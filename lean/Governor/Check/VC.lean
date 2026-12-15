import Governor.Semantics
import Governor.Check.Smt

/-!
# Verification conditions

For an admin rule `R` and an invariant `φ`, the query

  (all invariants, pre-state) ∧ (R's guard, pre-state) ∧ ¬ φ(post-state)

is unsatisfiable exactly when `R` cannot break `φ` from a valid state. States
are encoded symbolically: `Sym` gives, for each atom, an SMT term over the
pre-state's function symbols. The pre-state is the symbols themselves, and
each effect rewrites the terms the way `applyEffect` rewrites the state, so
the soundness proof (`Governor.Check.Sound`) goes effect by effect.

Names: rule parameter `x` is the SMT constant `@x`; bound variables are
`b0`, `b1`, … (numbered by nesting depth, so a binder never captures).
-/

namespace Governor.Check
open Governor

abbrev F := Formula String String
abbrev E := Effect String String

instance : Inhabited F := ⟨.tt⟩

structure NamedRule where
  name : String
  params : List String
  rule : Rule String String

instance : Inhabited NamedRule := ⟨{ name := "", params := [], rule := { guard := [], effects := [] } }⟩

/-- Role grants that some rule or event edits: the only ones that are state. -/
def editedGrants (rules : List NamedRule) : List (String × String) :=
  (rules.flatMap fun r => r.rule.effects.filterMap fun
    | .roleAdds r p | .roleDrops r p => some (r, p)
    | _ => none).eraseDups

structure Program where
  policy : Policy String String
  invariants : List (String × F)
  rules : List NamedRule
  events : List NamedRule
  /-- Role grants that are state (`editedGrants` of the rules and events).
  Soundness holds for any list, as long as states only grant these. -/
  editable : List (String × String)
  /-- For invariants compiled from a duty: the absences it must survive. -/
  slack : List (String × Nat) := []
  /-- Editable grants the policy declares (in force initially). -/
  initialGrants : List (String × String) := []

/-! ## Resilience levels

A duty with `resilient s` compiles to `at least k p. …` conditions. Events
(which cannot be refused) may use up one level of resilience: the bound drops
by one. In degraded mode, after `s - l` levels are used up, the bound is
`k - (s - l)`. Other invariants never weaken. -/

def atLevel (slack : Nat) (lvl : Option Nat) (φ : F) : F :=
  match lvl, φ with
  | some l, .atLeast k x b => if slack == 0 then φ else .atLeast (k - (slack - min l slack)) x b
  | _, _ => φ

/-- Is `φ` universal (true of a state unless some person breaks it)? Used by
the role lint, which only applies to such invariants. -/
def universal : F → Bool → Option Bool
  | .all _ _, pos => some pos
  | .ex _ _, pos => some !pos
  | .not φ, pos => universal φ !pos
  | .atLeast k _ _, pos => if k == 0 then none else some !pos
  | .atMost _ _ _, pos => some pos
  | _, _ => none

def degradedF (slack : Nat) (φ : F) : F :=
  match φ with
  | .atLeast k x b => if slack > 0 then .atLeast (k - 1) x b else φ
  | _ => φ

def fv : F → List String
  | .has x _ | .inRole x _ | .xhas x _ _ => [x]
  | .eq x y | .manages x y | .above _ x y => [x, y]
  | .tt => []
  | .not φ => fv φ
  | .and φ ψ | .or φ ψ => fv φ ++ fv ψ
  | .all x φ | .ex x φ | .atLeast _ x φ | .atMost _ x φ => (fv φ).filter (· ≠ x)

/-- The variables an effect is about. -/
def Effect.vars : E → List String
  | .gains x _ | .loses x _ | .joins x _ | .leaves x _ | .departs x => [x]
  | .reports x m => [x, m]
  | .xgains x _ _ | .xends x _ => [x]
  | .roleAdds _ _ | .roleDrops _ _ => []

/-- The checkable form of `NamedRule.WF`: guard and effects mention only
parameters. -/
def NamedRule.wfB (R : NamedRule) : Bool :=
  R.rule.guard.all (fun g => (fv g).all (fun y => decide (y ∈ R.params))) &&
  R.rule.effects.all (fun e => (Effect.vars e).all (fun x => decide (x ∈ R.params)))

/-- SMT names. -/
def pv (x : String) : V := .p x
def bv (n : Nat) : V := .b n

/-- A symbolic state: SMT terms for each atom, given the SMT variables naming
the people involved. -/
structure Sym where
  direct : V → String → Smt
  member : V → String → Smt
  manages : V → V → Smt
  rgrant : String → String → Smt
  xdirect : V → String → String → Smt

def preSym (editable : List (String × String)) : Sym where
  direct a p := .pred (.d p) [a]
  member a r := .pred (.m r) [a]
  manages a b := .pred .rel [a, b]
  rgrant r p := if editable.contains (r, p) then .pred (.g r p) [] else .ff
  xdirect a k p := .pred (.x k p) [a]

section
variable (P : Policy String String) (S : Sym)

/-- `holds`, symbolically. -/
def holdsS (a : V) (p : String) : Smt :=
  Smt.or' (S.direct a p) (Smt.any P.roles fun r => Smt.and' (S.member a r)
    (Smt.or' (Smt.ofBool (P.grantsStar r p)) (Smt.any (P.ancestors r) fun r₀ => S.rgrant r₀ p)))

/-- `inRole`, symbolically. -/
def inRoleS (a : V) (r : String) : Smt := Smt.any (P.seniors r) fun r' => S.member a r'

/-- `aboveB`: `u` is above `l` within `d` levels; `n` numbers fresh binders. -/
def aboveS : Nat → Nat → V → V → Smt
  | _, 0, _, _ => .ff
  | n, d + 1, u, l => Smt.or' (S.manages u l)
      (.ex (bv n) (Smt.and' (S.manages (bv n) l) (aboveS (n + 1) d u (bv n))))

/-- Pairwise distinct variables. -/
def distinctS : List V → Smt
  | [] => .tt
  | w :: ws => Smt.and' (Smt.every ws fun v => .not (.eq w v)) (distinctS ws)

def exs (ws : List V) (body : Smt) : Smt := ws.foldr (fun w acc => .ex w acc) body

/-- Encode a formula. `η` names the SMT variable of each formula variable;
`n` is the next fresh binder number. -/
def encode : Nat → (String → V) → F → Smt
  | _, η, .has x p => holdsS P S (η x) p
  | _, η, .inRole x r => inRoleS P S (η x) r
  | _, η, .eq x y => .eq (η x) (η y)
  | _, _, .tt => .tt
  | n, η, .not φ => Smt.not' (encode n η φ)
  | n, η, .and φ ψ => Smt.and' (encode n η φ) (encode n η ψ)
  | n, η, .or φ ψ => Smt.or' (encode n η φ) (encode n η ψ)
  | n, η, .all x φ => .all (bv n) (encode (n + 1) (Env.set η x (bv n)) φ)
  | n, η, .ex x φ => .ex (bv n) (encode (n + 1) (Env.set η x (bv n)) φ)
  | n, η, .atLeast k x φ =>
      let ws := (List.range k).map fun i => bv (n + i)
      exs ws (Smt.and' (distinctS ws) (Smt.every ws fun w => encode (n + k) (Env.set η x w) φ))
  | n, η, .atMost k x φ =>
      let ws := (List.range (k + 1)).map fun i => bv (n + i)
      Smt.not' (exs ws (Smt.and' (distinctS ws)
        (Smt.every ws fun w => encode (n + k + 1) (Env.set η x w) φ)))
  | _, η, .manages x y => S.manages (η x) (η y)
  | n, η, .above d x y => aboveS S n d (η x) (η y)
  | _, η, .xhas x p k => S.xdirect (η x) k p

end

/-- One effect, symbolically, mirroring `applyEffect`; `x` names parameter
`x`'s SMT constant. -/
def applyEffectS (S : Sym) : E → Sym
  | .gains x p => { S with direct := fun a q =>
      if q = p then Smt.or' (S.direct a q) (.eq a (pv x)) else S.direct a q }
  | .loses x p => { S with direct := fun a q =>
      if q = p then Smt.and' (S.direct a q) (Smt.not' (.eq a (pv x))) else S.direct a q }
  | .joins x r => { S with member := fun a s =>
      if s = r then Smt.or' (S.member a s) (.eq a (pv x)) else S.member a s }
  | .leaves x r => { S with member := fun a s =>
      if s = r then Smt.and' (S.member a s) (Smt.not' (.eq a (pv x))) else S.member a s }
  | .departs x => { S with
      direct := fun a q => Smt.and' (S.direct a q) (Smt.not' (.eq a (pv x)))
      member := fun a s => Smt.and' (S.member a s) (Smt.not' (.eq a (pv x)))
      xdirect := fun a k q => Smt.and' (S.xdirect a k q) (Smt.not' (.eq a (pv x)))
      manages := fun m r =>
        Smt.and' (Smt.and' (S.manages m r) (Smt.not' (.eq m (pv x)))) (Smt.not' (.eq r (pv x))) }
  | .reports x m =>
    let mg := fun a b => Smt.or' (Smt.and' (S.manages a b) (Smt.not' (.eq b (pv x))))
      (Smt.and' (.eq a (pv m)) (.eq b (pv x)))
    { S with manages := mg }
  | .roleAdds r p => { S with rgrant := fun rr q =>
      if rr = r ∧ q = p then .tt else S.rgrant rr q }
  | .roleDrops r p => { S with rgrant := fun rr q =>
      if rr = r ∧ q = p then .ff else S.rgrant rr q }
  | .xgains x p k => { S with xdirect := fun a kk q =>
      if kk = k ∧ q = p then Smt.or' (S.xdirect a kk q) (.eq a (pv x)) else S.xdirect a kk q }
  | .xends x k => { S with xdirect := fun a kk q =>
      if kk = k then Smt.and' (S.xdirect a kk q) (Smt.not' (.eq a (pv x))) else S.xdirect a kk q }

def applyAllS (S : Sym) (es : List E) : Sym := es.foldl applyEffectS S

/-- The parts of the query for rule `R` and invariant `φ`: the invariants
assumed (each encoded in the pre-state), the guard, and the goal: `φ` in the
pre-state and in the post-state. The query asserts the assumptions, the guard
and the negated post-state goal. -/
structure Query where
  assumptions : List Smt
  guard : Smt
  goalPre : Smt
  goalPost : Smt
  deriving Inhabited

/-- The invariants encoded in the pre-state: shared by every query. -/
def preInvs (pr : Program) : List Smt :=
  pr.invariants.map fun (_, ψ) => encode pr.policy (preSym pr.editable) 0 pv ψ

/-- The query, given the shared pre-state invariants and `φ`'s pre-state
encoding (so a driver can compute them once). -/
def queryWith (pr : Program) (pre : List Smt) (R : NamedRule) (φ : F) (φpre : Smt) : Query :=
  { assumptions := pre
    guard := Smt.every R.rule.guard fun g => encode pr.policy (preSym pr.editable) 0 pv g
    goalPre := φpre
    goalPost := encode pr.policy (applyAllS (preSym pr.editable) R.rule.effects) 0 pv φ }

/-- The query for arbitrary assumed formulas `A` and goal. -/
def queryFor (pr : Program) (A : List F) (R : NamedRule) (goal : F) : Query :=
  queryWith pr (A.map fun ψ => encode pr.policy (preSym pr.editable) 0 pv ψ) R goal
    (encode pr.policy (preSym pr.editable) 0 pv goal)

def query (pr : Program) (R : NamedRule) (φ : F) : Query :=
  queryWith pr (preInvs pr) R φ (encode pr.policy (preSym pr.editable) 0 pv φ)

/-- The query with only the assumptions in `sub` (a sublist of all of them, so
unsatisfiable with `sub` means unsatisfiable with all). -/
def Query.formulaOf (q : Query) (sub : List Smt) : Smt :=
  Smt.and' (Smt.every sub id) (Smt.and' q.guard (Smt.not' q.goalPost))

def Query.formula (q : Query) : Smt := q.formulaOf q.assumptions

/-- Frame: the effects leave `φ`'s encoding unchanged. Since `φ` is one of the
invariants, the query then asserts `φ` and `¬ φ` and needs no solver. -/
def Query.framed (q : Query) : Bool := decide (q.goalPre = q.goalPost)

end Governor.Check

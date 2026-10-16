/-!
# governor core semantics

A deep embedding of the core language of `docs/formal-core.md` §1–2, after
compilation: permissions and roles with a fixed (already closed) hierarchy,
formulas with counting quantifiers, effects, and admin/event steps.
Everything is executable, so the Python checker can be tested against it.
-/

namespace Governor

variable {Person Perm Role : Type} [DecidableEq Person] [DecidableEq Perm] [DecidableEq Role]

/-- The static part of a policy, with role inheritance already closed:
`grantsStar r p` says members of `r` hold `p` through fixed grants;
`seniors r` lists the roles whose members count as being in `r`;
`ancestors r` lists `r` and the roles it inherits from, whose *editable*
grants (part of the state) members of `r` also receive. -/
structure Policy (Perm Role : Type) where
  roles : List Role
  grantsStar : Role → Perm → Bool
  seniors : Role → List Role
  ancestors : Role → List Role

/-- An entitlement state over a finite list of people. Exception kinds are
named by strings. -/
structure State (Person Perm Role : Type) where
  people : List Person
  direct : Person → Perm → Bool
  member : Person → Role → Bool
  /-- `manages m r`: `m` is `r`'s line manager. -/
  manages : Person → Person → Bool := fun _ _ => false
  /-- Editable role grants currently in force. -/
  rgrant : Role → Perm → Bool := fun _ _ => false
  /-- Exception access: `xdirect a k p`, held apart from normal access. -/
  xdirect : Person → String → Perm → Bool := fun _ _ _ => false

/-- Effective (normal) holding: a direct grant, a fixed role grant, or an
editable grant of the role or one it inherits from. -/
def holds (P : Policy Perm Role) (σ : State Person Perm Role) (a : Person) (p : Perm) : Bool :=
  σ.direct a p || P.roles.any (fun r => σ.member a r &&
    (P.grantsStar r p || (P.ancestors r).any (fun r₀ => σ.rgrant r₀ p)))

/-- `u` is above `l` within `d` management levels. -/
def aboveB (σ : State Person Perm Role) : Nat → Person → Person → Bool
  | 0, _, _ => false
  | d + 1, u, l => σ.manages u l || σ.people.any (fun m => σ.manages m l && aboveB σ d u m)

/-- Effective membership: in `r` or in a role that inherits from it. -/
def inRole (P : Policy Perm Role) (σ : State Person Perm Role) (a : Person) (r : Role) : Bool :=
  (P.seniors r).any (fun r' => σ.member a r')

inductive Formula (Perm Role : Type) where
  | has : String → Perm → Formula Perm Role
  | inRole : String → Role → Formula Perm Role
  | eq : String → String → Formula Perm Role
  | tt : Formula Perm Role
  | not : Formula Perm Role → Formula Perm Role
  | and : Formula Perm Role → Formula Perm Role → Formula Perm Role
  | or : Formula Perm Role → Formula Perm Role → Formula Perm Role
  | all : String → Formula Perm Role → Formula Perm Role
  | ex : String → Formula Perm Role → Formula Perm Role
  | atLeast : Nat → String → Formula Perm Role → Formula Perm Role
  | atMost : Nat → String → Formula Perm Role → Formula Perm Role
  | manages : String → String → Formula Perm Role
  | above : Nat → String → String → Formula Perm Role
  | xhas : String → Perm → String → Formula Perm Role

/-- Update a variable environment. -/
def Env.set (ρ : String → Person) (x : String) (a : Person) : String → Person :=
  fun y => if y = x then a else ρ y

def eval (P : Policy Perm Role) (σ : State Person Perm Role) :
    (String → Person) → Formula Perm Role → Bool
  | ρ, .has x p => holds P σ (ρ x) p
  | ρ, .inRole x r => inRole P σ (ρ x) r
  | ρ, .eq x y => decide (ρ x = ρ y)
  | _, .tt => true
  | ρ, .not φ => !(eval P σ ρ φ)
  | ρ, .and φ ψ => eval P σ ρ φ && eval P σ ρ ψ
  | ρ, .or φ ψ => eval P σ ρ φ || eval P σ ρ ψ
  | ρ, .all x φ => σ.people.all (fun a => eval P σ (Env.set ρ x a) φ)
  | ρ, .ex x φ => σ.people.any (fun a => eval P σ (Env.set ρ x a) φ)
  | ρ, .atLeast k x φ =>
      decide (k ≤ (σ.people.filter (fun a => eval P σ (Env.set ρ x a) φ)).length)
  | ρ, .atMost k x φ =>
      decide ((σ.people.filter (fun a => eval P σ (Env.set ρ x a) φ)).length ≤ k)
  | ρ, .manages x y => σ.manages (ρ x) (ρ y)
  | ρ, .above d x y => aboveB σ d (ρ x) (ρ y)
  | ρ, .xhas x p k => σ.xdirect (ρ x) k p

inductive Effect (Perm Role : Type) where
  | gains : String → Perm → Effect Perm Role
  | loses : String → Perm → Effect Perm Role
  | joins : String → Role → Effect Perm Role
  | leaves : String → Role → Effect Perm Role
  | departs : String → Effect Perm Role
  | reports : String → String → Effect Perm Role
  | roleAdds : Role → Perm → Effect Perm Role
  | roleDrops : Role → Perm → Effect Perm Role
  | xgains : String → Perm → String → Effect Perm Role
  | xends : String → String → Effect Perm Role

/-- The person variable an effect is about (role edits have none). -/
def Effect.subject : Effect Perm Role → String
  | .gains x _ | .loses x _ | .joins x _ | .leaves x _ | .departs x => x
  | .reports x _ | .xgains x _ _ | .xends x _ => x
  | .roleAdds _ _ | .roleDrops _ _ => ""

/-- Role edits change every holder at once. -/
def Effect.isRoleEdit : Effect Perm Role → Bool
  | .roleAdds _ _ | .roleDrops _ _ => true
  | _ => false

def applyEffect (σ : State Person Perm Role) (ρ : String → Person) :
    Effect Perm Role → State Person Perm Role
  | .gains x p => { σ with direct := fun a q => σ.direct a q || (decide (a = ρ x) && decide (q = p)) }
  | .loses x p => { σ with direct := fun a q => σ.direct a q && !(decide (a = ρ x) && decide (q = p)) }
  | .joins x r => { σ with member := fun a s => σ.member a s || (decide (a = ρ x) && decide (s = r)) }
  | .leaves x r => { σ with member := fun a s => σ.member a s && !(decide (a = ρ x) && decide (s = r)) }
  | .departs x => { σ with direct := fun a q => σ.direct a q && !decide (a = ρ x),
                           member := fun a s => σ.member a s && !decide (a = ρ x),
                           xdirect := fun a k q => σ.xdirect a k q && !decide (a = ρ x),
                           manages := fun m r => σ.manages m r && !decide (m = ρ x) && !decide (r = ρ x) }
  | .reports x m => { σ with manages := fun a b =>
      (σ.manages a b && !decide (b = ρ x)) || (decide (a = ρ m) && decide (b = ρ x)) }
  | .roleAdds r p => { σ with rgrant := fun rr q => σ.rgrant rr q || (decide (rr = r) && decide (q = p)) }
  | .roleDrops r p => { σ with rgrant := fun rr q => σ.rgrant rr q && !(decide (rr = r) && decide (q = p)) }
  | .xgains x p k => { σ with xdirect := fun a kk q =>
      (σ.xdirect a kk q || (decide (a = ρ x) && decide (kk = k) && decide (q = p))) }
  | .xends x k => { σ with xdirect := fun a kk q => σ.xdirect a kk q && !(decide (a = ρ x) && decide (kk = k)) }

/-- Effects apply in order. -/
def applyAll (σ : State Person Perm Role) (ρ : String → Person) (es : List (Effect Perm Role)) :
    State Person Perm Role :=
  es.foldl (fun s e => applyEffect s ρ e) σ

/-- An admin rule or an event: a guard and effects over parameter variables. -/
structure Rule (Perm Role : Type) where
  guard : List (Formula Perm Role)
  effects : List (Effect Perm Role)

def Rule.enabled (P : Policy Perm Role) (σ : State Person Perm Role) (ρ : String → Person)
    (r : Rule Perm Role) : Prop :=
  ∀ g ∈ r.guard, eval P σ ρ g = true

/-- One step: some rule, some binding of its parameters, guard true. -/
def Step (P : Policy Perm Role) (rules : List (Rule Perm Role))
    (σ σ' : State Person Perm Role) : Prop :=
  ∃ r ∈ rules, ∃ ρ, r.enabled P σ ρ ∧ σ' = applyAll σ ρ r.effects

inductive Reach (P : Policy Perm Role) (rules : List (Rule Perm Role)) :
    State Person Perm Role → State Person Perm Role → Prop
  | refl (σ) : Reach P rules σ σ
  | step {σ₀ σ σ'} : Reach P rules σ₀ σ → Step P rules σ σ' → Reach P rules σ₀ σ'

/-- A state satisfies the invariants (closed formulas, any environment). -/
def Inv (P : Policy Perm Role) (I : List (Formula Perm Role)) (σ : State Person Perm Role) : Prop :=
  ∀ φ ∈ I, ∀ ρ, eval P σ ρ φ = true

end Governor

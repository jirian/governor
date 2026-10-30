/-!
# A small SMT language

The verification conditions the checker sends to the solver: Boolean
formulas over one uninterpreted sort of people, with Boolean-valued function
symbols (`pred f [x, y]`, nullary for constants) and first-order quantifiers.
Variables are strings. `denote` gives the meaning the soundness proof uses;
`toSmtLib` prints the same term for the solver.
-/

namespace Governor.Check

/-- Function symbols: one per atom of the state. `d p` is direct holding of
permission `p`, `m r` membership of role `r`, `rel` the reporting relation,
`g r p` an editable grant of `p` to `r` (nullary), `x k p` exception access. -/
inductive FSym where
  | d (p : String)
  | m (r : String)
  | rel
  | g (r p : String)
  | x (k p : String)
  deriving Inhabited, Repr, DecidableEq, Hashable

/-- The solver's name for a symbol. Injective as long as names contain no `:`
(the checker rejects such policies). -/
def FSym.name : FSym → String
  | .d p => "d:" ++ p
  | .m r => "m:" ++ r
  | .rel => "rel"
  | .g r p => "g:" ++ r ++ ":" ++ p
  | .x k p => "x:" ++ k ++ ":" ++ p

/-- SMT variables: `p x` is the constant for rule parameter `x`; `b n` is a
bound variable. -/
inductive V where
  | p (x : String)
  | b (n : Nat)
  deriving Inhabited, Repr, DecidableEq, Hashable

def V.name : V → String
  | .p x => "@" ++ x
  | .b n => "b" ++ toString n

inductive Smt where
  | tt
  | ff
  | pred (f : FSym) (args : List V)
  | eq (x y : V)
  | not (a : Smt)
  | and (a b : Smt)
  | or (a b : Smt)
  | all (x : V) (a : Smt)
  | ex (x : V) (a : Smt)
  deriving Inhabited, Repr, DecidableEq

/-- An interpretation: a domain `D`, a meaning for every function symbol, and
values for variables. -/
structure Interp (D : Type) where
  fn : FSym → List D → Bool

def Env.set {α D : Type} [DecidableEq α] (ν : α → D) (x : α) (d : D) : α → D :=
  fun y => if y = x then d else ν y

/-- Truth in an interpretation. Quantifiers range over all of `D`. -/
def denote {D : Type} (M : Interp D) : (V → D) → Smt → Prop
  | _, .tt => True
  | _, .ff => False
  | ν, .pred f xs => M.fn f (xs.map ν) = true
  | ν, .eq x y => ν x = ν y
  | ν, .not a => ¬ denote M ν a
  | ν, .and a b => denote M ν a ∧ denote M ν b
  | ν, .or a b => denote M ν a ∨ denote M ν b
  | ν, .all x a => ∀ d, denote M (Env.set ν x d) a
  | ν, .ex x a => ∃ d, denote M (Env.set ν x d) a

/-! ## Smart constructors

They fold `tt`/`ff` away, which keeps queries small; each is proved to mean
the same as the plain constructor. -/

def Smt.and' : Smt → Smt → Smt
  | .tt, b => b
  | a, .tt => a
  | .ff, _ => .ff
  | _, .ff => .ff
  | a, b => .and a b

def Smt.or' : Smt → Smt → Smt
  | .ff, b => b
  | a, .ff => a
  | .tt, _ => .tt
  | _, .tt => .tt
  | a, b => .or a b

def Smt.not' : Smt → Smt
  | .tt => .ff
  | .ff => .tt
  | a => .not a

def Smt.ofBool : Bool → Smt
  | true => .tt
  | false => .ff

/-- Disjunction of a list, `ff` when empty. -/
def Smt.any {α : Type} (xs : List α) (f : α → Smt) : Smt :=
  xs.foldr (fun x acc => Smt.or' (f x) acc) .ff

/-- Conjunction of a list, `tt` when empty. -/
def Smt.every {α : Type} (xs : List α) (f : α → Smt) : Smt :=
  xs.foldr (fun x acc => Smt.and' (f x) acc) .tt

section
variable {D : Type} (M : Interp D) (ν : V → D)

@[simp] theorem denote_and' (a b : Smt) :
    denote M ν (Smt.and' a b) ↔ denote M ν a ∧ denote M ν b := by
  unfold Smt.and'; split <;> simp_all [denote]

@[simp] theorem denote_or' (a b : Smt) :
    denote M ν (Smt.or' a b) ↔ denote M ν a ∨ denote M ν b := by
  unfold Smt.or'; split <;> simp_all [denote]

@[simp] theorem denote_not' (a : Smt) : denote M ν (Smt.not' a) ↔ ¬ denote M ν a := by
  unfold Smt.not'; split <;> simp_all [denote]

@[simp] theorem denote_ofBool (b : Bool) : denote M ν (Smt.ofBool b) ↔ b = true := by
  cases b <;> simp [Smt.ofBool, denote]

@[simp] theorem denote_any {α : Type} (xs : List α) (f : α → Smt) :
    denote M ν (Smt.any xs f) ↔ ∃ x ∈ xs, denote M ν (f x) := by
  induction xs with
  | nil => simp [Smt.any, denote]
  | cons x xs ih => simp_all [Smt.any]

@[simp] theorem denote_every {α : Type} (xs : List α) (f : α → Smt) :
    denote M ν (Smt.every xs f) ↔ ∀ x ∈ xs, denote M ν (f x) := by
  induction xs with
  | nil => simp [Smt.every, denote]
  | cons x xs ih => simp_all [Smt.every]

end

/-! ## SMT-LIB output -/

/-- Quoted symbols allow any name without `|` or `\`; the checker rejects
policies whose names contain them. -/
def sym (s : String) : String := "|" ++ s ++ "|"

def Smt.toSmtLib : Smt → String
  | .tt => "true"
  | .ff => "false"
  | .pred f [] => sym f.name
  | .pred f xs => "(" ++ sym f.name ++ " " ++ " ".intercalate (xs.map (sym ∘ V.name)) ++ ")"
  | .eq x y => "(= " ++ sym x.name ++ " " ++ sym y.name ++ ")"
  | .not a => "(not " ++ a.toSmtLib ++ ")"
  | .and a b => "(and " ++ a.toSmtLib ++ " " ++ b.toSmtLib ++ ")"
  | .or a b => "(or " ++ a.toSmtLib ++ " " ++ b.toSmtLib ++ ")"
  | .all x a => "(forall ((" ++ sym x.name ++ " Person)) " ++ a.toSmtLib ++ ")"
  | .ex x a => "(exists ((" ++ sym x.name ++ " Person)) " ++ a.toSmtLib ++ ")"

end Governor.Check

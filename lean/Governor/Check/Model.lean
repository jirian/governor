import Governor.Check.VC

/-!
# Counterexamples from solver models

When the solver answers `sat`, its model is read back as a concrete state and
parameter values, and the state is checked with the semantics itself
(`certify`). Nothing here needs to be right for soundness: a misread model
just fails the check, and the counterexample is reported as unconfirmed.
`Governor.Check.cti_sound` states what a passing check means.
-/

namespace Governor.Check
open Governor

/-! ## S-expressions -/

inductive Sexp where
  | atom (s : String)
  | list (xs : List Sexp)
  deriving Inhabited, Repr

/-- Tokens: parentheses, `|quoted|` symbols (bars dropped), strings, atoms;
`;` starts a comment. -/
def tokenize (s : String) : List String := Id.run do
  let cs := s.toList
  let mut out : Array String := #[]
  let mut cur : String := ""
  let mut i := 0
  let n := cs.length
  let arr := cs.toArray
  while i < n do
    let c := arr[i]!
    if c == ';' then
      if cur != "" then out := out.push cur; cur := ""
      while i < n && arr[i]! != '\n' do i := i + 1
    else if c == '|' then
      if cur != "" then out := out.push cur; cur := ""
      i := i + 1
      let mut q := ""
      while i < n && arr[i]! != '|' do q := q.push arr[i]!; i := i + 1
      out := out.push ("|" ++ q)
      i := i + 1
    else if c == '(' || c == ')' then
      if cur != "" then out := out.push cur; cur := ""
      out := out.push (String.singleton c)
      i := i + 1
    else if c.isWhitespace then
      if cur != "" then out := out.push cur; cur := ""
      i := i + 1
    else
      cur := cur.push c
      i := i + 1
  if cur != "" then out := out.push cur
  return out.toList

/-- A quoted token keeps a leading `|` so `(` inside a name is not a paren. -/
def unquote (t : String) : String := if t.startsWith "|" then t.drop 1 |>.toString else t

partial def parseSexps : List String → List Sexp × List String
  | [] => ([], [])
  | ")" :: rest => ([], ")" :: rest)
  | "(" :: rest =>
    let (inner, rest') := parseSexps rest
    let rest'' := match rest' with | ")" :: r => r | r => r
    let (more, rest''') := parseSexps rest''
    (.list inner :: more, rest''')
  | t :: rest =>
    let (more, rest') := parseSexps rest
    (.atom (unquote t) :: more, rest')

def Sexp.parseAll (s : String) : List Sexp := (parseSexps (tokenize s)).1

/-! ## Evaluating a model -/

inductive Val where
  | b (v : Bool)
  | e (name : String)
  deriving Inhabited, BEq, Repr

structure Model where
  elems : List String
  defs : List (String × List String × Sexp)   -- name, parameters, body

def Model.ofSexp : Sexp → Model
  | .list items =>
    let decls := items.filterMap fun
      | .list [.atom "declare-fun", .atom n, .list [], .atom "Person"] => some n
      | _ => none
    let defs := items.filterMap fun
      | .list [.atom "define-fun", .atom n, .list ps, _, body] =>
        some (n, ps.filterMap (fun | .list [.atom p, _] => some p | _ => none), body)
      | _ => none
    { elems := decls, defs := defs }
  | _ => { elems := [], defs := [] }

partial def Model.eval (M : Model) (env : List (String × Val)) : Sexp → Val
  | .atom "true" => .b true
  | .atom "false" => .b false
  | .atom a =>
    match env.lookup a with
    | some v => v
    | none =>
      if M.elems.contains a then .e a else
      match M.defs.find? (·.1 == a) with
      | some (_, [], body) => M.eval [] body
      | _ => .e a
  | .list [.atom "ite", c, t, f] =>
    if M.eval env c == .b true then M.eval env t else M.eval env f
  | .list (.atom "and" :: xs) => .b (xs.all fun x => M.eval env x == .b true)
  | .list (.atom "or" :: xs) => .b (xs.any fun x => M.eval env x == .b true)
  | .list [.atom "not", x] => .b (M.eval env x != .b true)
  | .list [.atom "=>", x, y] => .b (M.eval env x != .b true || M.eval env y == .b true)
  | .list [.atom "=", x, y] => .b (M.eval env x == M.eval env y)
  | .list (.atom "distinct" :: xs) =>
    let vs := xs.map (M.eval env)
    .b (vs.length == (vs.foldl (fun acc v => if acc.contains v then acc else acc ++ [v]) []).length)
  | .list [.atom "let", .list binds, body] =>
    let env' := binds.filterMap (fun | .list [.atom v, e] => some (v, M.eval env e) | _ => none)
    M.eval (env' ++ env) body
  | .list (.atom f :: args) =>
    match M.defs.find? (·.1 == f) with
    | some (_, ps, body) => M.eval (ps.zip (args.map (M.eval env)) ++ env) body
    | none => .b false
  | _ => .b false

/-- A Boolean symbol at some elements; symbols the model leaves out are false. -/
def Model.pred (M : Model) (f : FSym) (args : List String) : Bool :=
  match M.defs.find? (·.1 == f.name) with
  | some (_, ps, body) => M.eval (ps.zip (args.map Val.e)) body == .b true
  | none => false

/-- The person the model gives parameter `x`; a parameter the query does not
constrain is absent from the model and may be anyone, so take the first. -/
def Model.person (M : Model) (x : String) : String :=
  match M.eval [] (.atom (pv x).name) with
  | .e a => if M.elems.contains a then a else M.elems.headD ""
  | _ => M.elems.headD ""

/-- The concrete state a model describes. Only editable role grants are read. -/
def Model.state (M : Model) (editable : List (String × String)) : State String String String where
  people := M.elems
  direct a p := M.pred (.d p) [a]
  member a r := M.pred (.m r) [a]
  manages a b := M.pred .rel [a, b]
  rgrant r p := editable.contains (r, p) && M.pred (.g r p) []
  xdirect a k p := M.pred (.x k p) [a]

/-! ## The check -/

/-- `σ, ρ` is a counterexample to rule `R` preserving `φ`: a valid state (people
listed once, parameters among them, every invariant true) where `R`'s guard
holds and `φ` fails afterwards. Decided with the semantics itself. -/
def certifyWith (pr : Program) (assume : List F) (R : NamedRule) (φ : F)
    (σ : State String String String) (ρ : String → String) : Bool :=
  let P := pr.policy
  decide σ.people.Nodup &&
  R.params.all (fun x => σ.people.contains (ρ x)) &&
  assume.all (fun ψ => eval P σ ρ ψ) &&
  R.rule.guard.all (fun g => eval P σ ρ g) &&
  !(eval P (applyAll σ ρ R.rule.effects) ρ φ)

/-- `σ, ρ` is a valid state (people listed once, parameters among them,
every invariant true) where `R`'s guard holds and `extra` holds of `ρ`. Decides
the `sat` answers of the sanity checks. -/
def certifyEnabled (pr : Program) (R : NamedRule) (σ : State String String String)
    (ρ : String → String) : Bool :=
  decide σ.people.Nodup &&
  R.params.all (fun x => σ.people.contains (ρ x)) &&
  pr.invariants.all (fun (_, ψ) => eval pr.policy σ ρ ψ) &&
  R.rule.guard.all (fun g => eval pr.policy σ ρ g)

/-- A valid state: every invariant true. -/
def certifySat (pr : Program) (σ : State String String String) : Bool :=
  decide σ.people.Nodup && !σ.people.isEmpty &&
  pr.invariants.all (fun (_, ψ) => eval pr.policy σ (fun _ => σ.people.headD "") ψ)

def certify (pr : Program) (R : NamedRule) (φ : F) (σ : State String String String)
    (ρ : String → String) : Bool :=
  certifyWith pr (pr.invariants.map Prod.snd) R φ σ ρ

end Governor.Check

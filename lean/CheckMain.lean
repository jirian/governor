import Lean.Data.Json
import Governor.Check.Input
import Governor.Check.Model
import Governor.Front.Elab

/-!
# governor-check

    governor-check policy.acc [z3-path]
    governor-check program.json [z3-path]

Reads a core program (written by `governor export`), builds the verification
condition of every admin rule against every invariant, asks the solver, and
prints one line per pair: `rule<TAB>invariant<TAB>preserved|cti|unknown`.

Only `preserved` relies on the solver: it means the solver found the query
unsatisfiable. The solver path comes from the argument, `$GOVERNOR_Z3`, or
`z3` on the path.
-/

open Lean Governor Governor.Check Governor.Check.Json

/-- Function symbols with their arities, and free variables, of a term. -/
partial def collect (bound : List V) :
    Smt → StateM (Std.HashMap FSym Nat × List V) Unit
  | .tt | .ff => pure ()
  | .pred f xs => modify fun (fs, vs) =>
      (fs.insert f xs.length, vs ++ xs.filter fun x => !bound.contains x && !vs.contains x)
  | .eq x y => modify fun (fs, vs) =>
      (fs, vs ++ [x, y].filter fun v => !bound.contains v && !vs.contains v)
  | .not a => collect bound a
  | .and a b | .or a b => do collect bound a; collect bound b
  | .all x a | .ex x a => collect (x :: bound) a

def declareFun (f : FSym) (arity : Nat) : String :=
  "(declare-fun " ++ sym f.name ++ " (" ++ " ".intercalate (List.replicate arity "Person") ++ ") Bool)"

def badName (s : String) : Bool := s.any fun c => c == '|' || c == '\\' || c == ':'

def symbols (t : Smt) : Std.HashMap FSym Nat :=
  ((collect [] t).run ({}, [])).2.1

/-- One SMT-LIB script for a list of closed-up queries; `(check-sat)` per query. -/
def script (qs : List Smt) : String := Id.run do
  let ((), (fs, _)) := (qs.forM fun q => collect [] q).run ({}, [])
  let mut out := #["(set-option :produce-models true)", "(set-logic ALL)", "(declare-sort Person 0)"]
  for (f, k) in fs.toList do out := out.push (declareFun f k)
  for q in qs do
    let ((), (_, vs)) := (collect [] q).run ({}, [])
    out := out.push "(push 1)"
    for v in vs do out := out.push ("(declare-const " ++ sym v.name ++ " Person)")
    out := out.push ("(assert " ++ q.toSmtLib ++ ")")
    out := out.push "(check-sat)"
    out := out.push "(get-model)"
    out := out.push "(pop 1)"
  return "\n".intercalate out.toList ++ "\n"

/-- The solver's answer to each query, with its model when it gave one. -/
def solve (z3 file : String) (qs : List Smt) : IO (List (String × Option Model)) := do
  if qs.isEmpty then return []
  IO.FS.writeFile file (script qs)
  let res ← IO.Process.output { cmd := z3, args := #["-t:10000", file] }
  -- Each `(check-sat)` prints an answer; each `(get-model)` a model or an error.
  let rec pairUp : List Sexp → List (String × Option Model)
    | .atom a :: .list (.atom "error" :: _) :: rest => (a, none) :: pairUp rest
    | .atom a :: m@(.list _) :: rest => (a, some (Model.ofSexp m)) :: pairUp rest
    | .atom a :: rest => (a, none) :: pairUp rest
    | _ :: rest => pairUp rest
    | [] => []
  let answers := pairUp (Sexp.parseAll res.stdout)
  if answers.length != qs.length then
    throw <| IO.userError s!"expected {qs.length} answers, solver said:\n{res.stdout}{res.stderr}"
  return answers

def main (args : List String) : IO UInt32 := do
  let some file := args.head? | IO.eprintln "usage: governor-check program.json [z3]"; return 2
  let z3 ← match args[1]? with
    | some p => pure p
    | none => pure ((← IO.getEnv "GOVERNOR_Z3").getD "z3")
  let src ← IO.FS.readFile file
  -- A policy file goes through the Lean front end; JSON is the exported core.
  let loaded := if file.endsWith ".acc" then Governor.Front.load src
    else Json.parse src >>= parseProgram
  let pr ← match loaded with
    | .ok pr => pure pr
    | .error e => IO.eprintln s!"error: {e}"; return 2
  -- The side conditions of `preserved_sound`, and an injective printer.
  if let some R := pr.rules.find? (!·.wfB) then
    IO.eprintln s!"error: rule {R.name} mentions a variable that is not a parameter"; return 2
  if let some (n, _) := pr.invariants.find? (fun (_, φ) => !(fv φ).isEmpty) then
    IO.eprintln s!"error: invariant {n} has free variables"; return 2
  let names := pr.policy.roles ++ pr.invariants.map (·.1) ++ pr.rules.map (·.name)
  if let some n := names.find? badName then
    IO.eprintln s!"error: name {n} contains |, \\ or :"; return 2
  -- The shared parts of every query: the pre-state, the invariants encoded in
  -- it, and their symbols. Each query below is `query pr R φ` (`VC.lean`),
  -- built from these pieces so nothing is encoded twice.
  let pre := preSym pr.editable
  let preList := preInvs pr
  let preEnc := preList.toArray
  let preSyms := preEnc.map symbols
  let invs := pr.invariants.toArray
  let rules := pr.rules.toArray
  let nInv := invs.size
  let mut allSyms : Std.HashMap FSym Nat := preSyms.foldl (·.insertMany ·) {}
  -- 1. Frame: the effects do not touch what the invariant reads.
  -- 2. Sliced: only the invariants sharing a symbol with the guard or goal.
  --    Unsat with a sublist of the assumptions is unsat with all of them.
  -- 3. Full query, for the rest.
  let mut status : Array String := Array.replicate (rules.size * nInv) "preserved"
  let mut opens : Array (Nat × Query × List Smt × Bool) := #[]   -- pair index, query, slice, slice is all
  for ri in [0:rules.size] do
    let R := rules[ri]!
    let guard := Smt.every R.rule.guard fun g => encode pr.policy pre 0 pv g
    let post := applyAllS pre R.rule.effects
    let guardSyms := symbols guard
    for ii in [0:nInv] do
      let goalPost := encode pr.policy post 0 pv invs[ii]!.2
      let q : Query := { assumptions := preList, guard, goalPre := preEnc[ii]!, goalPost }
      if q.framed then continue
      let touched := guardSyms.insertMany (symbols goalPost)
      allSyms := allSyms.insertMany touched
      let keep := (List.range nInv).filter fun j =>
        preSyms[j]!.toList.any fun (f, _) => touched.contains f
      opens := opens.push (ri * nInv + ii, q, keep.map (preEnc[·]!), keep.length == nInv)
  let parts : FSym → List String
    | .d p | .m p => [p]
    | .rel => []
    | .g a b | .x a b => [a, b]
  if let some (f, _) := allSyms.toList.find? (fun (f, _) => (parts f).any badName) then
    IO.eprintln s!"error: symbol {f.name}: names must not contain |, \\ or :"; return 2
  let sliced ← solve z3 (file ++ ".sliced.smt2") (opens.toList.map fun (_, q, sub, _) => q.formulaOf sub)
  let mut answers : Array (String × Option Model) := sliced.toArray
  let againIdx := (List.range opens.size).filter fun k =>
    answers[k]!.1 != "unsat" && !opens[k]!.2.2.2
  let full ← solve z3 (file ++ ".full.smt2") (againIdx.map fun k => opens[k]!.2.1.formula)
  for (k, a) in againIdx.zip full do answers := answers.set! k a
  for k in [0:opens.size] do
    let (idx, _, _, _) := opens[k]!
    let R := rules[idx / nInv]!
    let φ := invs[idx % nInv]!.2
    status := status.set! idx <| match answers[k]! with
      | ("unsat", _) => "preserved"
      -- Certify: read the model as a state and check it with the semantics.
      | ("sat", some M) => if certify pr R φ (M.state pr.editable) M.person then "cti" else "unconfirmed"
      | ("sat", none) => "unconfirmed"
      | _ => "unknown"
  for idx in [0:status.size] do
    IO.println s!"{rules[idx / nInv]!.name}\t{invs[idx % nInv]!.1}\t{status[idx]!}"
  return 0

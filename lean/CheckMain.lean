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

/-- Check each rule against each goal, assuming `A` in the pre-state: the
query for a pair is `queryFor pr A R goal` (`VC.lean`); `preserved` is sound by
`query_sound`, and `cti` is certified by `certifyWith` (`certifyWith_sound`).
`goals[i]` is the goal for invariant `i`, or none to skip it. -/
def matrix (pr : Program) (z3 file : String) (rules : Array NamedRule) (A : List F)
    (goals : Array (Option F)) : IO (Array (Nat × Nat × String)) := do
  let pre := preSym pr.editable
  let preList := A.map fun ψ => encode pr.policy pre 0 pv ψ
  let preEnc := preList.toArray
  let preSyms := preEnc.map symbols
  let goalPre := goals.map fun g? => g?.map fun g => encode pr.policy pre 0 pv g
  let nInv := goals.size
  let mut out : Array (Nat × Nat × String) := #[]
  let mut opens : Array (Nat × Nat × F × Query × List Smt × Bool) := #[]
  for ri in [0:rules.size] do
    let R := rules[ri]!
    let guard := Smt.every R.rule.guard fun g => encode pr.policy pre 0 pv g
    let post := applyAllS pre R.rule.effects
    let guardSyms := symbols guard
    for ii in [0:nInv] do
      let some goal := goals[ii]! | continue
      let some gPre := goalPre[ii]! | continue
      let goalPost := encode pr.policy post 0 pv goal
      let q : Query := { assumptions := preList, guard, goalPre := gPre, goalPost }
      if q.framed then out := out.push (ri, ii, "preserved"); continue
      let touched := guardSyms.insertMany (symbols goalPost)
      let keep := (List.range preEnc.size).filter fun j =>
        preSyms[j]!.toList.any fun (f, _) => touched.contains f
      opens := opens.push (ri, ii, goal, q, keep.map (preEnc[·]!), keep.length == preEnc.size)
  let sliced ← solve z3 (file ++ ".sliced.smt2") (opens.toList.map fun (_, _, _, q, sub, _) => q.formulaOf sub)
  let mut answers := sliced.toArray
  let againIdx := (List.range opens.size).filter fun k => answers[k]!.1 != "unsat" && !opens[k]!.2.2.2.2.2
  let full ← solve z3 (file ++ ".full.smt2") (againIdx.map fun k => opens[k]!.2.2.2.1.formula)
  for (k, a) in againIdx.zip full do answers := answers.set! k a
  for k in [0:opens.size] do
    let (ri, ii, goal, _, _, _) := opens[k]!
    let st := match answers[k]! with
      | ("unsat", _) => "preserved"
      | ("sat", some M) =>
        if certifyWith pr A rules[ri]! goal (M.state pr.editable) M.person then "cti" else "unconfirmed"
      | ("sat", none) => "unconfirmed"
      | _ => "unknown"
    out := out.push (ri, ii, st)
  return out.qsort fun a b => a.1 < b.1 || (a.1 == b.1 && a.2.1 < b.2.1)

/-- Function symbols must have names the printer keeps apart. -/
def symbolsOk (pr : Program) : Option String := Id.run do
  let pre := preSym pr.editable
  let mut syms : Std.HashMap FSym Nat := {}
  for (_, ψ) in pr.invariants do syms := syms.insertMany (symbols (encode pr.policy pre 0 pv ψ))
  for R in pr.rules ++ pr.events do
    for g in R.rule.guard do syms := syms.insertMany (symbols (encode pr.policy pre 0 pv g))
  let parts : FSym → List String
    | .d p | .m p => [p]
    | .rel => []
    | .g a b | .x a b => [a, b]
  -- Effects can only name symbols of roles and permissions already checked above,
  -- or grants and exception kinds; check those too.
  for R in pr.rules ++ pr.events do
    for e in R.rule.effects do
      match e with
      | .roleAdds r p | .roleDrops r p => syms := syms.insert (.g r p) 0
      | .xgains _ p k => syms := syms.insert (.x k p) 1
      | .gains _ p | .loses _ p => syms := syms.insert (.d p) 1
      | .joins _ r | .leaves _ r => syms := syms.insert (.m r) 1
      | _ => pure ()
  return (syms.toList.find? (fun (f, _) => (parts f).any badName)).map (·.1.name)

def main (argv : List String) : IO UInt32 := do
  let all := argv.contains "--all"
  let args := argv.filter (· != "--all")
  let some file := args.head? | IO.eprintln "usage: governor-check [--all] policy.acc|program.json [z3]"; return 2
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
  if let some R := (pr.rules ++ pr.events).find? (!·.wfB) then
    IO.eprintln s!"error: rule {R.name} mentions a variable that is not a parameter"; return 2
  if let some (n, _) := pr.invariants.find? (fun (_, φ) => !(fv φ).isEmpty) then
    IO.eprintln s!"error: invariant {n} has free variables"; return 2
  let names := pr.policy.roles ++ pr.invariants.map (·.1) ++ pr.rules.map (·.name)
  if let some n := names.find? badName then
    IO.eprintln s!"error: name {n} contains |, \\ or :"; return 2
  if let some n := symbolsOk pr then
    IO.eprintln s!"error: symbol {n}: names must not contain |, \\ or :"; return 2
  let invs := pr.invariants.toArray
  let A := pr.invariants.map Prod.snd
  let slackOf (n : String) := (pr.slack.lookup n).getD 0
  let show_ (tag : String) (rules : Array NamedRule) (res : Array (Nat × Nat × String)) : IO Unit :=
    for (ri, ii, st) in res do
      IO.println s!"{tag}{rules[ri]!.name}\t{invs[ii]!.1}\t{st}"
  let rules := pr.rules.toArray
  show_ "" rules (← matrix pr z3 file rules A (invs.map fun (_, φ) => some φ))
  if all then
    -- Events cannot be refused: they may use up one level of a duty's resilience.
    let events := pr.events.toArray
    show_ "event\t" events
      (← matrix pr z3 file events A (invs.map fun (n, φ) => some (degradedF (slackOf n) φ)))
    let top := invs.foldl (fun m (n, _) => max m (slackOf n)) 0
    for lvl in [0:top] do
      let Al := pr.invariants.map fun (n, φ) => atLevel (slackOf n) (some lvl) φ
      -- Admin rules in degraded mode keep every invariant at its level.
      show_ s!"degraded{lvl}\t" rules
        (← matrix pr z3 file rules Al (invs.map fun (n, φ) => some (atLevel (slackOf n) (some lvl) φ)))
      -- Events from a degraded state: duties may drop one more level (none below 0).
      show_ s!"event-degraded{lvl}\t" events
        (← matrix pr z3 file events Al (invs.map fun (n, φ) =>
          if slackOf n == 0 then some φ
          else if lvl == 0 then none else some (atLevel (slackOf n) (some (lvl - 1)) φ)))
  return 0

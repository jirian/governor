import Lean.Data.Json
import Governor.Check.Input

/-!
Evaluates formulas with the Lean semantics, for differential testing against
the Python checker. Reads one JSON test case per line on stdin and prints
`true` or `false` per line.

A case is `{"roles": [...], "grants": {role: [perm]}, "seniors": {role: [role]},
"people": [...], "direct": [[person, perm]], "member": [[person, role]],
"formula": F}` where F is one of `{"has": [x, perm]}`, `{"in": [x, role]}`,
`{"eq": [x, y]}`, `{"tt": true}`, `{"not": F}`, `{"and": [F, F]}`,
`{"or": [F, F]}`, `{"all": [x, F]}`, `{"ex": [x, F]}`, `{"atLeast": [k, x, F]}`,
`{"atMost": [k, x, F]}`.
-/

open Lean Governor Governor.Check Governor.Check.Json

def runCase (line : String) : Except String Bool := do
  let j ← Json.parse line
  let roles ← strs (← j.getObjVal? "roles")
  let grants ← j.getObjVal? "grants"
  let seniors ← j.getObjVal? "seniors"
  let ancestors ← j.getObjVal? "ancestors"
  let grantsTbl ← roles.mapM fun r => do pure (r, ← table grants r)
  let seniorsTbl ← roles.mapM fun r => do pure (r, ← table seniors r)
  let ancestorsTbl ← roles.mapM fun r => do pure (r, ← table ancestors r)
  let P : Policy String String := {
    roles := roles
    grantsStar := fun r p => ((grantsTbl.lookup r).getD []).contains p
    seniors := fun r => (seniorsTbl.lookup r).getD []
    ancestors := fun r => (ancestorsTbl.lookup r).getD [] }
  let direct ← pairs (← j.getObjVal? "direct")
  let member ← pairs (← j.getObjVal? "member")
  let edges ← (← optArr j "edges").toList.mapM fun p => do pure ((← str (← arg p 0)), (← str (← arg p 1)))
  let rgrants ← (← optArr j "rgrant").toList.mapM fun p => do pure ((← str (← arg p 0)), (← str (← arg p 1)))
  let xs ← (← optArr j "xdirect").toList.mapM fun p => do
    pure ((← str (← arg p 0)), (← str (← arg p 1)), (← str (← arg p 2)))
  let σ : State String String String := {
    people := ← strs (← j.getObjVal? "people")
    direct := fun a p => direct.contains (a, p)
    member := fun a r => member.contains (a, r)
    manages := fun m r => edges.contains (m, r)
    rgrant := fun r p => rgrants.contains (r, p)
    xdirect := fun a k p => xs.contains (a, k, p) }
  let env ← (← optArr j "env").toList.mapM fun p => do pure ((← str (← arg p 0)), (← str (← arg p 1)))
  let ρ : String → String := fun x => (env.lookup x).getD ""
  let effects ← (← optArr j "effects").toList.mapM parseEffect
  let φ ← parseFormula (← j.getObjVal? "formula")
  return eval P (applyAll σ ρ effects) (fun _ => "") φ

def main : IO Unit := do
  let stdin ← IO.getStdin
  let stdout ← IO.getStdout
  repeat
    let line ← stdin.getLine
    if line.isEmpty then break
    match runCase line with
    | .ok b => stdout.putStrLn (toString b)
    | .error e => stdout.putStrLn s!"error: {e}"
    stdout.flush

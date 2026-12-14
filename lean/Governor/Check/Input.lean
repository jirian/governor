import Lean.Data.Json
import Governor.Check.VC

/-!
# Reading the core JSON

The format written by the Python front end (`governor.export`) and by the
differential tests: formulas and effects as one-key objects, a policy as
role tables. Shared by `governor-eval` and `governor-check`.
-/

namespace Governor.Check.Json
open Lean Governor

def str (j : Json) : Except String String := j.getStr?

def arg (v : Json) (i : Nat) : Except String Json := v.getArrVal? i

partial def parseFormula (j : Json) : Except String F := do
  let tag ← match j with
    | .obj kvs => match kvs.toArray with
      | #[⟨k, _⟩] => pure k
      | _ => throw "formula must have exactly one key"
    | _ => throw "formula must be an object"
  let v ← j.getObjVal? tag
  match tag with
  | "has" => return .has (← str (← arg v 0)) (← str (← arg v 1))
  | "in" => return .inRole (← str (← arg v 0)) (← str (← arg v 1))
  | "eq" => return .eq (← str (← arg v 0)) (← str (← arg v 1))
  | "tt" => return .tt
  | "not" => return .not (← parseFormula v)
  | "and" => return .and (← parseFormula (← arg v 0)) (← parseFormula (← arg v 1))
  | "or" => return .or (← parseFormula (← arg v 0)) (← parseFormula (← arg v 1))
  | "all" => return .all (← str (← arg v 0)) (← parseFormula (← arg v 1))
  | "ex" => return .ex (← str (← arg v 0)) (← parseFormula (← arg v 1))
  | "atLeast" => return .atLeast (← (← arg v 0).getNat?) (← str (← arg v 1)) (← parseFormula (← arg v 2))
  | "atMost" => return .atMost (← (← arg v 0).getNat?) (← str (← arg v 1)) (← parseFormula (← arg v 2))
  | "manages" => return .manages (← str (← arg v 0)) (← str (← arg v 1))
  | "above" => return .above (← (← arg v 0).getNat?) (← str (← arg v 1)) (← str (← arg v 2))
  | "xhas" => return .xhas (← str (← arg v 0)) (← str (← arg v 1)) (← str (← arg v 2))
  | t => throw s!"unknown formula tag {t}"

def parseEffect (j : Json) : Except String (Effect String String) := do
  let tag ← match j with
    | .obj kvs => match kvs.toArray with
      | #[⟨k, _⟩] => pure k
      | _ => throw "effect must have exactly one key"
    | _ => throw "effect must be an object"
  let v ← j.getObjVal? tag
  let s (i : Nat) := do str (← arg v i)
  match tag with
  | "gains" => return .gains (← s 0) (← s 1)
  | "loses" => return .loses (← s 0) (← s 1)
  | "joins" => return .joins (← s 0) (← s 1)
  | "leaves" => return .leaves (← s 0) (← s 1)
  | "departs" => return .departs (← str v)
  | "reports" => return .reports (← s 0) (← s 1)
  | "roleAdds" => return .roleAdds (← s 0) (← s 1)
  | "roleDrops" => return .roleDrops (← s 0) (← s 1)
  | "xgains" => return .xgains (← s 0) (← s 1) (← s 2)
  | "xends" => return .xends (← s 0) (← s 1)
  | t => throw s!"unknown effect tag {t}"

def strs (j : Json) : Except String (List String) := do
  (← j.getArr?).toList.mapM str

def pairs (j : Json) : Except String (List (String × String)) := do
  (← j.getArr?).toList.mapM fun p => do pure ((← str (← arg p 0)), (← str (← arg p 1)))

def table (j : Json) (key : String) : Except String (List String) :=
  match j.getObjVal? key with
  | .ok v => strs v
  | .error _ => pure []

def optArr (j : Json) (key : String) : Except String (Array Json) :=
  match j.getObjVal? key with
  | .ok v => v.getArr?
  | .error _ => pure #[]


def parsePolicy (j : Json) : Except String (Policy String String) := do
  let roles ← strs (← j.getObjVal? "roles")
  let grants ← j.getObjVal? "grants"
  let seniors ← j.getObjVal? "seniors"
  let ancestors ← j.getObjVal? "ancestors"
  let grantsTbl ← roles.mapM fun r => do pure (r, ← table grants r)
  let seniorsTbl ← roles.mapM fun r => do pure (r, ← table seniors r)
  let ancestorsTbl ← roles.mapM fun r => do pure (r, ← table ancestors r)
  return {
    roles := roles
    grantsStar := fun r p => ((grantsTbl.lookup r).getD []).contains p
    seniors := fun r => (seniorsTbl.lookup r).getD []
    ancestors := fun r => (ancestorsTbl.lookup r).getD [] }

def parseRule (j : Json) : Except String NamedRule := do
  return { name := ← str (← j.getObjVal? "name")
           params := ← strs (← j.getObjVal? "params")
           rule := { guard := ← (← (← j.getObjVal? "requires").getArr?).toList.mapM parseFormula
                     effects := ← (← (← j.getObjVal? "effects").getArr?).toList.mapM parseEffect } }

def parseProgram (j : Json) : Except String Program := do
  let rules ← (← optArr j "rules").toList.mapM parseRule
  let events ← (← optArr j "events").toList.mapM parseRule
  let invs ← (← (← j.getObjVal? "invariants").getArr?).toList.mapM pure
  let slack ← invs.filterMapM fun i => do
    match i.getObjVal? "slack" with
    | .ok v => do
      let k ← v.getNat?
      let n ← str (← i.getObjVal? "name")
      pure (if k > 0 then some (n, k) else none)
    | .error _ => pure none
  return { policy := ← parsePolicy j
           editable := editedGrants (rules ++ events)
           slack
           invariants := ← (← (← j.getObjVal? "invariants").getArr?).toList.mapM fun i => do
             pure ((← str (← i.getObjVal? "name")), (← parseFormula (← i.getObjVal? "formula")))
           rules, events }

end Governor.Check.Json

/-!
# Surface syntax and parser

The `.acc` language as the Python front end's grammar (`grammar.lark`)
defines it. This first version covers services, roles with grants and
inheritance, invariants, admin rules and events, the whole formula language
except unit forms, and every effect except unit and exception ones. Units,
duties, exceptions, channels and `role … can` are recognised and rejected with
a clear message (use `governor export` for those policies for now).
-/

namespace Governor.Front

abbrev Perm := String × String

inductive SF where
  | has (x : String) (p : Perm)
  | hasAll (x s : String)
  | hasK (x : String) (k : Nat) (ps : List Perm)
  | inRole (x r : String)
  | eq (x y : String)
  | neq (x y : String)
  | tt
  | ff
  | manages (x y : String)
  | above (x y : String)
  | not (a : SF)
  | and (as : List SF)
  | or (as : List SF)
  | quant (kind : String) (vs : List String) (body : SF)   -- "forall" | "exists" | "no"
  | hasAt (x : String) (p : Perm) (u : String)
  | inAt (x r u : String)
  | worksIn (x u : String)
  | sameUnit (x y : String)
  | unitQuant (kind : String) (v : String) (body : SF)     -- "forall" | "exists"
  | xhas (x : String) (p : Perm) (k : String)              -- only made by elaboration
  | count (kind : String) (k : Nat) (x : String) (body : SF) -- "atleast" | "atmost"
  deriving Inhabited, Repr

inductive SEff where
  | gains (x : String) (p : Perm)
  | loses (x : String) (p : Perm)
  | joins (x r : String)
  | leaves (x r : String)
  | departs (x : String)
  | reports (x m : String)
  | roleAdds (r : String) (p : Perm)
  | roleDrops (r : String) (p : Perm)
  | gainsAt (x : String) (p : Perm) (u : String)
  | losesAt (x : String) (p : Perm) (u : String)
  | joinsAt (x r u : String)
  | leavesAt (x r u : String)
  | moves (x u : String)
  | xgains (x : String) (p : Perm) (k : String)
  | xends (x k : String)
  deriving Inhabited, Repr

structure SRule where
  name : String
  params : List String
  unitParams : List String := []
  requires : List SF
  effects : List SEff
  event : Bool
  line : Nat
  deriving Inhabited

/-- What a duty step needs: a permission or membership of a role. -/
inductive Need where
  | perm (p : Perm)
  | role (r : String)
  deriving Inhabited, Repr, DecidableEq

structure SDuty where
  name : String
  steps : List (String × Need)
  distinct : Bool
  resilient : Nat
  perUnit : Bool := false
  line : Nat
  deriving Inhabited

/-- `role R can …`: an admin right of R's members. `var` is the person changed
(none for role edits); approvers are roles or "manager of var". -/
structure SCan where
  verb : String            -- appoint | remove | grant | revoke | add | drop
  role : String := ""      -- appoint/remove: the role; add/drop: the edited role
  perm : Perm := ("", "")  -- grant/revoke/add/drop
  asKind : Option String := none   -- grant … as an exception kind
  var : Option String
  approvers : List (Bool × String) := []   -- (true, R): someone in R; (false, x): x's manager
  outsideLine : Bool := false
  when_ : Option SF := none
  deriving Inhabited

inductive Decl where
  | service (name : String) (levels : List String) (perUnit : Bool) (line : Nat)
  | unit (name : String) (parent : Option String) (line : Nat)
  | role (name : String) (grants : List Perm) (inherits : List String) (can : List SCan) (line : Nat)
  | invariant (name : String) (f : SF) (line : Nat)
  | rule (r : SRule)
  | duty (d : SDuty)
  | channel (events : List SRule)
  | exception (name : String) (waives : List String) (owner : Option String) (coversDuties : Bool)
      (line : Nat)
  deriving Inhabited

/-! ## Tokens -/

structure Tok where
  text : String
  line : Nat
  deriving Inhabited, Repr

def isIdStart (c : Char) : Bool := c.isAlpha || c == '_'
def isIdChar (c : Char) : Bool := c.isAlphanum || c == '_'

def tokenize (s : String) : Except String (Array Tok) := Id.run do
  let cs := s.toList.toArray
  let n := cs.size
  let mut out : Array Tok := #[]
  let mut i := 0
  let mut line := 1
  while i < n do
    let c := cs[i]!
    if c == '\n' then line := line + 1; i := i + 1
    else if c.isWhitespace then i := i + 1
    else if c == '/' && i + 1 < n && cs[i+1]! == '/' then
      while i < n && cs[i]! != '\n' do i := i + 1
    else if isIdStart c then
      let mut t := ""
      while i < n && isIdChar cs[i]! do t := t.push cs[i]!; i := i + 1
      out := out.push ⟨t, line⟩
    else if c.isDigit then
      let mut t := ""
      while i < n && cs[i]!.isDigit do t := t.push cs[i]!; i := i + 1
      out := out.push ⟨t, line⟩
    else if c == '!' && i + 1 < n && cs[i+1]! == '=' then
      out := out.push ⟨"!=", line⟩; i := i + 2
    else if "{}():,.=".contains c then
      out := out.push ⟨String.singleton c, line⟩; i := i + 1
    else
      return .error s!"line {line}: unexpected character '{c}'"
  return .ok out

/-! ## Parser -/

abbrev P := StateT Nat (ReaderT (Array Tok) (Except String))

def peekAt (k : Nat) : P String := do
  let ts ← read
  return (ts[(← get) + k]?.map (·.text)).getD ""

def peek : P String := peekAt 0

def lineNo : P Nat := do
  let ts ← read
  let i ← get
  return (ts[i]?.map (·.line)).getD ((ts.back?.map (·.line)).getD 0)

def fail {α : Type} (msg : String) : P α := do
  throw s!"line {← lineNo}: {msg}"

def advance : P String := do
  let t ← peek
  if t == "" then fail "unexpected end of file"
  modify (· + 1)
  return t

def expect (t : String) : P Unit := do
  let got ← peek
  if got != t then fail s!"expected '{t}', found '{got}'"
  modify (· + 1)

def name : P String := do
  let t ← peek
  if t == "" || !isIdStart t.front then fail s!"expected a name, found '{t}'"
  modify (· + 1)
  return t

def nat : P Nat := do
  let t ← advance
  match t.toNat? with
  | some k => return k
  | none => fail s!"expected a number, found '{t}'"

def unsupported {α : Type} (what : String) : P α :=
  fail s!"{what} are not supported by the Lean front end yet; use `governor export`"

partial def sepBy1 {α : Type} (p : P α) (sep : String) : P (List α) := do
  let x ← p
  if (← peek) == sep then
    modify (· + 1)
    return x :: (← sepBy1 p sep)
  return [x]

def perm : P Perm := do
  let s ← name; expect "."; let l ← name; return (s, l)

mutual
partial def formula : P SF := do
  match ← peek with
  | "forall" =>
    modify (· + 1)
    if (← peek) == "unit" then
      modify (· + 1); let v ← name; expect "."; return .unitQuant "forall" v (← formula)
    let vs ← sepBy1 name ","; expect "."; return .quant "forall" vs (← formula)
  | "exists" =>
    modify (· + 1)
    if (← peek) == "unit" then
      modify (· + 1); let v ← name; expect "."; return .unitQuant "exists" v (← formula)
    let vs ← sepBy1 name ","; expect "."; return .quant "exists" vs (← formula)
  | "no" =>
    modify (· + 1)
    let vs ← sepBy1 name ","; expect "."; return .quant "no" vs (← formula)
  | "at" =>
    modify (· + 1)
    let kind ← match ← advance with
      | "least" => pure "atleast"
      | "most" => pure "atmost"
      | t => fail s!"expected 'least' or 'most', found '{t}'"
    let k ← nat; let x ← name; expect "."
    return .count kind k x (← formula)
  | _ => orF

partial def orF : P SF := do
  let first ← andF
  let mut parts := [first]
  while (← peek) == "or" do
    modify (· + 1); parts := parts ++ [← andF]
  return if parts.length == 1 then first else .or parts

partial def andF : P SF := do
  let first ← notF
  let mut parts := [first]
  while (← peek) == "and" do
    modify (· + 1); parts := parts ++ [← notF]
  return if parts.length == 1 then first else .and parts

partial def notF : P SF := do
  if (← peek) == "not" then
    modify (· + 1); return .not (← notF)
  atom

partial def atom : P SF := do
  match ← peek with
  | "true" => modify (· + 1); return .tt
  | "false" => modify (· + 1); return .ff
  | "(" => modify (· + 1); let f ← formula; expect ")"; return f
  | _ =>
    let x ← name
    match ← advance with
    | "has" =>
      if (← peek) == "all" then
        modify (· + 1); expect "levels"; expect "of"; return .hasAll x (← name)
      if (← peek) == "at" && (← peekAt 1) == "least" then
        modify (· + 2)
        let k ← nat; expect "of"; expect "{"
        let ps ← sepBy1 perm ","; expect "}"
        return .hasK x k ps
      let p ← perm
      if (← peek) == "at" then modify (· + 1); return .hasAt x p (← name)
      return .has x p
    | "in" =>
      let r ← name
      if (← peek) == "at" then modify (· + 1); return .inAt x r (← name)
      return .inRole x r
    | "works" => expect "in"; return .worksIn x (← name)
    | "shares" => expect "unit"; expect "with"; return .sameUnit x (← name)
    | "manages" => return .manages x (← name)
    | "is" => expect "above"; return .above x (← name)
    | "=" => return .eq x (← name)
    | "!=" => return .neq x (← name)
    | t => fail s!"unexpected '{t}' in a formula"
end

def effect : P SEff := do
  let x ← name
  match ← advance with
  | "gains" =>
    let p ← perm
    match ← peek with
    | "as" => modify (· + 1); return .xgains x p (← name)
    | "at" => modify (· + 1); return .gainsAt x p (← name)
    | _ => return .gains x p
  | "loses" =>
    if (← peek) == "exception" then modify (· + 1); return .xends x (← name)
    let p ← perm
    if (← peek) == "at" then modify (· + 1); return .losesAt x p (← name)
    return .loses x p
  | "joins" =>
    let r ← name
    if (← peek) == "at" then modify (· + 1); return .joinsAt x r (← name)
    return .joins x r
  | "leaves" =>
    let r ← name
    if (← peek) == "at" then modify (· + 1); return .leavesAt x r (← name)
    return .leaves x r
  | "departs" => return .departs x
  | "moves" => expect "to"; return .moves x (← name)
  | "reports" => expect "to"; return .reports x (← name)
  | "now" => expect "grants"; return .roleAdds x (← perm)
  | "no" => expect "longer"; expect "grants"; return .roleDrops x (← perm)
  | t => fail s!"unexpected '{t}' in an effect"

def ruleBody (nm : String) (event : Bool) (line : Nat) : P SRule := do
  expect "("
  let ps ← sepBy1 (do
    if (← peek) == "unit" then modify (· + 1); return (true, ← name)
    return (false, ← name)) ","
  let params := ps.filterMap fun (u, n) => if u then none else some n
  let unitParams := ps.filterMap fun (u, n) => if u then some n else none
  expect ")"; expect "{"
  let mut reqs := #[]
  let mut effs := #[]
  repeat
    match ← peek with
    | "requires" => modify (· + 1); reqs := reqs.push (← formula)
    | "effect" => modify (· + 1); effs := effs ++ (← sepBy1 effect ",").toArray
    | "}" => break
    | t => fail s!"expected 'requires', 'effect' or '}}', found '{t}'"
  expect "}"
  return { name := nm, params, unitParams, requires := reqs.toList, effects := effs.toList, event, line }

def approver : P (Bool × String) := do
  if (← peek) == "manager" && (← peekAt 1) == "of" then
    modify (· + 2); return (false, ← name)
  return (true, ← name)

def canClause : P SCan := do
  let mut c : SCan ← match ← advance with
    | "appoint" => do let r ← name; expect "to"; pure { verb := "appoint", role := r, var := some (← name) }
    | "remove" => do let r ← name; expect "from"; pure { verb := "remove", role := r, var := some (← name) }
    | "grant" => do
      let p ← perm; expect "to"; let x ← name
      if (← peek) == "as" then
        modify (· + 1); pure { verb := "grant", perm := p, var := some x, asKind := some (← name) }
      else pure { verb := "grant", perm := p, var := some x }
    | "revoke" => do let p ← perm; expect "from"; pure { verb := "revoke", perm := p, var := some (← name) }
    | "add" => do let p ← perm; expect "to"; pure { verb := "add", perm := p, role := ← name, var := none }
    | "drop" => do let p ← perm; expect "from"; pure { verb := "drop", perm := p, role := ← name, var := none }
    | t => fail s!"unexpected '{t}' after 'can'"
  repeat
    match ← peek with
    | "approved" =>
      modify (· + 1); expect "by"
      c := { c with approvers := c.approvers ++ (← sepBy1 approver ",") }
    | "outside" => modify (· + 1); expect "reporting"; expect "line"; c := { c with outsideLine := true }
    | "when" => modify (· + 1); c := { c with when_ := some (← formula) }
    | _ => break
  return c

def decl : P Decl := do
  let line ← lineNo
  match ← advance with
  | "service" =>
    let n ← name
    let isScoped ← if (← peek) == "scoped" then do
        modify (· + 1); expect "by"; expect "unit"; pure true
      else pure false
    expect "{"; expect "levels"; expect ":"
    let ls ← sepBy1 name ","; expect "}"
    return .service n ls isScoped line
  | "role" =>
    let n ← name
    let mut grants := []
    let mut inherits := []
    let mut cans := #[]
    repeat
      match ← peek with
      | "grants" => modify (· + 1); grants := grants ++ (← sepBy1 perm ",")
      | "inherits" => modify (· + 1); inherits := inherits ++ (← sepBy1 name ",")
      | "can" => modify (· + 1); cans := cans.push (← canClause)
      | _ => break
    return .role n grants inherits cans.toList line
  | "invariant" =>
    let n ← name; expect ":"; return .invariant n (← formula) line
  | "admin" => expect "rule"; let n ← name; return .rule (← ruleBody n false line)
  | "event" => let n ← name; return .rule (← ruleBody n true line)
  | "unit" =>
    let n ← name
    if (← peek) == "within" then modify (· + 1); return .unit n (some (← name)) line
    return .unit n none line
  | "duty" =>
    let n ← name
    expect "{"
    let mut steps := #[]
    let mut distinct := false
    let mut resilient := 0
    let mut perUnit := false
    repeat
      match ← peek with
      | "step" =>
        modify (· + 1)
        let sn ← name; expect "needs"
        let x ← name
        if (← peek) == "." then
          modify (· + 1); steps := steps.push (sn, Need.perm (x, ← name))
        else steps := steps.push (sn, Need.role x)
      | "distinct" => modify (· + 1); distinct := true
      | "resilient" => modify (· + 1); resilient := max resilient (← nat)
      | "per" => modify (· + 1); expect "unit"; perUnit := true
      | "}" => break
      | t => fail s!"unexpected '{t}' in a duty"
    expect "}"
    return .duty { name := n, steps := steps.toList, distinct, resilient, perUnit, line }
  | "exception" =>
    let n ← name; expect "{"
    let mut waives := []
    let mut owner := none
    let mut covers := false
    repeat
      match ← peek with
      | "waives" => modify (· + 1); waives := waives ++ (← sepBy1 name ",")
      | "owned" => modify (· + 1); expect "by"; owner := some (← name)
      | "covers" => modify (· + 1); expect "duties"; covers := true
      | "}" => break
      | t => fail s!"unexpected '{t}' in an exception"
    expect "}"
    return .exception n waives owner covers line
  | "channel" =>
    -- A way access changes outside the governed rules: one event per grant.
    let n ← name; expect "{"
    let mut evs := #[]
    repeat
      match ← peek with
      | "grants" =>
        modify (· + 1)
        for p in ← sepBy1 perm "," do
          evs := evs.push ({ name := s!"{n}.grants_{p.1}.{p.2}", params := ["p"], requires := [],
                             effects := [.gains "p" p], event := true, line } : SRule)
      | "assigns" =>
        modify (· + 1)
        for r in ← sepBy1 name "," do
          evs := evs.push ({ name := s!"{n}.assigns_{r}", params := ["p"], requires := [],
                             effects := [.joins "p" r], event := true, line } : SRule)
      | "}" => break
      | t => fail s!"unexpected '{t}' in a channel"
    expect "}"
    return .channel evs.toList
  | t => fail s!"unexpected '{t}' at the start of a declaration"

partial def decls : P (List Decl) := do
  if (← peek) == "" then return []
  let d ← decl
  return d :: (← decls)

def parse (src : String) : Except String (List Decl) := do
  let ts ← tokenize src
  let (ds, _) ← (decls.run 0).run ts
  return ds

end Governor.Front

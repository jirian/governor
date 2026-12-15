import Std.Data.HashMap
import Std.Data.HashSet
import Governor.Check.VC
import Governor.Front.Parse

/-!
# Elaboration

From parsed declarations to the core `Program` the checker works on, as the
Python front end's `resolve` does for the same constructs:

* inheritance is closed statically (a role's members hold the grants of every
  role it inherits from; `seniors r` are the roles whose members are in `r`);
* role grants that some rule or event edits are state, not part of the static
  closure;
* surface sugar is expanded: `has all levels of`, `has at least k of {…}`,
  `!=`, `false`, multi-variable and `no` quantifiers;
* formulas are miniscoped (keeps counts out from under quantifiers, so the
  queries stay in EPR);
* policies with reporting lines get the built-in invariants: one line manager
  each, and no management cycle up to the `is above` depth.
-/

namespace Governor.Front
open Governor Governor.Check

def aboveDepth : Nat := 4

def permName (p : Perm) : String := p.1 ++ "." ++ p.2

def sfv : SF → List String
  | .has x _ | .hasAll x _ | .hasK x _ _ | .inRole x _ => [x]
  | .hasAt x _ _ | .inAt x _ _ | .worksIn x _ => [x]
  | .eq x y | .neq x y | .manages x y | .above x y | .sameUnit x y => [x, y]
  | .unitQuant _ _ b => sfv b
  | .xhas x _ _ => [x]
  | .tt | .ff => []
  | .not a => sfv a
  | .and as | .or as => as.flatMap sfv
  | .quant _ vs b => (sfv b).filter (fun v => !vs.contains v)
  | .count _ _ x b => (sfv b).filter (· != x)

/-- Pull conjuncts (under ∃) or disjuncts (under ∀) that do not mention the
bound variables out of the quantifier. Valid over non-empty domains. -/
partial def miniscope : SF → SF
  | .not b => .not (miniscope b)
  | .and as => .and (as.map miniscope)
  | .or as => .or (as.map miniscope)
  | .count k n x b => .count k n x (miniscope b)
  | .quant kind vs b =>
    let b := miniscope b
    let q := if kind == "no" then "exists" else kind
    let join : List SF → SF := if q == "exists" then .and else .or
    let parts? : Option (List SF) := match b with
      | .and ps => if q == "exists" then some ps else none
      | .or ps => if q == "forall" then some ps else none
      | _ => none
    match parts? with
    | some ps =>
      let mentions (p : SF) := (sfv p).any vs.contains
      let inside := ps.filter mentions
      let outside := ps.filter (!mentions ·)
      if !outside.isEmpty && !inside.isEmpty then
        let inner := SF.quant q vs (if inside.length == 1 then inside.head! else join inside)
        let out := join (inner :: outside)
        if kind == "no" then .not out else out
      else .quant kind vs b
    | none => .quant kind vs b
  | f => f

def foldAnd : List F → F
  | [] => .tt
  | [a] => a
  | a :: as => .and a (foldAnd as)

def foldOr : List F → F
  | [] => .not .tt
  | [a] => a
  | a :: as => .or a (foldOr as)

def combinations {α : Type} : Nat → List α → List (List α)
  | 0, _ => [[]]
  | _, [] => []
  | k + 1, x :: xs => (combinations k xs).map (x :: ·) ++ combinations (k + 1) xs

structure Ctx where
  services : Std.HashMap String (List String)
  roles : Std.HashSet String

abbrev Ex := Except String

def checkPerm (c : Ctx) (line : Nat) (p : Perm) : Ex Unit := do
  match c.services.get? p.1 with
  | none => throw s!"line {line}: unknown service '{p.1}'"
  | some ls => unless ls.contains p.2 do throw s!"line {line}: service '{p.1}' has no level '{p.2}'"

def checkVar (scope : List String) (line : Nat) (x : String) : Ex Unit :=
  unless scope.contains x do throw s!"line {line}: unbound variable '{x}'"

def toCore (c : Ctx) (line : Nat) (scope : List String) : SF → Ex F
  | .has x p => do checkVar scope line x; checkPerm c line p; return .has x (permName p)
  | .hasAll x s => do
    checkVar scope line x
    let some ls := c.services.get? s | throw s!"line {line}: unknown service '{s}'"
    return foldAnd (ls.map fun l => .has x (permName (s, l)))
  | .hasK x k ps => do
    checkVar scope line x; ps.forM (checkPerm c line)
    return foldOr ((combinations k ps).map fun cs => foldAnd (cs.map fun p => .has x (permName p)))
  | .inRole x r => do
    checkVar scope line x
    unless c.roles.contains r do throw s!"line {line}: unknown role '{r}'"
    return .inRole x r
  | .eq x y => do checkVar scope line x; checkVar scope line y; return .eq x y
  | .neq x y => do checkVar scope line x; checkVar scope line y; return .not (.eq x y)
  | .tt => return .tt
  | .ff => return .not .tt
  | .manages x y => do checkVar scope line x; checkVar scope line y; return .manages x y
  | .above x y => do checkVar scope line x; checkVar scope line y; return .above aboveDepth x y
  | .not a => return .not (← toCore c line scope a)
  | .and as => return foldAnd (← as.mapM (toCore c line scope))
  | .or as => return foldOr (← as.mapM (toCore c line scope))
  | .quant kind vs b => do
    let body ← toCore c line (vs ++ scope) b
    let nest (mk : String → F → F) := vs.foldr mk body
    match kind with
    | "forall" => return nest .all
    | "exists" => return nest .ex
    | _ => return .not (nest .ex)
  | .count kind k x b => do
    let body ← toCore c line (x :: scope) b
    return if kind == "atleast" then .atLeast k x body else .atMost k x body
  | .xhas x p k => do checkVar scope line x; checkPerm c line p; return .xhas x (permName p) k
  | .hasAt .. | .inAt .. | .worksIn .. | .sameUnit .. | .unitQuant .. =>
    throw s!"line {line}: internal error: unit construct left after grounding"

/-! ## Units

Units form a fixed tree; everything about them is expanded away. A unit
becomes the internal role `@u` (a sub-unit's role inherits its parent's).
A service `scoped by unit` gets one level `l@u` per unit and level; a role is
scoped if it grants a scoped permission, inherits a scoped role, or is used
`at` a unit, and then exists once per unit as `R@u`. -/

structure UCtx where
  units : List String
  parent : Std.HashMap String (Option String)
  leaves : List String
  scopedSvc : Std.HashSet String
  baseLevels : Std.HashMap String (List String)
  scopedRoles : Std.HashSet String

def scopedName (n u : String) : String := n ++ "@" ++ u
def unitRole (u : String) : String := "@" ++ u

/-- `u` and the units above it. -/
def UCtx.ancestors (U : UCtx) (u : String) : List String := Id.run do
  let mut out := [u]
  let mut cur := u
  for _ in U.units do
    match U.parent.getD cur none with
    | some p => out := out ++ [p]; cur := p
    | none => break
  return out

def UCtx.unitOf (U : UCtx) (line : Nat) (env : List (String × String)) (n : String) : Ex String := do
  let u := (env.lookup n).getD n
  unless U.units.contains u do throw s!"line {line}: unknown unit '{n}'"
  return u

/-- Replace unit constructs and scoped atoms by finite combinations of
ordinary atoms (`model._ground`). -/
partial def ground (U : UCtx) (line : Nat) (env : List (String × String)) : SF → Ex SF
  | .has x p =>
    return if U.scopedSvc.contains p.1 then .or (U.units.map fun u => .has x (p.1, scopedName p.2 u))
      else .has x p
  | .hasAt x p u => do
    unless U.scopedSvc.contains p.1 do throw s!"line {line}: service '{p.1}' is not scoped by unit"
    return .or ((U.ancestors (← U.unitOf line env u)).map fun a => .has x (p.1, scopedName p.2 a))
  | .inRole x r =>
    return if U.scopedRoles.contains r then .or (U.units.map fun u => .inRole x (scopedName r u))
      else .inRole x r
  | .inAt x r u => do
    unless U.scopedRoles.contains r do throw s!"line {line}: role '{r}' is not used per unit"
    return .or ((U.ancestors (← U.unitOf line env u)).map fun a => .inRole x (scopedName r a))
  | .hasAll x sv =>
    return if U.scopedSvc.contains sv then
      .and ((U.baseLevels.getD sv []).map fun l => .or (U.units.map fun u => .has x (sv, scopedName l u)))
      else .hasAll x sv
  | .worksIn x u => do return .inRole x (unitRole (← U.unitOf line env u))
  | .sameUnit a b =>
    return .or (U.leaves.map fun u => .and [.inRole a (unitRole u), .inRole b (unitRole u)])
  | .unitQuant k v b => do
    let parts ← U.units.mapM fun u => ground U line ((v, u) :: env) b
    return if k == "forall" then .and parts else .or parts
  | .not a => return .not (← ground U line env a)
  | .and as => return .and (← as.mapM (ground U line env))
  | .or as => return .or (← as.mapM (ground U line env))
  | .quant k vs b => return .quant k vs (← ground U line env b)
  | .count k n x b => return .count k n x (← ground U line env b)
  | f => return f

def product {α : Type} (xs : List α) : Nat → List (List α)
  | 0 => [[]]
  | n + 1 => xs.flatMap fun x => (product xs n).map (x :: ·)

/-- One instance per assignment of units to the rule's unit parameters
(`model._ground_rule`): leaf units, or every unit when the rule grants `at`
a unit. -/
def groundRule (U : UCtx) (R : SRule) : Ex (List SRule) := do
  let scopedUse := R.effects.any fun
    | .gainsAt .. | .losesAt .. | .joinsAt .. | .leavesAt .. => true
    | _ => false
  let mut out := #[]
  for combo in product (if scopedUse then U.units else U.leaves) R.unitParams.length do
    let env := R.unitParams.zip combo
    let mut effs : Array SEff := #[]
    for e in R.effects do
      match e with
      | .gainsAt x p u | .losesAt x p u =>
        let u' ← U.unitOf R.line env u
        unless U.scopedSvc.contains p.1 do throw s!"line {R.line}: service '{p.1}' is not scoped"
        let q := (p.1, scopedName p.2 u')
        effs := effs.push (if let .gainsAt .. := e then .gains x q else .loses x q)
      | .joinsAt x r u => effs := effs.push (.joins x (scopedName r (← U.unitOf R.line env u)))
      | .leavesAt x r u => effs := effs.push (.leaves x (scopedName r (← U.unitOf R.line env u)))
      | .gains _ p | .loses _ p =>
        if U.scopedSvc.contains p.1 then throw s!"line {R.line}: '{p.1}' is scoped: say `at` a unit"
        effs := effs.push e
      | .joins _ r | .leaves _ r =>
        if U.scopedRoles.contains r then throw s!"line {R.line}: role '{r}' is per unit: say `at` a unit"
        effs := effs.push e
      | .moves x u =>
        let t ← U.unitOf R.line env u
        effs := effs ++ (U.units.map fun v => SEff.leaves x (unitRole v)).toArray
        effs := effs.push (.joins x (unitRole t))
      | e => effs := effs.push e
    let name := R.name ++ (if combo.isEmpty then "" else "[" ++ ",".intercalate combo ++ "]")
    out := out.push { R with name, unitParams := [], effects := effs.toList,
                             requires := ← R.requires.mapM (ground U R.line env) }
  return out.toList

/-- Compile a duty to counting invariants (Hall's condition; see
`Governor/Duty.lean`). Without `distinct`, each step needs `resilient + 1`
capable people; with it, every set `T` of steps needs `|T| + resilient`
people who can do some step in `T`. Conditions on the same set of needs keep
the strongest bound. -/
def dutyInvariants (c : Ctx) (U : UCtx) (d : SDuty) (unit : Option String) :
    Ex (List (String × SF)) := do
  if d.steps.isEmpty then throw s!"line {d.line}: duty '{d.name}' has no steps"
  let names := d.steps.map (·.1)
  if names.eraseDups.length != names.length then
    throw s!"line {d.line}: duplicate step in duty '{d.name}'"
  for (_, need) in d.steps do
    match need with
    | .role r => unless c.roles.contains r || U.scopedRoles.contains r do
        throw s!"line {d.line}: unknown role '{r}'"
    | .perm p =>
      if U.scopedSvc.contains p.1 then
        unless (U.baseLevels.getD p.1 []).contains p.2 do
          throw s!"line {d.line}: unknown permission '{p.1}.{p.2}'"
      else checkPerm c d.line p
  let subsets := if d.distinct then
      (List.range d.steps.length).flatMap fun i => combinations (i + 1) d.steps
    else d.steps.map fun s => [s]
  -- keyed by the set of needs, in first-seen order
  let mut best : Array (List Need × Nat × List (String × Need)) := #[]
  for sub in subsets do
    let need := (if d.distinct then sub.length else 1) + d.resilient
    let key := sub.map (·.2) |>.eraseDups
    match best.findIdx? (fun (k, _, _) => k.length == key.length && key.all k.contains) with
    | some i => if need > best[i]!.2.1 then best := best.set! i (key, need, sub)
    | none => best := best.push (key, need, sub)
  return best.toList.map fun (_, need, sub) =>
    let atoms := (sub.map fun (_, x) =>
      -- A scoped step counts whoever holds it for this unit, wherever they
      -- work; an unscoped one counts people working in the unit.
      match unit, x with
      | some u, .role r => if U.scopedRoles.contains r then SF.inAt "p" r u
          else .and [.inRole "p" (unitRole u), .inRole "p" r]
      | some u, .perm p => if U.scopedSvc.contains p.1 then SF.hasAt "p" p u
          else .and [.inRole "p" (unitRole u), .has "p" p]
      | none, .role r => .inRole "p" r
      | none, .perm p => .has "p" p)
    let atoms := atoms.foldl (fun acc a => if acc.any (reprStr · == reprStr a) then acc else acc ++ [a]) []
    let body := if atoms.length == 1 then atoms.head! else .or atoms
    let nm := match unit with | some u => s!"{d.name}@{u}" | none => d.name
    (s!"{nm}[{",".intercalate (sub.map (·.1))}]", .count "atleast" need "p" body)

/-- Exception access counts as holding a permission where a formula says so:
`has` is widened with the given exception kinds (`model._exception_views`). -/
partial def widen (kinds : List String) (services : Std.HashMap String (List String)) : SF → SF
  | .has x p => if kinds.isEmpty then .has x p else .or (.has x p :: kinds.map (.xhas x p ·))
  | .hasAll x sv => match services.get? sv with
    | some ls => .and (ls.map fun l => widen kinds services (.has x (sv, l)))
    | none => .hasAll x sv
  | .not a => .not (widen kinds services a)
  | .and as => .and (as.map (widen kinds services))
  | .or as => .or (as.map (widen kinds services))
  | .quant k vs b => .quant k vs (widen kinds services b)
  | .count k n x b => .count k n x (widen kinds services b)
  | f => f

/-- Compile `role R can …` into an admin rule, as `model._can_rule` does. The
participants are an initiator in R and one person per approver, pairwise
distinct and none of them the person changed. Returns the rule and the roles
whose members must stay available for it. -/
def canRule (role : String) (line : Nat) (c : SCan) : Ex (SRule × List String) := do
  let pn := fun (p : Perm) => p.1 ++ "." ++ p.2
  let target := match c.verb with
    | "appoint" | "remove" => c.role
    | "add" => pn c.perm ++ "_to_" ++ c.role
    | "drop" => pn c.perm ++ "_from_" ++ c.role
    | _ => pn c.perm ++ (match c.asKind with | some k => "_as_" ++ k | none => "")
  let name := role ++ "." ++ c.verb ++ "_" ++ target
  let people := "actor" :: (List.range c.approvers.length).map fun i => s!"approver{i + 1}"
  let distinctPairs : List SF :=
    (List.range people.length).flatMap fun i => ((List.range people.length).filter (· > i)).map fun j =>
      SF.not (.eq people[i]! people[j]!)
  let mut reqs : Array SF := #[.inRole "actor" role]
  let mut needed : Array String := #[role]
  match c.var with
  | none =>
    if c.outsideLine then throw s!"line {line}: 'outside reporting line' needs a person to change"
    for (person, (isRole, value)) in (people.drop 1).zip c.approvers do
      unless isRole do throw s!"line {line}: a role edit has no person whose manager approves"
      reqs := reqs.push (.inRole person value); needed := needed.push value
    reqs := reqs ++ distinctPairs.toArray
    if c.verb == "add" then
      reqs := reqs ++ (people.map fun p => SF.not (.inRole p c.role)).toArray
    if let some w := c.when_ then reqs := reqs.push w
    let eff := if c.verb == "add" then SEff.roleAdds c.role c.perm else .roleDrops c.role c.perm
    return ({ name, params := people, requires := reqs.toList, effects := [eff], event := false, line },
            needed.toList)
  | some v =>
    if people.contains v then
      throw s!"line {line}: '{v}' clashes with a participant name in {name}"
    for (person, (isRole, value)) in (people.drop 1).zip c.approvers do
      if isRole then
        reqs := reqs.push (.inRole person value); needed := needed.push value
      else
        if value != v then throw s!"line {line}: only the manager of '{v}' can approve"
        reqs := reqs.push (.manages person v)
    reqs := reqs ++ distinctPairs.toArray
    for person in people do
      reqs := reqs.push (.not (.eq person v))
      if c.outsideLine then reqs := reqs.push (.not (.above person v))
    if let some w := c.when_ then reqs := reqs.push w
    let eff := match c.verb, c.asKind with
      | "grant", some k => SEff.xgains v c.perm k
      | "appoint", _ => SEff.joins v c.role
      | "remove", _ => .leaves v c.role
      | "grant", _ => .gains v c.perm
      | _, _ => .loses v c.perm
    return ({ name, params := people ++ [v], requires := reqs.toList, effects := [eff], event := false,
              line }, needed.toList)

partial def usesRelations : SF → Bool
  | .manages _ _ | .above _ _ => true
  | .not a => usesRelations a
  | .and as | .or as => as.any usesRelations
  | .quant _ _ b | .count _ _ _ b => usesRelations b
  | _ => false

def elaborate (ds : List Decl) : Ex Program := do
  -- Tables, in declaration order.
  let mut services : Std.HashMap String (List String) := {}
  let mut roleOrder : Array String := #[]
  let mut grants : Std.HashMap String (List Perm) := {}
  let mut inherits : Std.HashMap String (List String) := {}
  let mut roleLine : Std.HashMap String Nat := {}
  let mut invs : Array (String × SF × Nat) := #[]
  let mut rules : Array SRule := #[]
  let mut duties : Array SDuty := #[]
  let mut units : Array String := #[]
  let mut parent : Std.HashMap String (Option String) := {}
  let mut scopedSvc : Std.HashSet String := {}
  let mut exceptions : Array (String × List String × Option String × Bool × Nat) := #[]
  for d in ds do
    match d with
    | .exception n w o cov line =>
      if exceptions.any (·.1 == n) then throw s!"line {line}: '{n}' declared twice"
      exceptions := exceptions.push (n, w, o, cov, line)
    | .channel evs => rules := rules ++ evs.toArray
    | .service n ls sc line =>
      if services.contains n then throw s!"line {line}: '{n}' declared twice"
      services := services.insert n ls
      if sc then scopedSvc := scopedSvc.insert n
    | .unit n par line =>
      if parent.contains n then throw s!"line {line}: '{n}' declared twice"
      units := units.push n; parent := parent.insert n par
    | .role n gs is _ line =>
      if grants.contains n then throw s!"line {line}: '{n}' declared twice"
      roleOrder := roleOrder.push n
      grants := grants.insert n gs; inherits := inherits.insert n is; roleLine := roleLine.insert n line
    | .invariant n f line => invs := invs.push (n, f, line)
    | .rule r => rules := rules.push r
    | .duty d => duties := duties.push d
  -- Every exception kind can expire for anyone (an event); its owner may end it early.
  for (n, _, owner, _, line) in exceptions do
    rules := rules.push { name := s!"{n}.expires", params := ["p"], requires := [],
                          effects := [.xends "p" n], event := true, line }
    if let some o := owner then
      rules := rules.push { name := s!"{n}.end", params := ["actor", "p"], requires := [.inRole "actor" o],
                            effects := [.xends "p" n], event := false, line }
  -- Admin rights declared on roles become admin rules plus a staffing duty.
  let mut staffing : Array (List String) := #[]
  for d in ds do
    if let .role n _ _ cans line := d then
      for c in cans do
        let (r, needed) ← canRule n line c
        rules := rules.push r
        let key := needed.mergeSort (· ≤ ·)
        unless staffing.contains key do staffing := staffing.push key
  for key in staffing do
    let steps := (List.range key.length).map fun i =>
      let r := key[i]!
      let stepName := if key.count r == 1 then r else s!"{r}{(key.take i).count r + 1}"
      (stepName, Need.role r)
    duties := duties.push { name := s!"Staffing[{"+".intercalate key}]", steps,
                            distinct := key.length > 1, resilient := 1, line := 0 }
  -- Units become internal roles; scoped services and roles get per-unit copies.
  for u in units do
    match parent.getD u none with
    | some par => unless parent.contains par do throw s!"unit '{u}' is within unknown unit '{par}'"
    | none => pure ()
  let parents : List String := units.toList.filterMap (parent.getD · none)
  let leaves := units.toList.filter (!parents.contains ·)
  let declaredRoles : Std.HashSet String := roleOrder.foldl (·.insert ·) {}
  for u in units do
    roleOrder := roleOrder.push (unitRole u)
    grants := grants.insert (unitRole u) []
    inherits := inherits.insert (unitRole u) ((parent.getD u none).toList.map unitRole)
  if !scopedSvc.isEmpty && units.isEmpty then throw "unit-scoped services need units"
  let mut usedAt : Std.HashSet String := {}
  let rec walk : SF → List String
    | .inAt _ r _ => [r]
    | .not a | .quant _ _ a | .count _ _ _ a | .unitQuant _ _ a => walk a
    | .and as | .or as => as.flatMap walk
    | _ => []
  for (_, f, _) in invs do for r in walk f do usedAt := usedAt.insert r
  for R in rules do
    for g in R.requires do for r in walk g do usedAt := usedAt.insert r
    for e in R.effects do
      match e with
      | .joinsAt _ r _ | .leavesAt _ r _ => usedAt := usedAt.insert r
      | _ => pure ()
  let mut scopedRoles : Std.HashSet String := {}
  for n in roleOrder do
    if declaredRoles.contains n && (usedAt.contains n || (grants.getD n []).any (scopedSvc.contains ·.1)) then
      scopedRoles := scopedRoles.insert n
  let mut changed := true
  while changed do
    changed := false
    for n in roleOrder do
      if declaredRoles.contains n && !scopedRoles.contains n &&
          (inherits.getD n []).any scopedRoles.contains then
        scopedRoles := scopedRoles.insert n; changed := true
  let mut baseLevels : Std.HashMap String (List String) := {}
  for sv in scopedSvc.toList do
    let base := services.getD sv []
    baseLevels := baseLevels.insert sv base
    services := services.insert sv (units.toList.flatMap fun u => base.map (scopedName · u))
  let mut expanded : Array String := #[]
  for n in roleOrder do
    if scopedRoles.contains n then
      for u in units do
        let nu := scopedName n u
        expanded := expanded.push nu
        grants := grants.insert nu ((grants.getD n []).map fun (sv, l) =>
          if scopedSvc.contains sv then (sv, scopedName l u) else (sv, l))
        inherits := inherits.insert nu ((inherits.getD n []).map fun q =>
          if scopedRoles.contains q then scopedName q u else q)
        roleLine := roleLine.insert nu (roleLine.getD n 0)
    else expanded := expanded.push n
  roleOrder := expanded
  let U : UCtx := { units := units.toList, parent, leaves, scopedSvc, baseLevels, scopedRoles }
  -- Invariants: "forall unit u. B" is one invariant per unit.
  let mut grounded : Array (String × SF × Nat) := #[]
  for (n, f, line) in invs do
    match f with
    | .unitQuant "forall" v b =>
      for u in units do grounded := grounded.push (s!"{n}[{u}]", ← ground U line [(v, u)] b, line)
    | _ => grounded := grounded.push (n, ← ground U line [] f, line)
  if leaves.length > 1 then  -- everyone works in at most one leaf unit
    let pairs := (combinations 2 leaves).map fun ab =>
      SF.and [.inRole "p" (unitRole ab[0]!), .inRole "p" (unitRole ab[1]!)]
    grounded := grounded.push ("OneUnitPerPerson", .quant "no" ["p"] (.or pairs), 0)
  invs := grounded
  rules := (← rules.toList.mapM (groundRule U)).flatten.toArray
  let roleSet : Std.HashSet String := roleOrder.foldl (·.insert ·) {}
  let c : Ctx := { services, roles := roleSet }
  for r in roleOrder do
    let line := roleLine.getD r 0
    for p in grants.getD r [] do checkPerm c line p
    for q in inherits.getD r [] do
      unless roleSet.contains q do
        throw s!"line {line}: role '{r}' inherits unknown role '{q}'"
  -- Editable grants: those some rule or event edits.
  let mut editable : Std.HashSet (String × String) := {}
  for R in rules do
    for e in R.effects do
      match e with
      | .roleAdds r p | .roleDrops r p =>
        unless roleSet.contains r do throw s!"cannot edit unknown role '{r}'"
        checkPerm c R.line p
        editable := editable.insert (r, permName p)
      | _ => pure ()
  -- Ancestors (a role and everything it inherits from), with cycle detection.
  let mut anc : Std.HashMap String (Std.HashSet String) := {}
  for r in roleOrder do
    let mut seen : Std.HashSet String := {}
    let mut todo := inherits.getD r []
    while !todo.isEmpty do
      let x := todo.head!
      todo := todo.tail
      if x == r then throw s!"role inheritance cycle through '{r}'"
      unless seen.contains x do
        seen := seen.insert x
        todo := inherits.getD x [] ++ todo
    anc := anc.insert r (seen.insert r)
  let mut perms : Std.HashMap String (Std.HashSet String) := {}
  let mut seniors : Std.HashMap String (Array String) := {}
  for r in roleOrder do
    let as := anc.getD r {}
    let mut ps : Std.HashSet String := {}
    for a in as.toList do
      for g in grants.getD a [] do
        unless editable.contains (a, permName g) do ps := ps.insert (permName g)
    perms := perms.insert r ps
    for a in as.toList do
      seniors := seniors.insert a ((seniors.getD a #[]).push r)
  let ancList : Std.HashMap String (List String) :=
    roleOrder.foldl (fun m r => m.insert r ((anc.getD r {}).toList)) {}
  let policy : Policy String String := {
    roles := roleOrder.toList
    grantsStar := fun r p => (perms.getD r {}).contains p
    seniors := fun r => (seniors.getD r #[]).toList
    ancestors := fun r => ancList.getD r [] }
  -- Formulas.
  let excNames := exceptions.toList.map (·.1)
  for (n, _, owner, _, line) in exceptions do
    if let some o := owner then
      unless declaredRoles.contains o do throw s!"line {line}: exception '{n}' owned by unknown role '{o}'"
  let covering := exceptions.toList.filterMap fun (n, _, _, cov, _) => if cov then some n else none
  let notWaiving (inv : String) := exceptions.toList.filterMap fun (n, w, _, _, _) =>
    if w.contains inv then none else some n
  let mut invariants : Array (String × F) := #[]
  let mut slack : Array (String × Nat) := #[]
  for (n, f, line) in invs do
    invariants := invariants.push (n, ← toCore c line [] (miniscope (widen (notWaiving n) services f)))
  for d in duties do
    if d.perUnit && leaves.isEmpty then
      throw s!"line {d.line}: duty '{d.name}' is per unit but no units exist"
    for u in (if d.perUnit then leaves.map some else [none]) do
      for (n, f) in ← dutyInvariants c U d u do
        if d.resilient > 0 then slack := slack.push (n, d.resilient)
        invariants := invariants.push (n,
          ← toCore c d.line [] (miniscope (widen covering services (← ground U d.line [] f))))
  for (n, w, _, _, line) in exceptions do
    for inv in w do
      unless invariants.any (·.1 == inv) do
        throw s!"line {line}: exception '{n}' waives unknown invariant '{inv}'"
  let effect (line : Nat) (scope : List String) : SEff → Ex Governor.Check.E
    | .gains x p => do checkVar scope line x; checkPerm c line p; return .gains x (permName p)
    | .loses x p => do checkVar scope line x; checkPerm c line p; return .loses x (permName p)
    | .joins x r => do
      checkVar scope line x
      unless roleSet.contains r do throw s!"line {line}: unknown role '{r}'"
      return .joins x r
    | .leaves x r => do
      checkVar scope line x
      unless roleSet.contains r do throw s!"line {line}: unknown role '{r}'"
      return .leaves x r
    | .departs x => do checkVar scope line x; return .departs x
    | .reports x m => do checkVar scope line x; checkVar scope line m; return .reports x m
    | .roleAdds r p => return .roleAdds r (permName p)
    | .roleDrops r p => return .roleDrops r (permName p)
    | .xgains x p k => do
      checkVar scope line x; checkPerm c line p
      unless excNames.contains k do throw s!"line {line}: unknown exception '{k}'"
      return .xgains x (permName p) k
    | .xends x k => do
      checkVar scope line x
      unless excNames.contains k do throw s!"line {line}: unknown exception '{k}'"
      return .xends x k
    | _ => throw s!"line {line}: internal error: unit effect left after grounding"
  let mut adminRules : Array NamedRule := #[]
  let mut events : Array NamedRule := #[]
  for R in rules do
    if R.params.eraseDups.length != R.params.length then
      throw s!"line {R.line}: duplicate parameter in rule '{R.name}'"
    let guard ← R.requires.mapM fun g => toCore c R.line R.params (miniscope (widen excNames services g))
    let effs ← R.effects.mapM (effect R.line R.params)
    let nr : NamedRule := { name := R.name, params := R.params, rule := { guard, effects := effs } }
    if R.event then events := events.push nr else adminRules := adminRules.push nr
  -- Built-in invariants for reporting lines.
  let relations := invs.any (fun (_, f, _) => usesRelations f) ||
    rules.any (fun R => R.requires.any usesRelations ||
      R.effects.any fun | .reports _ _ => true | _ => false)
  if relations then
    let one := miniscope (.quant "no" ["p", "m1", "m2"]
      (.and [.manages "m1" "p", .manages "m2" "p", .not (.eq "m1" "m2")]))
    invariants := invariants.push ("OneLineManager", ← toCore c 0 [] one)
    invariants := invariants.push ("NoManagementCycle", ← toCore c 0 [] (.quant "no" ["p"] (.above "p" "p")))
  return { policy, invariants := invariants.toList, rules := adminRules.toList,
           events := events.toList, editable := editable.toList, slack := slack.toList,
           initialGrants := editable.toList.filter fun (r, p) =>
             (grants.getD r []).any (permName · == p) }

def load (src : String) : Ex Program := do
  elaborate (← parse src)

end Governor.Front

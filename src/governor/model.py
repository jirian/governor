"""Name resolution, role-hierarchy closure and the decidable-fragment check."""

from __future__ import annotations

import itertools
from dataclasses import dataclass, field, replace

from .syntax import ABOVE_DEPTH
from .syntax import (
    And, Const, Count, Decl, Duty, Effect, Eq, Formula, Has, HasAll, In, Invariant, Not, Or,
    ROLE_EDITS, Above, Exception_, HasAt, InAt, Manages, Perm, Quant, RoleCan, XHas, Role, Rule, SameUnit, Service, Unit, UnitQuant, WorksIn, parse,
)

UNIT = "@"  # units are compiled to internal membership predicates "@<unit>"


def unit_role(unit: str) -> str:
    return UNIT + unit


class GovernorError(Exception):
    pass


@dataclass
class Program:
    services: dict[str, tuple[str, ...]]
    roles: dict[str, Role]
    invariants: list[Invariant]
    rules: list[Rule]           # admin rules: actions someone chooses to take
    events: list[Rule]          # things that happen and cannot be refused
    # Static closures: the role hierarchy is fixed, so inheritance is compiled
    # away instead of being encoded as transitive closure in the logic.
    role_perms: dict[str, frozenset[Perm]]      # effective grants of a role
    roles_granting: dict[Perm, tuple[str, ...]]  # roles whose members hold perm
    seniors: dict[str, tuple[str, ...]]          # roles whose members are "in" role
    units: dict[str, str | None] = field(default_factory=dict)  # unit -> parent
    # Whether the policy uses reporting lines (a binary relation between
    # people). Without it every predicate is unary (monadic logic).
    relations: bool = False
    # (role, perm) pairs that some rule or event can add to or drop from a
    # role definition. They are part of the state; every other grant is fixed.
    editable: list[tuple[str, Perm]] = field(default_factory=list)
    initial_grants: frozenset = frozenset()       # editable pairs declared in the policy
    dynamic_granting: dict = field(default_factory=dict)  # perm -> [base roles r0]
    exceptions: dict = field(default_factory=dict)        # kind -> Exception_
    # Interchangeable units: leaf unit -> its sibling leaves (itself included),
    # when nothing in the policy names a unit, so permuting siblings maps the
    # program to itself. Empty when the policy is not symmetric.
    symmetric: dict[str, tuple[str, ...]] = field(default_factory=dict)
    # Duty conditions proved redundant (see symbolic.prune_implied): not used
    # as solver assumptions and not checked separately for admin rules.
    implied: dict[str, str] = field(default_factory=dict)

    @property
    def leaf_units(self) -> list[str]:
        return [u for u in self.units if u not in self.units.values()]

    @property
    def perms(self) -> list[Perm]:
        return [(s, l) for s, levels in self.services.items() for l in levels]

    def levels_of(self, service: str) -> list[Perm]:
        return [(service, l) for l in self.services[service]]


def load(source: str) -> Program:
    return resolve(parse(source))


def resolve(decls: list[Decl]) -> Program:
    services: dict[str, tuple[str, ...]] = {}
    roles: dict[str, Role] = {}
    invariants: list[Invariant] = []
    rules: list[Rule] = []
    events: list[Rule] = []
    duties: list[Duty] = []
    units: dict[str, str | None] = {}
    scoped_decl: set[str] = set()
    exceptions: dict[str, Exception_] = {}
    for d in decls:
        match d:
            case Unit():
                _fresh(d.name, units, d.line)
                units[d.name] = d.parent
            case Service():
                _fresh(d.name, services, d.line)
                services[d.name] = d.levels
                if d.scoped:
                    scoped_decl.add(d.name)
            case Role():
                _fresh(d.name, roles, d.line)
                roles[d.name] = d
            case Invariant():
                invariants.append(d)
            case Rule():
                (events if d.kind == "event" else rules).append(d)
            case Duty():
                duties.append(d)
            case Exception_():
                _fresh(d.name, exceptions, d.line)
                exceptions[d.name] = d

    def check_perm(perm: Perm, line: int):
        s, l = perm
        if s not in services:
            raise GovernorError(f"line {line}: unknown service '{s}'")
        if l not in services[s]:
            raise GovernorError(f"line {line}: service '{s}' has no level '{l}'")

    # Every exception kind can expire for anyone at any time (an event), and
    # its owner may end it early (an admin rule).
    for x in exceptions.values():
        events.append(Rule(f"{x.name}.expires", ("p",), (), (Effect("xends", "p", None, exc=x.name),),
                           x.line, kind="event"))
        if x.owner is not None:
            rules.append(Rule(f"{x.name}.end", ("actor", "p"), (In("actor", x.owner),),
                              (Effect("xends", "p", None, exc=x.name),), x.line))

    # Admin rights declared on roles become admin rules plus a staffing duty.
    staffing: dict[tuple[str, ...], Duty] = {}
    for role in list(roles.values()):
        for c in role.can:
            rule, needed = _can_rule(role, c)
            rules.append(rule)
            key = tuple(sorted(needed))
            if key not in staffing:
                steps = tuple((r if key.count(r) == 1 else f"{r}{key[:i].count(r) + 1}", r)
                              for i, r in enumerate(key))
                staffing[key] = Duty(f"Staffing[{'+'.join(key)}]", steps, len(key) > 1, 1,
                                     role.line)
    duties.extend(staffing.values())

    symmetric = _symmetry(units, invariants, rules + events, duties, exceptions)

    # Units become internal roles; a sub-unit "inherits" its parent, so its
    # members also work in the parent unit.
    for u, parent in units.items():
        if parent is not None and parent not in units:
            raise GovernorError(f"unit '{u}' is within unknown unit '{parent}'")
        roles[unit_role(u)] = Role(unit_role(u), (), (unit_role(parent),) if parent else (), 0)
    leaves = [u for u in units if u not in units.values()]
    ctx = _scope(services, roles, units, leaves, invariants, rules + events, scoped_decl)
    # "forall unit u. B" is one independent invariant per unit; checking them
    # separately lets the frame rule skip the units a rule does not touch.
    split = []
    for i in invariants:
        if isinstance(i.formula, UnitQuant) and i.formula.kind == "forall":
            split += [replace(i, name=f"{i.name}[{u}]", group=i.name, units=(u,),
                              formula=_ground(i.formula.body, {i.formula.var: u}, ctx, i.line))
                      for u in units]
        else:
            split.append(replace(i, formula=_ground(i.formula, {}, ctx, i.line)))
    invariants = split
    if len(leaves) > 1:  # built in: everyone works in at most one leaf unit
        pairs = tuple(And((In("p", unit_role(a)), In("p", unit_role(b))))
                      for a, b in itertools.combinations(leaves, 2))
        invariants.append(Invariant("OneUnitPerPerson", Quant("no", ("p",), Or(pairs)), 0,
                                    origin=None))
    rules = [g for r in rules for g in _ground_rule(r, ctx)]
    events = [g for r in events for g in _ground_rule(r, ctx)]

    for r in roles.values():
        for p in r.grants:
            check_perm(p, r.line)
        for parent in r.inherits:
            if parent not in roles:
                raise GovernorError(f"line {r.line}: role '{r.name}' inherits unknown role '{parent}'")

    editable = sorted({e.target for r in rules + events for e in r.effects if e.kind in ROLE_EDITS},
                      key=str)
    for role_name, perm in editable:
        if role_name not in roles or role_name.startswith(UNIT):
            raise GovernorError(f"cannot edit unknown role '{role_name}'")
        if role_name in ctx.scoped_roles:
            raise GovernorError(f"editing per-unit role '{role_name}' is not supported yet")
        check_perm(perm, roles[role_name].line)
    editable_set = set(editable)
    initial_grants = frozenset(pair for pair in editable if pair[1] in roles[pair[0]].grants)
    role_perms: dict[str, frozenset[Perm]] = {}

    def closure(name: str, stack: tuple[str, ...]) -> frozenset[Perm]:
        if name in stack:
            cycle = " -> ".join(stack[stack.index(name):] + (name,))
            raise GovernorError(f"role inheritance cycle: {cycle}")
        if name not in role_perms:
            r = roles[name]
            acc = {g for g in r.grants if (name, g) not in editable_set}
            for parent in r.inherits:
                acc |= closure(parent, stack + (name,))
            role_perms[name] = frozenset(acc)
        return role_perms[name]

    for name in roles:
        closure(name, ())

    def ancestors(name: str) -> set[str]:
        out = {name}
        for parent in roles[name].inherits:
            out |= ancestors(parent)
        return out

    seniors = {name: tuple(r for r in roles if name in ancestors(r)) for name in roles}
    all_perms = [(s, l) for s, levels in services.items() for l in levels]
    roles_granting = {p: tuple(r for r in roles if p in role_perms[r]) for p in all_perms}

    for d in duties:
        if d.per_unit and not leaves:
            raise GovernorError(f"line {d.line}: duty '{d.name}' is per unit but no units exist")
        for u in (leaves if d.per_unit else [None]):
            invariants.extend(replace(i, formula=_ground(i.formula, {}, ctx, d.line))
                              for i in _duty_invariants(d, services, roles, u, ctx))
    if exceptions:
        invariants, rules, events = _exception_views(invariants, rules, events, exceptions, services)
    invariants = [replace(i, formula=miniscope(i.formula)) for i in invariants]
    rules = [replace(r, requires=tuple(miniscope(g) for g in r.requires)) for r in rules]
    events = [replace(r, requires=tuple(miniscope(g) for g in r.requires)) for r in events]

    relations = _uses_relations(invariants, rules + events)
    if relations:  # built in: a forest of single line managers
        invariants += [
            Invariant("OneLineManager", miniscope(Quant("no", ("p", "m1", "m2"), And((
                Manages("m1", "p"), Manages("m2", "p"), Not(Eq("m1", "m2")))))), 0),
            # Acyclicity is not first-order; this bounded version forbids
            # cycles of up to ABOVE_DEPTH managers (including self-management).
            Invariant("NoManagementCycle", Quant("no", ("p",), Above("p", "p", ABOVE_DEPTH)), 0),
        ]
    dynamic = {p: [r0 for r0, q in editable if q == p] for p in all_perms}
    for x in exceptions.values():
        if x.owner is not None and x.owner not in roles:
            raise GovernorError(f"line {x.line}: exception '{x.name}' owned by unknown role '{x.owner}'")
    prog = Program(services, roles, invariants, rules, events, role_perms, roles_granting, seniors,
                   units=units, relations=relations, editable=editable,
                   initial_grants=initial_grants, dynamic_granting=dynamic,
                   exceptions=exceptions, symmetric=symmetric)

    for inv in invariants:
        _check_formula(prog, inv.formula, set(), inv.line)
    for rule in rules + events:
        if len(set(rule.params)) != len(rule.params):
            raise GovernorError(f"line {rule.line}: duplicate parameter in rule '{rule.name}'")
        scope = set(rule.params)
        for f in rule.requires:
            _check_formula(prog, f, scope, rule.line)
        for e in rule.effects:
            if e.kind in ROLE_EDITS:
                continue  # validated with the editable pairs above
            if e.kind in ("xgains", "xends"):
                _check_var(e.var, scope, rule.line)
                if e.exc not in exceptions:
                    raise GovernorError(f"line {rule.line}: unknown exception '{e.exc}'")
                if e.kind == "xgains":
                    check_perm(e.target, rule.line)
                continue
            _check_var(e.var, scope, rule.line)
            if e.kind == "reports":
                _check_var(e.target, scope, rule.line)
            elif e.kind in ("gains", "loses"):
                check_perm(e.target, rule.line)
            elif e.kind in ("joins", "leaves") and e.target not in roles:
                raise GovernorError(f"line {rule.line}: unknown role '{e.target}'")
    return prog


def _can_rule(role: Role, c: RoleCan) -> tuple[Rule, list[str]]:
    """Compile `role R can ...` into an admin rule. The participants are an
    initiator in R and one person per approver; they are pairwise distinct
    and none of them is the person changed. Returns the rule and the roles
    whose members must stay available for it (for the staffing duty)."""
    if c.verb == "grant_as":
        (svc, lvl), kind = c.target
        target_name = f"{svc}.{lvl}_as_{kind}"
    elif c.verb in ("add", "drop"):
        edited, (svc, lvl) = c.target
        target_name = f"{svc}.{lvl}_{'to' if c.verb == 'add' else 'from'}_{edited}"
    else:
        target_name = c.target if isinstance(c.target, str) else f"{c.target[0]}.{c.target[1]}"
    name = f"{role.name}.{'grant' if c.verb == 'grant_as' else c.verb}_{target_name}"
    people = ["actor"] + [f"approver{i}" for i in range(1, len(c.approvers) + 1)]
    if c.var is None:
        return _can_edit_rule(role, c, name, people)
    if c.var in people:
        raise GovernorError(f"line {role.line}: '{c.var}' clashes with a participant name in {name}")
    requires: list[Formula] = [In("actor", role.name)]
    needed = [role.name]
    for person, (kind, value) in zip(people[1:], c.approvers):
        if kind == "role":
            requires.append(In(person, value))
            needed.append(value)
        else:
            if value != c.var:
                raise GovernorError(f"line {role.line}: only the manager of '{c.var}' can approve")
            requires.append(Manages(person, c.var))
    for a, b in itertools.combinations(people, 2):
        requires.append(Not(Eq(a, b)))
    for person in people:  # nobody approves a change to themselves
        requires.append(Not(Eq(person, c.var)))
        if c.outside_line:
            requires.append(Not(Above(person, c.var, ABOVE_DEPTH)))
    if c.when is not None:
        requires.append(c.when)
    if c.verb == "grant_as":
        effect = Effect("xgains", c.var, c.target[0], exc=c.target[1])
    else:
        kind = {"appoint": "joins", "remove": "leaves", "grant": "gains", "revoke": "loses"}[c.verb]
        effect = Effect(kind, c.var, c.target)
    return Rule(name, tuple(people) + (c.var,), tuple(requires), (effect,), role.line), needed


def _exception_views(invariants, rules, events, exceptions, services):
    """Decide which exception access each formula sees. A plain `has` in a
    formula means normal access; it is widened to include exception kinds:
      - invariants: every kind that does not waive the invariant,
      - duties: only kinds declared `covers duties`,
      - guards: every kind (a guard like `not p has X` must see emergencies)."""
    for x in exceptions.values():
        for w in x.waives:
            if not any(i.name == w for i in invariants):
                raise GovernorError(f"line {x.line}: exception '{x.name}' waives unknown invariant '{w}'")

    def widen(f, kinds):
        match f:
            case Has(v, perm):
                return Or((f,) + tuple(XHas(v, perm, k) for k in kinds)) if kinds else f
            case HasAll(v, svc) if svc in services:
                return And(tuple(widen(Has(v, (svc, l)), kinds) for l in services[svc]))
            case Not(body):
                return Not(widen(body, kinds))
            case And(parts):
                return And(tuple(widen(p, kinds) for p in parts))
            case Or(parts):
                return Or(tuple(widen(p, kinds) for p in parts))
            case Quant(kind, vars, body):
                return Quant(kind, vars, widen(body, kinds))
            case Count(kind, k, var, body):
                return Count(kind, k, var, widen(body, kinds))
        return f

    def kinds_for(inv):
        if inv.origin:
            return [x.name for x in exceptions.values() if x.covers_duties]
        return [x.name for x in exceptions.values() if inv.name not in x.waives]

    everything = list(exceptions)
    invariants = [replace(i, formula=widen(i.formula, kinds_for(i))) for i in invariants]
    rules = [replace(r, requires=tuple(widen(g, everything) for g in r.requires)) for r in rules]
    events = [replace(r, requires=tuple(widen(g, everything) for g in r.requires)) for r in events]
    return invariants, rules, events


def _can_edit_rule(role: Role, c: RoleCan, name: str, people: list[str]) -> tuple[Rule, list[str]]:
    """`role R can add/drop S.l to/from T`: a change to a role definition.
    Participants are distinct and, for `add`, none of them may hold T (or a
    role inheriting it): nobody enriches a role they hold."""
    if c.outside_line:
        raise GovernorError(f"line {role.line}: 'outside reporting line' needs a person to change")
    edited, perm = c.target
    requires: list[Formula] = [In("actor", role.name)]
    needed = [role.name]
    for person, (kind, value) in zip(people[1:], c.approvers):
        if kind != "role":
            raise GovernorError(f"line {role.line}: a role edit has no person whose manager approves")
        requires.append(In(person, value))
        needed.append(value)
    for a, b in itertools.combinations(people, 2):
        requires.append(Not(Eq(a, b)))
    if c.verb == "add":
        requires += [Not(In(person, edited)) for person in people]
    if c.when is not None:
        requires.append(c.when)
    kind = "role_adds" if c.verb == "add" else "role_drops"
    return Rule(name, tuple(people), tuple(requires), (Effect(kind, "", (edited, perm)),),
                role.line), needed


def _duty_invariants(d: Duty, services: dict[str, tuple[str, ...]],
                     roles: dict[str, Role], unit: str | None = None,
                     ctx: "Ctx | None" = None) -> list[Invariant]:
    """Compile a duty to counting invariants.

    Without `distinct`, every step needs resilient+1 capable people. With
    `distinct`, steps must go to different people, i.e. a system of distinct
    representatives must exist. By Hall's theorem it does iff for every
    subset T of steps at least |T| people can do some step in T; surviving
    any s absences raises that to |T|+s. Each condition is an existential
    count, so duties stay inside EPR. A step may need a permission or
    membership of a role (e.g. the authority to appoint people).
    """
    scoped_r = ctx.scoped_roles if ctx else set()
    scoped_s = ctx.scoped_services if ctx else set()
    for _, need in d.steps:
        if isinstance(need, str):
            if need not in roles and need not in scoped_r:
                raise GovernorError(f"line {d.line}: unknown role '{need}'")
        elif need[0] in scoped_s:
            if need[1] not in ctx.base_levels[need[0]]:
                raise GovernorError(f"line {d.line}: unknown permission '{need[0]}.{need[1]}'")
        elif need[0] not in services or need[1] not in services[need[0]]:
            raise GovernorError(f"line {d.line}: unknown permission '{need[0]}.{need[1]}'")
    if not d.steps:
        raise GovernorError(f"line {d.line}: duty '{d.name}' has no steps")
    names = [n for n, _ in d.steps]
    if len(set(names)) != len(names):
        raise GovernorError(f"line {d.line}: duplicate step in duty '{d.name}'")
    subsets = (
        [c for size in range(1, len(d.steps) + 1) for c in itertools.combinations(d.steps, size)]
        if d.distinct else [(step,) for step in d.steps])
    # Steps that need the same thing collapse: a condition depends only on
    # the *set* of distinct needs in it, so keep the strongest bound per set.
    best: dict[frozenset, tuple[int, tuple]] = {}
    for subset in subsets:
        need = (len(subset) if d.distinct else 1) + d.resilient
        key = frozenset(x for _, x in subset)
        if key not in best or need > best[key][0]:
            best[key] = (need, subset)
    out = []
    for need, subset in best.values():
        def atom(x):
            # A scoped step counts whoever holds it *for* this unit, wherever
            # they work; an unscoped one counts people working in the unit.
            if unit is not None and isinstance(x, str) and x in scoped_r:
                return InAt("p", x, unit)
            if unit is not None and not isinstance(x, str) and x[0] in scoped_s:
                return HasAt("p", x, unit)
            a = In("p", x) if isinstance(x, str) else Has("p", x)
            return a if unit is None else And((In("p", unit_role(unit)), a))
        atoms = list(dict.fromkeys(atom(x) for _, x in subset))
        body = atoms[0] if len(atoms) == 1 else Or(tuple(atoms))
        label = ",".join(n for n, _ in subset)
        name = d.name if unit is None else f"{d.name}@{unit}"
        out.append(Invariant(f"{name}[{label}]", Count("atleast", need, "p", body),
                             d.line, origin=d.name, slack=d.resilient, n_steps=len(atoms),
                             group=None if unit is None else f"{d.name}[{label}]",
                             units=() if unit is None else (unit,)))
    return out


@dataclass
class Ctx:
    """What grounding needs to know about units and scoping."""
    units: dict[str, str | None]
    leaves: list[str]
    scoped_services: set[str]
    base_levels: dict[str, tuple[str, ...]]  # original levels of scoped services
    scoped_roles: set[str]

    def ancestors(self, u: str) -> list[str]:
        out = [u]
        while self.units[out[-1]] is not None:
            out.append(self.units[out[-1]])
        return out


def scoped_name(name: str, unit: str) -> str:
    return f"{name}@{unit}"


def _scope(services, roles, units, leaves, invariants, rules, scoped_services) -> Ctx:
    """Expand unit-scoped services and roles in place: each level and each
    scoped role exists once per unit. A role is scoped if it grants a scoped
    permission, inherits from a scoped role, or is ever used `at` a unit."""
    base_levels = {d: services[d] for d in scoped_services}
    if scoped_services and not units:
        raise GovernorError("unit-scoped services need units")
    used_at: set[str] = set()

    def walk(f):
        match f:
            case InAt(_, r, _):
                used_at.add(r)
            case Not(body) | Quant(_, _, body) | Count(_, _, _, body) | UnitQuant(_, _, body):
                walk(body)
            case And(parts) | Or(parts):
                for x in parts:
                    walk(x)
    for i in invariants:
        walk(i.formula)
    for r in rules:
        for g in r.requires:
            walk(g)
        used_at |= {e.target for e in r.effects if e.at and e.kind in ("joins", "leaves")}
    plain = {n for n, r in roles.items() if not n.startswith(UNIT)}
    scoped = {n for n in plain if n in used_at
              or any(s in scoped_services for s, _ in roles[n].grants)}
    changed = True
    while changed:
        changed = False
        for n in plain - scoped:
            if any(p in scoped for p in roles[n].inherits):
                scoped.add(n)
                changed = True
    for d in scoped_services:
        services[d] = tuple(scoped_name(l, u) for u in units for l in base_levels[d])
    for n in scoped:
        r = roles.pop(n)
        for u in units:
            roles[scoped_name(n, u)] = Role(
                scoped_name(n, u),
                tuple((s, scoped_name(l, u)) if s in scoped_services else (s, l)
                      for s, l in r.grants),
                tuple(scoped_name(p, u) if p in scoped else p for p in r.inherits),
                r.line)
    return Ctx(units, leaves, scoped_services, base_levels, scoped)


def _ground(f: Formula, env: dict[str, str], ctx: Ctx, line: int) -> Formula:
    """Replace unit constructs and scoped atoms by finite combinations of
    ordinary atoms."""
    units, leaves = ctx.units, ctx.leaves

    def unit_of(name: str) -> str:
        u = env.get(name, name)
        if u not in units:
            raise GovernorError(f"line {line}: unknown unit '{name}'")
        return u

    def scoped_perm(var, perm, us):
        s, l = perm
        if s not in ctx.scoped_services:
            raise GovernorError(f"line {line}: service '{s}' is not scoped by unit")
        return Or(tuple(Has(var, (s, scoped_name(l, u))) for u in us))

    def scoped_role(var, role, us):
        if role not in ctx.scoped_roles:
            raise GovernorError(f"line {line}: role '{role}' is not used per unit")
        return Or(tuple(In(var, scoped_name(role, u)) for u in us))

    g = lambda x: _ground(x, env, ctx, line)  # noqa: E731
    match f:
        case Has(var, perm) if perm[0] in ctx.scoped_services:
            return scoped_perm(var, perm, list(units))
        case HasAt(var, perm, u):
            return scoped_perm(var, perm, ctx.ancestors(unit_of(u)))
        case In(var, role) if role in ctx.scoped_roles:
            return scoped_role(var, role, list(units))
        case InAt(var, role, u):
            return scoped_role(var, role, ctx.ancestors(unit_of(u)))
        case HasAll(var, svc) if svc in ctx.scoped_services:
            return And(tuple(scoped_perm(var, (svc, l), list(units)) for l in ctx.base_levels[svc]))
        case WorksIn(var, u):
            return In(var, unit_role(unit_of(u)))
        case SameUnit(a, b):
            return Or(tuple(And((In(a, unit_role(u)), In(b, unit_role(u)))) for u in leaves))
        case UnitQuant(kind, var, body):
            parts = tuple(_ground(body, env | {var: u}, ctx, line) for u in units)
            return (And if kind == "forall" else Or)(parts)
        case Not(body):
            return Not(g(body))
        case And(parts):
            return And(tuple(g(p) for p in parts))
        case Or(parts):
            return Or(tuple(g(p) for p in parts))
        case Quant(kind, vars, body):
            return Quant(kind, vars, g(body))
        case Count(kind, k, var, body):
            return Count(kind, k, var, g(body))
    return f


def _ground_rule(r: Rule, ctx: Ctx) -> list[Rule]:
    """One instance per assignment of units to the rule's unit parameters
    (leaf units, plus every unit for scoped grants); `moves to` becomes
    leaving every unit and joining one; scoped grants name their unit."""
    units, leaves = ctx.units, ctx.leaves
    scoped_use = any(e.at for e in r.effects)
    out = []
    for combo in itertools.product(list(units) if scoped_use else leaves,
                                   repeat=len(r.unit_params)):
        env = dict(zip(r.unit_params, combo))
        effects = []
        for e in r.effects:
            if e.at is not None:
                u = env.get(e.at, e.at)
                if u not in units:
                    raise GovernorError(f"line {r.line}: unknown unit '{e.at}'")
                if e.kind in ("gains", "loses"):
                    if e.target[0] not in ctx.scoped_services:
                        raise GovernorError(f"line {r.line}: service '{e.target[0]}' is not scoped")
                    target = (e.target[0], scoped_name(e.target[1], u))
                else:
                    target = scoped_name(e.target, u)
                effects.append(Effect(e.kind, e.var, target))
            elif e.kind in ("gains", "loses") and e.target[0] in ctx.scoped_services:
                raise GovernorError(f"line {r.line}: '{e.target[0]}' is scoped: say `at` a unit")
            elif e.kind in ("joins", "leaves") and e.target in ctx.scoped_roles:
                raise GovernorError(f"line {r.line}: role '{e.target}' is per unit: say `at` a unit")
            elif e.kind == "moves":
                target = env.get(e.target, e.target)
                if target not in units:
                    raise GovernorError(f"line {r.line}: unknown unit '{e.target}'")
                effects += [Effect("leaves", e.var, unit_role(u)) for u in units]
                effects.append(Effect("joins", e.var, unit_role(target)))
            else:
                effects.append(e)
        name = r.name + (f"[{','.join(combo)}]" if combo else "")
        out.append(replace(r, name=name, unit_params=(), units=combo, effects=tuple(effects),
                           requires=tuple(_ground(g, env, ctx, r.line) for g in r.requires)))
    return out


def _mentions_relation(f: Formula) -> bool:
    match f:
        case Manages() | Above():
            return True
        case Not(body) | Quant(_, _, body) | Count(_, _, _, body):
            return _mentions_relation(body)
        case And(parts) | Or(parts):
            return any(_mentions_relation(p) for p in parts)
    return False


def _symmetry(units, invariants, rules, duties, exceptions) -> dict[str, tuple[str, ...]]:
    """Sibling leaf units are interchangeable when the policy never names a
    unit: units are only reached through `unit` parameters and `forall/exists
    unit`. Then any permutation of siblings maps the program to itself, and a
    check about some units has the same outcome as the renamed check.
    Conservative: exceptions disable it."""
    if len(units) < 2 or exceptions:
        return {}

    def named(f, bound) -> bool:
        match f:
            case HasAt(_, _, u) | InAt(_, _, u) | WorksIn(_, u):
                return u not in bound
            case UnitQuant(_, var, body):
                return named(body, bound | {var})
            case Not(body) | Quant(_, _, body) | Count(_, _, _, body):
                return named(body, bound)
            case And(parts) | Or(parts):
                return any(named(x, bound) for x in parts)
        return False

    if any(named(i.formula, set()) for i in invariants):
        return {}
    for r in rules:
        bound = set(r.unit_params)
        if any(named(g, bound) for g in r.requires):
            return {}
        for e in r.effects:
            if (e.at is not None and e.at not in bound) or (e.kind == "moves" and e.target not in bound):
                return {}
    leaves = [u for u in units if u not in units.values()]
    groups: dict[str | None, list[str]] = {}
    for u in leaves:
        groups.setdefault(units[u], []).append(u)
    return {u: tuple(g) for g in groups.values() if len(g) > 1 for u in g}


def _uses_relations(invariants: list[Invariant], rules: list[Rule]) -> bool:
    return (any(_mentions_relation(i.formula) for i in invariants)
            or any(_mentions_relation(g) for r in rules for g in r.requires)
            or any(e.kind == "reports" for r in rules for e in r.effects))


def _fresh(name: str, table: dict, line: int):
    if name in table:
        raise GovernorError(f"line {line}: '{name}' declared twice")


def _check_var(var: str, scope: set[str], line: int):
    if var not in scope:
        raise GovernorError(f"line {line}: unbound variable '{var}'")


def _check_formula(prog: Program, f: Formula, scope: set[str], line: int):
    match f:
        case Has(var, (s, l)):
            _check_var(var, scope, line)
            if s not in prog.services or l not in prog.services[s]:
                raise GovernorError(f"line {line}: unknown permission '{s}.{l}'")
        case XHas(var, _, _):
            _check_var(var, scope, line)
        case HasAll(var, s):
            _check_var(var, scope, line)
            if s not in prog.services:
                raise GovernorError(f"line {line}: unknown service '{s}'")
        case In(var, role):
            _check_var(var, scope, line)
            if role not in prog.roles:
                raise GovernorError(f"line {line}: unknown role '{role}'")
        case Eq(a, b) | Manages(a, b) | Above(a, b, _):
            _check_var(a, scope, line)
            _check_var(b, scope, line)
        case Const():
            pass
        case Not(body):
            _check_formula(prog, body, scope, line)
        case And(parts) | Or(parts):
            for p in parts:
                _check_formula(prog, p, scope, line)
        case Quant(_, vars, body):
            _check_formula(prog, body, scope | set(vars), line)
        case Count(_, _, var, body):
            _check_formula(prog, body, scope | {var}, line)


# --- decidable fragment ---------------------------------------------------
#
# Every verification condition has the shape
#     Inv(pre) /\ Guard(pre) /\ not Inv_i(post)
# over one uninterpreted sort Person with only unary predicates and
# constants. It is in EPR (effectively propositional logic, decidable) iff,
# after pushing negations inward, no existential sits under a universal.
# Invariants occur both positively and negatively, so they must be
# alternation-free; guards occur only positively.

def _quantifier(f: Formula, positive: bool) -> str | None:
    match f:
        case Quant("forall", _, _):
            return "A" if positive else "E"
        case Quant("exists", _, _):
            return "E" if positive else "A"
        case Quant("no", _, _):
            return "A" if positive else "E"
        case Count("atleast", k, _, _):
            return None if k == 0 else ("E" if positive else "A")
        case Count("atmost", _, _, _):
            return "A" if positive else "E"
    return None



def alternations(f: Formula, positive: bool, under_forall: bool = False) -> list[str]:
    """Return a description of each forall-exists alternation in f."""
    q = _quantifier(f, positive)
    if isinstance(f, Above) and f.depth > 1:  # expands to existential chains
        q = "E" if positive else "A"
    issues = []
    if q == "E" and under_forall:
        issues.append(_describe(f))
    under = under_forall or q == "A"
    match f:
        case Not(body):
            issues += alternations(body, not positive, under_forall)
        case And(parts) | Or(parts):
            for p in parts:
                issues += alternations(p, positive, under_forall)
        case Quant(kind, _, body):
            issues += alternations(body, positive if kind != "no" else not positive, under)
        case Count(kind, _, _, body):
            # at most k x. B  ==  forall x1..x(k+1) distinct. not (B(x1) and ...)
            issues += alternations(body, positive if kind == "atleast" else not positive, under)
    return issues


def _describe(f: Formula) -> str:
    match f:
        case Quant(kind, vars, _):
            return f"{kind} {', '.join(vars)}"
        case Count(kind, k, var, _):
            return f"{'at least' if kind == 'atleast' else 'at most'} {k} {var}"
        case Above(a, b, _):
            return f"{a} is above {b}"
    return "?"


def fragment_report(prog: Program) -> list[str]:
    """Constructs that leave EPR. An empty list means every check is decidable."""
    out = []
    for inv in prog.invariants:
        issues = alternations(inv.formula, True) + alternations(inv.formula, False)
        if issues:
            out.append(f"invariant {inv.name} (line {inv.line}): quantifier alternation at "
                       + "; ".join(sorted(set(issues))))
    for rule in prog.rules:
        for g in rule.requires:
            issues = alternations(g, True)
            if issues:
                out.append(f"rule {rule.name} (line {rule.line}): forall-exists in guard at "
                           + "; ".join(sorted(set(issues))))
    return out


# --- footprints -----------------------------------------------------------
#
# The atoms a formula reads and a rule writes: ("d", perm) for a direct grant,
# ("m", role) for role membership. Used for the frame rule (a rule that
# writes nothing an invariant reads preserves it) and for slicing the
# assumptions handed to the solver.

Atom = tuple[str, object]


def footprint(prog: Program, f: Formula) -> frozenset[Atom]:
    match f:
        case Has(_, perm):
            dyn = prog.dynamic_granting.get(perm, [])
            return frozenset({("d", perm)} | {("m", r) for r in prog.roles_granting[perm]}
                             | {("g", (r0, perm)) for r0 in dyn}
                             | {("m", r) for r0 in dyn for r in prog.seniors[r0]})
        case HasAll(_, s):
            return frozenset().union(*(footprint(prog, Has("_", p)) for p in prog.levels_of(s)))
        case In(_, role):
            return frozenset(("m", r) for r in prog.seniors[role])
        case Manages() | Above():
            return frozenset({("rel", "manages")})
        case XHas(_, perm, kind):
            return frozenset({("x", (kind, perm))})
        case Not(body) | Quant(_, _, body) | Count(_, _, _, body):
            return footprint(prog, body)
        case And(parts) | Or(parts):
            return frozenset().union(*(footprint(prog, p) for p in parts))
    return frozenset()


def writes(prog: Program, rule: Rule) -> frozenset[Atom]:
    out = set()
    for e in rule.effects:
        if e.kind == "departs":
            out |= {("d", p) for p in prog.perms} | {("m", r) for r in prog.roles}
            out |= {("x", (k, p)) for k in prog.exceptions for p in prog.perms}
            out.add(("rel", "manages"))
        elif e.kind == "xgains":
            out.add(("x", (e.exc, e.target)))
        elif e.kind == "xends":
            out |= {("x", (e.exc, p)) for p in prog.perms}
        elif e.kind == "reports":
            out.add(("rel", "manages"))
        elif e.kind in ROLE_EDITS:
            out.add(("g", e.target))
        else:
            out.add(("d" if e.kind in ("gains", "loses") else "m", e.target))
    return frozenset(out)


# --- miniscoping ----------------------------------------------------------
#
# Pull conjuncts/disjuncts that do not mention a quantified variable out of
# its scope: forall x. (A(x) or B) == (forall x. A(x)) or B, and so on (valid
# over non-empty domains). This keeps formulas such as
#   no p. p has Sign and p has Creds and (at most 1 q. q has Creds)
# inside EPR, where the nested count would otherwise sit under a quantifier.

def free_vars(f: Formula) -> frozenset[str]:
    match f:
        case Has(v, _) | HasAll(v, _) | In(v, _) | XHas(v, _, _):
            return frozenset({v})
        case Eq(a, b) | Manages(a, b) | Above(a, b, _):
            return frozenset({a, b})
        case Const():
            return frozenset()
        case Not(body):
            return free_vars(body)
        case And(parts) | Or(parts):
            return frozenset().union(*(free_vars(p) for p in parts))
        case Quant(_, vars, body):
            return free_vars(body) - set(vars)
        case Count(_, _, var, body):
            return free_vars(body) - {var}
    raise TypeError(f)


def miniscope(f: Formula) -> Formula:
    match f:
        case Not(body):
            return Not(miniscope(body))
        case And(parts):
            return And(tuple(miniscope(p) for p in parts))
        case Or(parts):
            return Or(tuple(miniscope(p) for p in parts))
        case Count(kind, k, var, body):
            return Count(kind, k, var, miniscope(body))
        case Quant(kind, vars, body):
            body = miniscope(body)
            # "no x. B" is "not exists x. B": scope it as an exists.
            q = "exists" if kind == "no" else kind
            joiner = And if q == "exists" else Or  # the connective that distributes
            if isinstance(body, joiner):
                inside = tuple(p for p in body.parts if free_vars(p) & set(vars))
                outside = tuple(p for p in body.parts if not free_vars(p) & set(vars))
                if outside and inside:
                    inner = Quant(q, vars, inside[0] if len(inside) == 1 else joiner(inside))
                    out = joiner((inner,) + outside)
                    return Not(out) if kind == "no" else out
            return Quant(kind, vars, body)
    return f


# --- role lint ------------------------------------------------------------

def self_conflicting_roles(prog: Program) -> list[tuple[str, str]]:
    """Roles that break a universal invariant on their own: anyone assigned
    the role alone is already in violation. Returns (role, invariant)."""
    from .concrete import State, holds  # local import: concrete depends on model
    out = []
    for name in prog.roles:
        if name.startswith(UNIT):
            continue
        st = State(("x",), member=frozenset({("x", name)}), role_grants=prog.initial_grants)
        for inv in prog.invariants:
            if _quantifier(inv.formula, True) == "A" and not holds(prog, st, inv.formula, {}):
                out.append((name, inv.name))
    return out

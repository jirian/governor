"""AST for governor and the parser that produces it."""

from __future__ import annotations

from dataclasses import dataclass
from pathlib import Path

from lark import Lark, Transformer, v_args

Perm = tuple[str, str]  # (service, level)


# --- formulas -------------------------------------------------------------

@dataclass(frozen=True)
class Has:
    var: str
    perm: Perm


@dataclass(frozen=True)
class HasAll:
    var: str
    service: str


@dataclass(frozen=True)
class In:
    var: str
    role: str


@dataclass(frozen=True)
class WorksIn:
    var: str
    unit: str  # a unit name or a unit variable


@dataclass(frozen=True)
class Manages:
    """`manager` is the direct line manager of `report`."""
    manager: str
    report: str


@dataclass(frozen=True)
class Above:
    """`upper` is `lower`'s manager, their manager's manager, ... up to
    `depth` levels. Bounded, so it needs no transitive closure."""
    upper: str
    lower: str
    depth: int


@dataclass(frozen=True)
class HasAt:
    """Holds a permission of a unit-scoped service for unit `unit` (a unit
    name or variable), directly or through a grant at a parent unit."""
    var: str
    perm: Perm
    unit: str


@dataclass(frozen=True)
class InAt:
    var: str
    role: str
    unit: str


@dataclass(frozen=True)
class XHas:
    """Holds `perm` under an exception of kind `kind` (not normal access)."""
    var: str
    perm: Perm
    kind: str


@dataclass(frozen=True)
class SameUnit:
    left: str
    right: str


@dataclass(frozen=True)
class UnitQuant:
    kind: str  # "forall" | "exists"
    var: str
    body: Formula


@dataclass(frozen=True)
class Eq:
    left: str
    right: str


@dataclass(frozen=True)
class Const:
    value: bool


@dataclass(frozen=True)
class Not:
    body: Formula


@dataclass(frozen=True)
class And:
    parts: tuple[Formula, ...]


@dataclass(frozen=True)
class Or:
    parts: tuple[Formula, ...]


@dataclass(frozen=True)
class Quant:
    kind: str  # "forall" | "exists" | "no"
    vars: tuple[str, ...]
    body: Formula


@dataclass(frozen=True)
class Count:
    kind: str  # "atleast" | "atmost"
    k: int
    var: str
    body: Formula


Formula = (Has | HasAll | In | Eq | Const | Not | And | Or | Quant | Count
           | WorksIn | SameUnit | UnitQuant | Manages | Above | HasAt | InAt | XHas)

ABOVE_DEPTH = 4  # "is above" looks this many management levels up


def expand_above(upper: str, lower: str, depth: int) -> Formula:
    """Above as a disjunction of manager chains with existential middles."""
    chains = [Manages(upper, lower)]
    for n in range(1, depth):
        mids = tuple(f"{upper}~{lower}~{i}" for i in range(n))
        links = [Manages(upper, mids[0])] + [Manages(a, b) for a, b in zip(mids, mids[1:])]
        links.append(Manages(mids[-1], lower))
        chains.append(Quant("exists", mids, And(tuple(links))))
    return Or(tuple(chains))


# --- declarations ---------------------------------------------------------

@dataclass(frozen=True)
class Effect:
    kind: str  # "gains" | "loses" | "joins" | "leaves" | "departs" | "moves" | "reports"
    #          | "role_adds" | "role_drops" (target = (role, perm); var unused)
    #          | "xgains" (target perm, exc = kind) | "xends" (exc = kind)
    var: str
    target: Perm | str | None  # Perm, role, unit (moves), manager variable (reports), None
    at: str | None = None      # unit (name or variable) for scoped grants and roles
    exc: str | None = None     # exception kind for xgains / xends


@dataclass(frozen=True)
class Unit:
    name: str
    parent: str | None
    line: int


@dataclass(frozen=True)
class Exception_:
    name: str
    waives: tuple[str, ...]
    owner: str | None
    covers_duties: bool
    line: int


@dataclass(frozen=True)
class Service:
    name: str
    levels: tuple[str, ...]
    line: int
    scoped: bool = False  # every level exists separately for each unit


@dataclass(frozen=True)
class RoleCan:
    """`role R can <verb> <target> to/from <var> [approved by ...] [outside
    reporting line] [when φ]`: an admin right of R's members."""
    verb: str                 # "appoint" | "remove" | "grant" | "revoke" | "add" | "drop"
    target: Perm | str | tuple  # role, permission, or (role, permission) for add/drop
    var: str | None           # the person being changed (None for role edits)
    approvers: tuple[tuple[str, str], ...] = ()  # ("role", R) or ("manager", var)
    outside_line: bool = False
    when: Formula | None = None


@dataclass(frozen=True)
class Role:
    name: str
    grants: tuple[Perm, ...]
    inherits: tuple[str, ...]
    line: int
    can: tuple[RoleCan, ...] = ()


@dataclass(frozen=True)
class Invariant:
    name: str
    formula: Formula
    line: int
    origin: str | None = None  # the duty an invariant was derived from
    slack: int = 0             # absences the duty must survive (its `resilient`)
    n_steps: int = 1           # distinct step needs in a duty condition
    group: str | None = None   # the declared invariant a per-unit instance came from
    units: tuple[str, ...] = ()  # the unit a per-unit instance is about


@dataclass(frozen=True)
class Duty:
    """Work the organization must stay able to do: each step needs someone
    holding a permission; with `distinct`, different people for different
    steps; with `resilient s`, even if any s people are absent."""
    name: str
    steps: tuple[tuple[str, Perm | str], ...]  # step name -> permission or role
    distinct: bool
    resilient: int
    line: int
    per_unit: bool = False  # one copy of the duty for every leaf unit


@dataclass(frozen=True)
class Rule:
    """An admin rule (an action someone may choose to take) or, with
    kind="event", something that happens and cannot be refused."""
    name: str
    params: tuple[str, ...]
    requires: tuple[Formula, ...]
    effects: tuple[Effect, ...]
    line: int
    kind: str = "admin"
    unit_params: tuple[str, ...] = ()  # expanded over every unit at load time
    units: tuple[str, ...] = ()        # after expansion: the units bound to unit_params


Decl = Service | Role | Unit | Invariant | Rule | Duty | Exception_


# --- parser ---------------------------------------------------------------

_GRAMMAR = (Path(__file__).parent / "grammar.lark").read_text()


@v_args(inline=True)
class _ToAst(Transformer):
    def start(self, *decls):
        out = []
        for d in decls:  # a channel declares several events
            out.extend(d if isinstance(d, list) else [d])
        return out

    def name_list(self, *names):
        return tuple(str(n) for n in names)

    def perm(self, service, level):
        return (str(service), str(level))

    def perm_list(self, *perms):
        return tuple(perms)

    @v_args(meta=True, inline=False)
    def service(self, meta, children):
        name, *rest = children
        return Service(str(name), rest[-1], meta.line, scoped=len(rest) == 2)

    def scoped(self):
        return True

    def gains_at(self, var, perm, unit):
        return Effect("gains", str(var), perm, str(unit))

    def loses_at(self, var, perm, unit):
        return Effect("loses", str(var), perm, str(unit))

    def joins_at(self, var, role, unit):
        return Effect("joins", str(var), str(role), str(unit))

    def leaves_at(self, var, role, unit):
        return Effect("leaves", str(var), str(role), str(unit))

    def has_at(self, var, perm, unit):
        return HasAt(str(var), perm, str(unit))

    def in_at(self, var, role, unit):
        return InAt(str(var), str(role), str(unit))

    def grants(self, perms):
        return ("grants", perms)

    def inherits(self, names):
        return ("inherits", names)

    @v_args(meta=True, inline=False)
    def role(self, meta, children):
        name, *clauses = children
        grants = tuple(p for kind, ps in clauses if kind == "grants" for p in ps)
        inherits = tuple(r for kind, rs in clauses if kind == "inherits" for r in rs)
        can = tuple(c for kind, c in clauses if kind == "can")
        return Role(str(name), grants, inherits, meta.line, can)

    def can(self, action, *opts):
        verb, target, var = action
        approvers = tuple(a for kind, v in opts if kind == "approved" for a in v)
        outside = any(kind == "outside" for kind, _ in opts)
        when = next((v for kind, v in opts if kind == "when"), None)
        return ("can", RoleCan(verb, target, var, approvers, outside, when))

    def can_appoint(self, role, var):
        return ("appoint", str(role), str(var))

    def can_remove(self, role, var):
        return ("remove", str(role), str(var))

    def can_grant(self, perm, var):
        return ("grant", perm, str(var))

    def can_grant_as(self, perm, var, kind):
        return ("grant_as", (perm, str(kind)), str(var))

    def gains_as(self, var, perm, kind):
        return Effect("xgains", str(var), perm, exc=str(kind))

    def loses_exception(self, var, kind):
        return Effect("xends", str(var), None, exc=str(kind))

    @v_args(meta=True, inline=False)
    def channel(self, meta, children):
        name, *items = children
        rules = []
        for kind, values in items:
            for v in values:
                if kind == "grants":
                    label, effect = f"{v[0]}.{v[1]}", Effect("gains", "p", v)
                else:
                    label, effect = str(v), Effect("joins", "p", str(v))
                rules.append(Rule(f"{name}.{kind}_{label}", ("p",), (), (effect,), meta.line,
                                  kind="event"))
        return rules

    def chan_grants(self, perms):
        return ("grants", perms)

    def chan_assigns(self, names):
        return ("assigns", names)

    @v_args(meta=True, inline=False)
    def exception(self, meta, children):
        name, *items = children
        waives = tuple(w for k, v in items if k == "waives" for w in v)
        owner = next((v for k, v in items if k == "owner"), None)
        covers = any(k == "covers" for k, _ in items)
        return Exception_(str(name), waives, owner, covers, meta.line)

    def waives(self, names):
        return ("waives", names)

    def owned_by(self, role):
        return ("owner", str(role))

    def covers_duties(self):
        return ("covers", True)

    def can_revoke(self, perm, var):
        return ("revoke", perm, str(var))

    def can_add(self, perm, role):
        return ("add", (str(role), perm), None)

    def can_drop(self, perm, role):
        return ("drop", (str(role), perm), None)

    def role_adds(self, role, perm):
        return Effect("role_adds", "", (str(role), perm))

    def role_drops(self, role, perm):
        return Effect("role_drops", "", (str(role), perm))

    def approved_by(self, *approvers):
        return ("approved", tuple(approvers))

    def outside_line(self):
        return ("outside", True)

    def when(self, formula):
        return ("when", formula)

    def approver_role(self, role):
        return ("role", str(role))

    def approver_manager(self, var):
        return ("manager", str(var))

    @v_args(meta=True, inline=False)
    def invariant(self, meta, children):
        name, formula = children
        return Invariant(str(name), formula, meta.line)

    def step(self, name, perm):
        return ("step", (str(name), perm))

    def step_role(self, name, role):
        return ("step", (str(name), str(role)))

    def distinct(self):
        return ("distinct", True)

    def resilient(self, k):
        return ("resilient", int(k))

    @v_args(meta=True, inline=False)
    def duty(self, meta, children):
        name, *items = children
        steps = tuple(v for kind, v in items if kind == "step")
        distinct = any(kind == "distinct" for kind, _ in items)
        per_unit = any(kind == "per_unit" for kind, _ in items)
        resilient = max((v for kind, v in items if kind == "resilient"), default=0)
        return Duty(str(name), steps, distinct, resilient, meta.line, per_unit)

    def requires(self, formula):
        return ("requires", formula)

    def effects(self, effect_list):
        return ("effects", effect_list)

    def effect_list(self, *effects):
        return tuple(effects)

    def gains(self, var, perm):
        return Effect("gains", str(var), perm)

    def loses(self, var, perm):
        return Effect("loses", str(var), perm)

    def joins(self, var, role):
        return Effect("joins", str(var), str(role))

    def leaves(self, var, role):
        return Effect("leaves", str(var), str(role))

    def departs(self, var):
        return Effect("departs", str(var), None)

    def param_list(self, *params):
        return tuple(params)

    def person_param(self, name):
        return ("person", str(name))

    def unit_param(self, name):
        return ("unit", str(name))

    @staticmethod
    def _rule(meta, children, kind):
        name, params, *stmts = children
        requires = tuple(f for k, f in stmts if k == "requires")
        effects = tuple(e for k, es in stmts if k == "effects" for e in es)
        persons = tuple(n for k, n in params if k == "person")
        units = tuple(n for k, n in params if k == "unit")
        return Rule(str(name), persons, requires, effects, meta.line, kind, units)

    @v_args(meta=True, inline=False)
    def unit(self, meta, children):
        name, *parent = children
        return Unit(str(name), str(parent[0]) if parent else None, meta.line)

    def per_unit(self):
        return ("per_unit", True)

    def moves(self, var, unit):
        return Effect("moves", str(var), str(unit))

    def forall_unit(self, var, body):
        return UnitQuant("forall", str(var), body)

    def exists_unit(self, var, body):
        return UnitQuant("exists", str(var), body)

    def works_in(self, var, unit):
        return WorksIn(str(var), str(unit))

    def manages(self, manager, report):
        return Manages(str(manager), str(report))

    def above(self, upper, lower):
        return Above(str(upper), str(lower), ABOVE_DEPTH)

    def reports_to(self, var, manager):
        return Effect("reports", str(var), str(manager))

    def same_unit(self, left, right):
        return SameUnit(str(left), str(right))

    def has_k(self, var, k, perms):
        # "p has at least k of {a, b, ...}": some k of them, as a disjunction
        import itertools
        return Or(tuple(And(tuple(Has(str(var), x) for x in c))
                        for c in itertools.combinations(perms, int(k))))

    @v_args(meta=True, inline=False)
    def admin(self, meta, children):
        return self._rule(meta, children, "admin")

    @v_args(meta=True, inline=False)
    def event(self, meta, children):
        return self._rule(meta, children, "event")

    def forall(self, names, body):
        return Quant("forall", names, body)

    def exists(self, names, body):
        return Quant("exists", names, body)

    def no(self, names, body):
        return Quant("no", names, body)

    def atleast(self, k, var, body):
        return Count("atleast", int(k), str(var), body)

    def atmost(self, k, var, body):
        return Count("atmost", int(k), str(var), body)

    def or_f(self, *parts):
        return Or(tuple(parts))

    def and_f(self, *parts):
        return And(tuple(parts))

    def not_(self, body):
        return Not(body)

    def has(self, var, perm):
        return Has(str(var), perm)

    def has_all(self, var, service):
        return HasAll(str(var), str(service))

    def in_(self, var, role):
        return In(str(var), str(role))

    def eq(self, left, right):
        return Eq(str(left), str(right))

    def neq(self, left, right):
        return Not(Eq(str(left), str(right)))

    def true(self):
        return Const(True)

    def false(self):
        return Const(False)


_parser = Lark(_GRAMMAR, parser="lalr", propagate_positions=True)


def parse(source: str) -> list[Decl]:
    return _ToAst().transform(_parser.parse(source))


ROLE_EDITS = ("role_adds", "role_drops")

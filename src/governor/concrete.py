"""Concrete entitlement states: evaluation, rule application, explanations."""

from __future__ import annotations

import itertools
import json
from collections import deque
from dataclasses import dataclass, field, replace
from pathlib import Path

from .model import GovernorError, Program
from .syntax import (
    Above, And, Const, Count, Eq, Formula, Has, HasAll, In, Invariant, Manages, Not, Or, Perm,
    Quant, Rule, ROLE_EDITS, XHas,
)


@dataclass(frozen=True)
class State:
    persons: tuple[str, ...]
    direct: frozenset[tuple[str, Perm]] = field(default_factory=frozenset)
    member: frozenset[tuple[str, str]] = field(default_factory=frozenset)
    edges: frozenset[tuple[str, str]] = field(default_factory=frozenset)  # (manager, report)
    # Editable (role, perm) pairs currently granted; None means "as declared".
    role_grants: frozenset | None = None
    # Exception access: (person, kind, perm), held apart from normal access.
    xdirect: frozenset = frozenset()


def load_snapshot(prog: Program, path: str | Path) -> State:
    data = json.loads(Path(path).read_text())
    persons, direct, member, edges, xdirect = [], set(), set(), set(), set()
    people = data.get("people", {})
    for name, entry in people.items():
        persons.append(name)
        if "manager" in entry:
            if entry["manager"] not in people:
                raise GovernorError(f"snapshot: {name}'s manager '{entry['manager']}' is not listed")
            edges.add((entry["manager"], name))
        if "unit" in entry:
            if entry["unit"] not in prog.units:
                raise GovernorError(f"snapshot: {name} works in unknown unit '{entry['unit']}'")
            member.add((name, "@" + entry["unit"]))
        for kind, perms in entry.get("exceptions", {}).items():
            if kind not in prog.exceptions:
                raise GovernorError(f"snapshot: {name} holds unknown exception '{kind}'")
            for p in perms:
                s_, _, l_ = p.partition(".")
                if (s_, l_) not in prog.perms:
                    raise GovernorError(f"snapshot: {name} has unknown permission '{p}'")
                xdirect.add((name, kind, (s_, l_)))
        for role in entry.get("roles", []):
            if role not in prog.roles:
                raise GovernorError(f"snapshot: {name} has unknown role '{role}'")
            member.add((name, role))
        for p in entry.get("direct", []):
            s, _, l = p.partition(".")
            if (s, l) not in prog.perms:
                raise GovernorError(f"snapshot: {name} has unknown permission '{p}'")
            direct.add((name, (s, l)))
    return State(tuple(persons), frozenset(direct), frozenset(member), frozenset(edges),
                 prog.initial_grants, frozenset(xdirect))


# --- evaluation -----------------------------------------------------------

def current_grants(prog: Program, st: State) -> frozenset:
    return prog.initial_grants if st.role_grants is None else st.role_grants


def has(prog: Program, st: State, person: str, perm: Perm) -> bool:
    if (person, perm) in st.direct or any(
            (person, r) in st.member for r in prog.roles_granting[perm]):
        return True
    grants = current_grants(prog, st)
    return any((r0, perm) in grants and any((person, r) in st.member for r in prog.seniors[r0])
               for r0 in prog.dynamic_granting.get(perm, ()))


def in_role(prog: Program, st: State, person: str, role: str) -> bool:
    return any((person, r) in st.member for r in prog.seniors[role])


def holds(prog: Program, st: State, f: Formula, env: dict[str, str]) -> bool:
    match f:
        case Has(v, perm):
            return has(prog, st, env[v], perm)
        case HasAll(v, s):
            return all(has(prog, st, env[v], p) for p in prog.levels_of(s))
        case In(v, role):
            return in_role(prog, st, env[v], role)
        case Eq(a, b):
            return env[a] == env[b]
        case Manages(a, b):
            return (env[a], env[b]) in st.edges
        case XHas(v, perm, kind):
            return (env[v], kind, perm) in st.xdirect
        case Above(a, b, depth):
            upper, cur = env[a], {env[b]}
            for _ in range(depth):
                cur = {m for m, r in st.edges if r in cur}
                if upper in cur:
                    return True
            return False
        case Const(value):
            return value
        case Not(body):
            return not holds(prog, st, body, env)
        case And(parts):
            return all(holds(prog, st, p, env) for p in parts)
        case Or(parts):
            return any(holds(prog, st, p, env) for p in parts)
        case Quant(kind, vars, body):
            found = (holds(prog, st, body, env | dict(zip(vars, xs)))
                     for xs in itertools.product(st.persons, repeat=len(vars)))
            if kind == "forall":
                return all(found)
            return any(found) if kind == "exists" else not any(found)
        case Count(kind, k, var, body):
            n = len(satisfying(prog, st, var, body, env))
            return n >= k if kind == "atleast" else n <= k
    raise TypeError(f)


def satisfying(prog, st, var, body, env) -> list[str]:
    return [p for p in st.persons if holds(prog, st, body, env | {var: p})]


def violated(prog: Program, st: State) -> list[Invariant]:
    return [inv for inv in prog.invariants if not holds(prog, st, inv.formula, {})]


def enabled(prog: Program, st: State, rule: Rule, env: dict[str, str]) -> bool:
    return all(holds(prog, st, g, env) for g in rule.requires)


def apply(st: State, rule: Rule, env: dict[str, str], prog: Program | None = None) -> State:
    direct, member, edges = set(st.direct), set(st.member), set(st.edges)
    xdirect = set(st.xdirect)
    grants = (set(current_grants(prog, st)) if prog is not None else set(st.role_grants or ())) \
        if any(e.kind in ROLE_EDITS for e in rule.effects) else None
    for e in rule.effects:
        if e.kind == "role_adds":
            grants.add(e.target)
            continue
        if e.kind == "role_drops":
            grants.discard(e.target)
            continue
        if e.kind == "xgains":
            xdirect.add((env[e.var], e.exc, e.target))
            continue
        if e.kind == "xends":
            xdirect = {f for f in xdirect if not (f[0] == env[e.var] and f[1] == e.exc)}
            continue
        fact = (env[e.var], e.target)
        match e.kind:
            case "departs":
                xdirect = {f for f in xdirect if f[0] != fact[0]}
                direct = {f for f in direct if f[0] != fact[0]}
                member = {f for f in member if f[0] != fact[0]}
                edges = {f for f in edges if fact[0] not in f}
            case "reports":
                edges = {f for f in edges if f[1] != fact[0]} | {(env[e.target], fact[0])}
            case "gains":
                direct.add(fact)
            case "loses":
                direct.discard(fact)
            case "joins":
                member.add(fact)
            case "leaves":
                member.discard(fact)
    out = replace(st, direct=frozenset(direct), member=frozenset(member), edges=frozenset(edges),
                  xdirect=frozenset(xdirect))
    return out if grants is None else replace(out, role_grants=frozenset(grants))


# --- explanations ---------------------------------------------------------

def witness(prog: Program, st: State, inv: Invariant) -> str:
    """Say in domain terms why a violated invariant is false in st."""
    f = inv.formula
    match f:
        case Quant("no", vars, body):
            hits = [xs for xs in itertools.product(st.persons, repeat=len(vars))
                    if holds(prog, st, body, dict(zip(vars, xs)))]
            return "violated by " + ", ".join("(" + ", ".join(xs) + ")" if len(xs) > 1 else xs[0]
                                              for xs in hits)
        case Quant("forall", vars, body):
            hits = [xs for xs in itertools.product(st.persons, repeat=len(vars))
                    if not holds(prog, st, body, dict(zip(vars, xs)))]
            return "fails for " + ", ".join(", ".join(xs) for xs in hits)
        case Count(kind, k, var, body):
            who = satisfying(prog, st, var, body, {})
            bound = "at least" if kind == "atleast" else "at most"
            return f"{len(who)} holder(s) {who or ''} but {bound} {k} required".replace(" []", "")
        case Not(And(parts)) if any(isinstance(p, Quant) and p.kind == "exists" for p in parts):
            who = sorted(witness_people(prog, st, inv))
            return "violated by " + ", ".join(who) + " (and every side condition holds)"
        case And(parts):  # e.g. a per-unit invariant: explain the first failing part
            for part in parts:
                if not holds(prog, st, part, {}):
                    return witness(prog, st, replace(inv, formula=part))
    return "formula is false"


def witness_people(prog: Program, st: State, inv: Invariant) -> set[str]:
    """The people a violation is about, for focused rendering."""
    f = inv.formula
    match f:
        case Quant("no", vars, body):
            return {x for xs in itertools.product(st.persons, repeat=len(vars))
                    if holds(prog, st, body, dict(zip(vars, xs))) for x in xs}
        case Quant("forall", vars, body):
            return {x for xs in itertools.product(st.persons, repeat=len(vars))
                    if not holds(prog, st, body, dict(zip(vars, xs))) for x in xs}
        case Count(_, _, var, body):
            return set(satisfying(prog, st, var, body, {}))
        case Not(And(parts)):
            return {x for p in parts if isinstance(p, Quant) and p.kind == "exists"
                    for xs in itertools.product(st.persons, repeat=len(p.vars))
                    if holds(prog, st, p.body, dict(zip(p.vars, xs))) for x in xs}
        case And(parts):
            return set().union(*(witness_people(prog, st, replace(inv, formula=p))
                                 for p in parts if not holds(prog, st, p, {})))
    return set()


def describe_person(prog: Program, st: State, person: str) -> str:
    mine = sorted(r for p, r in st.member if p == person)
    units = [r[1:] for r in mine if r.startswith("@")]
    roles = [r for r in mine if not r.startswith("@")]
    held = []
    for perm in prog.perms:
        if not has(prog, st, person, perm):
            continue
        grants = current_grants(prog, st)
        sources = (["direct"] if (person, perm) in st.direct else []) + [
            r for r in roles if perm in prog.role_perms[r]
            or any((r0, perm) in grants and r in prog.seniors[r0]
                   for r0 in prog.dynamic_granting.get(perm, ()))]
        held.append(f"{perm[0]}.{perm[1]} ({', '.join(sources)})")
    parts = []
    if units:
        parts.append("unit: " + ", ".join(units))
    bosses = sorted(m for m, r in st.edges if r == person)
    if bosses:
        parts.append("reports to " + ", ".join(bosses))
    if roles:
        parts.append("roles: " + ", ".join(roles))
    parts.append("holds: " + (", ".join(held) if held else "nothing"))
    xs = sorted(f"{s}.{l} ({k})" for q, k, (s, l) in st.xdirect if q == person)
    if xs:
        parts.append("by exception: " + ", ".join(xs))
    return "; ".join(parts)


def render_state(prog: Program, st: State, indent: str = "    ",
                 focus: set[str] | None = None) -> str:
    shown = [p for p in st.persons if focus is None or p in focus]
    width = max((len(p) for p in shown), default=0)
    lines = [f"{indent}{p.ljust(width)}  {describe_person(prog, st, p)}" for p in shown]
    hidden = len(st.persons) - len(shown)
    if hidden:
        who = "other person" if hidden == 1 else "other people"
        lines.append(f"{indent}(+{hidden} {who} with ordinary access, needed so the"
                     " state satisfies every duty)")
    return "\n".join(lines)


# --- counterexample minimization -----------------------------------------

def minimize_cti(prog: Program, st: State, rule: Rule, env: dict[str, str],
                 goal: Formula) -> State:
    """Greedily drop facts and unbound persons while the counterexample to
    induction survives, so the printed state shows only what matters."""

    def still_cti(s: State) -> bool:
        return (not violated(prog, s) and enabled(prog, s, rule, env)
                and not holds(prog, apply(s, rule, env, prog), goal, {}))

    bound = set(env.values())
    for p in [p for p in st.persons if p not in bound]:
        cand = State(tuple(x for x in st.persons if x != p),
                     frozenset(f for f in st.direct if f[0] != p),
                     frozenset(f for f in st.member if f[0] != p),
                     frozenset(f for f in st.edges if p not in f), st.role_grants,
                 frozenset(f for f in st.xdirect if f[0] != p))
        if still_cti(cand):
            st = cand
    # The state is valid, so dropping a fact can only break invariants that
    # read it: re-check those, the guard and the goal.
    from .model import footprint
    reads = [(i, footprint(prog, i.formula)) for i in prog.invariants]

    def still_cti_without(s: State, atom) -> bool:
        return (all(holds(prog, s, i.formula, {}) for i, fp in reads if atom in fp)
                and enabled(prog, s, rule, env)
                and not holds(prog, apply(s, rule, env, prog), goal, {}))

    for fact in sorted(st.direct, key=str):
        cand = replace(st, direct=st.direct - {fact})
        if still_cti_without(cand, ("d", fact[1])):
            st = cand
    for fact in sorted(st.member, key=str):
        cand = replace(st, member=st.member - {fact})
        if still_cti_without(cand, ("m", fact[1])):
            st = cand
    for fact in sorted(st.edges, key=str):
        cand = replace(st, edges=st.edges - {fact})
        if still_cti(cand):
            st = cand
    for fact in sorted(st.xdirect, key=str):
        cand = replace(st, xdirect=st.xdirect - {fact})
        if still_cti(cand):
            st = cand
    return _renumber(st, bound)


def _renumber(st: State, bound: set[str]) -> State:
    """Rename unbound persons u1, u2, ... and list bound ones first."""
    others = [p for p in st.persons if p not in bound]
    names = {p: f"u{i}" for i, p in enumerate(others, 1)} | {p: p for p in bound}
    order = [p for p in st.persons if p in bound] + others
    return State(tuple(names[p] for p in order),
                 frozenset((names[p], x) for p, x in st.direct),
                 frozenset((names[p], x) for p, x in st.member),
                 frozenset((names[a], names[b]) for a, b in st.edges), st.role_grants,
                 frozenset((names[p], k, x) for p, k, x in st.xdirect))


# --- bounded search from a snapshot --------------------------------------

# --- symmetry reduction ---------------------------------------------------
#
# Every predicate is unary, so two people with the same facts (the same
# access profile) are interchangeable: no formula can tell them apart except
# by counting. Counts only compare against constants, so beyond a cutoff
# extra copies of a profile change nothing. Searching from a compressed
# snapshot with at most `cutoff` people per profile therefore finds the same
# violations and plans, up to renaming people.

def _max_count(f: Formula) -> int:
    match f:
        case Count(kind, k, _, body):
            return max(k + (kind == "atmost"), _max_count(body))
        case Quant(_, vars, body):
            return max(len(vars), _max_count(body))
        case Not(body):
            return _max_count(body)
        case And(parts) | Or(parts):
            return max((_max_count(p) for p in parts), default=0)
    return 0


def cutoff(prog: Program, depth: int) -> int:
    """People per profile to keep: enough to witness any count in the
    policy, plus everyone a depth-step plan can bind as a parameter."""
    formulas = [i.formula for i in prog.invariants] + [
        g for r in prog.rules + prog.events for g in r.requires]
    arity = max((len(r.params) for r in prog.rules + prog.events), default=0)
    return max((_max_count(f) for f in formulas), default=0) + arity * (depth + 1) + 1


def profile_of(st: State) -> dict[str, tuple[frozenset, frozenset]]:
    """Each person's access profile: their direct grants and memberships."""
    direct: dict[str, set] = {p: set() for p in st.persons}
    member: dict[str, set] = {p: set() for p in st.persons}
    for p, x in st.direct:
        direct[p].add(x)
    for p, x in st.member:
        member[p].add(x)
    for p, k, x in st.xdirect:
        member[p].add((k, x))  # exception holdings are part of the profile
    return {p: (frozenset(direct[p]), frozenset(member[p])) for p in st.persons}


def compress(st: State, keep: int) -> tuple[State, dict[str, int]]:
    # Only valid when every predicate is unary: with reporting lines, two
    # people with the same access can still be told apart by who they manage.
    if st.edges:
        return st, {p: 1 for p in st.persons}
    """Keep at most `keep` people per access profile. Returns the reduced
    state and, for each kept representative, how many people it stands for
    (counted only for the first representative of each profile)."""
    profiles: dict = {}
    for p, sig in profile_of(st).items():
        profiles.setdefault(sig, []).append(p)
    kept = [p for people in profiles.values() for p in people[:keep]]
    stands_for = {people[0]: len(people) for people in profiles.values()}
    keep_set = set(kept)
    return State(tuple(kept), frozenset(f for f in st.direct if f[0] in keep_set),
                 frozenset(f for f in st.member if f[0] in keep_set),
                 st.edges, st.role_grants,
                 frozenset(f for f in st.xdirect if f[0] in keep_set)), stands_for


def recovery(prog: Program, init: State, depth: int):
    """For every way an event can hit the snapshot, look for the shortest
    sequence of admin actions that restores every invariant. One extra
    person with no access ("new_hire") is available to be appointed.
    Yields (event, binding, broken invariants, plan or None, exhaustive)."""
    # People with the same access profile are interchangeable, so one
    # representative per profile covers every way an event can hit.
    reps, seen_sig = [], set()
    for p, sig in profile_of(init).items():
        if init.edges:  # reporting lines make people distinguishable
            reps.append(p)
        elif sig not in seen_sig:
            seen_sig.add(sig)
            reps.append(p)
    for ev in prog.events:
        for xs in itertools.product(reps, repeat=len(ev.params)):
            env = dict(zip(ev.params, xs))
            if not enabled(prog, init, ev, env):
                continue
            hit = apply(init, ev, env, prog)
            broken = violated(prog, hit)
            if not broken:
                continue
            gone = {env[e.var] for e in ev.effects if e.kind == "departs"}
            start = replace(hit, persons=tuple(p for p in hit.persons if p not in gone)
                            + ("new_hire",))
            from .symbolic import bounded_plan  # symbolic depends on concrete
            plan = bounded_plan(prog, start, depth)
            yield ev, env, broken, plan, True


@dataclass
class Trace:
    steps: list[tuple[Rule, dict[str, str], State]]  # rule, binding, resulting state
    broken: list[Invariant]


def shortest_violations(prog: Program, init: State, depth: int,
                        max_states: int = 200_000) -> tuple[dict[str, Trace], bool]:
    """BFS over admin actions from init. Returns, per invariant name, the
    shortest trace that breaks it, and whether the search was exhaustive."""
    found: dict[str, Trace] = {}
    seen = {init}
    frontier = deque([(init, [])])
    exhaustive = True
    targets = {inv.name for inv in prog.invariants} - {inv.name for inv in violated(prog, init)}
    while frontier and targets - found.keys():
        st, path = frontier.popleft()
        if len(path) == depth:
            continue
        for rule in prog.rules:
            for xs in itertools.product(st.persons, repeat=len(rule.params)):
                env = dict(zip(rule.params, xs))
                if not enabled(prog, st, rule, env):
                    continue
                nxt = apply(st, rule, env, prog)
                if nxt in seen:
                    continue
                seen.add(nxt)
                step = path + [(rule, env, nxt)]
                broken = [inv for inv in violated(prog, nxt) if inv.name in targets]
                for inv in broken:
                    found.setdefault(inv.name, Trace(step, broken))
                # Nothing but the guards stops an administrator, so keep
                # exploring through states that already break some invariant.
                if len(seen) >= max_states:
                    exhaustive = False
                    continue
                frontier.append((nxt, step))
    return found, exhaustive

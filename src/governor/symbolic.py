"""Z3 encoding: per-admin-rule inductive preservation checks.

For rule r and invariant I we ask Z3 whether

    Inv(pre) /\\ Guard_r(pre, params) /\\ post = Effect_r(pre, params) /\\ not I(post)

is satisfiable over an uninterpreted sort Person. Unsat means r preserves I
from *every* state satisfying the invariants, hence along every sequence of
admin actions. Sat yields a counterexample to induction (CTI), which is
extracted into a concrete State and re-checked by the concrete evaluator.
"""

from __future__ import annotations

import itertools
from collections import defaultdict
from dataclasses import dataclass, replace
from typing import Callable

import z3

from .concrete import State, apply, current_grants, enabled, holds, minimize_cti, violated
from .model import Program, _quantifier, footprint, free_vars, writes
from .syntax import (
    Above, And, Const, Count, Eq, Formula, Has, HasAll, In, Invariant, Manages, Not, Or, Quant,
    Rule, ROLE_EDITS, XHas, expand_above,
)


def at_level(inv: Invariant, level: int | None) -> Formula:
    """inv as it must hold once the organization has used up all but `level`
    of a duty's resilience (None: full strength). Non-duty invariants never
    weaken."""
    f = inv.formula
    if level is None or inv.slack == 0 or not (isinstance(f, Count) and f.kind == "atleast"):
        return f
    return Count("atleast", f.k - (inv.slack - min(level, inv.slack)), f.var, f.body)


def degraded(inv: Invariant) -> Formula:
    """What an unrefusable event must still leave intact: a duty with
    resilience s may lose one capable person (the bound drops by one);
    every other invariant must hold as written."""
    f = inv.formula
    if inv.slack > 0 and isinstance(f, Count) and f.kind == "atleast":
        return Count("atleast", f.k - 1, f.var, f.body)
    return f

Pred = Callable[[z3.ExprRef], z3.BoolRef]


@dataclass
class SymState:
    direct: dict  # Perm -> Pred
    member: dict  # role -> Pred
    manages: Callable | None = None  # (manager, report) -> BoolRef
    rgrant: dict | None = None       # editable (role, perm) -> BoolRef
    xdirect: dict | None = None      # (exception kind, perm) -> Pred


@dataclass
class Result:
    rule: Rule
    invariant: Invariant
    status: str                # "preserved" | "cti" | "unknown"
    how: str = "full"          # "frame" | "sliced" | "full": what decided it
    cti: State | None = None
    binding: dict[str, str] | None = None


class Encoder:
    """With `finite=(sort, elements)` people are a known finite set and
    quantifiers and counts are expanded over it (used for bounded search
    from a snapshot); otherwise Person is uninterpreted (used for proofs)."""

    def __init__(self, prog: Program, timeout_ms: int = 10_000, finite=None):
        self.prog = prog
        self.timeout_ms = timeout_ms
        self.Person, self.elements = finite if finite else (z3.DeclareSort("Person"), None)
        self._fresh = itertools.count()
        self._fp_cache: dict[int, tuple] = {}
        self._term_cache: dict[tuple, tuple] = {}
        self._wr_cache: dict[int, tuple] = {}
        self.d_funcs = {p: z3.Function(f"direct_{p[0]}_{p[1]}", self.Person, z3.BoolSort())
                        for p in prog.perms}
        self.m_funcs = {r: z3.Function(f"member_{r}", self.Person, z3.BoolSort())
                        for r in prog.roles}
        self.rel_func = z3.Function("manages", self.Person, self.Person, z3.BoolSort())
        self.x_funcs = {(k, p): z3.Function(f"exc_{k}_{p[0]}_{p[1]}", self.Person, z3.BoolSort())
                        for k in prog.exceptions for p in prog.perms}
        self.g_consts = {pair: z3.Bool(f"grant_{pair[0]}_{pair[1][0]}_{pair[1][1]}")
                         for pair in prog.editable}
        self.pre = SymState({p: f for p, f in self.d_funcs.items()},
                            {r: f for r, f in self.m_funcs.items()}, self.rel_func,
                            dict(self.g_consts), dict(self.x_funcs))

    # --- formulas ---------------------------------------------------------

    def var(self, name: str) -> z3.ExprRef:
        return z3.Const(f"{name}!{next(self._fresh)}", self.Person)

    def has(self, st: SymState, x, perm) -> z3.BoolRef:
        dynamic = [z3.And(st.rgrant[(r0, perm)], z3.Or(*[st.member[r](x) for r in self.prog.seniors[r0]]))
                   for r0 in self.prog.dynamic_granting.get(perm, ())]
        return z3.Or(st.direct[perm](x), *[st.member[r](x) for r in self.prog.roles_granting[perm]],
                     *dynamic)

    def formula(self, f: Formula, st: SymState, env: dict) -> z3.BoolRef:
        match f:
            case Has(v, perm):
                return self.has(st, env[v], perm)
            case HasAll(v, s):
                return z3.And(*[self.has(st, env[v], p) for p in self.prog.levels_of(s)])
            case In(v, role):
                return z3.Or(*[st.member[r](env[v]) for r in self.prog.seniors[role]])
            case Eq(a, b):
                return env[a] == env[b]
            case Manages(a, b):
                return st.manages(env[a], env[b])
            case XHas(v, perm, kind):
                return st.xdirect[(kind, perm)](env[v])
            case Above(a, b, depth) if self.elements is not None:
                # finite people: level-by-level reachability, no nested quantifiers
                frontier = {e: st.manages(e, env[b]) for e in self.elements}
                hits = [z3.Or(*[z3.And(env[a] == e, v) for e, v in frontier.items()])]
                for _ in range(depth - 1):
                    frontier = {e: z3.Or(*[z3.And(st.manages(e, m), v)
                                           for m, v in frontier.items()])
                                for e in self.elements}
                    hits.append(z3.Or(*[z3.And(env[a] == e, v) for e, v in frontier.items()]))
                return z3.Or(*hits)
            case Above(a, b, depth):
                return self.formula(expand_above(a, b, depth), st, env)
            case Const(value):
                return z3.BoolVal(value)
            case Not(body):
                return z3.Not(self.formula(body, st, env))
            case And(parts):
                return z3.And(*[self.formula(p, st, env) for p in parts])
            case Or(parts):
                return z3.Or(*[self.formula(p, st, env) for p in parts])
            case Quant(kind, vars, body) if self.elements is not None:
                hits = [self.formula(body, st, env | dict(zip(vars, xs)))
                        for xs in itertools.product(self.elements, repeat=len(vars))]
                if kind == "forall":
                    return z3.And(*hits)
                return z3.Or(*hits) if kind == "exists" else z3.Not(z3.Or(*hits))
            case Count(kind, k, var, body) if self.elements is not None:
                terms = [(self.formula(body, st, env | {var: e}), 1) for e in self.elements]
                return z3.PbGe(terms, k) if kind == "atleast" else z3.PbLe(terms, k)
            case Quant(kind, vars, body):
                xs = [self.var(v) for v in vars]
                inner = self.formula(body, st, env | dict(zip(vars, xs)))
                if kind == "forall":
                    return z3.ForAll(xs, inner)
                ex = z3.Exists(xs, inner)
                return ex if kind == "exists" else z3.Not(ex)
            case Count("atleast", k, var, body):
                if k == 0:
                    return z3.BoolVal(True)
                xs = [self.var(var) for _ in range(k)]
                parts = [self.formula(body, st, env | {var: x}) for x in xs]
                return z3.Exists(xs, z3.And(z3.Distinct(*xs) if k > 1 else z3.BoolVal(True), *parts))
            case Count("atmost", k, var, body):
                xs = [self.var(var) for _ in range(k + 1)]
                parts = [self.formula(body, st, env | {var: x}) for x in xs]
                distinct = z3.Distinct(*xs) if k > 0 else z3.BoolVal(True)
                return z3.ForAll(xs, z3.Implies(distinct, z3.Not(z3.And(*parts))))
        raise TypeError(f)

    def invariants(self, st: SymState, only: list[Invariant] | None = None,
                   level: int | None = None) -> z3.BoolRef:
        invs = self.prog.invariants if only is None else only
        if level is None:  # implied conditions are only proved at full strength
            invs = [i for i in invs if i.name not in self.prog.implied]
        return z3.And(*[self._inv_term(i, st, level) for i in invs])

    def _inv_term(self, inv: Invariant, st: SymState, level: int | None) -> z3.BoolRef:
        """An invariant's Z3 term; cached for the pre-state, which never changes."""
        if st is not self.pre:
            return self.formula(at_level(inv, level), st, {})
        key = (id(inv), level)
        if key not in self._term_cache:
            self._term_cache[key] = (inv, self.formula(at_level(inv, level), st, {}))
        return self._term_cache[key][1]

    # --- transitions ------------------------------------------------------

    def post(self, rule: Rule, env: dict, base: SymState | None = None) -> SymState:
        """The post-state as predicate macros over the pre-state functions,
        so transitions add no quantifiers."""
        base = base or self.pre
        direct, member, manages = dict(base.direct), dict(base.member), base.manages
        rgrant = dict(base.rgrant or {})
        xdirect = dict(base.xdirect or {})
        for e in rule.effects:
            if e.kind in ROLE_EDITS:
                rgrant[e.target] = z3.BoolVal(e.kind == "role_adds")
                continue
            t = env[e.var]
            if e.kind == "xgains":
                old = xdirect[(e.exc, e.target)]
                xdirect[(e.exc, e.target)] = lambda x, old=old, t=t: z3.Or(old(x), x == t)
                continue
            if e.kind == "xends":
                for key in [k for k in xdirect if k[0] == e.exc]:
                    xdirect[key] = lambda x, old=xdirect[key], t=t: z3.And(old(x), x != t)
                continue
            if e.kind == "departs":  # the person keeps nothing; their reports lose a manager
                for table in (direct, member, xdirect):
                    for key, old in list(table.items()):
                        table[key] = lambda x, old=old, t=t: z3.And(old(x), x != t)
                manages = lambda x, y, old=manages, t=t: z3.And(old(x, y), x != t, y != t)  # noqa: E731
                continue
            if e.kind == "reports":  # t's only line manager becomes env[e.target]
                m = env[e.target]
                manages = lambda x, y, old=manages, t=t, m=m: z3.Or(  # noqa: E731
                    z3.And(old(x, y), y != t), z3.And(x == m, y == t))
                continue
            table = direct if e.kind in ("gains", "loses") else member
            old = table[e.target]
            if e.kind in ("gains", "joins"):
                table[e.target] = lambda x, old=old, t=t: z3.Or(old(x), x == t)
            else:
                table[e.target] = lambda x, old=old, t=t: z3.And(old(x), x != t)
        return SymState(direct, member, manages, rgrant, xdirect)

    # --- queries ----------------------------------------------------------

    def _footprint(self, f: Formula) -> frozenset:
        key = id(f)
        if key not in self._fp_cache:
            self._fp_cache[key] = (f, footprint(self.prog, f))  # keep f alive: ids are reused
        return self._fp_cache[key][1]

    def _writes(self, rule: Rule) -> frozenset:
        key = id(rule)
        if key not in self._wr_cache:
            self._wr_cache[key] = (rule, writes(self.prog, rule))
        return self._wr_cache[key][1]

    def solver(self) -> z3.Solver:
        s = z3.Solver()
        s.set("timeout", self.timeout_ms)
        return s

    def invariants_satisfiable(self) -> tuple[str, list[str]]:
        """Whether some state satisfies every invariant; if not, a minimal
        set of invariants that already contradict each other."""
        s = self.solver()
        s.set("core.minimize", True)
        tags = {}
        for i, inv in enumerate(self.prog.invariants):
            tag = z3.Bool(f"inv!{i}")
            tags[str(tag)] = inv.name
            s.assert_and_track(self.formula(inv.formula, self.pre, {}), tag)
        answer = s.check()
        core = [tags[str(t)] for t in s.unsat_core()] if answer == z3.unsat else []
        if answer == z3.unknown and self.elements is None:
            return self._satisfiable_finite()
        return str(answer), core

    def _satisfiable_finite(self, bound: int = 8) -> tuple[str, list[str]]:
        """Counting invariants (lower bounds from duties against a headcount
        cap) can defeat Z3 on an uninterpreted sort. Look for a model with
        1, 2, ... people: one found is a model. When an invariant caps the
        number of people (`at most N p. true`), no model has more than N, so
        unsat for every size up to N is unsat."""
        caps = [(i.formula.k, i.name) for i in self.prog.invariants
                if isinstance(i.formula, Count) and i.formula.kind == "atmost"
                and i.formula.body == Const(True)]
        cap, cap_name = min(caps) if caps else (None, None)
        core: list[str] = []
        for n in range(1, (cap if cap is not None else bound) + 1):
            sort, elems = z3.EnumSort(f"U{next(_search_ids)}", [f"u{i}" for i in range(n)])
            enc = Encoder(self.prog, self.timeout_ms, finite=(sort, elems))
            s = enc.solver()
            s.set("core.minimize", True)
            tags = {}
            for i, inv in enumerate(self.prog.invariants):
                tag = z3.Bool(f"inv!{i}")
                tags[str(tag)] = inv.name
                s.assert_and_track(enc.formula(inv.formula, enc.pre, {}), tag)
            answer = s.check()
            if answer == z3.sat:
                return "sat", []
            if answer == z3.unknown:
                return "unknown", []
            core = [tags[str(t)] for t in s.unsat_core()]
        # The sizes tried stand in for the cap: it belongs in the core.
        return ("unsat", core + [cap_name] * (cap_name not in core)) if cap is not None \
            else ("unknown", [])

    def _self_changes(self, rule: Rule) -> list[tuple[str, str]]:
        """Pairs (q, s): in some valid state, the rule can fire with the acting
        parameter q equal to the person s it grants something to. Removing
        access from oneself is harmless and not reported."""
        adds = {e.var for e in rule.effects
                if e.kind in ("gains", "joins", "moves", "reports", "xgains")}
        found = []
        for s_var in adds:
            for q in rule.params:
                if q == s_var or q in {e.target for e in rule.effects if e.kind == "reports"}:
                    continue
                if self._enabled_somewhere(rule, lambda env: env[q] == env[s_var]) == "sat":
                    found.append((q, s_var))
        return found

    def _rule_can_fire(self, rule: Rule) -> str:
        return self._enabled_somewhere(rule)

    def _enabled_somewhere(self, rule: Rule, extra=None) -> str:
        """Is there a valid state where the rule's guard holds (and `extra`)?
        First assume only the invariants sharing atoms with the guard: unsat
        there is unsat overall, and a model whose state (completed by
        `_complete`) satisfies every invariant and the guard concretely is a
        witness. Otherwise ask again with all invariants."""
        prog = self.prog
        touched = frozenset().union(*(self._footprint(g) for g in rule.requires))
        sliced = [j for j in prog.invariants if self._footprint(j.formula) & touched]
        attempts = [sliced] if len(sliced) < len(prog.invariants) else []
        for assumed in attempts + [None]:
            env = {p: self.var(p) for p in rule.params}
            s = self.solver()
            s.add(self.invariants(self.pre, assumed))
            s.add(*[self.formula(g, self.pre, env) for g in rule.requires])
            if extra is not None:
                s.add(extra(env))
            answer = s.check()
            if answer == z3.unsat or assumed is None:
                return str(answer)
            if answer == z3.sat:
                read = touched.union(*(self._footprint(j.formula) for j in sliced))
                st, binding = self._extract(s.model(), rule, env, read)
                for cand in (st, self._complete(st, read)):
                    if (cand is not None and enabled(prog, cand, rule, binding)
                            and all(holds(prog, cand, i.formula, {}) for i in prog.invariants)):
                        return "sat"
        return str(answer)

    def _valid_state(self) -> State | None:
        """Some concrete state satisfying every invariant (computed once)."""
        if not hasattr(self, "_valid"):
            self._valid = None
            s = self.solver()
            s.add(self.invariants(self.pre))
            if s.check() == z3.sat:
                st, _ = self._extract(s.model(), None, {})
                if not violated(self.prog, st):
                    self._valid = self._shrink(st)
        return self._valid

    def _shrink(self, st: State) -> State:
        """Drop people, then memberships, while every invariant still holds:
        Z3's model fills in arbitrary facts, and completed states are
        checked concretely many times."""
        prog = self.prog

        def without(st, gone):
            return State(tuple(x for x in st.persons if x not in gone),
                         frozenset(f for f in st.direct if f[0] not in gone),
                         frozenset(f for f in st.member if f[0] not in gone))

        def drop_people(st):
            # In halving batches, then one by one.
            size = max(1, len(st.persons) // 2)
            while True:
                people = list(st.persons)
                for i in range(0, len(people), size):
                    cand = without(st, set(people[i:i + size]))
                    if cand.persons and not violated(prog, cand):
                        st = cand
                if size == 1:
                    return st
                size //= 2

        st = drop_people(st)
        # Removing facts from a valid state can only break invariants that
        # read them; check just those, removing in halving batches.
        def ok(cand, facts, tag):
            atoms = {(tag, f[1]) for f in facts}
            return all(holds(prog, cand, i.formula, {}) for i in prog.invariants
                       if self._footprint(i.formula) & atoms)

        for kind, tag in (("direct", "d"), ("member", "m")):
            facts = sorted(getattr(st, kind), key=str)
            size = max(1, len(facts) // 2)
            while facts:
                kept = []
                for i in range(0, len(facts), size):
                    chunk = set(facts[i:i + size])
                    cand = replace(st, **{kind: getattr(st, kind) - chunk})
                    if ok(cand, chunk, tag):
                        st = cand
                    else:
                        kept += facts[i:i + size]
                facts = kept
                if size == 1:
                    break
                size = max(1, size // 2)
        return st

    def _complete(self, st: State, read: frozenset) -> State | None:
        """Add a valid state's people to `st`, keeping st's facts on the atoms
        a sliced query read and the valid state's facts on all others. Used
        only as a candidate: callers re-check everything concretely."""
        prog = self.prog
        base = self._valid_state()
        if base is None or prog.relations or self.g_consts or self.x_funcs:
            return None
        ren = {p: f"w{i + 1}·{p}" for i, p in enumerate(base.persons)}
        direct = {(p, x) for p, x in st.direct if ("d", x) in read} | {
            (ren[p], x) for p, x in base.direct if ("d", x) not in read}
        member = {(p, r) for p, r in st.member if ("m", r) in read} | {
            (ren[p], r) for p, r in base.member if ("m", r) not in read}
        return State(st.persons + tuple(ren[p] for p in base.persons),
                     frozenset(direct), frozenset(member))

    # --- symmetry: interchangeable units ---------------------------------
    #
    # When prog.symmetric is set, permuting sibling units maps the program to
    # itself, so a check about some units has the outcome of the same check
    # about any other units in the same pattern. Each orbit is solved once,
    # for a representative; counterexamples are renamed and re-checked
    # concretely, so a reported one is always genuine.

    def _orbit(self, units: tuple[str, ...]):
        """The canonical pattern of a sequence of units, the representative
        sequence, and the permutation taking the representative to `units`."""
        sym = self.prog.symmetric
        first: dict[tuple, list[str]] = {}
        pattern, rep = [], []
        for u in units:
            g = sym.get(u)
            if g is None:
                pattern.append(("=", u))
                rep.append(u)
                continue
            seen = first.setdefault(g, [])
            if u not in seen:
                seen.append(u)
            i = seen.index(u)
            pattern.append((g, i))
            rep.append(g[i])
        perm: dict[str, str] = {}
        for g, actual in first.items():
            src = list(g[:len(actual)])
            perm.update(zip(src, actual))
            # complete to a permutation of the whole sibling group
            perm.update(zip([x for x in g if x not in src], [x for x in g if x not in actual]))
        return tuple(pattern), tuple(rep), perm

    def _index(self):
        if not hasattr(self, "_rules_by"):
            self._rules_by = {(r.name.split("[")[0], r.kind, r.units): r
                              for r in self.prog.rules + self.prog.events}
            self._invs_by = {(i.group or i.name, i.units): i for i in self.prog.invariants}
            self._orbit_cache: dict = {}
        return self._rules_by, self._invs_by

    def _rename(self, st: State, perm: dict[str, str]) -> State:
        def name(x: str) -> str:
            if x.startswith("@"):
                return "@" + perm.get(x[1:], x[1:])
            base, sep, u = x.rpartition("@")
            return f"{base}@{perm.get(u, u)}" if sep else x
        return State(st.persons,
                     frozenset((p, (sv, name(l))) for p, (sv, l) in st.direct),
                     frozenset((p, name(r)) for p, r in st.member),
                     st.edges, st.role_grants,
                     frozenset((p, k, (sv, name(l))) for p, k, (sv, l) in st.xdirect))

    def rule_can_fire(self, rule: Rule) -> str:
        return self._per_rule("fire", rule, self._rule_can_fire)

    def self_changes(self, rule: Rule) -> list[tuple[str, str]]:
        return self._per_rule("self", rule, self._self_changes)

    def _per_rule(self, what: str, rule: Rule, compute):
        if not self.prog.symmetric or not rule.units:
            return compute(rule)
        rules_by, _ = self._index()
        pattern, rep, _ = self._orbit(rule.units)
        key = (what, rule.name.split("[")[0], rule.kind, pattern)
        if key not in self._orbit_cache:
            rep_rule = rules_by.get((key[1], rule.kind, rep), rule)
            self._orbit_cache[key] = compute(rep_rule)
        return self._orbit_cache[key]

    def check(self, rule: Rule, inv: Invariant, target: Formula | None = None,
              level: int | None = None) -> Result:
        if not self.prog.symmetric or not (rule.units or inv.units):
            return self._check(rule, inv, target, level)
        # Callers derive the target from the invariant; name how, so the
        # representative's target can be derived the same way.
        if target is None:
            how = None
        elif target == degraded(inv):
            how = "degraded"
        elif target == inv.formula:
            how = "self"
        elif level is not None and level >= 1 and target == at_level(inv, level - 1):
            how = "below"
        else:
            return self._check(rule, inv, target, level)
        rules_by, invs_by = self._index()
        pattern, rep, perm = self._orbit(rule.units + inv.units)
        n = len(rule.units)
        base, group = rule.name.split("[")[0], inv.group or inv.name
        key = ("check", base, rule.kind, group, how, level, pattern)
        rep_rule = rules_by.get((base, rule.kind, rep[:n]))
        rep_inv = invs_by.get((group, rep[n:]))
        if rep_rule is None or rep_inv is None:
            return self._check(rule, inv, target, level)
        if key not in self._orbit_cache:
            rep_target = {None: None, "degraded": degraded(rep_inv), "self": rep_inv.formula,
                          "below": at_level(rep_inv, (level or 0) - 1)}[how]
            self._orbit_cache[key] = self._check(rep_rule, rep_inv, rep_target, level)
        r = self._orbit_cache[key]
        if rep_rule is rule and rep_inv is inv:
            return r
        if r.status != "cti":
            return Result(rule, inv, r.status, how=f"symmetry ({r.how})")
        cti = self._rename(r.cti, perm)
        goal = at_level(inv, level) if target is None else target
        prog = self.prog
        if (all(holds(prog, cti, at_level(i, level), {}) for i in prog.invariants)
                and enabled(prog, cti, rule, r.binding)
                and not holds(prog, apply(cti, rule, r.binding, prog), goal, {})):
            return Result(rule, inv, "cti", how="symmetry", cti=cti, binding=r.binding)
        return self._check(rule, inv, target, level)

    def _check(self, rule: Rule, inv: Invariant, target: Formula | None = None,
               level: int | None = None) -> Result:
        """Does `rule` preserve `inv`? With `target`, ask instead whether the
        post-state satisfies `target` (used for events, which only need to
        keep a duty within its resilience). With `level`, assume and prove
        every invariant at that degraded resilience level."""
        prog = self.prog
        goal = at_level(inv, level) if target is None else target
        # A redundant duty condition holds in any state satisfying the
        # universal invariants and the duty's single-step conditions, all of
        # which are checked themselves (not for degraded event targets).
        if (level is None and inv.name in prog.implied
                and (target is None or goal == inv.formula)):
            return Result(rule, inv, "preserved", how="implied")
        # Single-subject lemma: if every effect changes the same one person,
        # any count drops by at most one, so "at least k" in the pre-state
        # gives "at least k-1" afterwards. This is what resilience buys.
        assumed = at_level(inv, level)
        if (target is not None and isinstance(goal, Count) and isinstance(assumed, Count)
                and goal.kind == assumed.kind == "atleast" and goal.k <= assumed.k - 1
                and goal.body == assumed.body and free_vars(goal.body) <= {goal.var}
                and _atomic(goal.body) and len({e.var for e in rule.effects}) <= 1
                and not any(e.kind in ROLE_EDITS for e in rule.effects)
                and ("rel", "manages") not in footprint(prog, goal.body)):
            return Result(rule, inv, "preserved", how="single-subject")
        # Frame rule: the post-state agrees with the pre-state on everything
        # inv reads, and inv is assumed in the pre-state.
        written = self._writes(rule)
        if not written & self._footprint(inv.formula):
            return Result(rule, inv, "preserved", how="frame")
        # Slice: first assume only invariants that share atoms with this
        # check. Dropping assumptions is sound; a model of the sliced query is
        # a real CTI only if its pre-state satisfies every invariant, which
        # the concrete semantics checks; otherwise retry with all of them.
        touched = written | self._footprint(goal).union(
            *(self._footprint(g) for g in rule.requires))
        sliced = [j for j in prog.invariants
                  if j is inv or self._footprint(j.formula) & touched]
        attempts = [(sliced, "sliced")] if len(sliced) < len(prog.invariants) else []
        attempts.append((None, "full"))
        found = None
        for assumed, how in attempts:
            env = {p: self.var(p) for p in rule.params}
            s = self.solver()
            s.add(self.invariants(self.pre, assumed, level))
            s.add(*[self.formula(g, self.pre, env) for g in rule.requires])
            s.add(z3.Not(self.formula(goal, self.post(rule, env), {})))
            answer = s.check()
            if answer == z3.unsat:
                return Result(rule, inv, "preserved", how=how)
            if answer == z3.sat and assumed is not None:
                read = touched.union(*(self._footprint(j.formula) for j in assumed))
                st, binding = self._extract(s.model(), rule, env, read)
                for cand in (st, self._complete(st, read)):
                    if (cand is not None
                            and all(holds(prog, cand, at_level(i, level), {})
                                    for i in prog.invariants)
                            and enabled(prog, cand, rule, binding)
                            and not holds(prog, apply(cand, rule, binding, prog), goal, {})):
                        found = cand, binding
                        break
                if found:
                    break
        if found is None and answer == z3.unknown:
            return Result(rule, inv, "unknown")
        st, binding = found or self._extract(s.model(), rule, env)
        # Differential check: the concrete semantics must agree with Z3.
        assert all(holds(prog, st, at_level(i, level), {}) for i in prog.invariants), \
            "symbolic/concrete disagreement (pre-state)"
        assert enabled(prog, st, rule, binding), "symbolic/concrete disagreement (guard)"
        assert not holds(prog, apply(st, rule, binding, prog), goal, {}), \
            "symbolic/concrete disagreement (post-state)"
        cti = st if level is not None else minimize_cti(prog, st, rule, binding, goal)
        return Result(rule, inv, "cti", cti=cti, binding=binding)

    def _extract(self, m: z3.ModelRef, rule: Rule, env: dict,
                 atoms: frozenset | None = None) -> tuple[State, dict[str, str]]:
        universe = list(m.get_universe(self.Person) or [])
        values = {p: m.eval(c, model_completion=True) for p, c in env.items()}
        for v in values.values():
            if not any(v.eq(u) for u in universe):
                universe.append(v)
        names = []
        for i, u in enumerate(universe):
            bound = [p for p, v in values.items() if v.eq(u)]
            names.append("/".join(bound) if bound else f"u{i + 1}")
        binding = {p: names[next(i for i, u in enumerate(universe) if v.eq(u))]
                   for p, v in values.items()}

        def true(expr) -> bool:
            return z3.is_true(m.eval(expr, model_completion=True))

        # With `atoms`, read only those: the rest is left false (callers
        # complete the state and check it concretely).
        d_funcs = {p: f for p, f in self.d_funcs.items() if atoms is None or ("d", p) in atoms}
        m_funcs = {r: f for r, f in self.m_funcs.items() if atoms is None or ("m", r) in atoms}
        direct = frozenset((names[i], p) for i, u in enumerate(universe)
                           for p, f in d_funcs.items() if true(f(u)))
        member = frozenset((names[i], r) for i, u in enumerate(universe)
                           for r, f in m_funcs.items() if true(f(u)))
        edges = frozenset((names[i], names[j]) for i, u in enumerate(universe)
                          for j, v in enumerate(universe) if true(self.rel_func(u, v)))
        grants = frozenset(pair for pair, c in self.g_consts.items() if true(c))
        xdirect = frozenset((names[i], k, p) for i, u in enumerate(universe)
                            for (k, p), f in self.x_funcs.items() if true(f(u)))
        return State(tuple(names), direct, member, edges, grants, xdirect), binding


def _atomic(f: Formula) -> bool:
    match f:
        case Quant() | Count():
            return False
        case Not(body):
            return _atomic(body)
        case And(parts) | Or(parts):
            return all(_atomic(p) for p in parts)
    return True


def prune_implied(prog: Program, timeout_ms: int = 10_000) -> dict[str, str]:
    """Drop duty (Hall) conditions that the SoD invariants already imply.

    For a `distinct` duty, the condition on a step set T (at least |T|+s
    people can do some step in T) follows from the single-step conditions
    (each step has 1+s capable people) whenever T contains a set D of steps
    whose holders are provably disjoint and |D|*(1+s) >= |T|+s. Disjointness
    of two steps is proved once, from the universal invariants alone.
    """
    enc = Encoder(prog, timeout_ms)
    universal = [i for i in prog.invariants if _quantifier(i.formula, True) == "A"]
    cache: dict = {}

    def disjoint(a: Formula, b: Formula) -> bool:
        if a == b:
            return False
        if (a, b) not in cache:
            s = enc.solver()
            s.add(enc.invariants(enc.pre, universal))
            x = enc.var("x")
            s.add(enc.formula(a, enc.pre, {"p": x}), enc.formula(b, enc.pre, {"p": x}))
            cache[(a, b)] = cache[(b, a)] = s.check() == z3.unsat
        return cache[(a, b)]

    implied = {}
    for inv in prog.invariants:
        f = inv.formula
        if not (inv.origin and inv.n_steps > 1 and isinstance(f, Count)
                and isinstance(f.body, Or) and len(f.body.parts) == inv.n_steps):
            continue
        atoms = f.body.parts
        best = max(len(c) for size in range(1, len(atoms) + 1)
                   for c in itertools.combinations(atoms, size)
                   if all(disjoint(a, b) for a, b in itertools.combinations(c, 2)))
        if best * (1 + inv.slack) >= f.k:
            implied[inv.name] = f"{best} of its steps have provably disjoint holders"
    prog.implied = implied
    return implied


_search_ids = itertools.count()


def bounded_plan(prog: Program, st: State, depth: int, timeout_ms: int = 30_000):
    """Shortest sequence (up to `depth`) of admin actions from the concrete
    state `st` after which every invariant holds. The solver picks the rules
    and their parameters. Returns a list of (rule, binding), [] when st is
    already valid, or None when no plan exists within depth (or the solver
    gave up)."""
    if not violated(prog, st):
        return []
    plan = _bounded_search(prog, st, depth, timeout_ms, None)
    if plan:
        cur = _replay(prog, st, plan)
        assert not violated(prog, cur), "symbolic/concrete disagreement (plan result)"
    return plan


def bounded_attack(prog: Program, st: State, depth: int, inv: Invariant,
                   timeout_ms: int = 30_000, last: Rule | None = None):
    """Shortest sequence (up to `depth`) of admin actions from `st` that
    breaks `inv`, or None. Only worth running for invariants whose inductive
    check failed: an inductive invariant cannot be broken from a valid state.
    With `last`, the final step must be that rule (to confirm one CTI)."""
    plan = _bounded_search(prog, st, depth, timeout_ms, inv, last)
    if plan:
        cur = _replay(prog, st, plan)
        assert not holds(prog, cur, inv.formula, {}), "symbolic/concrete disagreement (attack)"
    return plan


def _replay(prog, st, plan):
    cur = st
    for rule, env in plan:
        assert enabled(prog, cur, rule, env), "symbolic/concrete disagreement (plan)"
        cur = apply(cur, rule, env, prog)
    return cur


def _bounded_search(prog: Program, st: State, depth: int, timeout_ms: int,
                    breaks: Invariant | None, last: Rule | None = None):
    names = list(st.persons)
    Person, elems = z3.EnumSort(f"P{next(_search_ids)}", names)
    enc = Encoder(prog, timeout_ms, finite=(Person, elems))
    elem = dict(zip(names, elems))

    def fixed(true_for: set[str]) -> Pred:
        return lambda x: z3.Or(*[x == elem[n] for n in true_for]) if true_for else z3.BoolVal(False)

    def fixed_rel(pairs):
        return lambda x, y: z3.Or(*[z3.And(x == elem[a], y == elem[b]) for a, b in pairs]) \
            if pairs else z3.BoolVal(False)

    granted = current_grants(prog, st)
    s0 = SymState({p: fixed({n for n, q in st.direct if q == p}) for p in prog.perms},
                  {r: fixed({n for n, q in st.member if q == r}) for r in prog.roles},
                  fixed_rel(st.edges), {pair: z3.BoolVal(pair in granted) for pair in prog.editable},
                  {(k, p): fixed({n for n, kk, q in st.xdirect if kk == k and q == p})
                   for k in prog.exceptions for p in prog.perms})
    rules = _cone(prog, breaks, last)
    arity = max((len(r.params) for r in rules), default=0)
    # For each atom, the (indices of the) rules that write it. An atom no rule
    # writes keeps its predicate; the others choose by rule over their writers
    # only, defaulting to the old value.
    wr = [writes(prog, r) for r in rules]
    writers = defaultdict(list)
    for j, w in enumerate(wr):
        for atom in w:
            writers[atom].append(j)
    for k in range(1, depth + 1):
        s = enc.solver()
        state, steps = s0, []
        for i in range(k):
            c = z3.Int(f"rule_{i}")
            xs = [z3.Const(f"arg_{i}_{j}", Person) for j in range(arity)]
            envs = [dict(zip(r.params, xs)) for r in rules]
            s.add(z3.Or(*[z3.And(c == j, *[enc.formula(g, state, envs[j]) for g in r.requires])
                          for j, r in enumerate(rules)]))
            posts = [enc.post(r, envs[j], state) for j, r in enumerate(rules)]
            # Fresh predicates per step, pinned element by element: linear size.
            nxt = SymState({}, {}, rgrant={}, xdirect={})
            for pair in prog.editable:
                ws = writers[("g", pair)]
                if not ws:
                    nxt.rgrant[pair] = state.rgrant[pair]
                    continue
                g = z3.Bool(f"grant_{i}_{pair}")
                value = state.rgrant[pair]
                for j in reversed(ws):
                    value = z3.If(c == j, posts[j].rgrant[pair], value)
                s.add(g == value)
                nxt.rgrant[pair] = g
            if prog.relations and writers[("rel", "manages")]:
                rel = z3.Function(f"manages_{i}", Person, Person, z3.BoolSort())
                for a in elems:
                    for b in elems:
                        value = state.manages(a, b)
                        for j in reversed(writers[("rel", "manages")]):
                            value = z3.If(c == j, posts[j].manages(a, b), value)
                        s.add(rel(a, b) == value)
                nxt.manages = rel
            else:
                nxt.manages = state.manages
            x_keys = [(k, p) for k in prog.exceptions for p in prog.perms]
            for table, tag, key_set in (("direct", "d", prog.perms),
                                        ("member", "m", list(prog.roles)),
                                        ("xdirect", "x", x_keys)):
                for key in key_set:
                    ws = writers[(tag, key)]
                    old_pred = getattr(state, table)[key]
                    if not ws:
                        getattr(nxt, table)[key] = old_pred
                        continue
                    f = z3.Function(f"{table}_{i}_{key}", Person, z3.BoolSort())
                    for e in elems:
                        value = old_pred(e)
                        for j in reversed(ws):
                            value = z3.If(c == j, getattr(posts[j], table)[key](e), value)
                        s.add(f(e) == value)
                    getattr(nxt, table)[key] = f
            steps.append((c, xs))
            state = nxt
        if last is not None:
            s.add(steps[-1][0] == rules.index(last))
        if breaks is None:
            s.add(enc.invariants(state))
        else:
            s.add(z3.Not(enc.formula(breaks.formula, state, {})))
        answer = s.check()
        if answer == z3.unknown:
            return None
        if answer == z3.sat:
            m = s.model()
            plan = []
            for c, xs in steps:
                rule = rules[m.eval(c).as_long()]
                vals = [str(m.eval(x, model_completion=True)) for x in xs]
                plan.append((rule, dict(zip(rule.params, vals))))
            return plan
    return None


def _cone(prog: Program, breaks: Invariant | None, last: Rule | None) -> list[Rule]:
    """The rules that can influence `breaks` (or any invariant): those writing
    an atom it reads, closed under the atoms their guards read. A rule outside
    writes only atoms outside, so dropping it changes neither which cone rules
    are enabled nor the cone atoms' values: plans project onto the cone, and
    cone plans are plans."""
    invs = prog.invariants if breaks is None else [breaks]
    cone = set().union(*(footprint(prog, i.formula) for i in invs))
    keep = {id(last)} if last is not None else set()
    if last is not None:
        cone |= set().union(*(footprint(prog, g) for g in last.requires))
    changed = True
    while changed:
        changed = False
        for r in prog.rules:
            if id(r) not in keep and writes(prog, r) & cone:
                keep.add(id(r))
                cone |= set().union(*(footprint(prog, g) for g in r.requires))
                changed = True
    return [r for r in prog.rules if id(r) in keep]


def check_all(prog: Program, timeout_ms: int = 10_000) -> list[Result]:
    enc = Encoder(prog, timeout_ms)
    return [enc.check(rule, inv) for rule in prog.rules for inv in prog.invariants]


def check_events(prog: Program, timeout_ms: int = 10_000) -> list[Result]:
    enc = Encoder(prog, timeout_ms)
    return [enc.check(ev, inv, degraded(inv)) for ev in prog.events for inv in prog.invariants]


def degraded_levels(prog: Program) -> list[int]:
    """The resilience levels below full strength that some duty can reach."""
    top = max((i.slack for i in prog.invariants), default=0)
    return list(range(top))


def check_events_degraded(prog: Program, timeout_ms: int = 10_000) -> list[tuple[int, Result]]:
    """Events starting from a degraded state (level j): SoD invariants must
    still hold as written, duty conditions may drop to level j-1; at level 0
    a further event is beyond the declared resilience, so duties are skipped."""
    enc = Encoder(prog, timeout_ms)
    out = []
    for lvl in degraded_levels(prog):
        for ev in prog.events:
            for inv in prog.invariants:
                if inv.slack == 0:
                    target = inv.formula
                elif lvl == 0:
                    continue
                else:
                    target = at_level(inv, lvl - 1)
                out.append((lvl, enc.check(ev, inv, target, level=lvl)))
    return out


def check_degraded(prog: Program, timeout_ms: int = 10_000) -> list[tuple[int, Result]]:
    """Admin rules must also preserve every invariant in degraded mode,
    i.e. after events have used up part of the duties' resilience. Together
    with the event checks this gives: while at most s events are pending
    recovery, every duty with `resilient s` stays feasible."""
    enc = Encoder(prog, timeout_ms)
    return [(lvl, enc.check(rule, inv, level=lvl)) for lvl in degraded_levels(prog)
            for rule in prog.rules for inv in prog.invariants]

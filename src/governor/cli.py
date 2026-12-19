"""governor check FILE [--snapshot JSON] [--depth N]"""

from __future__ import annotations

import argparse
import sys
import time
from pathlib import Path

from lark.exceptions import LarkError

from dataclasses import replace

from .syntax import Count

from .concrete import (
    apply, compress, cutoff, load_snapshot, profile_of, recovery, render_state, shortest_violations,
    violated, witness, witness_people,
)
from .model import (
    GovernorError, Program, footprint, fragment_report, load, self_conflicting_roles, writes,
)
from .symbolic import (
    Encoder, Result, at_level, bounded_attack, check_degraded, check_events_degraded, degraded,
    degraded_levels, prune_implied,
)

MARK = {"preserved": "✓", "cti": "✗", "unknown": "?"}


def _binding(env: dict[str, str]) -> str:
    return ", ".join(f"{k}={v}" for k, v in env.items())


def _restorable(prog: Program, inv) -> bool:
    """Could any admin rule, in principle, repair inv? A count needs a rule
    that grants something it counts (placing people in units alone does
    not); anything else needs a rule that touches what it reads."""
    reads = footprint(prog, inv.formula)
    if isinstance(inv.formula, Count) and inv.formula.kind == "atleast":
        capability = {a for a in reads if not (a[0] == "m" and str(a[1]).startswith("@"))}
        return any((("d" if e.kind == "gains" else "m"), e.target) in capability
                   for r in prog.rules for e in r.effects if e.kind in ("gains", "joins"))
    return any(writes(prog, r) & reads for r in prog.rules)


def _base(name: str) -> str:
    """The declared rule an instance came from: assign[B01] -> assign."""
    return name.split("[", 1)[0]


def _group(inv) -> str:
    return inv.group or inv.name


WORST = {"preserved": 0, "unknown": 1, "cti": 2}


def _matrix(w, rows, invariants, results):
    """One row per declared rule and one column per declared invariant; a
    cell shows the worst outcome over their unit instances."""
    cells: dict[tuple[str, str], str] = {}
    for x in results:
        key = (_base(x.rule.name), _group(x.invariant))
        if WORST[x.status] >= WORST[cells.get(key, "preserved")]:
            cells[key] = x.status
    names = list(dict.fromkeys(_base(r.name) for r in rows))
    cols = list(dict.fromkeys(_group(i) for i in invariants))
    name_w = max(len(n) for n in names)
    w("  " + " " * name_w + "  " + "  ".join(cols))
    for n in names:
        w("  " + n.ljust(name_w) + "  "
          + "  ".join(MARK[cells.get((n, c), "preserved")].center(len(c)) for c in cols))
    w()


def _first_per_group(results):
    """The first failure of each (declared rule, declared invariant) pair,
    with how many further instances failed the same way."""
    seen: dict[tuple[str, str, str], list] = {}
    for r in results:
        seen.setdefault((_base(r.rule.name), _group(r.invariant), r.status), []).append(r)
    return [(rs[0], len(rs) - 1) for rs in seen.values()]


def report(prog: Program, snapshot: str | None, depth: int, out=sys.stdout) -> int:
    """Run every check and print a report. Returns the number of problems."""
    w = lambda s="": print(s, file=out)  # noqa: E731
    problems = 0
    derived = [i for i in prog.invariants if i.origin]
    w(f"{len(prog.services)} service(s), {len(prog.roles)} role(s), "
      f"{len(prog.invariants) - len(derived)} invariant(s), {len(prog.rules)} admin rule(s)")
    duties = sorted({i.origin for i in derived})
    for d in duties:
        conds = [i for i in derived if i.origin == d]
        w(f"  duty {d} → " + "; ".join(
            f"{i.formula.k}+ can do {i.name[len(d):]}" for i in conds))
    w()

    # 1. decidable fragment
    frag = fragment_report(prog)
    w("Fragment")
    if frag:
        for line in frag:
            w(f"  ! {line}")
        if prog.relations:
            w("  ! with reporting lines the logic is no longer monadic: outside EPR these checks"
              " may be undecidable, and Z3 may return 'unknown'")
        else:
            w("  ! still decidable (every predicate is unary), but Z3 is only reliably complete"
              " in EPR: checks touching these may return 'unknown'")
    else:
        w("  ✓ all verification conditions are in EPR: Z3 decides every check below")
    w()

    # 2. sanity
    implied = prune_implied(prog)
    enc = Encoder(prog)
    w("Sanity")
    sat, core = enc.invariants_satisfiable()
    if sat == "sat":
        w("  ✓ invariants are jointly satisfiable")
    elif sat == "unknown":
        problems += 1
        w("  ? Z3 could not decide whether the invariants are jointly satisfiable;"
          " checks below may be vacuous")
    else:
        problems += 1
        w(f"  ✗ no state satisfies the invariants ({sat}); every check below is vacuous")
        if core:
            w("    these contradict each other: " + ", ".join(core))
    dead = [r.name for r in prog.rules if enc.rule_can_fire(r) != "sat"]
    for name in dead:
        problems += 1
        w(f"  ✗ rule {name} can never fire in a valid state")
    if prog.rules and not dead:
        w("  ✓ every admin rule can fire in some valid state")
    selfish: dict[tuple[str, str], list[str]] = {}
    for rule in prog.rules:
        for q, target in enc.self_changes(rule):
            problems += 1
            selfish.setdefault((q, target), []).append(rule.name)
    for (q, target), names in selfish.items():
        if len(names) == 1:
            w(f"  ✗ rule {names[0]} lets {q} grant something to themselves ({q} = {target})")
            continue
        bases = list(dict.fromkeys(_base(n) for n in names))
        shown = ", ".join(bases[:3]) + (f", … ({len(bases)} declared)" if len(bases) > 3 else "")
        w(f"  ✗ {len(names)} rules let {q} grant something to themselves ({q} = {target}): {shown}")
    lint = self_conflicting_roles(prog)
    for role, inv in lint:
        problems += 1
        w(f"  ✗ role {role} breaks {inv} on its own: nobody can ever hold it")
    if prog.roles and not lint:
        w("  ✓ no role violates an invariant by itself")
    if implied:
        w(f"  ✓ {len(implied)} duty condition(s) follow from the SoD invariants and need no"
          " separate proof: " + ", ".join(implied))
    w()

    # 3. inductive checks
    t0 = time.perf_counter()
    results = [enc.check(r, i) for r in prog.rules for i in prog.invariants]
    elapsed = time.perf_counter() - t0
    if not prog.rules:
        w("No admin rules: nothing can change the state.\n")
    else:
        w(f"Admin rules × invariants  (inductive, all states; {len(results)} checks in {elapsed:.2f}s)")
        _matrix(w, prog.rules, prog.invariants, results)

    failures = [r for r in results if r.status != "preserved"]
    traces, exhaustive, init, ev_results = {}, True, None, []
    if snapshot:
        full = load_snapshot(prog, snapshot)
        init, _ = compress(full, cutoff(prog, depth))
        # Only invariants whose inductive check failed can be broken from a
        # valid snapshot; search for those alone.
        if not violated(prog, init):
            for r in failures:
                if r.status == "cti":
                    plan = bounded_attack(prog, init, depth, r.invariant, last=r.rule)
                    if plan:
                        traces[(r.rule.name, r.invariant.name)] = plan

    problems += len(failures)
    for r, more in _first_per_group(failures):
        if r.status == "unknown":
            w(f"? {r.rule.name} / {r.invariant.name}: solver returned unknown"
              + (f" (and {more} more instance(s))" if more else "") + "\n")
            continue
        w(f"✗ {r.rule.name} can break {r.invariant.name}"
          + (f"  (and {more} more instance(s) of {_base(r.rule.name)} / {_group(r.invariant)})"
             if more else ""))
        after = apply(r.cti, r.rule, r.binding, prog)
        focus = set(r.binding.values()) | witness_people(prog, after, r.invariant)
        w("  from a state satisfying every invariant:")
        w(render_state(prog, r.cti, focus=focus))
        w(f"  {r.rule.name}({_binding(r.binding)}) gives:")
        w(render_state(prog, after, focus=focus))
        w(f"  {r.invariant.name}: {witness(prog, after, r.invariant)}")
        if init is not None:
            key = (r.rule.name, r.invariant.name)
            if key in traces:
                w(f"  → REAL: from the snapshot, {len(traces[key])} step(s) ending with"
                  f" {r.rule.name} break it, see below")
            else:
                w(f"  → not reachable from the snapshot within {depth} step(s) (all paths explored):"
                  " either latent (it needs a state the snapshot does not have yet)")
                w("    or the invariant is too weak to prove and needs a helper invariant")
        w()

    # 4. events: things that happen and cannot be refused
    if prog.events:
        ev_results = [enc.check(e, i, degraded(i)) for e in prog.events for i in prog.invariants]
        w("Events × invariants  (can something nobody can refuse break an invariant"
          " beyond its resilience?)")
        _matrix(w, prog.events, prog.invariants, ev_results)
        for r in ev_results:
            if r.status == "preserved":
                continue
            problems += 1
            if r.status == "unknown":
                w(f"? {r.rule.name} / {r.invariant.name}: solver returned unknown\n")
                continue
            goal = replace(r.invariant, formula=degraded(r.invariant))
            is_count = isinstance(r.invariant.formula, Count)
            kind = ("single point of failure" if r.invariant.slack == 0 else
                    "resilience too low") if is_count else "violation nobody chose"
            w(f"✗ {r.rule.name} can break {r.invariant.name} ({kind})")
            after = apply(r.cti, r.rule, r.binding, prog)
            focus = set(r.binding.values()) | witness_people(prog, after, goal)
            w("  from a state satisfying every invariant:")
            w(render_state(prog, r.cti, focus=focus))
            w(f"  {r.rule.name}({_binding(r.binding)}) gives:")
            w(render_state(prog, after, focus=focus))
            w(f"  {r.invariant.name}: {witness(prog, after, goal)}")
            if not is_count:
                w("  the event itself creates the violation, so a request-time check cannot"
                  " block it; tighten the invariant or the rules that set up this state")
            elif r.invariant.slack == 0:
                w("  no admin rule can prevent this; give the duty `resilient 1` or accept the risk")
            else:
                w("  the duty's resilience does not cover this event")
            w()

    # 5. degraded mode: admin rules after events used up some resilience
    if prog.events and prog.rules and degraded_levels(prog):
        full_fail = {(r.rule.name, r.invariant.name) for r in failures + ev_results
                     if r.status != "preserved"}
        extra = [(lvl, r) for lvl, r in check_degraded(prog) + check_events_degraded(prog)
                 if r.status != "preserved" and (r.rule.name, r.invariant.name) not in full_fail]
        n = len(degraded_levels(prog)) * len(prog.rules) * len(prog.invariants)
        w(f"Degraded mode  (admin rules after events used up resilience; {n} checks)")
        if not extra:
            w("  ✓ every admin rule that is safe at full strength stays safe after events")
        for lvl, r in extra:
            problems += 1
            goal = replace(r.invariant, formula=at_level(r.invariant, lvl - (r.rule.kind == "event")))
            after = apply(r.cti, r.rule, r.binding, prog)
            w(f"  ✗ {r.rule.name} can break {r.invariant.name} once only {lvl} absence(s) of"
              f" slack remain: {witness(prog, after, goal)}")
        w()

    # 6. snapshot
    if init is not None:
        n_profiles = len(set(profile_of(full).values()))
        w(f"Snapshot  ({len(full.persons)} people, {n_profiles} distinct access profiles; "
          f"searching over {len(init.persons)} representatives)")
        bad = violated(prog, full)
        if not bad:
            w("  ✓ satisfies every invariant")
        for inv in bad:
            problems += 1
            w(f"  ✗ {inv.name}: {witness(prog, full, inv)}")
        for (rule_name, name), plan in sorted(traces.items()):
            w(f"\n  Shortest admin sequence breaking {name} via {rule_name}:")
            final = init
            for i, (rule, env) in enumerate(plan, 1):
                w(f"    {i}. {rule.name}({_binding(env)})")
                final = apply(final, rule, env, prog)
            inv = next(i for i in prog.invariants if i.name == name)
            w(f"    {name}: {witness(prog, final, inv)}")
        w()
        if prog.events and bad:
            w("  Recovery after events: skipped, because the snapshot already violates invariants;"
              " fix those first")
            w()
        elif prog.events:
            hits = list(recovery(prog, init, depth))
            w(f"  Recovery after events  ({len(hits)} event instance(s) break an invariant;"
              " a fresh new_hire may be appointed)")
            for ev, env, broken, plan, exh in hits:
                names = ", ".join(i.name for i in broken)
                if plan is None:
                    problems += 1
                    stuck = [i.name for i in broken if not _restorable(prog, i)]
                    if stuck:
                        why = ("no admin rule grants what " + ", ".join(stuck)
                               + " needs: nobody is authorized to restore it")
                    else:
                        why = (f"no recovery within {depth} admin step(s)"
                               + ("" if exh else ", search truncated"))
                    w(f"    ✗ {ev.name}({_binding(env)}) breaks {names}: {why}")
                else:
                    steps = "; ".join(f"{r.name}({_binding(e)})" for r, e in plan)
                    w(f"    ✓ {ev.name}({_binding(env)}) breaks {names}; recover: {steps}")
            if not hits:
                w("    ✓ no single event breaks an invariant")
            w()

    w("OK" if problems == 0 else f"{problems} problem(s)")
    return problems


def findings(prog: Program) -> dict[tuple, str]:
    """Every problem the snapshot-free checks find, keyed by stable names so
    two versions of a policy can be compared."""
    prune_implied(prog)
    enc = Encoder(prog)
    out: dict[tuple, str] = {}
    sat, core = enc.invariants_satisfiable()
    if sat != "sat":
        out[("unsat",)] = "no state satisfies the invariants: " + ", ".join(core)
    for r in prog.rules:
        if enc.rule_can_fire(r) != "sat":
            out[("dead", r.name)] = f"rule {r.name} can never fire"
        for q, t in enc.self_changes(r):
            out[("self", r.name, q)] = f"rule {r.name} lets {q} grant something to themselves"
    for role, inv in self_conflicting_roles(prog):
        out[("role", role, inv)] = f"role {role} breaks {inv} on its own"
    for r in [enc.check(r, i) for r in prog.rules for i in prog.invariants]:
        if r.status != "preserved":
            out[("admin", r.rule.name, r.invariant.name)] = \
                f"admin rule {r.rule.name} can break {r.invariant.name}"
    for r in [enc.check(e, i, degraded(i)) for e in prog.events for i in prog.invariants]:
        if r.status != "preserved":
            out[("event", r.rule.name, r.invariant.name)] = \
                f"event {r.rule.name} can break {r.invariant.name}"
    if prog.events and prog.rules:
        for _, r in check_degraded(prog) + check_events_degraded(prog):
            key = ("admin" if r.rule.kind == "admin" else "event", r.rule.name, r.invariant.name)
            if r.status != "preserved" and key not in out:
                out[("degraded", r.rule.name, r.invariant.name)] = \
                    f"{r.rule.name} can break {r.invariant.name} after events used up resilience"
    return out


def diff(old: Program, new: Program, out=sys.stdout) -> int:
    """What a policy change newly allows. Returns the number of regressions."""
    w = lambda s="": print(s, file=out)  # noqa: E731
    before, after = findings(old), findings(new)
    names = lambda prog: ({r.name for r in prog.rules + prog.events},  # noqa: E731
                          {i.name for i in prog.invariants})
    (r0, i0), (r1, i1) = names(old), names(new)
    w("Policy changes")
    for label, gone, came in (("rule/event", r0 - r1, r1 - r0), ("invariant", i0 - i1, i1 - i0)):
        for n in sorted(came):
            w(f"  + {label}: {n}")
        for n in sorted(gone):
            w(f"  - {label}: {n}")
    if r0 == r1 and i0 == i1:
        w("  (same rules and invariants; definitions may differ)")
    w()
    new_keys = sorted(after.keys() - before.keys())
    fixed = sorted(before.keys() - after.keys())
    kept = sorted(before.keys() & after.keys())
    w(f"Newly possible ({len(new_keys)})")
    for k in new_keys:
        w(f"  ✗ {after[k]}")
    w(f"\nFixed ({len(fixed)})")
    for k in fixed:
        w(f"  ✓ {before[k]}")
    w(f"\nStill present ({len(kept)})")
    for k in kept:
        w(f"  · {after[k]}")
    w()
    w("OK: the change introduces no new problem" if not new_keys
      else f"{len(new_keys)} new problem(s) introduced by the change")
    return len(new_keys)


def main(argv: list[str] | None = None) -> int:
    ap = argparse.ArgumentParser(prog="governor")
    sub = ap.add_subparsers(dest="cmd", required=True)
    c = sub.add_parser("check", help="verify a policy file")
    c.add_argument("file")
    c.add_argument("--snapshot", help="JSON entitlement snapshot to check and search from")
    c.add_argument("--depth", type=int, default=3, help="admin steps to search from the snapshot")
    d = sub.add_parser("diff", help="what a policy change newly allows")
    d.add_argument("old")
    d.add_argument("new")
    e = sub.add_parser("export", help="print the elaborated core program as JSON (for governor-check)")
    e.add_argument("file")
    i = sub.add_parser("import-sap", help="policy and snapshot from SAP table exports (CSV)")
    i.add_argument("directory", help="USR02.csv, AGR_USERS.csv, AGR_1251.csv, AGR_AGRS.csv")
    i.add_argument("--ruleset", help="SoD ruleset (ruleset.json format of scripts/sap_sod.py)")
    i.add_argument("--date", help="assignments valid on this date (YYYY-MM-DD; default today)")
    i.add_argument("--policy", required=True, help="where to write the policy (.acc)")
    i.add_argument("--snapshot", required=True, help="where to write the snapshot (.json)")
    ic = sub.add_parser("import-csv", help="policy and snapshot from identity/role/entitlement CSVs")
    ic.add_argument("directory", help="roles.csv, assignments.csv, and optionally role_parents.csv, "
                                      "entitlements.csv, identities.csv")
    ic.add_argument("--invariants", help="a policy file whose invariants and rules to append")
    ic.add_argument("--policy", required=True, help="where to write the policy (.acc)")
    ic.add_argument("--snapshot", required=True, help="where to write the snapshot (.json)")
    en = sub.add_parser("import-entra", help="policy and snapshot from a Microsoft Entra ID export")
    en.add_argument("export", help="JSON with users, groups, directoryRoles, applications, appRoleAssignments")
    en.add_argument("--invariants", help="a policy file whose invariants and rules to append")
    en.add_argument("--policy", required=True, help="where to write the policy (.acc)")
    en.add_argument("--snapshot", required=True, help="where to write the snapshot (.json)")
    args = ap.parse_args(argv)
    try:
        if args.cmd in ("import-entra", "import-csv"):
            import json
            from .importers.entra import import_entra
            from .importers.generic import import_generic
            policy, snap = (import_entra(args.export) if args.cmd == "import-entra"
                            else import_generic(args.directory))
            if args.invariants:
                policy += "\n" + Path(args.invariants).read_text()
            Path(args.policy).write_text(policy)
            Path(args.snapshot).write_text(json.dumps(snap, indent=1) + "\n")
            print(f"wrote {args.policy} and {args.snapshot} ({len(snap['people'])} people)")
            return 0
        if args.cmd == "import-sap":
            import json
            from datetime import date
            from .importers.sap import import_sap
            policy, snap = import_sap(args.directory, args.ruleset,
                                      date.fromisoformat(args.date) if args.date else None)
            Path(args.policy).write_text(policy)
            Path(args.snapshot).write_text(json.dumps(snap, indent=1) + "\n")
            print(f"wrote {args.policy} ({policy.count(chr(10) + 'role ')} roles) and "
                  f"{args.snapshot} ({len(snap['people'])} people)")
            return 0
        if args.cmd == "export":
            from .export import export
            print(export(load(Path(args.file).read_text())))
            return 0
        if args.cmd == "diff":
            print(f"governor diff: {args.old} -> {args.new}\n")
            return 1 if diff(load(Path(args.old).read_text()), load(Path(args.new).read_text())) else 0
        prog = load(Path(args.file).read_text())
        print(f"governor: {args.file}")
        return 1 if report(prog, args.snapshot, args.depth) else 0
    except (GovernorError, LarkError) as e:
        print(f"error: {e}", file=sys.stderr)
        return 2


if __name__ == "__main__":
    sys.exit(main())

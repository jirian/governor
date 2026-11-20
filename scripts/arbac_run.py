"""Answer an ARBAC reachability query translated by arbac_bench.py, timing each phase.

    python scripts/arbac_run.py examples/arbac/mohawk_positive_5 [max_depth]

The policy has an invariant `Goal` (the target user does not reach the goal). If the file
also carries unreachability hints, the answer is a proof: every invariant inductive and true
in the snapshot. Otherwise iterative deepening looks for a plan that breaks Goal; a plan is
replayed concretely before it is reported.
"""
import sys
import time
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent.parent / "src"))
from governor.concrete import apply, enabled, holds, load_snapshot, violated  # noqa: E402
from governor.model import load  # noqa: E402
from governor.symbolic import _cone, bounded_attack, check_all  # noqa: E402


def greedy_plan(prog, st, goal, limit=100_000):
    """Apply assignment rules forward, never revoking, until the goal is violated. Untrusted
    search over Governor's concrete semantics: each step is checked by `enabled`, and the
    result counts only if `goal` fails in the final state. Complete when there are no negative
    preconditions (assignments are then monotone), otherwise a heuristic."""
    people = list(st.persons)
    assigns = [r for r in prog.rules if any(e.kind == "joins" for e in r.effects)]
    plan, cur = [], st
    while len(plan) < limit:
        progress = False
        for r in assigns:
            target = next(e.target for e in r.effects if e.kind == "joins")
            for p in people:
                if (p, target) in cur.member:
                    continue
                for actor in people:
                    env = {"actor": actor, "p": p}
                    if enabled(prog, cur, r, env):
                        cur = apply(cur, r, env, prog)
                        plan.append((r, env))
                        progress = True
                        if not holds(prog, cur, goal.formula, {}):
                            return plan
                        break
        if not progress:
            return None
    return None


def run(stem: str, max_depth: int = 8) -> dict:
    t0 = time.perf_counter()
    prog = load(Path(stem + ".acc").read_text())
    snap = Path(stem + ".json")
    st = load_snapshot(prog, snap if snap.exists() else stem.removesuffix("_proof") + ".json")
    goal = next(i for i in prog.invariants if i.name == "Goal")
    t1 = time.perf_counter()
    out = {"rules": len(prog.rules), "load_s": round(t1 - t0, 2)}
    if any(i.name.startswith(("Empty_", "TargetNot_")) for i in prog.invariants):
        results = check_all(prog)
        ok = all(r.status == "preserved" for r in results) and not violated(prog, st)
        out.update(answer="unreachable (proved)" if ok else "proof failed",
                   pairs=len(results), solve_s=round(time.perf_counter() - t1, 2))
        return out
    out["cone"] = len(_cone(prog, goal, None))
    plan = greedy_plan(prog, st, goal)
    if plan:
        out["answer"] = f"reachable: forward plan of {len(plan)} steps, replayed"
        # A shortest plan, when one is short enough for bounded search.
        if len(prog.rules) <= 1000:
            for d in range(1, min(max_depth, len(plan)) + 1):
                short = bounded_attack(prog, st, d, goal)
                if short:
                    out["shortest"] = len(short)
                    break
    else:
        out["answer"] = f"forward search stuck; no plan within {max_depth} steps"
        for d in range(1, max_depth + 1):
            short = bounded_attack(prog, st, d, goal)
            if short:
                out.update(answer=f"reachable in {len(short)} steps", shortest=len(short))
                break
    out["solve_s"] = round(time.perf_counter() - t1, 2)
    return out


if __name__ == "__main__":
    print(Path(sys.argv[1]).name, run(sys.argv[1], int(sys.argv[2]) if len(sys.argv) > 2 else 8))

"""Time the inductive checks on synthetic policies of growing size.

Each service gets 4 levels, a FullControl and a FourEyes invariant, a
coverage invariant on its last level, three roles (one inheriting another)
and guarded grant / role-join / revoke rules. The check count is
rules x invariants, independent of how many people the bank employs.
"""

import sys
import time

from governor.model import load
from governor.symbolic import check_all


def policy(n: int) -> str:
    out = ["role Admin"]
    for i in range(n):
        s = f"S{i}"
        out += [
            f"service {s} {{ levels: l0, l1, l2, l3 }}",
            f"role {s}_Op grants {s}.l0",
            f"role {s}_Senior grants {s}.l1 inherits {s}_Op",
            f"role {s}_Ctl grants {s}.l3",
            f"invariant {s}_Full: no p. p has all levels of {s}",
            f"invariant {s}_FourEyes: no p. p has {s}.l0 and p has {s}.l2",
            f"invariant {s}_Cov: at least 2 p. p has {s}.l3",
            f"admin rule {s}_grant_l2(actor, p) {{ requires actor in Admin "
            f"requires not p has {s}.l0 effect p gains {s}.l2 }}",
            f"admin rule {s}_promote(actor, p) {{ requires actor in Admin "
            f"requires not p has {s}.l2 effect p joins {s}_Senior }}",
            f"admin rule {s}_revoke(actor, p) {{ requires actor in Admin "
            f"requires at least 3 q. q has {s}.l3 effect p loses {s}.l3 }}",
        ]
    return "\n".join(out)


for n in map(int, sys.argv[1:] or ["1", "5", "10", "20", "40"]):
    prog = load(policy(n))
    t0 = time.perf_counter()
    results = check_all(prog)
    dt = time.perf_counter() - t0
    bad = sum(r.status != "preserved" for r in results)
    unknown = sum(r.status == "unknown" for r in results)
    solver = sum(r.how != "frame" for r in results)
    print(f"services={n:3d} roles={len(prog.roles):4d} invariants={len(prog.invariants):4d} "
          f"rules={len(prog.rules):4d} checks={len(results):6d} "
          f"time={dt:7.2f}s  per-check={1000 * dt / len(results):6.1f}ms  "
          f"solver-calls={solver} failing={bad} unknown={unknown}")

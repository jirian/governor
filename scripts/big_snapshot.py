"""Check branches.acc against a synthetic bank of N people.

Usage: python scripts/big_snapshot.py 50000
"""

import io
import json
import random
import sys
import tempfile
import time
from pathlib import Path

from governor.cli import report
from governor.model import load

n = int(sys.argv[1]) if len(sys.argv) > 1 else 50_000
random.seed(1)
branches = ["Zurich", "Geneva", "Basel"]
people = {}
for b in branches:
    people[f"head_{b}"] = {"unit": b, "roles": ["BranchHead"]}
people["hr"] = {"unit": "Zurich", "roles": ["HR"]}
for i in range(n - len(people)):
    b = random.choice(branches)
    roles = random.choices([["Clerk"], ["Approver"], []], weights=[3, 1, 6])[0]
    people[f"emp{i}"] = {"unit": b, "roles": roles}

with tempfile.NamedTemporaryFile("w", suffix=".json", delete=False) as f:
    json.dump({"people": people}, f)
prog = load((Path(__file__).parent.parent / "examples" / "branches.acc").read_text())
out = io.StringIO()
t0 = time.perf_counter()
report(prog, f.name, 2, out)
print(f"{n} people: full check in {time.perf_counter() - t0:.1f}s")
print("\n".join(l for l in out.getvalue().splitlines() if l.startswith("Snapshot") or "problem" in l))

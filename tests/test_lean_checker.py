"""Differential testing of the checkers: the Lean one (lean/CheckMain.lean,
whose verification conditions are proved sound) against the Python one, on
every example and on the case studies. Build it first:
(cd lean && lake build governor-check)."""

import os
import subprocess
from pathlib import Path

import pytest

from governor.export import export
from governor.model import load
from governor.symbolic import check_all

ROOT = Path(__file__).parent.parent
EXE = ROOT / "lean" / ".lake" / "build" / "bin" / "governor-check"
Z3 = ROOT / ".venv" / "bin" / "z3"
POLICIES = sorted(ROOT.glob("examples/*.acc")) + [
    ROOT / "examples" / "sap" / f for f in ("sap_fixed_art_fn.acc", "sap_fixed_art_tcode.acc")
] + [ROOT / "examples" / "arbac" / f for f in ("university.acc", "university_extend.acc",
                                                "healthcare.acc")]
POLICIES = [p for p in POLICIES if p.exists()]  # case studies need scripts/fetch_datasets.sh

pytestmark = pytest.mark.skipif(not EXE.exists(), reason="Lean checker not built")


def lean_matrix(prog, tmp_path):
    core = tmp_path / "core.json"
    core.write_text(export(prog))
    out = subprocess.run([str(EXE), str(core), str(Z3 if Z3.exists() else "z3")],
                         capture_output=True, text=True, check=True).stdout
    return {(r, i): s for r, i, s in (line.split("\t") for line in out.splitlines())}


@pytest.mark.parametrize("path", POLICIES, ids=lambda p: p.name)
def test_lean_and_python_checkers_agree(path, tmp_path):
    prog = load(path.read_text())
    lean = lean_matrix(prog, tmp_path)
    python = {(r.rule.name, r.invariant.name): r.status for r in check_all(prog)}
    assert lean.keys() == python.keys()
    disagree = {k: (python[k], lean[k]) for k in python
                if "unknown" not in (python[k], lean[k]) and python[k] != lean[k]}
    assert not disagree
    # Lean may leave a pair undecided only where Python does too (the
    # Python checker still has optimizations the Lean one has not proved).
    undecided = [k for k in python if lean[k] == "unknown" and python[k] != "unknown"]
    assert not undecided, undecided[:5]

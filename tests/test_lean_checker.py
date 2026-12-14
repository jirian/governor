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


def lean_matrix_source(path):
    """The Lean front end on the .acc file itself; None if it does not support the policy yet."""
    res = subprocess.run([str(EXE), str(path), str(Z3 if Z3.exists() else "z3")],
                         capture_output=True, text=True)
    if "not supported by the Lean front end" in res.stderr:
        return None
    assert res.returncode == 0, res.stderr
    return {(r, i): s for r, i, s in (line.split("\t") for line in res.stdout.splitlines())}


@pytest.mark.parametrize("path", POLICIES, ids=lambda p: p.name)
def test_lean_front_end_agrees(path, tmp_path):
    """The Lean parser and elaborator give the same verdicts as the exported core."""
    source = lean_matrix_source(path)
    if source is None:
        pytest.skip("uses a construct the Lean front end does not support yet")
    core = lean_matrix(load(path.read_text()), tmp_path)
    assert source.keys() == core.keys()
    # A solver timeout can make one run "unknown" where another decides.
    assert {k: v for k, v in source.items() if "unknown" not in (v, core[k])} == \
        {k: v for k, v in core.items() if "unknown" not in (v, source[k])}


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


@pytest.mark.parametrize("path", POLICIES, ids=lambda p: p.name)
def test_lean_events_and_degraded_mode_agree(path):
    """Events (which may use up one level of a duty's resilience), admin rules
    in degraded mode, and events from degraded states."""
    from governor.symbolic import check_degraded, check_events, check_events_degraded
    prog = load(path.read_text())
    if not prog.events and not any(i.slack for i in prog.invariants):
        pytest.skip("no events and no resilient duties")
    res = subprocess.run([str(EXE), "--all", str(path), str(Z3 if Z3.exists() else "z3")],
                         capture_output=True, text=True)
    assert res.returncode == 0, res.stderr
    lean = {}
    for line in res.stdout.splitlines():
        parts = line.split("\t")
        if len(parts) == 4:
            lean[(parts[0], parts[1], parts[2])] = parts[3]
    python = {("event", r.rule.name, r.invariant.name): r.status for r in check_events(prog)}
    python |= {(f"degraded{lvl}", r.rule.name, r.invariant.name): r.status
               for lvl, r in check_degraded(prog)}
    python |= {(f"event-degraded{lvl}", r.rule.name, r.invariant.name): r.status
               for lvl, r in check_events_degraded(prog)}
    assert lean.keys() == python.keys()
    disagree = {k: (python[k], lean[k]) for k in python
                if "unknown" not in (python[k], lean[k]) and python[k] != lean[k]}
    assert not disagree, list(disagree.items())[:5]

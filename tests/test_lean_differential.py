"""Differential testing: the Python evaluator against the Lean semantics
(lean/Governor/Semantics.lean), on random policies, states and formulas.
Build the Lean side first: (cd lean && lake build governor-eval)."""

import json
import random
import subprocess
from pathlib import Path

import pytest

from governor.concrete import State, apply, holds
from governor.model import load
from governor.syntax import (
    Above, And, Const, Count, Effect, Eq, Has, In, Manages, Not, Or, Quant, Rule, XHas,
)

EXE = Path(__file__).parent.parent / "lean" / ".lake" / "build" / "bin" / "governor-eval"
PERMS = [("S", "a"), ("S", "b"), ("S", "c")]

pytestmark = pytest.mark.skipif(not EXE.exists(), reason="Lean evaluator not built")


def random_policy(rng):
    roles = [f"R{i}" for i in range(4)]
    lines = ["service S { levels: a, b, c }", "exception E { }"]
    for i, r in enumerate(roles):
        grants = rng.sample(PERMS, rng.randint(0, 2))
        parents = rng.sample(roles[:i], rng.randint(0, min(i, 2)))
        clause = (" grants " + ", ".join(f"{s}.{l}" for s, l in grants)) if grants else ""
        clause += (" inherits " + ", ".join(parents)) if parents else ""
        lines.append(f"role {r}{clause}")
    # make a few (role, perm) pairs editable, so role grants become state
    edits = [f"{rng.choice(roles)} {'now' if rng.random() < 0.5 else 'no longer'} grants "
             f"S.{rng.choice('abc')}" for _ in range(rng.randint(0, 3))]
    if edits:
        lines.append("admin rule edit(actor) { effect " + ", ".join(edits) + " }")
    return load("\n".join(lines))


def random_state(rng, prog):
    people = tuple(f"p{i}" for i in range(rng.randint(1, 4)))
    direct = frozenset((p, x) for p in people for x in PERMS if rng.random() < 0.3)
    member = frozenset((p, r) for p in people for r in prog.roles if rng.random() < 0.25)
    edges = frozenset((m, r) for m in people for r in people if rng.random() < 0.2)
    grants = frozenset(pair for pair in prog.editable if rng.random() < 0.5)
    xdirect = frozenset((p, "E", x) for p in people for x in PERMS if rng.random() < 0.2)
    return State(people, direct, member, edges, grants, xdirect)


def random_effects(rng, prog):
    out = []
    for _ in range(rng.randint(0, 3)):
        kind = rng.choice(["gains", "loses", "joins", "leaves", "departs", "reports",
                           "xgains", "xends"] + (["role"] if prog.editable else []))
        x = rng.choice(["x", "y"])
        if kind in ("gains", "loses"):
            out.append(Effect(kind, x, rng.choice(PERMS)))
        elif kind in ("joins", "leaves"):
            out.append(Effect(kind, x, rng.choice(list(prog.roles))))
        elif kind == "departs":
            out.append(Effect(kind, x, None))
        elif kind == "reports":
            out.append(Effect(kind, x, "y" if x == "x" else "x"))
        elif kind == "xgains":
            out.append(Effect(kind, x, rng.choice(PERMS), exc="E"))
        elif kind == "xends":
            out.append(Effect(kind, x, None, exc="E"))
        else:
            out.append(Effect(rng.choice(["role_adds", "role_drops"]), "",
                              rng.choice(prog.editable)))
    return out


def effect_json(e):
    perm = lambda p: f"{p[0]}.{p[1]}"  # noqa: E731
    match e.kind:
        case "gains" | "loses":
            return {e.kind: [e.var, perm(e.target)]}
        case "joins" | "leaves":
            return {e.kind: [e.var, e.target]}
        case "departs":
            return {"departs": e.var}
        case "reports":
            return {"reports": [e.var, e.target]}
        case "xgains":
            return {"xgains": [e.var, perm(e.target), e.exc]}
        case "xends":
            return {"xends": [e.var, e.exc]}
        case "role_adds" | "role_drops":
            return {"roleAdds" if e.kind == "role_adds" else "roleDrops":
                    [e.target[0], perm(e.target[1])]}
    raise TypeError(e)


def random_formula(rng, prog, bound, depth):
    if depth == 0 or (bound and rng.random() < 0.3):
        if not bound:
            return Const(True)
        kind = rng.choice(["has", "in", "eq", "manages", "above", "xhas"])
        x = rng.choice(bound)
        if kind == "has":
            return Has(x, rng.choice(PERMS))
        if kind == "in":
            return In(x, rng.choice(list(prog.roles)))
        if kind == "manages":
            return Manages(x, rng.choice(bound))
        if kind == "above":
            return Above(x, rng.choice(bound), rng.randint(1, 3))
        if kind == "xhas":
            return XHas(x, rng.choice(PERMS), "E")
        return Eq(x, rng.choice(bound))
    kind = rng.choice(["not", "and", "or", "forall", "exists", "no", "atleast", "atmost"])
    sub = lambda b=bound: random_formula(rng, prog, b, depth - 1)  # noqa: E731
    if kind == "not":
        return Not(sub())
    if kind in ("and", "or"):
        return (And if kind == "and" else Or)((sub(), sub()))
    v = f"v{depth}"
    if kind in ("forall", "exists", "no"):
        return Quant(kind, (v,), sub(bound + [v]))
    return Count(kind, rng.randint(0, 3), v, sub(bound + [v]))


def to_json(f):
    match f:
        case Has(x, (s, l)):
            return {"has": [x, f"{s}.{l}"]}
        case In(x, r):
            return {"in": [x, r]}
        case Eq(a, b):
            return {"eq": [a, b]}
        case Const(True):
            return {"tt": True}
        case Not(b):
            return {"not": to_json(b)}
        case And((a, b)):
            return {"and": [to_json(a), to_json(b)]}
        case Or((a, b)):
            return {"or": [to_json(a), to_json(b)]}
        case Quant("forall", (v,), b):
            return {"all": [v, to_json(b)]}
        case Quant("exists", (v,), b):
            return {"ex": [v, to_json(b)]}
        case Quant("no", (v,), b):
            return {"not": {"ex": [v, to_json(b)]}}
        case Count(kind, k, v, b):
            return {"atLeast" if kind == "atleast" else "atMost": [k, v, to_json(b)]}
        case Manages(a, b):
            return {"manages": [a, b]}
        case Above(a, b, d):
            return {"above": [d, a, b]}
        case XHas(x, (s, l), k):
            return {"xhas": [x, f"{s}.{l}", k]}
    raise TypeError(f)


def test_python_and_lean_semantics_agree():
    rng = random.Random(2026)
    cases, expected = [], []
    for _ in range(10000):
        prog = random_policy(rng)
        st = random_state(rng, prog)
        f = random_formula(rng, prog, [], rng.randint(1, 4))
        effects = random_effects(rng, prog)
        env = {"x": rng.choice(st.persons), "y": rng.choice(st.persons)}
        after = apply(st, Rule("r", ("x", "y"), (), tuple(effects), 0), env, prog)
        cases.append(json.dumps({
            "roles": list(prog.roles),
            "grants": {r: [f"{s}.{l}" for s, l in sorted(prog.role_perms[r])] for r in prog.roles},
            "seniors": {r: list(prog.seniors[r]) for r in prog.roles},
            "ancestors": {r: [r0 for r0 in prog.roles if r in prog.seniors[r0]] for r in prog.roles},
            "people": list(st.persons),
            "direct": [[p, f"{s}.{l}"] for p, (s, l) in sorted(st.direct)],
            "member": [[p, r] for p, r in sorted(st.member)],
            "edges": [[m, r] for m, r in sorted(st.edges)],
            "rgrant": [[r, f"{s}.{l}"] for r, (s, l) in sorted(st.role_grants or ())],
            "xdirect": [[p, k, f"{s}.{l}"] for p, k, (s, l) in sorted(st.xdirect)],
            "env": [[k, v] for k, v in env.items()],
            "effects": [effect_json(e) for e in effects],
            "formula": to_json(f),
        }))
        expected.append(holds(prog, after, f, {}))
    out = subprocess.run([str(EXE)], input="\n".join(cases) + "\n", capture_output=True,
                         text=True, check=True).stdout.split()
    assert len(out) == len(cases), out[:5]
    mismatches = [(c, e, o) for c, e, o in zip(cases, expected, out) if str(e).lower() != o]
    assert not mismatches, mismatches[:3]

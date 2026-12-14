"""Export an elaborated program as the core JSON read by the Lean checker
(lean/Governor/Check). Everything the front end compiles away (units,
inheritance closure, duties, role abilities) is already gone: what remains
is the core language of lean/Governor/Semantics.lean."""

import json

from .model import Program
from .syntax import (
    Above, And, Const, Count, Effect, Eq, Has, HasAll, In, Manages, Not, Or, Quant, Rule, XHas,
)


def perm_name(p) -> str:
    return f"{p[0]}.{p[1]}"


def formula_json(f, prog: Program):
    match f:
        case Has(x, p):
            return {"has": [x, perm_name(p)]}
        case HasAll(x, s):
            return formula_json(And(tuple(Has(x, p) for p in prog.levels_of(s))), prog)
        case In(x, r):
            return {"in": [x, r]}
        case Eq(a, b):
            return {"eq": [a, b]}
        case Const(True):
            return {"tt": True}
        case Const(False):
            return {"not": {"tt": True}}
        case Not(b):
            return {"not": formula_json(b, prog)}
        case And(parts) | Or(parts):
            tag = "and" if isinstance(f, And) else "or"
            if not parts:
                return formula_json(Const(isinstance(f, And)), prog)
            out = formula_json(parts[-1], prog)
            for p in reversed(parts[:-1]):
                out = {tag: [formula_json(p, prog), out]}
            return out
        case Quant(kind, vs, b):
            out = formula_json(b, prog)
            tag = "all" if kind == "forall" else "ex"
            for v in reversed(vs):
                out = {tag: [v, out]}
            return {"not": out} if kind == "no" else out
        case Count(kind, k, v, b):
            return {"atLeast" if kind == "atleast" else "atMost": [k, v, formula_json(b, prog)]}
        case Manages(a, b):
            return {"manages": [a, b]}
        case Above(a, b, d):
            return {"above": [d, a, b]}
        case XHas(x, p, k):
            return {"xhas": [x, perm_name(p), k]}
    raise TypeError(f"not in the core language: {f!r}")


def effect_json(e: Effect):
    match e.kind:
        case "gains" | "loses":
            return {e.kind: [e.var, perm_name(e.target)]}
        case "joins" | "leaves":
            return {e.kind: [e.var, e.target]}
        case "departs":
            return {"departs": e.var}
        case "reports":
            return {"reports": [e.var, e.target]}
        case "xgains":
            return {"xgains": [e.var, perm_name(e.target), e.exc]}
        case "xends":
            return {"xends": [e.var, e.exc]}
        case "role_adds" | "role_drops":
            return {"roleAdds" if e.kind == "role_adds" else "roleDrops":
                    [e.target[0], perm_name(e.target[1])]}
    raise TypeError(f"not in the core language: {e!r}")


def rule_json(r: Rule, prog: Program):
    return {"name": r.name, "params": list(r.params),
            "requires": [formula_json(g, prog) for g in r.requires],
            "effects": [effect_json(e) for e in r.effects]}


def program_json(prog: Program) -> dict:
    roles = list(prog.roles)
    grants = {r: sorted(perm_name(p) for p, rs in prog.roles_granting.items() if r in rs)
              for r in roles}
    return {
        "perms": [perm_name(p) for p in prog.perms],
        "roles": roles,
        "grants": grants,
        "seniors": {r: list(prog.seniors[r]) for r in roles},
        "ancestors": {r: [r0 for r0 in roles if r in prog.seniors[r0]] for r in roles},
        "editable": [[r, perm_name(p)] for r, p in prog.editable],
        "exceptions": list(prog.exceptions),
        "relations": prog.relations,
        "invariants": [{"name": i.name, "formula": formula_json(i.formula, prog), "slack": i.slack}
                       for i in prog.invariants],
        "rules": [rule_json(r, prog) for r in prog.rules],
        "events": [rule_json(r, prog) for r in prog.events],
    }


def export(prog: Program) -> str:
    return json.dumps(program_json(prog))

"""Import identities, roles and entitlements from plain CSV files, the shape IGA tools
(SailPoint IdentityIQ / Identity Security Cloud, Saviynt, ...) export after renaming columns:

  roles.csv         role, entitlement          what each role grants ("App.right")
  role_parents.csv  role, parent               role inheritance (optional)
  assignments.csv   identity, role             who holds which role
  entitlements.csv  identity, entitlement      direct entitlements (optional)
  identities.csv    identity, active           inactive identities are left out (optional)

Entitlements are written `Application.Right`; each application becomes a service whose
levels are its rights.
"""
import csv
import re
from pathlib import Path


def ident(name: str) -> str:
    s = re.sub(r"[^A-Za-z0-9_]", "_", name).strip("_")
    return s if s and (s[0].isalpha() or s[0] == "_") else "T" + s


def _rows(directory: Path, name: str) -> list[dict]:
    path = directory / name
    if not path.exists():
        return []
    with open(path, newline="", encoding="utf-8-sig") as f:
        return [{k.strip().lower(): (v or "").strip() for k, v in r.items()} for r in csv.DictReader(f)]


def _perm(entitlement: str) -> tuple[str, str]:
    app, _, right = entitlement.partition(".")
    if not right:
        raise ValueError(f"entitlement '{entitlement}' is not Application.Right")
    return ident(app), ident(right)


def import_generic(directory: str | Path) -> tuple[str, dict]:
    d = Path(directory)
    grants: dict[str, set] = {}
    for r in _rows(d, "roles.csv"):
        grants.setdefault(r["role"], set())
        if r.get("entitlement"):
            grants[r["role"]].add(_perm(r["entitlement"]))
    parents: dict[str, list[str]] = {}
    for r in _rows(d, "role_parents.csv"):
        parents.setdefault(r["role"], []).append(r["parent"])
        grants.setdefault(r["role"], set()); grants.setdefault(r["parent"], set())
    inactive = {r["identity"] for r in _rows(d, "identities.csv")
                if r.get("active", "true").lower() in ("false", "0", "no", "inactive")}
    people: dict[str, dict] = {}
    for r in _rows(d, "assignments.csv"):
        if r["identity"] in inactive:
            continue
        grants.setdefault(r["role"], set())
        people.setdefault(r["identity"], {}).setdefault("roles", []).append(ident(r["role"]))
    for r in _rows(d, "entitlements.csv"):
        if r["identity"] in inactive:
            continue
        s, l = _perm(r["entitlement"])
        people.setdefault(r["identity"], {}).setdefault("direct", []).append(f"{s}.{l}")
    services: dict[str, set] = {}
    for ps in grants.values():
        for s, l in ps:
            services.setdefault(s, set()).add(l)
    for e in people.values():
        for p in e.get("direct", []):
            s, l = p.split(".")
            services.setdefault(s, set()).add(l)
    out = [f"// Imported from {d.name}.", ""]
    out += [f"service {s} {{ levels: {', '.join(sorted(ls))} }}" for s, ls in sorted(services.items())]
    out.append("")
    for r in sorted(grants):
        clause = ""
        if grants[r]:
            clause += " grants " + ", ".join(f"{s}.{l}" for s, l in sorted(grants[r]))
        if parents.get(r):
            clause += " inherits " + ", ".join(ident(p) for p in parents[r])
        out.append(f"role {ident(r)}{clause}")
    snap = {"people": {ident(i): {k: sorted(set(v)) for k, v in e.items()}
                       for i, e in sorted(people.items())}}
    return "\n".join(out) + "\n", snap

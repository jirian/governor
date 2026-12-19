"""Import an SAP user/role export as a Governor policy and snapshot.

Input: a directory of CSV exports of the standard tables (header row with the SAP field
names; SE16N or SUIM can produce them):

  USR02      BNAME, USTYP, UFLAG, GLTGV, GLTGB  users; locked (UFLAG != 0) or expired users
                                                are left out
  AGR_USERS  AGR_NAME, UNAME, FROM_DAT, TO_DAT  role assignments, with validity dates
  AGR_1251   AGR_NAME, OBJECT, FIELD, LOW, HIGH authorization values; S_TCODE/TCD gives the
                                                transactions a role grants (`*` and ranges are
                                                expanded over the transactions known)
  AGR_AGRS   AGR_NAME, CHILD_AGR                composite roles (optional)

Output:
  - a policy: `service SAP { levels: <transactions> }`, one role per single role granting its
    transactions, composite roles inheriting their children, and, with a ruleset (the
    ruleset.json format of scripts/sap_sod.py), one SoD invariant per risk;
  - a snapshot: each valid user's roles on the given date.

Transactions are the only authorization modelled, as in the SoD study; other objects'
values are ignored.
"""
import csv
import json
import re
from datetime import date
from pathlib import Path


def ident(name: str) -> str:
    """SAP names to Governor identifiers: Z:FI_AP/CLERK -> Z_FI_AP_CLERK."""
    s = re.sub(r"[^A-Za-z0-9_]", "_", name.replace("*", "X")).strip("_")
    return s if s and (s[0].isalpha() or s[0] == "_") else "T" + s


def _rows(directory: Path, table: str) -> list[dict]:
    path = directory / f"{table}.csv"
    if not path.exists():
        return []
    with open(path, newline="", encoding="utf-8-sig") as f:
        return [{k.strip().upper(): (v or "").strip() for k, v in row.items()} for row in csv.DictReader(f)]


def _date(s: str, default: date) -> date:
    s = s.replace("-", "").replace(".", "")
    if not s or set(s) == {"0"}:
        return default
    try:
        return date(int(s[:4]), int(s[4:6]), int(s[6:8]))
    except ValueError:
        return default


def _valid(row: dict, start: str, end: str, on: date) -> bool:
    return _date(row.get(start, ""), date.min) <= on <= _date(row.get(end, ""), date.max)


def _expand(low: str, high: str, known: list[str]) -> list[str]:
    """A TCD value: a transaction, a pattern with `*`, or a range LOW..HIGH."""
    if high:
        return [t for t in known if low <= t <= high]
    if "*" in low:
        rx = re.compile("^" + re.escape(low).replace(r"\*", ".*") + "$")
        return [t for t in known if rx.match(t)]
    return [low]


def import_sap(directory: str | Path, ruleset: str | Path | None = None,
               on: date | None = None) -> tuple[str, dict]:
    directory = Path(directory)
    on = on or date.today()
    rules = json.loads(Path(ruleset).read_text()) if ruleset else None
    rule_tcodes = sorted({t for f in (rules or {}).get("functions", []) for t in f["tcodes"]})
    auth = _rows(directory, "AGR_1251")
    explicit = sorted({r["LOW"] for r in auth if r.get("OBJECT") == "S_TCODE"
                       and r.get("FIELD") == "TCD" and r.get("LOW") and "*" not in r["LOW"]
                       and not r.get("HIGH")})
    known = sorted(set(explicit) | set(rule_tcodes))
    grants: dict[str, set[str]] = {}
    for r in auth:
        if r.get("OBJECT") == "S_TCODE" and r.get("FIELD") == "TCD" and r.get("LOW"):
            grants.setdefault(r["AGR_NAME"], set()).update(_expand(r["LOW"], r.get("HIGH", ""), known))
    children: dict[str, list[str]] = {}
    for r in _rows(directory, "AGR_AGRS"):
        children.setdefault(r["AGR_NAME"], []).append(r["CHILD_AGR"])
    users = {r["BNAME"]: r for r in _rows(directory, "USR02")}
    active = {u for u, r in users.items()
              if r.get("UFLAG", "0") in ("", "0") and _valid(r, "GLTGV", "GLTGB", on)}
    assigned: dict[str, list[str]] = {}
    for r in _rows(directory, "AGR_USERS"):
        if (not users or r["UNAME"] in active) and _valid(r, "FROM_DAT", "TO_DAT", on):
            assigned.setdefault(r["UNAME"], []).append(r["AGR_NAME"])
    roles = sorted(set(grants) | set(children) | {c for cs in children.values() for c in cs}
                   | {a for rs in assigned.values() for a in rs})
    names = {r: ident(r) for r in roles}
    if len(set(names.values())) != len(names):
        raise ValueError("two SAP roles map to the same Governor name")
    levels = sorted({t for ts in grants.values() for t in ts} | set(rule_tcodes))
    tc = {t: ident(t) for t in levels}

    out = [f"// Imported from SAP tables in {directory.name} (valid on {on.isoformat()}).",
           "// Transactions only: other authorization objects are not modelled.", ""]
    if levels:
        out.append(f"service SAP {{ levels: {', '.join(tc[t] for t in levels)} }}")
    else:
        out.append("service SAP { levels: NONE }")
    out.append("")
    for r in roles:
        clause = ""
        if grants.get(r):
            clause += " grants " + ", ".join(f"SAP.{tc[t]}" for t in sorted(grants[r]))
        if children.get(r):
            clause += " inherits " + ", ".join(names[c] for c in children[r])
        out.append(f"role {names[r]}{clause}" + (f"   // {r}" if names[r] != r else ""))
    if rules:
        out.append("")
        fns = {f["code"]: f for f in rules["functions"]}
        for risk in rules["risks"]:
            sides = [" or ".join(f"p has SAP.{tc[t]}" for t in fns[f["code"]]["tcodes"])
                     for f in risk["functions"]]
            out.append(f"// {risk['id']} ({risk['level']}): {risk['title']}")
            out.append(f"invariant {ident(risk['id'])}: no p. " + " and ".join(f"({s})" for s in sides))
    snapshot = {"people": {ident(u): {"roles": [names[a] for a in sorted(set(rs))]}
                           for u, rs in sorted(assigned.items())}}
    return "\n".join(out) + "\n", snapshot

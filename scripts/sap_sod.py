"""Encode the public SAP-format SoD material as governor policies.

Sources (datasets/sap/, fetched 2026-11-20):
  sod-conflicts.html   MTC Skopos, "SoD Conflicts in SAP" (2026-02-08): 33 detailed risks
                       (two functions each, or three) and the IDs and topics of the rest.
  sod-matrix-sample.csv  MTC Skopos sample ruleset in the SAP GRC upload format: 5 risks.

SAP GRC semantics: a function is a set of actions (transaction codes); a user has the function
when they hold any of its actions; a risk is raised when a user has every function of the risk.
Permission-level conditions (auth object values) are not modelled: everything is at tcode level.

Outputs (examples/sap/):
  ruleset.json     the parsed ruleset
  sap_lint.acc     the ruleset plus one probe role per tcode: the role lint reports every tcode
                   that raises a risk on its own
  sap_staff.acc    one role per function, one resilient duty per function, SoD invariants
  sap_staff_N.acc  the same with at most N people: the smallest satisfiable N is the headcount
"""
import csv
import html
import json
import re
import sys
from collections import OrderedDict
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
DATA = ROOT / "datasets" / "sap"
OUT = ROOT / "examples" / "sap"

MODULE = {"PTP": "P2P", "FIN": "FI", "OTC": "SD", "HCM": "HR", "INV": "MM", "SYS": "Basis",
          "FI": "FI", "MM": "P2P", "CA": "Basis"}


def article_text():
    t = (DATA / "sod-conflicts.html").read_text()
    t = re.sub(r"<script.*?</script>|<style.*?</style>", "", t, flags=re.S)
    t = html.unescape(re.sub(r"<[^>]+>", "\n", t))
    return [l.strip() for l in t.split("\n") if l.strip()]


def split_list(s):
    return [x.strip() for x in s.split(",") if x.strip()]


def parse_article():
    """Detailed risks: header 'ID - title', '(Level)', description, column headers, then per
    function: CODE, '- Name', tcodes, [Fiori apps], auth objects."""
    lines = article_text()
    risks, i = [], 0
    head = re.compile(r"^([A-Z]{2,4}-\d+) - (.+)$")
    while i < len(lines):
        m = head.match(lines[i])
        if not m or not lines[i + 1].startswith("("):
            i += 1
            continue
        rid, title = m.groups()
        level = lines[i + 1].strip("()")
        desc = lines[i + 2]
        j = i + 3
        assert lines[j] == "Function", (rid, lines[j])
        cols = []
        j += 1
        while lines[j].startswith("Key "):
            cols.append(lines[j])
            j += 1
        fiori = "Key Fiori Apps" in cols
        funcs = []
        while j + 1 < len(lines) and re.fullmatch(r"[A-Z]{4}", lines[j]) and lines[j + 1].startswith("- "):
            code, name = lines[j], lines[j + 1][2:]
            tcodes = split_list(lines[j + 2])
            k = j + 3
            # The Fiori column is empty for some functions: Fiori IDs look like F0593 / BNK_APP.
            apps = []
            if fiori and k + 1 < len(lines) and not re.fullmatch(r"[A-Z]{4}", lines[k + 1]) \
                    and re.match(r"^(F\d{4}|[A-Z]+_APP)", lines[k]):
                apps = split_list(lines[k])
                k += 1
            auth = split_list(lines[k])
            funcs.append({"code": code, "name": name, "tcodes": tcodes, "apps": apps, "auth": auth})
            j = k + 1
        risks.append({"id": rid, "title": title, "level": level, "description": desc,
                      "functions": funcs, "source": "article"})
        i = j
    # Risks named but not detailed, e.g. "FIN-05 (Cost Center + Cost Transfer)".
    named = []
    for l in lines:
        if "include:" in l:
            for rid, topic in re.findall(r"([A-Z]{3}-\d+(?:–[A-Z]{3}-\d+)?) \(([^)]*)\)", l):
                named.append({"id": rid, "topic": topic})
    counts = {m.group(1): int(m.group(2)) for l in lines
              for m in [re.match(r"^(.+) - (\d+) SoD risks$", l)] if m}
    return risks, named, counts


def parse_csv():
    rows = list(csv.DictReader(open(DATA / "sod-matrix-sample.csv")))
    risks = OrderedDict()
    for r in rows:
        rk = risks.setdefault(r["Access Risk ID"], {
            "id": r["Access Risk ID"], "title": r["Access Risk Description"].split(":")[0],
            "level": r["Access Risk Level"], "description": r["Access Risk Description"],
            "type": r["Rule Set"], "functions": OrderedDict(), "source": "csv"})
        f = rk["functions"].setdefault(r["Functions"], {
            "code": r["Functions"], "name": r["Function Description"], "tcodes": [], "apps": [],
            "auth": []})
        if r["Action"] not in f["tcodes"]:
            f["tcodes"].append(r["Action"])
        if r["Permission Object"] not in f["auth"]:
            f["auth"].append(r["Permission Object"])
    out = []
    for rk in risks.values():
        rk["functions"] = list(rk["functions"].values())
        out.append(rk)
    return out


def ident(tcode):
    """F-53 -> F_53, VB(6 -> VB_6, PC00_M*_CALC -> PC00_MX_CALC, /SCWM/PIPR -> SCWM_PIPR."""
    s = tcode.replace("*", "X")
    s = re.sub(r"[^A-Za-z0-9_]", "_", s).strip("_")
    return s if s[0].isalpha() else "T" + s


def build():
    art, named, counts = parse_article()
    csv_risks = parse_csv()
    # A function code is defined once in SAP GRC; the article lists each function's "key"
    # transactions per risk, and the lists differ. We take the union and record the drift.
    functions, drift = OrderedDict(), {}
    for r in art + csv_risks:
        for f in r["functions"]:
            g = functions.setdefault(f["code"], {"code": f["code"], "name": f["name"],
                                                 "tcodes": [], "module": MODULE[r["id"].split("-")[0]],
                                                 "variants": []})
            g["variants"].append(sorted(f["tcodes"]))
            for t in f["tcodes"]:
                if t not in g["tcodes"]:
                    g["tcodes"].append(t)
    for code, g in functions.items():
        vs = {tuple(v) for v in g["variants"]}
        if len(vs) > 1:
            drift[code] = len(vs)
    sod = [r for r in art + csv_risks if len(r["functions"]) > 1]
    critical = [r for r in csv_risks if len(r["functions"]) == 1]
    return {"risks": sod, "critical": critical, "named_only": named, "counts": counts,
            "functions": list(functions.values()), "drift": drift}


# The article names further risks only by topic ("PTP-06 (PO + Payment)"). At function level we
# read each topic as functions: an existing code where the article defines one, otherwise a new
# code (marked *). This is our reading, not the source's: see studies/sap_sod.md. Ranges and
# vague topics (FIN-08–10, FIN-18–19, OTC-06–07, OTC-18–19) and the repeated PTP-04 are skipped.
NAMED = {
    "PTP-06": "PORD VPAY", "PTP-07": "PORD VMNT", "PTP-08": "PORD IREL*", "PTP-09": "GMOV ICNT",
    "PTP-10": "MATM* PORD", "PTP-11": "VINV BREC*", "PTP-12": "VPAY BREC*", "PTP-13": "MCHK VMNT",
    "PTP-14": "VMNT BREC*", "PTP-15": "VINV VMNT EFTP*", "PTP-16": "PORD CCTR*",
    "FIN-05": "CCTR* CTRF*", "FIN-06": "CAPP* BREC*", "FIN-07": "AMST GMOV", "FIN-11": "BNKM CPAY*",
    "FIN-12": "TRCR* TRCF*", "FIN-13": "BNKM CPAY*", "FIN-14": "VINV CCTR*", "FIN-15": "BNKM TRCR*",
    "FIN-16": "VINV AMST", "FIN-17": "CAPP* TRCR*",
    "OTC-04": "SORD CLRC*", "OTC-05": "BILL* CLRC*", "OTC-08": "CAPP* CMNT CONT*",
    "OTC-09": "SORD RBLK*", "OTC-10": "CRDT BILL*", "OTC-11": "CMNT CLRC*", "OTC-12": "CMNT BILL*",
    "OTC-13–OTC-14": "SORD CRMM", "OTC-15": "BILL* CLRC*", "OTC-16–OTC-17": "CMNT CRDT",
    "HCM-04": "TIME PDST", "HCM-05": "EMPL TIME", "HCM-06": "PSTA* EMPL", "HCM-07": "PSTA* PYRL",
    "HCM-08": "LOCK* ULCK*", "HCM-09": "PDST PYRL", "HCM-10": "PAMT* EMPL", "HCM-11": "PAMT* PCFG*",
    "HCM-12": "EMPL PCFG*",
    "INV-03": "QRES* WCNT", "INV-04": "JRNL WCNT", "INV-05": "GMOV ICNT", "INV-06": "JRNL ICNT",
    "SYS-06": "DEVL CLAD", "SYS-07": "DEVL CTRS", "SYS-08–SYS-11": "UTIL* SYAD|CNFG|CLAD|CTRS",
    "SYS-12–SYS-13": "TBMT* SYAD|CLAD", "SYS-14": "SCAD CTRS", "SYS-15": "CNFG CTRS",
    "SYS-16": "CLAD CNFG",
}


def named_risks(rs):
    """The named-only risks as function-level risks (one per alternative in a range)."""
    known = {f["code"] for f in rs["functions"]}
    out = []
    for n in rs["named_only"]:
        spec = NAMED.get(n["id"])
        if spec is None:
            continue
        *fixed, last = spec.split()
        for i, alt in enumerate(last.split("|")):
            codes = [c.rstrip("*") for c in fixed + [alt]]
            assert all(c in known or c + "*" in spec for c in codes), (n["id"], codes)
            out.append({"id": n["id"] + ("" if "|" not in last else f"/{i + 1}"),
                        "title": n["topic"], "level": "High", "source": "named",
                        "functions": [{"code": c} for c in codes]})
    return out


def has_fn(f, var="p", via=None):
    """p holds one of f's transactions. With `via` (tcode -> roles granting it) as membership
    in a granting role: exact when transactions come only from a fixed role catalogue."""
    if via is None:
        return "(" + " or ".join(f"{var} has SAP.{ident(t)}" for t in f["tcodes"]) + ")"
    roles = sorted({r for t in f["tcodes"] for r in via[ident(t)]})
    return "(" + " or ".join(f"{var} in Fn_{r}" for r in roles) + ")"


def granting(rs):
    via = OrderedDict()
    for f in rs["functions"]:
        for t in f["tcodes"]:
            via.setdefault(ident(t), []).append(ident(f["code"]))
    return via


def header(rs, extra="", via=None):
    fns = {f["code"]: f for f in rs["functions"]}
    # One service: a transaction is one permission whichever functions list it.
    tcodes = OrderedDict((ident(t), t) for f in rs["functions"] for t in f["tcodes"])
    out = [f"// Generated by scripts/sap_sod.py from datasets/sap/ (MTC Skopos, public). {extra}",
           "// Tcode level: a function is held when any of its transactions is held.", ""]
    out.append(f"service SAP {{ levels: {', '.join(tcodes)} }}")
    out.append("")
    for r in rs["risks"]:
        body = " and ".join(has_fn(fns[f["code"]], via=via) for f in r["functions"])
        names = " + ".join(f["code"] for f in r["functions"])
        out.append(f"// {r['id']} ({r['level']}): {r['title']}  [{names}]")
        out.append(f"invariant {ident(r['id'])}: no p. {body}")
    out.append("")
    return out, fns


def lint_policy(rs):
    out, fns = header(rs, "Probe roles: one per tcode.")
    for t in sorted({ident(t) for f in rs["functions"] for t in f["tcodes"]}):
        out.append(f"role Probe_{t} grants SAP.{t}")
    return "\n".join(out) + "\n"


def staff_policy(rs, cap=None, resilient=1):
    """Tcode level: function roles grant their transactions; the SoD invariants of header()."""
    out, fns = header(rs, f"Staffing{'' if cap is None else f' with at most {cap} people'}.")
    for f in rs["functions"]:
        grants = ", ".join(f"SAP.{ident(t)}" for t in f["tcodes"])
        out.append(f"role Fn_{ident(f['code'])} grants {grants}   // {f['name']}")
    out.append("")
    for f in staffed(rs):
        out.append(f"duty Staff_{ident(f['code'])} {{ step do needs Fn_{ident(f['code'])} resilient {resilient} }}")
    if cap is not None:
        out.append(f"\ninvariant Headcount: at most {cap} p. true")
    return "\n".join(out) + "\n"


def staffed(rs):
    """Every function needs holders except critical-access ones, which nobody should hold routinely."""
    crit = {f["code"] for r in rs["critical"] for f in r["functions"]}
    return [f for f in rs["functions"] if f["code"] not in crit]


def function_policy(rs, cap=None, resilient=1, per_unit=False, named=False):
    """Function level: a risk is raised by holding its functions, as if auth-object values kept
    every function's transactions apart. This is the ruleset's own conflict structure."""
    fs = staffed(rs)
    risks = rs["risks"] + (named_risks(rs) if named else [])
    have = {f["code"] for f in fs}
    for r in risks:
        for f in r["functions"]:
            if f["code"] not in have:
                have.add(f["code"])
                fs.append({"code": f["code"], "name": "named in the article only"})
    out = [f"// Generated by scripts/sap_sod.py: function-level staffing of the published ruleset"
           f"{'' if cap is None else f', at most {cap} people'}"
           f"{', per company code' if per_unit else ''}, resilient {resilient}.", ""]
    for f in fs:
        out.append(f"role Fn_{ident(f['code'])}   // {f['name']}")
    out.append("")
    at = " at u" if per_unit else ""
    for r in risks:
        body = " and ".join(f"p in Fn_{ident(f['code'])}{at}" for f in r["functions"])
        out.append(f"// {r['id']} ({r['level']}): {r['title']}")
        out.append(f"invariant {ident(r['id'])}: {'forall unit u. ' if per_unit else ''}no p. {body}")
    out.append("")
    for f in fs:
        pu = " per unit" if per_unit else ""
        out.append(f"duty Staff_{ident(f['code'])} {{ step do needs Fn_{ident(f['code'])}"
                   f"{f' resilient {resilient}' if resilient else ''}{pu} }}")
    if cap is not None:
        out.append(f"\ninvariant Headcount: at most {cap} p. true")
    return "\n".join(out) + "\n"


def admin_policy(rs, guard="function", self_check=True, role_edits=True, roles_only=None,
                 provisioning=True, edit_guard=False):
    """Provisioning and role maintenance at tcode level.

    User administrators (USRM) assign function roles. Before assigning, they run risk analysis
    the way a function-level SoD matrix does: `guard="function"` refuses p if p already holds a
    function that some risk pairs with the new one. `guard="tcode"` refuses if any risk would be
    raised by p's transactions after the assignment, which is what GRC simulation does.
    Role administrators (ROLM) may add to a function role any transaction of its module."""
    if roles_only is None:
        roles_only = not role_edits
    # SAP users get transactions through roles. For a fixed catalogue, "holds a transaction" is
    # then "is in a role granting it"; role edits change which roles grant what, so with role
    # edits the risks are stated on transactions held.
    via = granting(rs) if roles_only else None
    out, fns = header(rs, f"Administration, {guard}-level risk analysis"
                          f"{', risks over role membership' if via else ''}.", via)
    by_mod = OrderedDict()
    for f in rs["functions"]:
        for t in f["tcodes"]:
            by_mod.setdefault(f["module"], OrderedDict())[ident(t)] = None
    for f in rs["functions"]:
        grants = ", ".join(f"SAP.{ident(t)}" for t in f["tcodes"])
        out.append(f"role Fn_{ident(f['code'])} grants {grants}   // {f['name']}")
        if role_edits and f["code"] == "ROLM":
            # Role administrators may add to a function role any transaction of its module.
            for g in rs["functions"]:
                own = {ident(t) for t in g["tcodes"]}
                for t in by_mod[g["module"]]:
                    if t not in own:
                        when = edit_when(rs, fns, g, t) if edit_guard else ""
                        out.append(f"  can add SAP.{t} to Fn_{ident(g['code'])}{when}")
    out.append("")
    for f in rs["functions"] if provisioning else []:
        F = ident(f["code"])
        out.append(f"admin rule assign_{F}(actor, p) {{")
        out.append("  requires actor in Fn_USRM" + (" and actor != p" if self_check else ""))
        if guard == "function":
            for r in rs["risks"]:
                others = [g for g in r["functions"] if g["code"] != f["code"]]
                if len(others) < len(r["functions"]):
                    cond = " and ".join(f"p in Fn_{ident(g['code'])}" for g in others)
                    out.append(f"  requires not ({cond})   // {r['id']}")
        else:
            granted = {ident(t) for t in f["tcodes"]}
            for r in rs["risks"]:
                sides = []
                for g in r["functions"]:
                    ts = {ident(t) for t in fns[g["code"]]["tcodes"]}
                    if ts & granted:
                        continue          # the new role supplies this side
                    sides.append(has_fn(fns[g["code"]], via=via))
                if len(sides) < len(r["functions"]):
                    out.append(f"  requires not ({' and '.join(sides) or 'true'})   // {r['id']}")
        out.append(f"  effect p joins Fn_{F}\n}}")
        out.append(f"admin rule revoke_{F}(actor, p) {{\n  requires actor in Fn_USRM\n"
                   f"  effect p leaves Fn_{F}\n}}")
    return "\n".join(out) + "\n"


def repaired(rs):
    """A copy where no function raises a risk on its own: while a function's transactions meet
    every side of a risk, drop the smallest such meet from it. This stands for what a real ruleset
    does with permission values (STMS with import rights vs without). Returns (copy, removals)."""
    import copy
    rs = copy.deepcopy(rs)
    fns = {f["code"]: f for f in rs["functions"]}
    removed = []
    changed = True
    while changed:
        changed = False
        for f in rs["functions"]:
            ts = set(f["tcodes"])
            for r in rs["risks"]:
                sides = [ts & set(fns[g["code"]]["tcodes"]) for g in r["functions"]]
                if all(sides):
                    drop = min((x for x, g in zip(sides, r["functions"]) if g["code"] != f["code"]),
                               key=len)
                    f["tcodes"] = [t for t in f["tcodes"] if t not in drop]
                    removed.append((f["code"], r["id"], sorted(drop)))
                    changed = True
                    break
    return rs, removed


def edit_when(rs, fns, g, t):
    """Guard for adding transaction t to g's role: for every risk with a side containing t, no
    current holder of the role already has the other sides."""
    conds = []
    for r in rs["risks"]:
        for side in r["functions"]:
            if t not in {ident(x) for x in fns[side["code"]]["tcodes"]}:
                continue
            rest = [has_fn(fns[h["code"]]) for h in r["functions"] if h is not side]
            conds.append(f"(no p. p in Fn_{ident(g['code'])} and {' and '.join(rest)})")
    return f" when {' and '.join(dict.fromkeys(conds))}" if conds else ""


def only(rs, source):
    risks = [r for r in rs["risks"] if r["source"] == source]
    used = {f["code"] for r in risks for f in r["functions"]}
    return dict(rs, risks=risks, critical=[r for r in rs["critical"] if r["source"] == source],
                functions=[f for f in rs["functions"] if f["code"] in used])


def main():
    rs = build()
    OUT.mkdir(parents=True, exist_ok=True)
    (OUT / "ruleset.json").write_text(json.dumps(rs, indent=1) + "\n")
    (OUT / "sap_lint.acc").write_text(lint_policy(rs))
    (OUT / "sap_staff.acc").write_text(staff_policy(rs))
    # The article and the CSV are separate rulesets whose functions overlap (XK01 is in VMNT and
    # in P2P-01); the admin study also runs on the article alone.
    art = only(rs, "article")
    for name, src in [("art_fn", "function"), ("art_tcode", "tcode")]:
        (OUT / f"sap_fixed_{name}.acc").write_text(
            admin_policy(repaired(art)[0], src, True, False))
    fixed, removed = repaired(rs)
    (OUT / "repairs.json").write_text(json.dumps(removed, indent=1) + "\n")
    for name, guard, edits, self_check in [("fn", "function", False, True),
                                           ("tcode", "tcode", False, True),
                                           ("noself", "tcode", False, False),
                                           ]:
        (OUT / f"sap_fixed_{name}.acc").write_text(admin_policy(fixed, guard, self_check, edits))
    for name, eg in [("edits", False), ("edits_guarded", True)]:
        (OUT / f"sap_fixed_{name}.acc").write_text(
            admin_policy(fixed, "tcode", True, True, provisioning=False, edit_guard=eg))
    (OUT / "sap_admin.acc").write_text(admin_policy(rs))
    (OUT / "sap_admin_fn.acc").write_text(admin_policy(rs, role_edits=False))
    (OUT / "sap_admin_tcode.acc").write_text(admin_policy(rs, guard="tcode", role_edits=False))
    (OUT / "sap_admin_noself.acc").write_text(admin_policy(rs, self_check=False, role_edits=False))
    for res in (0, 1):
        for n in range(1, 13):
            (OUT / f"sap_fn_r{res}_{n}.acc").write_text(function_policy(rs, cap=n, resilient=res))
            (OUT / f"sap_fnx_r{res}_{n}.acc").write_text(
                function_policy(rs, cap=n, resilient=res, named=True))
    print(f"{len(rs['risks'])} SoD risks, {len(rs['critical'])} critical-access risks, "
          f"{len(rs['functions'])} functions, "
          f"{sum(len(f['tcodes']) for f in rs['functions'])} function-tcode pairs, "
          f"{len(rs['named_only'])} named-only entries ({len(named_risks(rs))} read as risks); "
          f"drift: {rs['drift']}")


if __name__ == "__main__":
    main()

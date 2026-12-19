"""Import a Microsoft Entra ID export as a Governor policy and snapshot.

Input: one JSON file with the Microsoft Graph collections (as returned by
`GET /users`, `/groups` with `members`, `/directoryRoles` with `members`, and the
`appRoleAssignments` of users and groups), and each application's app roles:

  {"users": [{"id", "userPrincipalName", "accountEnabled"}],
   "groups": [{"id", "displayName", "members": [<user or group id>]}],
   "directoryRoles": [{"id", "displayName", "members": [<user or group id>]}],
   "applications": [{"displayName", "appRoles": [{"id", "value"}]}],
   "appRoleAssignments": [{"principalId", "resourceDisplayName", "appRoleId"}]}

Mapping:
  - each application is a service whose levels are its app roles' values;
  - each group is a role; a group that is a member of another group inherits it;
  - each activated directory role is a role `Dir_<name>`;
  - an app role assigned to a group is granted by the group's role; one assigned to a
    user is a direct grant;
  - disabled accounts are left out of the snapshot.
SoD rules (Entra ID Governance "incompatible groups", or any others) are written as
invariants in a separate file and checked together with the import.
"""
import json
import re
from pathlib import Path


def ident(name: str) -> str:
    s = re.sub(r"[^A-Za-z0-9_]", "_", name).strip("_")
    return s if s and (s[0].isalpha() or s[0] == "_") else "T" + s


def import_entra(path: str | Path) -> tuple[str, dict]:
    data = json.loads(Path(path).read_text())
    users = {u["id"]: u for u in data.get("users", [])}
    groups = {g["id"]: g for g in data.get("groups", [])}
    droles = {r["id"]: r for r in data.get("directoryRoles", [])}
    apps = {a["displayName"]: a for a in data.get("applications", [])}
    role_name = {gid: ident(g["displayName"]) for gid, g in groups.items()}
    role_name |= {rid: "Dir_" + ident(r["displayName"]) for rid, r in droles.items()}
    if len(set(role_name.values())) != len(role_name):
        raise ValueError("two groups or directory roles map to the same Governor name")
    app_value = {}  # appRoleId -> (service, level)
    for name, a in apps.items():
        for ar in a.get("appRoles", []):
            app_value[ar["id"]] = (ident(name), ident(ar["value"]))
    grants: dict[str, list[str]] = {}
    direct: dict[str, list[str]] = {}
    for asg in data.get("appRoleAssignments", []):
        if asg["appRoleId"] not in app_value:
            continue  # default access (no app role)
        svc, lvl = app_value[asg["appRoleId"]]
        perm = f"{svc}.{lvl}"
        if asg["principalId"] in groups:
            grants.setdefault(asg["principalId"], []).append(perm)
        elif asg["principalId"] in users:
            direct.setdefault(asg["principalId"], []).append(perm)
    inherits: dict[str, list[str]] = {}
    member_of: dict[str, list[str]] = {}
    for rid, r in list(groups.items()) + list(droles.items()):
        for m in r.get("members", []):
            if m in groups:
                inherits.setdefault(m, []).append(role_name[rid])
            elif m in users:
                member_of.setdefault(m, []).append(role_name[rid])

    services: dict[str, list[str]] = {}
    for svc, lvl in app_value.values():
        services.setdefault(svc, [])
        if lvl not in services[svc]:
            services[svc].append(lvl)
    out = [f"// Imported from Entra ID ({Path(path).name}).", ""]
    for svc, levels in sorted(services.items()):
        out.append(f"service {svc} {{ levels: {', '.join(levels)} }}")
    out.append("")
    for rid in sorted(role_name, key=role_name.get):
        clause = ""
        if grants.get(rid):
            clause += " grants " + ", ".join(sorted(set(grants[rid])))
        if inherits.get(rid):
            clause += " inherits " + ", ".join(sorted(set(inherits[rid])))
        display = (groups.get(rid) or droles.get(rid))["displayName"]
        out.append(f"role {role_name[rid]}{clause}   // {display}")
    people = {}
    for uid, u in sorted(users.items(), key=lambda kv: kv[1]["userPrincipalName"]):
        if not u.get("accountEnabled", True):
            continue
        entry = {}
        if member_of.get(uid):
            entry["roles"] = sorted(set(member_of[uid]))
        if direct.get(uid):
            entry["direct"] = sorted(set(direct[uid]))
        people[ident(u["userPrincipalName"].split("@")[0])] = entry
    return "\n".join(out) + "\n", {"people": people}

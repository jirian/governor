import itertools
import io
import json
from pathlib import Path

import pytest

from governor.cli import report
from governor.concrete import (
    State, apply, enabled, holds, load_snapshot, shortest_violations, violated,
)
from governor.model import GovernorError, fragment_report, load, self_conflicting_roles
from governor.symbolic import check_all

EXAMPLES = Path(__file__).parent.parent / "examples"


def statuses(prog):
    return {(r.rule.name, r.invariant.name): r.status for r in check_all(prog)}


def test_payments_matrix():
    prog = load((EXAMPLES / "payments.acc").read_text())
    s = statuses(prog)
    broken = {k for k, v in s.items() if v != "preserved"}
    assert broken == {
        ("promote_manager", "FourEyes"),
        ("promote_manager", "FullControl"),
        ("promote_manager", "OwnersDontOperate"),
        ("revoke_release", "Coverage"),
    }


def test_payments_bugs_are_reachable_from_snapshot():
    prog = load((EXAMPLES / "payments.acc").read_text())
    init = load_snapshot(prog, EXAMPLES / "payments_snapshot.json")
    assert violated(prog, init) == []
    traces, exhaustive = shortest_violations(prog, init, depth=2)
    assert set(traces) == {"FourEyes", "FullControl", "Coverage", "OwnersDontOperate"}
    assert all(len(t.steps) == 1 for t in traces.values())


def test_weak_invariant_gives_unreachable_cti_and_helpers_fix_it():
    weak = load((EXAMPLES / "four_eyes_weak.acc").read_text())
    assert {k for k, v in statuses(weak).items() if v == "cti"} == {
        ("grant_initiate", "FourEyes"), ("grant_approve", "FourEyes")}
    init = load_snapshot(weak, EXAMPLES / "four_eyes_snapshot.json")
    traces, exhaustive = shortest_violations(weak, init, depth=4)
    assert traces == {} and exhaustive

    strong = load((EXAMPLES / "four_eyes_strong.acc").read_text())
    assert set(statuses(strong).values()) == {"preserved"}


def test_cti_is_a_real_counterexample_to_induction():
    prog = load((EXAMPLES / "payments.acc").read_text())
    for r in check_all(prog):
        if r.status == "cti":
            assert violated(prog, r.cti) == []
            assert not holds(prog, apply(r.cti, r.rule, r.binding, prog), r.invariant.formula, {})


def test_role_inheritance_is_effective():
    prog = load("""
        service S { levels: a, b }
        role Junior grants S.a
        role Senior grants S.b inherits Junior
        invariant Split: no p. p has S.a and p has S.b
    """)
    st = State(("x",), member=frozenset({("x", "Senior")}))
    assert [i.name for i in violated(prog, st)] == ["Split"]


@pytest.mark.parametrize("k, holders, ok", [(2, 1, False), (2, 2, True), (0, 0, True)])
def test_at_least(k, holders, ok):
    prog = load(f"""
        service S {{ levels: a }}
        invariant Cov: at least {k} p. p has S.a
    """)
    people = tuple(f"p{i}" for i in range(3))
    st = State(people, direct=frozenset((p, ("S", "a")) for p in people[:holders]))
    assert (violated(prog, st) == []) == ok


def test_at_most_preserved_by_guarded_grant():
    prog = load("""
        service S { levels: admin }
        role Root
        invariant FewAdmins: at most 2 p. p has S.admin
        admin rule grant(actor, p) {
          requires actor in Root
          requires at most 1 q. q has S.admin
          effect p gains S.admin
        }
        admin rule grant_unguarded(actor, p) {
          requires actor in Root
          effect p gains S.admin
        }
    """)
    s = statuses(prog)
    assert s[("grant", "FewAdmins")] == "preserved"
    assert s[("grant_unguarded", "FewAdmins")] == "cti"


def test_fragment_flags_alternation():
    # "everyone holding S.a has a distinct backup" is forall-exists
    prog = load("""
        service S { levels: a }
        role Backup
        invariant Buddy: forall p. not p has S.a or (exists q. q != p and q in Backup)
    """)
    assert len(fragment_report(prog)) == 1
    clean = load("""
        service S { levels: a, b }
        invariant X: no p. p has S.a and p has S.b
        invariant Y: at least 3 p. p has S.a
    """)
    assert fragment_report(clean) == []


def test_errors():
    with pytest.raises(GovernorError, match="unknown role"):
        load("service S { levels: a } invariant I: no p. p in Ghost")
    with pytest.raises(GovernorError, match="cycle"):
        load("role A inherits B role B inherits A")
    with pytest.raises(GovernorError, match="unbound"):
        load("service S { levels: a } invariant I: no p. q has S.a")


def test_cli_report_runs():
    prog = load((EXAMPLES / "four_eyes_strong.acc").read_text())
    out = io.StringIO()
    assert report(prog, str(EXAMPLES / "four_eyes_snapshot.json"), 3, out) == 0
    assert "OK" in out.getvalue()


DUTY = """
    service Payments {{ levels: initiate, approve }}
    duty Run {{
      step initiate needs Payments.initiate
      step approve  needs Payments.approve
      {extra}
    }}
"""


def test_one_person_cannot_staff_a_two_person_duty():
    # The only person able to do anything holds both steps: each step has a
    # capable person, but there are not two *different* people.
    prog = load(DUTY.format(extra="distinct"))
    both = frozenset({("alice", ("Payments", "initiate")), ("alice", ("Payments", "approve"))})
    st = State(("alice", "bob"), direct=both)
    assert [i.name for i in violated(prog, st)] == ["Run[initiate,approve]"]
    # Without `distinct`, one person may do both steps.
    assert violated(load(DUTY.format(extra="")), st) == []


def test_hall_condition_matches_brute_force():
    import itertools
    prog = load(DUTY.format(extra="distinct\nresilient 1"))
    people = ("a", "b", "c")
    perms = [("Payments", "initiate"), ("Payments", "approve")]
    facts = [(p, x) for p in people for x in perms]
    for bits in itertools.product([0, 1], repeat=len(facts)):
        st = State(people, direct=frozenset(f for f, b in zip(facts, bits) if b))

        def staffable(absent):
            here = [p for p in people if p not in absent]
            return any(i != j and ((i, perms[0]) in st.direct) and ((j, perms[1]) in st.direct)
                       for i in here for j in here)

        expected = all(staffable({x}) for x in people)
        assert (violated(prog, st) == []) == expected, st


def test_duty_examples():
    prog = load((EXAMPLES / "payment_run.acc").read_text())
    broken = {(r.rule.name, r.invariant.name) for r in check_all(prog) if r.status != "preserved"}
    assert broken == {("remove_approver", "PaymentRun[approve]")}


def test_contradictory_policy_names_the_conflict():
    from governor.symbolic import Encoder
    prog = load((EXAMPLES / "impossible.acc").read_text())
    answer, core = Encoder(prog).invariants_satisfiable()
    assert answer == "unsat"
    assert set(core) == {"OneApprover", "PaymentRun[approve]"}


def test_miniscoping_keeps_sole_access_in_epr():
    prog = load("""
        service B { levels: sign, creds }
        invariant Sole: no p. p has B.sign and p has B.creds and (at most 1 q. q has B.creds)
    """)
    assert fragment_report(prog) == []
    one = State(("a", "b"), direct=frozenset({("a", ("B", "sign")), ("a", ("B", "creds"))}))
    two = State(("a", "b"), direct=one.direct | {("b", ("B", "creds"))})
    assert [i.name for i in violated(prog, one)] == ["Sole"]
    assert violated(prog, two) == []


def test_role_lint():
    from governor.model import self_conflicting_roles
    prog = load("""
        service P { levels: a, b }
        role Bad grants P.a, P.b
        role Fine grants P.a
        invariant Split: no p. p has P.a and p has P.b
    """)
    assert self_conflicting_roles(prog) == [("Bad", "Split")]


def test_leaver_can_create_an_sod_violation():
    from governor.symbolic import check_events
    prog = load((EXAMPLES / "treasury.acc").read_text())
    from governor.symbolic import prune_implied
    prune_implied(prog)
    broken = {(r.rule.name, r.invariant.name) for r in check_events(prog) if r.status != "preserved"}
    assert broken == {("leaver", "SoleCredentials"), ("leaver", "VendorMaintenance[maintain]"),
                      ("leaver", "SecurityAdministration[admin]")}


def test_resilient_duties_survive_single_person_events():
    from governor.symbolic import check_events
    prog = load((EXAMPLES / "payment_run.acc").read_text() + "\nevent leaver(p) { effect p departs }")
    results = check_events(prog)
    assert all(r.status == "preserved" for r in results)
    assert {r.how for r in results if r.invariant.origin} <= {"single-subject", "implied", "frame"}


def test_pruned_duty_conditions_are_really_implied():
    import itertools
    from governor.symbolic import prune_implied
    prog = load((EXAMPLES / "payment_run.acc").read_text())
    implied = prune_implied(prog)
    assert implied  # FourEyes makes initiators and approvers disjoint
    people = ("a", "b", "c", "d")
    perms = prog.perms
    facts = [(p, x) for p in people for x in perms]
    kept = [i for i in prog.invariants if i.name not in implied]
    dropped = [i for i in prog.invariants if i.name in implied]
    for bits in itertools.product([0, 1], repeat=len(facts)):
        st = State(people, direct=frozenset(f for f, b in zip(facts, bits) if b))
        if all(holds(prog, st, i.formula, {}) for i in kept):
            assert all(holds(prog, st, i.formula, {}) for i in dropped), st


def test_recovery_and_missing_admin_path():
    from governor.concrete import recovery
    prog = load((EXAMPLES / "treasury.acc").read_text())
    init = load_snapshot(prog, EXAMPLES / "treasury_snapshot.json")
    hits = {(ev.name, env["p"]): plan for ev, env, broken, plan, _ in recovery(prog, init, 1)}
    assert hits[("leaver", "sid")] is None          # nobody may appoint a security admin
    assert hits[("leaver", "olga")] is not None     # the other access owner can appoint one
    assert all(e["p"] != "olga" for _, e in hits[("leaver", "olga")])  # not the leaver herself


def test_mover_keeps_access_and_fix_verifies():
    from governor.symbolic import check_events, prune_implied
    bad = load((EXAMPLES / "mover.acc").read_text())
    prune_implied(bad)
    broken = {(r.rule.name, r.invariant.name) for r in check_events(bad) if r.status != "preserved"}
    assert broken == {("transfer[FrontOffice]", "FrontOfficeHoldsNoControls")}
    good = load((EXAMPLES / "mover_fixed.acc").read_text())
    prune_implied(good)
    assert all(r.status == "preserved" for r in check_events(good) + check_all(good))


def test_unit_quantifier_includes_parent_units():
    # The guard below also matches the parent unit Bank, so it does not
    # protect each branch: the checker must find that.
    prog = load("""
        unit Bank
        unit A within Bank
        unit B within Bank
        service P { levels: approve }
        role Approver grants P.approve
        role Head
        duty D { step approve needs P.approve  resilient 1  per unit }
        admin rule remove(actor, p) {
          requires actor in Head
          requires exists unit u. p works in u and (at least 3 q. q works in u and q has P.approve)
          effect p leaves Approver
        }
        admin rule remove_ok(actor, p) {
          requires actor in Head
          requires at least 3 q. q shares unit with p and q has P.approve
          effect p leaves Approver
        }
    """)
    s = statuses(prog)
    assert "cti" in {s[("remove", "D@A[approve]")], s[("remove", "D@B[approve]")]}
    assert s[("remove_ok", "D@A[approve]")] == s[("remove_ok", "D@B[approve]")] == "preserved"


def test_branch_recovery_needs_placing_a_new_hire():
    from governor.concrete import recovery
    prog = load((EXAMPLES / "branches.acc").read_text())
    init = load_snapshot(prog, EXAMPLES / "branches_snapshot.json")
    plans = {(ev.name, env["p"]): plan for ev, env, _, plan, _ in recovery(prog, init, 2)}
    assert plans[("leaver", "head_basel")] is None
    plan = plans[("leaver", "clerk1_geneva")]
    assert [r.name for r, _ in plan] == ["place_new_hire[Geneva]", "appoint_clerk"]


def test_k_of_n_shorthand():
    prog = load("""
        service P { levels: a, b, c, d }
        invariant AtMostTwo: no p. p has at least 3 of {P.a, P.b, P.c, P.d}
    """)
    two = State(("x",), direct=frozenset({("x", ("P", "a")), ("x", ("P", "c"))}))
    three = State(("x",), direct=two.direct | {("x", ("P", "d"))})
    assert violated(prog, two) == [] and [i.name for i in violated(prog, three)] == ["AtMostTwo"]


def test_rule_safe_at_full_strength_but_not_after_an_event():
    # An emergency procedure: when only one approver is left, they may also
    # initiate. At full strength the duty guarantees two approvers, so the
    # rule never fires; after one absence it fires and breaks four-eyes.
    from governor.symbolic import check_degraded, prune_implied
    prog = load("""
        service P { levels: initiate, approve }
        role Head
        invariant FourEyes: no p. p has P.initiate and p has P.approve
        duty Run { step i needs P.initiate  step a needs P.approve  distinct  resilient 1 }
        admin rule dual_hat(actor, p) {
          requires actor in Head and p has P.approve
          requires at most 1 q. q has P.approve
          effect p gains P.initiate
        }
        event leaver(p) { effect p departs }
    """)
    prune_implied(prog)
    full = {(r.rule.name, r.invariant.name): r.status for r in check_all(prog)}
    deg = {(r.rule.name, r.invariant.name): r.status for _, r in check_degraded(prog)}
    assert full[("dual_hat", "FourEyes")] == "preserved"
    assert deg[("dual_hat", "FourEyes")] == "cti"


def test_at_level():
    from governor.symbolic import at_level
    prog = load((EXAMPLES / "payment_run.acc").read_text())
    inv = next(i for i in prog.invariants if i.name == "PaymentRun[initiate,approve]")
    assert inv.formula.k == 3 and at_level(inv, 0).k == 2 and at_level(inv, None).k == 3


def test_reporting_lines():
    from governor.symbolic import check_events, prune_implied
    prog = load((EXAMPLES / "reporting.acc").read_text())
    prune_implied(prog)
    admin = {(r.rule.name, r.invariant.name) for r in check_all(prog) if r.status != "preserved"}
    events = {(r.rule.name, r.invariant.name) for r in check_events(prog) if r.status != "preserved"}
    assert admin == {("reassign", "NoApprovingOwnLine")}
    assert events == {("reorg", "NoApprovingOwnLine")}
    init = load_snapshot(prog, EXAMPLES / "reporting_snapshot.json")
    from governor.symbolic import bounded_attack
    inv = next(i for i in prog.invariants if i.name == "NoApprovingOwnLine")
    plan = bounded_attack(prog, init, 1, inv)
    assert [r.name for r, _ in plan] == ["reassign"]


def test_is_above_is_bounded_and_matches_its_expansion():
    from governor.syntax import Above, expand_above
    edges = frozenset({("a", "b"), ("b", "c"), ("c", "d"), ("d", "e"), ("e", "f")})
    st = State(tuple("abcdef"), edges=edges)
    prog = load("service S { levels: x }")
    for depth in (1, 2, 4):
        for u in st.persons:
            for l in st.persons:
                env = {"u": u, "l": l}
                assert holds(prog, st, Above("u", "l", depth), env) == \
                    holds(prog, st, expand_above("u", "l", depth), env)
    assert holds(prog, st, Above("u", "l", 4), {"u": "a", "l": "e"})
    assert not holds(prog, st, Above("u", "l", 4), {"u": "a", "l": "f"})


def test_forall_exists_over_reporting_lines_is_flagged_but_provable_here():
    prog = load((EXAMPLES / "independent_approver.acc").read_text())
    assert any("IndependentApprover" in line for line in fragment_report(prog))
    assert set(statuses(prog).values()) == {"preserved"}


def test_unit_scoped_permissions():
    from governor.symbolic import bounded_attack
    prog = load((EXAMPLES / "scoped.acc").read_text())
    broken = {(r.rule.name, r.invariant.name) for r in check_all(prog) if r.status != "preserved"}
    # "forall unit u" is checked per unit: a grant at Bank reaches both branches.
    assert broken == {(rule, f"FourEyesPerBranch[{u}]")
                      for rule in ("appoint_clerk[Bank]", "appoint_approver[Bank]",
                                   "appoint_regional_approver")
                      for u in ("Zurich", "Geneva")}
    assert {i.group for i in prog.invariants if i.name.startswith("FourEyesPerBranch")} \
        == {"FourEyesPerBranch"}
    init = load_snapshot(prog, EXAMPLES / "scoped_snapshot.json")
    assert violated(prog, init) == []  # zoe initiates in Zurich, approves for Geneva: allowed
    invs = [i for i in prog.invariants if i.group == "FourEyesPerBranch"]
    rule = {r.name: r for r in prog.rules}
    assert any(bounded_attack(prog, init, 2, i, last=rule["appoint_regional_approver"])
               for i in invs)
    assert all(bounded_attack(prog, init, 2, i, last=rule["appoint_clerk[Bank]"]) is None
               for i in invs)  # latent


def test_grant_at_parent_unit_covers_children():
    prog = load("""
        unit Bank
        unit A within Bank
        unit B within Bank
        service P scoped by unit { levels: approve }
        role Approver grants P.approve
        invariant X: no p. p has P.approve at A
    """)
    at_bank = State(("r",), member=frozenset({("r", "Approver@Bank")}))
    at_b = State(("r",), member=frozenset({("r", "Approver@B")}))
    assert [i.name for i in violated(prog, at_bank)] == ["X"]
    assert violated(prog, at_b) == []


def test_scoped_role_needs_a_unit():
    with pytest.raises(GovernorError, match="per unit"):
        load("""
            unit Bank
            unit A within Bank
            service P scoped by unit { levels: a }
            role R grants P.a
            role Head
            admin rule r(actor, p) { requires actor in Head  effect p joins R }
        """)


def test_role_centric_admin_rights():
    prog = load((EXAMPLES / "approvals.acc").read_text())
    rules = {r.name: r for r in prog.rules}
    assert set(rules) == {"AppOwner.appoint_Clerk", "AppOwner.appoint_Approver",
                          "AppOwner.remove_Approver", "AppOwner.appoint_Releaser",
                          "RiskOfficer.grant_Payments.initiate"}
    assert rules["AppOwner.appoint_Approver"].params == ("actor", "approver1", "p")
    broken = {(r.rule.name, r.invariant.name) for r in check_all(prog) if r.status != "preserved"}
    assert ("RiskOfficer.grant_Payments.initiate", "FourEyes") in broken
    assert ("AppOwner.remove_Approver", "PaymentRun[approve]") in broken
    # the approval conditions themselves are sound
    assert ("AppOwner.appoint_Approver", "FourEyes") not in broken
    # staffing duties: two distinct owners needed, surviving one absence -> 3
    staff = {i.name: i.formula.k for i in prog.invariants if i.origin and "Staffing" in i.origin}
    assert staff["Staffing[AppOwner+AppOwner][AppOwner1,AppOwner2]"] == 3


def test_role_centric_rules_forbid_self_approval_but_plain_rules_may_not():
    from governor.symbolic import Encoder
    prog = load("""
        service P { levels: a }
        role Holder grants P.a
        role Owner can appoint Holder to p approved by Owner
        admin rule plain(actor, p) { requires actor in Owner  effect p joins Holder }
    """)
    enc = Encoder(prog)
    found = {r.name: enc.self_changes(r) for r in prog.rules}
    assert found["Owner.appoint_Holder"] == []
    assert found["plain"] == [("actor", "p")]


def test_manager_approval_and_outside_line():
    prog = load("""
        service P { levels: a }
        role Holder grants P.a
        role Owner can appoint Holder to p approved by manager of p outside reporting line
    """)
    # the manager is always above p, so the rule can never fire: sanity reports it dead
    from governor.symbolic import Encoder
    assert Encoder(prog).rule_can_fire(prog.rules[0]) == "unsat"


def test_identical_duty_steps_collapse():
    prog = load("""
        service P { levels: approve, release }
        duty D { step a1 needs P.approve  step a2 needs P.approve  step r needs P.release
                 distinct  resilient 1 }
    """)
    conds = {i.name: i.formula.k for i in prog.invariants}
    assert conds == {"D[a1,a2]": 3, "D[r]": 2, "D[a1,a2,r]": 4}


def test_role_edits():
    from governor.symbolic import bounded_attack, prune_implied
    prog = load((EXAMPLES / "role_edits.acc").read_text())
    prune_implied(prog)  # as the report does
    broken = {(r.rule.name, r.invariant.name) for r in check_all(prog) if r.status != "preserved"}
    assert broken == {
        ("AppOwner.appoint_Auditor", "FourEyes"),
        ("AppOwner.appoint_Auditor", "ReleaseApart"),
        ("RoleOwner.add_Payments.approve_to_Auditor", "ReleaseApart"),
        ("RoleOwner.add_Payments.initiate_to_Treasurer", "FourEyes"),
        ("RoleOwner.add_Payments.initiate_to_Treasurer", "ReleaseApart"),
        ("RoleOwner.drop_Payments.release_from_Treasurer", "PaymentRun[release]"),
    }
    init = load_snapshot(prog, EXAMPLES / "role_edits_snapshot.json")
    rules = {r.name: r for r in prog.rules}
    four_eyes = next(i for i in prog.invariants if i.name == "FourEyes")
    # harmless today, unsafe after a role edit: needs exactly two steps
    assert bounded_attack(prog, init, 1, four_eyes, last=rules["AppOwner.appoint_Auditor"]) is None
    plan = bounded_attack(prog, init, 2, four_eyes, last=rules["AppOwner.appoint_Auditor"])
    assert [r.name for r, _ in plan] == ["RoleOwner.add_Payments.approve_to_Auditor",
                                         "AppOwner.appoint_Auditor"]


def test_role_edit_reaches_inheriting_roles():
    prog = load("""
        service P { levels: a, b }
        role Base grants P.a
        role Senior inherits Base
        invariant X: no p. p has P.a and p has P.b
        admin rule edit(actor) { effect Base now grants P.b }
    """)
    st = State(("s",), member=frozenset({("s", "Senior")}), role_grants=prog.initial_grants)
    rule = prog.rules[0]
    after = apply(st, rule, {"actor": "s"}, prog)
    assert violated(prog, st) == [] and [i.name for i in violated(prog, after)] == ["X"]


def test_nobody_enriches_a_role_they_hold():
    prog = load("""
        service P { levels: a, b }
        role T grants P.a
        role Editor can add P.b to T
    """)
    rule = prog.rules[0]
    holds_t = State(("e",), member=frozenset({("e", "Editor"), ("e", "T")}))
    other = State(("e", "x"), member=frozenset({("e", "Editor"), ("x", "T")}))
    assert not enabled(prog, holds_t, rule, {"actor": "e"})
    assert enabled(prog, other, rule, {"actor": "e"})


def test_exceptions_waive_only_what_they_name():
    from governor.symbolic import check_events, prune_implied
    prog = load((EXAMPLES / "exceptions.acc").read_text())
    prune_implied(prog)
    s = {(r.rule.name, r.invariant.name): r.status for r in check_all(prog)}
    emergency = ["Admin.grant_Payments.approve_as_Emergency", "Admin.grant_Payments.initiate_as_Emergency"]
    for rule in emergency:
        assert s[(rule, "FourEyes")] == s[(rule, "ReleaseApart")] == "preserved"  # waived
        assert s[(rule, "NoTotalControl")] == "cti"                               # not waived
    # expiry can always happen: it never breaks anything beyond resilience
    assert all(r.status == "preserved" for r in check_events(prog) if r.rule.name.endswith(".expires"))
    init = load_snapshot(prog, EXAMPLES / "exceptions_snapshot.json")
    assert violated(prog, init) == []  # rob: releaser with emergency approve, waived


def test_waiver_semantics():
    prog = load("""
        service P { levels: a, b }
        invariant Split: no p. p has P.a and p has P.b
        exception E { waives Split }
        exception C { }
    """)
    base = frozenset({("x", ("P", "a"))})
    by_e = State(("x",), direct=base, xdirect=frozenset({("x", "E", ("P", "b"))}))
    by_c = State(("x",), direct=base, xdirect=frozenset({("x", "C", ("P", "b"))}))
    assert violated(prog, by_e) == []
    assert [i.name for i in violated(prog, by_c)] == ["Split"]


def test_duties_ignore_exception_access_unless_covering():
    prog = load("""
        service P { levels: a }
        duty D { step s needs P.a }
        exception E { }
        exception C { covers duties }
    """)
    only_e = State(("x",), xdirect=frozenset({("x", "E", ("P", "a"))}))
    only_c = State(("x",), xdirect=frozenset({("x", "C", ("P", "a"))}))
    assert [i.name for i in violated(prog, only_e)] == ["D[s]"]
    assert violated(prog, only_c) == []


def test_diff_reports_regressions_and_fixes():
    from governor.cli import diff
    old = load((EXAMPLES / "payments.acc").read_text())
    new = load((EXAMPLES / "payments_v2.acc").read_text())
    out = io.StringIO()
    assert diff(old, new, out) == 3
    text = out.getvalue()
    assert "✓ admin rule revoke_release can break Coverage" in text
    assert "✗ event PaymentsConsole.grants_Payments.approve can break FourEyes" in text
    assert diff(old, old, io.StringIO()) == 0


def test_channel_is_an_event_per_grant():
    prog = load("""
        service P { levels: a }
        role R grants P.a
        channel Console { grants P.a  assigns R }
    """)
    assert sorted(e.name for e in prog.events) == ["Console.assigns_R", "Console.grants_P.a"]


def test_duty_compiler_matches_the_lean_definition():
    """The Python compiler must emit, for every non-empty set of steps T, the
    condition `at least |T| + s` over the needs in T (Lean: `dutyCondition`),
    keeping per set of distinct needs only the strongest (Lean: `atLeast_mono`)."""
    import itertools
    import random
    from governor.syntax import Has, Or
    rng = random.Random(5)
    levels = ["a", "b", "c"]
    for _ in range(200):
        n, s = rng.randint(1, 4), rng.randint(0, 2)
        needs = [rng.choice(levels) for _ in range(n)]
        steps = "  ".join(f"step t{i} needs P.{l}" for i, l in enumerate(needs))
        distinct = rng.random() < 0.7
        prog = load(f"service P {{ levels: a, b, c }}\n"
                    f"duty D {{ {steps} {'distinct' if distinct else ''} resilient {s} }}")
        got = set()
        for inv in prog.invariants:
            body = inv.formula.body
            atoms = body.parts if isinstance(body, Or) else (body,)
            got.add((frozenset(a.perm[1] for a in atoms), inv.formula.k))
        subsets = ([c for size in range(1, n + 1) for c in itertools.combinations(range(n), size)]
                   if distinct else [(i,) for i in range(n)])
        spec: dict = {}
        for T in subsets:
            key = frozenset(needs[i] for i in T)
            k = (len(T) if distinct else 1) + s
            spec[key] = max(spec.get(key, 0), k)
        assert got == set(spec.items()), (needs, distinct, s)


@pytest.mark.parametrize("example", ["payment_run", "treasury", "approvals", "role_edits", "exceptions"])
def test_pruned_conditions_meet_the_lean_hypotheses(example):
    """Every condition the tool prunes must satisfy `prune_sound`'s hypotheses
    (lean/Governor/Prune.lean): a set D of its steps with pairwise disjoint
    holders, |D|*(1+s) >= |T|+s, and D's single-step conditions kept."""
    import itertools
    from governor.symbolic import prune_implied
    from governor.syntax import Or
    prog = load((EXAMPLES / f"{example}.acc").read_text())
    implied = prune_implied(prog)
    assert implied, "the example should exercise pruning"
    by_name = {i.name: i for i in prog.invariants}
    kept_single = {}
    for i in prog.invariants:
        if i.origin and i.n_steps == 1 and i.name not in implied:
            kept_single.setdefault(i.origin, set()).add((i.formula.body, i.formula.k))
    from governor.symbolic import Encoder, _quantifier
    import z3
    enc = Encoder(prog)
    universal = [i for i in prog.invariants if _quantifier(i.formula, True) == "A"]

    def disjoint(a, b):
        s = enc.solver()
        s.add(enc.invariants(enc.pre, universal))
        x = enc.var("x")
        s.add(enc.formula(a, enc.pre, {"p": x}), enc.formula(b, enc.pre, {"p": x}))
        return s.check() == z3.unsat

    for name in implied:
        inv = by_name[name]
        atoms, k, s = inv.formula.body.parts, inv.formula.k, inv.slack
        witnesses = [c for size in range(1, len(atoms) + 1) for c in itertools.combinations(atoms, size)
                     if all(disjoint(a, b) for a, b in itertools.combinations(c, 2))
                     and len(c) * (1 + s) >= k]
        assert witnesses, name
        singles = kept_single[inv.origin]
        assert any(all(any(body == a and kk >= 1 + s for body, kk in singles) for a in d)
                   for d in witnesses), name


def _bank(kind, **kw):
    """One branch of the regenerated bank ARBAC policy (scripts/bank_arbac.py)."""
    import importlib.util
    spec = importlib.util.spec_from_file_location(
        "bank_arbac", Path(__file__).parent.parent / "scripts" / "bank_arbac.py")
    gen = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(gen)
    gen.BRANCHES = ["B01"]
    return load(gen.generate(False) if kind == "faithful" else gen.generate_native(**kw)), gen


def test_bank_arbac_findings():
    prog, gen = _bank("faithful")
    broken = {(r.rule.name.split("[")[0], r.invariant.group)
              for r in check_all(prog) if r.status != "preserved"}
    expected = set()
    for d in gen.DIVISIONS:
        # Case-1 rules (no other junior role held) ignore managerial roles.
        expected |= {(f"assign_{d}_{r}_1", f"ManagersApart_{d}") for r in gen.JUNIOR}
        # Senior inherits Junior: Senior plus two of {Special, Asst, Clerk}
        # is 3 assigned but 4 effective roles; each set completed by any member.
        for pair in itertools.combinations(["Special", "Asst", "Clerk"], 2):
            held = {"Senior", *pair}
            for last in held:
                others = [x for x in gen.JUNIOR if x != last]
                combos = [c for k in range(3) for c in itertools.combinations(others, k)]
                n = combos.index(tuple(x for x in others if x in held - {last})) + 1
                expected.add((f"assign_{d}_{last}_{n}", f"EffectiveSoP_{d}"))
    assert broken == expected  # the designed SoP bound itself holds everywhere
    init = load_snapshot(prog, EXAMPLES / "bank_arbac" / "bank1_snapshot.json")
    assert violated(prog, init) == []


def test_bank_native_verifies_and_unguarded_revocation_breaks_duties():
    from governor.symbolic import check_degraded, check_events
    prog, _ = _bank("native")
    assert {r.status for r in check_all(prog) + check_events(prog)} == {"preserved"}
    assert {r.status for _, r in check_degraded(prog)} <= {"preserved"}
    loose, _ = _bank("native", guarded_revoke=False)
    broken = {(r.rule.name.split("[")[0], r.invariant.origin)
              for r in check_all(loose) if r.status != "preserved"}
    assert {(f"revoke_FA_{r}", "FA_Work") for r in ("HOD", "GM", "Clerk")} <= broken


def test_symmetry_reduction_agrees_with_checking_every_instance():
    import dataclasses
    from governor.symbolic import check_events
    _, gen = _bank("faithful")
    gen.BRANCHES = ["B01", "B02"]
    progs = [load((EXAMPLES / "branches.acc").read_text()), load(gen.generate(False))]
    for prog in progs:
        assert prog.symmetric, "policy names no unit, so siblings are interchangeable"
        plain = dataclasses.replace(prog, symmetric={})
        for run in (check_all, check_events):
            got = {(r.rule.name, r.invariant.name): r.status for r in run(prog)}
            want = {(r.rule.name, r.invariant.name): r.status for r in run(plain)}
            assert got == want
        for r in check_all(prog):  # transferred counterexamples are genuine
            if r.status == "cti":
                assert enabled(prog, r.cti, r.rule, r.binding)
                assert not violated(prog, r.cti)


def test_naming_a_unit_disables_symmetry():
    assert not load((EXAMPLES / "scoped.acc").read_text()).symmetric  # `at Bank`


DATASETS = Path(__file__).parent.parent / "datasets"
needs_sap = pytest.mark.skipif(not (DATASETS / "sap").exists(),
                               reason="run scripts/fetch_datasets.sh")
needs_vac = pytest.mark.skipif(not (DATASETS / "vac").exists(),
                               reason="run scripts/fetch_datasets.sh")


def _sap():
    """The public SAP-format SoD material (scripts/sap_sod.py)."""
    import importlib.util
    spec = importlib.util.spec_from_file_location(
        "sap_sod", Path(__file__).parent.parent / "scripts" / "sap_sod.py")
    gen = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(gen)
    return gen, gen.build()


@needs_sap
def test_sap_ruleset_lint_finds_single_transaction_risks():
    from governor.model import self_conflicting_roles
    gen, rs = _sap()
    assert (len(rs["risks"]), len(rs["functions"])) == (25, 43)
    lint = set(self_conflicting_roles(load(gen.lint_policy(rs))))
    assert lint == {("Probe_CAT4", "HCM_02"), ("Probe_F_04", "PTP_03"), ("Probe_ME28", "PTP_04"),
                    ("Probe_ME29N", "PTP_04"), ("Probe_STMS", "SYS_02")}
    # Security Admin as SYS-01 defines it is the SYS-03 conflict.
    assert ("Fn_SCAD", "SYS_03") in set(self_conflicting_roles(load(gen.staff_policy(rs))))
    fixed, _ = gen.repaired(rs)
    assert not self_conflicting_roles(load(gen.staff_policy(fixed)))


@needs_sap
def test_sap_headcount():
    from governor.symbolic import Encoder
    gen, rs = _sap()

    def sat(n, res, named=False):
        return Encoder(load(gen.function_policy(rs, n, res, named=named))).invariants_satisfiable()

    assert sat(2, 0)[0] == "unsat" and sat(3, 0)[0] == "sat"
    answer, core = sat(5, 1)            # Z3 alone says unknown; finite search decides it
    assert answer == "unsat" and {"PTP_01", "PTP_02", "PTP_03", "Headcount"} <= set(core)
    assert sat(6, 1)[0] == "sat"
    assert sat(3, 0, True)[0] == "unsat" and sat(4, 0, True)[0] == "sat"


@needs_sap
def test_sap_function_level_risk_analysis_is_not_enough():
    gen, rs = _sap()
    art, _ = gen.repaired(gen.only(rs, "article"))
    tcode = load(gen.admin_policy(art, "tcode", True, False))
    assert {r.status for r in check_all(tcode)} == {"preserved"}
    fn = load(gen.admin_policy(art, "function", True, False))
    broken = {(r.rule.name, r.invariant.name) for r in check_all(fn) if r.status != "preserved"}
    assert len(broken) == 39
    # An AP invoice clerk (VINV grants F-02, FB60) given GL master data has FIN-01.
    assert ("assign_GLMD", "FIN_01") in broken


def _arbac():
    import importlib.util
    spec = importlib.util.spec_from_file_location(
        "arbac_bench", Path(__file__).parent.parent / "scripts" / "arbac_bench.py")
    gen = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(gen)
    return gen


@needs_vac
def test_ccs2007_smer_breaks_through_inheritance():
    gen = _arbac()
    pol = gen.parse_ccs((gen.CCS / "university_policy.txt").read_text())
    prog = load(gen.governor_ccs(pol, "university"))
    broken = {(r.rule.name, r.invariant.name) for r in check_all(prog) if r.status != "preserved"}
    assert broken == {
        ("assign1_Undergrad", "SMER_Undergrad_Grad"), ("assign7_Grad", "SMER_Undergrad_Grad"),
        # RA, DeanOfAdmissions and Provost are not in any SMER pair; their juniors are.
        ("assign6_RA", "SMER_Undergrad_Grad"),
        ("assign12_AdmissionsOfficer", "SMER_AdmissionsOfficer_GradAdmissionsCommittee"),
        ("assign13_GradAdmissionsCommittee", "SMER_AdmissionsOfficer_GradAdmissionsCommittee"),
        ("assign21_DeanOfAdmissions", "SMER_AdmissionsOfficer_GradAdmissionsCommittee"),
        ("assign27_Provost", "SMER_AdmissionsOfficer_GradAdmissionsCommittee"),
    }
    enforced = load(gen.governor_ccs(pol, "university", enforce_smer=True))
    assert {r.status for r in check_all(enforced)} == {"preserved"}


@needs_vac
def test_ccs2007_unreachability_proofs(tmp_path):
    """Hints from the fixpoint make every invariant inductive and hold initially, so the
    goal is unreachable; this covers two queries whose published answer is "yes"."""
    gen = _arbac()
    for policy, k in [("healthcare_policy.txt", 2), ("university_policy.txt", 1),
                      ("university_policy.txt", 3)]:
        pol = gen.parse_ccs((gen.CCS / policy).read_text())
        q = pol["queries"][k - 1]
        init = {f"u{i}": rs for i, rs in enumerate(q["users"])}
        hints = gen.unreachability_hints(pol["juniors"], pol["ca"], init, f"u{q['target']}",
                                         q["goal"])
        src = (gen.governor_ccs(pol, policy, queries=True, enforce_smer=True)
               + "\n".join(hints) + "\n" + gen.query_goal(q["goal"]) + "\n")
        prog = load(src)
        assert {r.status for r in check_all(prog)} == {"preserved"}
        snap = tmp_path / f"{policy}_{k}.json"
        snap.write_text(json.dumps(gen.query_snapshot(q)))
        assert not violated(prog, load_snapshot(prog, snap))


def test_sap_import(tmp_path):
    """SAP table exports: locked and expired users and expired assignments are left out,
    patterns and ranges of transactions are expanded, composite roles inherit."""
    from datetime import date
    from governor.importers.sap import import_sap
    fixtures = Path(__file__).parent / "fixtures" / "sap_export"
    policy, snap = import_sap(fixtures, fixtures / "ruleset.json", date(2025, 6, 1))
    assert snap == {"people": {"ALICE": {"roles": ["Z_AP_CLERK", "Z_AP_PAYMENTS"]},
                               "BOB": {"roles": ["Z_AP_CLERK"]},
                               "ERIN": {"roles": ["Z_PURCH_ALL"]}}}
    assert "role Z_VENDOR_MAINT grants SAP.XK01, SAP.XK02" in policy
    assert "role Z_PURCH_ALL inherits Z_PO_CREATE, Z_PO_RELEASE" in policy
    prog = load(policy)
    path = tmp_path / "snap.json"
    path.write_text(json.dumps(snap))
    assert {i.name for i in violated(prog, load_snapshot(prog, path))} == {"PTP_03", "PTP_04"}


def test_entra_import(tmp_path):
    """Entra ID: nested groups inherit, group app roles are role grants, user app roles
    are direct grants, disabled accounts are left out."""
    from governor.importers.entra import import_entra
    policy, snap = import_entra(Path(__file__).parent / "fixtures" / "entra_export.json")
    assert "role Treasury_Leads grants Payments.approve inherits Payments_Makers" in policy
    assert set(snap["people"]) == {"ana", "ben", "ops"}
    prog = load(policy + "\ninvariant FourEyes: no p. p has Payments.initiate and p has Payments.approve\n")
    path = tmp_path / "snap.json"
    path.write_text(json.dumps(snap))
    st = load_snapshot(prog, path)
    four = next(i for i in prog.invariants if i.name == "FourEyes")
    breaking = {p for p in st.persons
                if not holds(prog, State((p,), st.direct, st.member), four.formula, {})}
    assert breaking == {"ana", "ops"}   # ana by a direct grant, ops through group nesting


def test_generic_csv_import():
    from governor.importers.generic import import_generic
    policy, snap = import_generic(Path(__file__).parent / "fixtures" / "iga_export")
    assert "role AP_Lead inherits AP_Clerk, AP_Payer" in policy
    assert snap == {"people": {"ana": {"roles": ["AP_Clerk"]}, "ben": {"roles": ["AP_Lead"]}}}
    prog = load(policy + "\ninvariant InvoicePay: no p. p has SAP.MIRO and p has SAP.F110\n")
    assert ("AP_Lead", "InvoicePay") in set(self_conflicting_roles(prog))


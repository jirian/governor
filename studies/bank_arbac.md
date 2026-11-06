# Case study: the 18-branch bank ARBAC policy

As of 2026-11-19. Jayaraman, Ganesh, Tripunitara, Rinard and Chapin, "ARBAC Policy for a Large
Multi-National Bank" ([arXiv 1110.2849](https://arxiv.org/abs/1110.2849)), is the only published
ARBAC policy modelled on a bank. It extends the Dresdner Bank branch of Schaad et al. (SACMAT 2001)
to 18 branches.

## Source

The policy file itself is lost:
- the authors' page (`kjayaram.mysite.syr.edu/mohawk`) is archived, but the case-study PDF it
  links returns 404;
- the Mohawk Google Code project, recovered from Google's archive (source and `testcases.tar.gz`),
  contains only the synthetic test suites.

The report specifies the construction completely, however, so `scripts/bank_arbac.py` regenerates
it. The regenerated policy has:
- 594 roles: per branch, Employee, four division roles (FA, ST, OB, SE), and per division two
  managerial roles (HOD, GM) and five non-managerial roles;
- the hierarchy of Figure 1;
- the can_assign rules of Section 3 (11 per non-managerial role, as in Table 2, and one per
  managerial role) and an unconditional can_revoke for every role.

Two assumptions are needed, because the report leaves them open: Admin assigns Employee
unconditionally, and assigns a division role to any Employee of the same branch.

## Encoding

ARBAC preconditions are about *assigned* roles. Governor's `p in R` follows inheritance, so the
faithful translation keeps roles flat (`in` means assigned). The hierarchy appears in the
invariants that are about effective membership, as "assigned R or any role above R". The policy
has no permissions, so none are invented.

| Version | File | Declared rules | Ground rules |
|---|---|---|---|
| ARBAC original | (lost) | 4,104 can_assign + 594 can_revoke, plus unstated Employee/division rules | — |
| Faithful, one rule per branch | `bank18_literal.acc` | 4,788 | 4,788 |
| Faithful, generic over the branch | `bank18.acc` | 266 | 4,788 |
| Governor style | `bank18_native.acc` | 66 | 1,188 |

`unit u` parameters remove the 18-fold copying. The Governor-style version also replaces the 11
enumerated preconditions per role (Table 2) with one guard. ARBAC needs the enumeration because
it has no negation of a conjunction; Governor states the bound directly.

## Properties

The report states the intent in prose. Each statement became an invariant per division, for
every branch (`forall unit u`):
- **SoP:** nobody is *assigned* 4 of the 5 non-managerial roles. This is the report's
  ⟨{…}, 3⟩ constraint, and the property its safety queries test.
- **ManagersApart:** "a user assigned to any of the non-managerial roles cannot be assigned to a
  managerial role" (Section 3).
- **EffectiveSoP:** below management, nobody *effectively* holds 4 of the 5 roles through the
  hierarchy. This is SoP read as a statement about what people can do.

## Findings on the original policy

1. **SoP holds.** Every rule preserves it, in every state and every branch, so the report's two
   safety queries ("four roles in any branch" and "in all branches") are answered at once. Mohawk
   needs a separate encoding with helper roles for each query.
2. **ManagersApart is violated.** The order matters:
   - the managerial rules require no non-managerial role;
   - the "case 1" rules (the first row of Table 2, one per non-managerial role) do not require
     the absence of a managerial role.

   So an Admin can appoint someone HOD and then make them Clerk. That is 5 rules per division.
   The fix is one more negative precondition on each case-1 rule.
3. **The bound is weaker than it looks.** Senior inherits Junior, so someone assigned Senior and
   two of {Special, Asst, Clerk} holds only 3 assigned roles but 4 effective ones. Exactly 9
   rules per division complete such a set: 3 sets, each completed by any of its 3 members. Whether
   this matters depends on what the 4-role bound was meant to protect. The report argues SoP as
   preventing one person from "obtaining all the privileges necessary", which effective
   membership measures; assigned membership does not.
4. **Admin can administer themselves.** No rule excludes actor = p. All 233 assignment rules let
   an Admin give themselves any branch role. ARBAC's separate administration keeps Admin out of
   the regular roles, but nothing in the rules enforces that.

Findings 2 and 3 need no snapshot: the inductive check reports them for every branch, with a
counterexample state.

Both are also reachable from a concrete four-person branch: an Admin, a HOD, a member of staff
holding Senior and Special, and a new hire.
- **ManagersApart:** all 5 case-1 rules break it in one step, applied to the HOD.
- **EffectiveSoP:** 6 of its 9 rules break it within two steps, applied to the member of staff.
  The other 3 need a starting combination this branch does not have.

## What ARBAC cannot say: duties

The Governor-style version adds what a bank would want and ARBAC cannot express: every division
of every branch must be able to do its work with maker–checker and one person absent.

```
duty FA_Work {
  step prepare needs FA_Clerk
  step approve needs FA_GM
  distinct
  resilient 1
  per unit
}
```

This compiles (Hall) to: at least 2 people can approve, at least 2 can prepare, and at least 3
can do one or the other, in each branch.

- **With the original unconditional revocation** (`bank18_native_unguarded.acc`), revoking HOD,
  GM or Clerk breaks the duty. The Admin can always remove the last approver.
- **With guarded revocation** (a revocation needs 3 other preparers and 2 other approvers to
  remain), `bank18_native.acc` verifies completely:
  - every admin rule preserves SoP and every duty condition;
  - the `leaver` event (someone leaves the bank) stays within the duty's resilience;
  - degraded mode holds: every rule stays safe after an absence.

While writing the Governor-style version, the checker also caught a mistake of ours.
Demoting a manager who still held non-managerial roles could leave them with 4 of 5.
Demotion now ends the division's non-managerial roles as well.

## Scale

Run on one core, with all checker changes below. "Inductive" is the rule × invariant (and
duty condition) matrix. "Total" adds the sanity checks, events, degraded mode and the report.

| Version | Branches | Ground rules | Pairs | Inductive | Total | Outcome |
|---|---|---|---|---|---|---|
| faithful | 1 | 266 | 3,192 | 4.5 s | 7 s | 289 problems |
| faithful | 4 | 1,064 | 52,136 | 5.8 s | 10 s | 1,156 problems |
| faithful | 8 | 2,128 | 206,416 | 9.3 s | 15 s | 2,312 problems |
| faithful | 18 | 4,788 | 1,038,996 | 27 s | 41 s | 5,202 problems |
| Governor style | 1 | 66 | 1,056 | 1.1 s | 3 s | verified |
| Governor style | 4 | 264 | 17,160 | 1.2 s | 8 s | verified |
| Governor style | 8 | 528 | 68,112 | 1.4 s | 20 s | verified |
| Governor style | 18 | 1,188 | 343,332 | 3.7 s | 161 s | verified |
| unconditional revoke | 1 | 66 | 1,056 | 1.5 s | 4 s | 20 problems |
| unconditional revoke | 8 | 528 | 68,112 | 33 s | 77 s | 160 problems |
| unconditional revoke | 18 | 1,188 | 343,332 | 249 s | 591 s | 360 problems |

Problems scale exactly with the number of branches: the same findings in every branch.

Before these changes, the faithful version at 18 branches took 1,015 s, and the Governor-style
version took 1,851 s.

The two versions with duties still grow faster than linearly in total. The concrete checks of
completed and transferred states evaluate every branch's invariants, and the completion state
has staff in every branch. The inductive matrix itself stays nearly flat. Where counterexamples
exist (unconditional revoke), each orbit's counterexample is found, minimized and re-validated
on states that grow with the number of branches.

## Checker changes made for this study

At 18 branches the first run did not finish within 15 minutes. Four changes followed, all
sound:
1. **`forall unit u` invariants are split** into one invariant per unit, reported under the
   declared name. The frame rule then skips every branch a rule does not touch.
2. **Footprints and write sets are cached** per formula and rule.
3. **Sliced counterexamples are validated concretely.** If the pre-state of a sliced model
   satisfies every invariant under the concrete semantics, it is a real counterexample, and the
   query with all invariants is skipped.
4. **The sanity checks are sliced too.** "Can this rule fire?" and "can the actor grant to
   themselves?" use the same scheme.
5. **Sliced models are completed concretely.** A model of a sliced query says nothing about the
   atoms it did not read, such as other branches' duty lower bounds. So the checker adds the
   people of one state that satisfies every invariant, keeping that state's facts on exactly
   those atoms, and re-checks everything concretely: every invariant, the guard and the broken
   post-state. Only if that fails does it fall back to the full query.

   The full query is what blew up with duties. A few hundred lower bounds make Z3 count
   pigeonholes: at 4 branches the native version took more than 15 minutes before this change
   and 56 s after.
6. **Symmetry over interchangeable units.** Nothing in either bank policy names a branch:
   branches are reached only through `unit u` parameters and `forall unit u`. Permuting the
   branches therefore maps the program to itself. The loader decides this syntactically: no
   unit constant in any formula or effect, and no exceptions. It then treats sibling leaf units
   as interchangeable. Each check is solved once per orbit: the declared rule, the declared
   invariant, the level, and the pattern of units up to permutation. The result is transferred
   by renaming units. Transferred counterexamples are re-checked concretely, so a reported one
   is always genuine; transferred proofs rely on the symmetry argument, which is not yet in
   Lean. A test compares the results with symmetry on and off, pair by pair, on `branches.acc`
   and a two-branch bank.
7. **Smaller completion state.** The valid state used for completion is shrunk once. Removing
   a fact can only break invariants that read it, so only those are re-checked, and removals
   go in halving batches. This took 164 s at 8 branches before the change and 12 s after.

The report now has one row per declared rule and one column per declared invariant.

## Threats

- **The policy is a reconstruction.** Where the report is explicit, the reconstruction is exact.
  The Employee and division assignment rules are our assumption. Findings 2–4 do not depend on
  them.
- **Fidelity to Table 2.** The report names "FA-Specialist" in the text and "FA-Special" in
  Table 1. We follow Table 1. Table 2 enumerates the combinations for FA-Clerk only, and the
  other roles follow "the same procedure".
- **It is a designed policy, not production data.** It is credible as a structural stand-in,
  not as evidence of how often these bugs occur in practice.

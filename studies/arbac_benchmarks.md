# ARBAC benchmarks: ccs2007 and Mohawk

As of 2026-11-20. Translations come from `scripts/arbac_bench.py`, answers and timings from
`scripts/arbac_run.py`, and the tests are `tests/test_governor.py -k ccs2007`.

## What is being compared

**Different questions.** ARBAC analyzers (Mohawk, VAC, ASASPTIME, Stoller et al.'s tool) answer
**user-role reachability**: from an initial assignment, can administrators acting under the
rules put a given user into a given role? Governor's core check answers something else: every
rule preserves every invariant, from every state that satisfies them all. Reachability is the
special case "the target never gets the goal role", relative to one initial state.

Governor answers a reachability query in two ways:

- **Reachable.** Bounded search from the snapshot finds a plan, which is replayed concretely
  before it is reported.
- **Unreachable.** Governor proves an inductive invariant that excludes the goal and holds
  initially. Governor doesn't infer that invariant. A 30-line over-approximating fixpoint
  (`unreachability_hints`) proposes it, and Governor checks it, so the fixpoint's correctness
  doesn't matter for soundness:
  - roles nobody can ever be assigned, computed with negative preconditions ignored;
  - roles the target user can never be assigned.

  When the fixpoint finds the goal over-approximately reachable but no plan exists, the answer
  is "no plan within k steps", which is not a proof.

**Translation** (ARBAC to Governor):
- `can_assign(a, pre, t)` becomes an admin rule:
  - `actor in a`;
  - each literal of `pre`, as `p in r` or `not p in r`;
  - the effect `p joins t`.
  Self-assignment is allowed, as in ARBAC.
- `can_revoke(a, t)` becomes a rule with `p leaves t` (weak revocation).
- The hierarchy becomes `inherits`. Governor's `p in r` counts implicit membership, which is
  how preconditions and goals work in hierarchical ARBAC.
- `SMER(a, b)` becomes the invariant `no p. p in a and p in b`. In query mode, it is also
  enforced as guards: joining `t` is refused if `t` or a junior of `t` conflicts with a role
  the user already effectively holds.
- The query's target user carries a marker role `Target`, which no rule assigns. The goal is
  the invariant `no p. p in Target and p in g1 and ...`.

## ccs2007: Stoller et al.'s hand-written policies

The policies are the healthcare and university policies from Stoller, Yang, Ramakrishnan and
Gofman (CCS 2007), as shipped with VAC: 13 and 32 roles; 13 and 28 `can_assign` rules; 2 SMER
constraints each. The "extend" variant has 34 roles, 30 rules and 5 SMER constraints.

### SMER without enforcement

The question is which rules can break a SMER constraint. Each check takes about a second.

| Policy | Rules that can break a SMER | Through inheritance only |
| --- | --- | --- |
| healthcare | 4 (assign Receptionist, Doctor, PrimaryDoctor, Patient) | 0 |
| university | 7 | **3** |
| university_extend | 15 (rule, SMER) pairs | **8** |

The "through inheritance only" rules assign a role that appears in no SMER pair. The violation
comes from a junior of that role:

- **`can_assign(Faculty, Student, RA)`** makes an undergraduate an RA. RA inherits Grad, which
  breaks SMER(Undergrad, Grad).
- **`can_assign(President, true, DeanOfAdmissions)`** and **`can_assign(President, Professor
  and not DeptChair, Provost)`** break SMER(AdmissionsOfficer, GradAdmissionsCommittee). The
  chain is Provost > DeanOfAdmissions > AdmissionsOfficer.
- **In the extended policy,** Undergrad and Grad inherit Student, so assigning either of them
  breaks SMER(ProjectDirector, Student) and SMER(Student, Supervisor).

The source anticipates this ("recall that SMER constraints take implicit role membership into
account"). But its own description of the hierarchy-free version lists the SMER constraints
as `SMER(Undergrad, Grad)` and `SMER(r, GradAdmissionsCommittee) for r in [AdmissionsOfficer,
President]`. That expands the second constraint over AdmissionsOfficer's seniors but not the
first over Grad's seniors (TA, RA) or Undergrad's senior (Grader). A hierarchy-free analysis
of that version would therefore accept making an undergraduate an RA.

With SMER enforced as guards over effective membership (`enforce_smer=True`), every rule
preserves every SMER (test `test_ccs2007_smer_breaks_through_inheritance`).

### Reachability queries

The queries come from each policy's `[QUERY]` section. The expected answers are from the
"sample analysis questions" in `res/*.txt`.

| Query | Published answer | Governor | Time |
| --- | --- | --- | --- |
| healthcare q1 `reach[](0, Doctor Nurse)` | (none) | unreachable, **proved** | 0.2 s |
| healthcare q2 `reach[Doctor][](1, PatientWithTPC)` | yes | unreachable, **proved** | 0.2 s |
| university q1 `reach[Faculty][Undergrad](1, HonorsStudent)` | no | unreachable, proved | 0.8 s |
| university q2 `reach[DeptChair][Undergrad](1, HonorsStudent)` | yes | reachable, 2 steps | 2.3 s |
| university q3 `reach[DeptChair][Faculty][Student](2, HonorsStudent)` | yes | unreachable, **proved** | 0.9 s |
| university q4 `reach[Provost][DeptChair](1, Dean)` | no | no plan within 4 steps | 11 s |
| university q5 `reach[Provost][Professor DeptChair](1, Dean)` | yes | reachable, 2 steps | 7.7 s |
| university q6 `reach[President][Professor DeptChair](1, DeptChair Dean)` | yes | reachable, 2 steps | 3.8 s |

The extended policy gives the same answers.

**Disagreements.** Governor disagrees with the published answer twice, and both times it has a
proof:

- **healthcare q2.** The published plan is "the Doctor assigns himself to ThirdParty and then
  assigns the target user to PatientWithTPC". But `can_assign(ThirdParty, Patient,
  PatientWithTPC)` requires the target to be a Patient. Only a Receptionist assigns Patient,
  only a Manager assigns Receptionist, and nobody can become a Manager. The answer would be yes
  under the commented-out hierarchy edge `Patient > PatientWithTPC`, or with the target
  starting in Patient.
- **university q3.** The published "yes" is for a variant with an added "not DeptChair"
  precondition, and its text has the target "initially in Student". HonorsStudent requires
  Undergrad, which only an AdmissionsOfficer assigns. Nobody in the query is one or can become
  one (DeanOfAdmissions, then President). The answer would be yes if the target started in
  Undergrad.

Either the published answers assume a different initial state from the `[QUERY]` lines, or
they are mistaken. We report the disagreement, not a verdict.

**q4** depends on a negative precondition and on weak revocation. Removing DeptChair also
removes the implied Professor, which assignment to Dean requires. The fixpoint ignores
negative preconditions, so it proposes no invariant, and Governor can only report "no plan
within 4 steps".

## Mohawk

The tests are Jayaraman et al.'s generated benchmark, from the Google Code archive. It has
three suites of 11 tests each:
- **positive:** positive preconditions only;
- **mixed:** with negative preconditions;
- **mixednocr:** mixed, without revocation.

Sizes run from 4 roles and 9 rules up to 80,001 roles and about 354,000 rules. One user is
initially assigned (the administrator), and the query asks whether one fresh user can reach
one role.

RESULTS-MOHAWK

**Checker change: smaller search encodings.** Two changes made bounded search scale:
- **Writers only.** Each state atom's next value is chosen only among the rules that write it,
  with the old value as the default. Before, every atom had an if-chain over every rule.
- **Cone of influence** (`_cone`). The search keeps only the rules that write an atom the goal
  reads, closed under the atoms their guards read. A rule outside the cone writes only atoms
  outside it, so dropping it changes neither which cone rules are enabled nor the values of the
  cone's atoms. Plans project onto the cone, and every cone plan is a plan.

On Mohawk the cone is the whole policy: every role feeds the goal. The cone matters for
policies whose invariants read few atoms. The writers-only encoding took mixed test 4 from
16 s to 2.8 s through the CLI, with the same plan. Every plan is still replayed concretely.

## Threats

- **Translation.** Our translation of ARBAC semantics follows the source descriptions. Mohawk
  rules with administrator `FALSE` are dropped (never applicable).
- **Search people.** The bounded search uses only the people in the snapshot: users holding a
  role initially, plus the target. A plan found this way is a plan in the full system, because
  the other users start empty and the rules test only the actor and p. "No plan within k
  steps" is relative to those people.
- **No head-to-head runs.** Mohawk needs NuSMV and VAC needs its bundled libraries; we have not
  run either.

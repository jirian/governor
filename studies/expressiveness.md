# Expressiveness study and uncontrollable events

As of 2026-10-29. The study collected 30 access-control requirements from public sources and
classified each by what the language needs to express it. The ones with structural content were
then encoded as a treasury case study (`examples/treasury.acc`).

**Result:** none of the 30 requirements needed a construct outside the decidable fragment (EPR).
- 17 are fully expressible: 15 with the language as it was, and 2 after small extensions made in
  this study.
- 6 are partly expressible: the entitlement part fits, and the rest is request-time or process
  logic.
- 2 need an extension with a known decidable design (accounts vs. people).
- 5 are out of scope by design.

## Corpus

Sources:
- **T:** a treasury SoD guide ([Monetizely](https://www.getmonetizely.com/articles/currency-reset-how-do-you-set-up-effective-segregation-of-duties-for-treasury-transfers)).
- **D:** [DORA RTS Art. 21](https://www.springlex.eu/en/packages/dora/rts-rmf-regulation/article-21/).
- **N:** [NIST SP 800-53 AC-5](https://csf.tools/reference/nist-sp-800-53/r5/ac/ac-5/).
- **A:** the [AWS Financial Services Lens, FSISEC04](https://docs.aws.amazon.com/wellarchitected/latest/financial-services-industry-lens/fsisec04.html).
- **O:** Oracle Fusion security documentation. Seen only as search snippets of
  [docs.oracle.com](https://docs.oracle.com/cd/E29597_01/fusionapps.1111/e20381/F358420AN1FBC7.htm);
  the page was not opened.
- **S:** [SAP SoD conflict guidance](https://sapaudits.pages.dev/blog/sap-sod-conflicts-fixes).

The fit levels in the table:
- **Fits:** expressible as written.
- **Fits (new):** expressible after an extension made in this study.
- **Partial:** the structural part fits; the rest belongs elsewhere.
- **Extension:** needs a construct not yet built.
- **Out:** not an entitlement property.

| ID | Requirement | Class | Fit | Encoding in `treasury.acc` |
| --- | --- | --- | --- | --- |
| T1 | Nobody initiates and approves the same transaction | Per-transaction SoD | Partial | `InitiateApprove` (static approximation); the `StandardPayment` duty for staffing; per-transaction enforcement is request-time |
| T2 | Nobody approves and executes transfers | Pairwise SoD | Fits | `ApproveRelease` |
| T3 | Nobody executes and reconciles | Pairwise SoD | Fits | `ReconcileSeparate` |
| T4 | Nobody maintains vendor master and initiates payments | Pairwise, cross-service | Fits | `VendorPayment` |
| T5 | Nobody has signature authority and *sole* access to banking credentials | SoD with nested count | Fits (new) | `SoleCredentials`, decidable after miniscoping |
| T6 | Initiation, approval, execution and reconciliation are separated; nobody holds more than two | k-of-n | Fits | `AtMostTwoOfFour` (written as disjunctions; a k-of-n shorthand is wanted). "More than two" comes from a search snippet |
| T7 | Reconcilers cannot initiate, approve or execute | Pairwise SoD | Fits | `ReconcileSeparate` |
| T8 | The Assistant Controller approves up to $50k | Approval tiers | Partial | tiers as levels (`approve_std`, `approve_high`); the amount check is request-time |
| T9 | Over $100k: two distinct approvers, separate execution | Duty, distinct people | Fits | `HighValuePayment` |
| T10 | Backup approvers for absences | Resilience | Fits | `resilient 1` on duties |
| T11 | Overrides need senior approval, justification and reporting | Admin authority plus process | Partial | rule guard fits; justification and reporting are process |
| T12 | Quarterly access certification | Periodic process | Out | |
| T13 | Analysts cannot approve their own transactions | Per-transaction | Out | request-time (for example Cedar) |
| D1 | Need-to-know and least privilege | Usage semantics | Out | needs usage data, not structure |
| D2 | SoD prevents allocating combinations that circumvent controls | Preventive SoD | Fits | admin-rule preservation, the core check |
| D3 | Limit generic or shared accounts; users identifiable | Accounts vs people | Extension | a second sort for accounts with an owner relation; stays decidable when sorts are stratified |
| D4 | Assigned responsibilities for granting, reviewing and revoking | Admin authority | Fits | admin rules, `AccessAdministration`, `OwnersDontOperate` |
| D5 | Privileged and emergency access only as needed or ad hoc | Break-glass, time-bound | Partial | `break_glass_release` rule; expiry needs time (could be an expiry event) |
| D6 | Withdraw access without undue delay on termination | Leaver | Partial | `leaver` event; "without undue delay" is timing |
| D7 | Review rights yearly, or every 6 months for critical systems | Periodic process | Out | |
| D8 | Dedicated administrator accounts | Accounts vs people | Extension | as D3 |
| N1 | Security administrators do not manage audit functions | Pairwise SoD | Fits | `AdminVsAudit` |
| N2 | Divide mission functions among different individuals | Generic SoD and duties | Fits | invariants plus duties |
| A1 | A request's requestor and approver differ | Per-request | Out | request-time; staffing consequence via a duty |
| A2 | No one administrator controls an entire system | Full control | Fits | `NoTotalControl` |
| A3 | Alert when someone can approve their own requests | Detective SoD | Fits | snapshot check |
| O1 | No user both creates invoices and creates payments; provisioning is blocked | Pairwise, preventive | Fits | invariant plus guarded admin rules |
| O2 | A delivered job role contains incompatible duties | Role definition conflict | Fits (new) | role lint flags `APSupervisor` |
| O3 | Create invoice vs receive goods | Pairwise SoD | Fits | same shape as T4 (not in the case study) |
| S1 | Create vendor and pay *that* vendor | Per-object SoD | Partial | static approximation fits; per-vendor scoping needs an object sort |

Three patterns stand out.
- **Request-time requirements belong elsewhere.** The out-of-scope items are per-request (T13,
  A1) or process (T12, D7). They are what Cedar-style request-time policies and IGA workflows
  handle. The language should interoperate with those, not absorb them.
- **Every partial item splits the same way:** a structural part we check, and a request-time or
  timing part we don't.
- **Extensions keep decidability.** Accounts, objects (vendors, company codes) and org units all
  need a second sort and binary relations. EPR allows predicates of any arity, so these stay
  decidable. Uninterpreted functions between sorts would also stay decidable if the sort graph is
  acyclic.

## Language changes made because of the study

- **Miniscoping:** subformulas that don't mention a quantified variable are pulled out of its
  scope. Without it, T5 looked like a ∀∃ formula and was flagged as outside EPR.
- **Role lint:** reports roles that break a universal invariant on their own (O2).
- **Duty steps can need a role,** for example `step grant needs AccessOwner`. This models admin
  authority as a duty, so key-person risk in administration is checked.

## Case study results (`treasury.acc` and an 18-person snapshot)

Run with `uv run governor check examples/treasury.acc --snapshot examples/treasury_snapshot.json
--depth 1`. The policy has 14 roles, 9 invariants, 6 duties, 10 admin rules and 2 events.

| Finding | Kind | Caught by |
| --- | --- | --- |
| `APSupervisor` breaks `InitiateApprove` by itself | Role definition | role lint |
| `break_glass_release` breaks 4 SoD invariants; each is reachable in 1 step from the snapshot | Admin rule | inductive check plus snapshot search |
| When one of two credential holders leaves, the signatory becomes the *sole* holder | Violation created by an event | event check |
| `VendorMaintenance` and `SecurityAdministration` have no backup | Single point of failure | event check |
| Nobody is authorized to appoint a security admin or banking admin, so those losses cannot be repaired | Missing admin path | recovery search |
| The other 14 event instances that break an invariant (12 leavers, 2 movers) can be repaired in one admin step | | recovery search |

Performance:
- **Naive:** the 270 admin-rule checks took 112 s, and 2 timed out at 10 s. The cost comes from
  "at least 4 distinct people" Hall conditions.
- **With pruning:** 6 of the 14 multi-step duty conditions follow from SoD invariants that make
  the steps' holders disjoint. This is proved once per pair of steps. Dropping them brought the
  full run to 7.2 s with no timeouts. A brute-force test confirms the pruning is sound.
- **Lesson:** decidable does not mean cheap. Exploiting structure (frame rule, slicing, implied
  duty conditions) is a necessary part of the design, not an optimization added afterwards.

## Step 3: events nobody can refuse

`event leaver(p) { effect p departs }` declares something that happens whether or not it breaks
an invariant. Three checks use it:

1. **Event × invariant.** SoD invariants must survive the event as written. A duty with
   resilience s only has to keep its condition at s − 1. The **single-subject lemma** discharges
   this without a solver: if an event changes only one person, any count drops by at most one.
   That is exactly what `resilient` pays for.
2. **Event-created violations.** A leaver can *create* an SoD violation in someone else's access
   (T5). No request-time monitor can prevent this, because nobody requested anything, and the
   departure cannot be refused.
3. **Recovery.** From the snapshot, the tool tries every event instance and searches for the
   shortest admin sequence that restores all invariants, with one fresh hire available. It
   reports where recovery is impossible and why: no admin rule writes what the broken invariant
   reads.

This answers the "why not just check at request time?" objection with evidence, not argument.
In the case study, none of the 5 problems found through events would be visible to a
request-time monitor:
- the event-created SoD violation,
- the 2 single points of failure,
- the 2 missing admin paths.

## Threats to validity

- **The corpus is public guidance, not a bank's actual ruleset.** SAP's standard ruleset is not
  public, and the ARES 2024 dataset of Groll et al. has not been accessed. Practitioner interviews
  and a data partner are needed to confirm the shapes.
- **I wrote both the classification and the encodings,** which biases towards "fits". The
  interview tally of rule shapes (block C of the guide) is the independent check.
- **The snapshot is synthetic.** The recovery search is breadth-first and was run at depth 1.
  Deeper searches over larger snapshots need the planned Datalog or symbolic backend.

## Follow-up: org structure and scale (same day)

**Units.** Units are a finite tree declared in the policy, and everything about them expands into
unary membership atoms. Every policy stays in EPR, and every predicate stays unary, which is what
the compression below relies on.
- `mover.acc` models a mover who keeps their middle-office rights. The event check reports it as
  a violation nobody chose. `mover_fixed.acc` proves that a mover process stripping unit-bound
  access is correct.
  - **Correction (2026-10-31):** this was first described as "the Société Générale pattern". SocGen's
    own inspection report does not support "kept old access". It describes a function reserved for
    trading assistants with no technical protection against traders (a role-design gap), collusion,
    and his manager's departure as the trigger.
- `branches.acc` has duties per branch and administration scoped to one's own branch. Writing it,
  I made a mistake the checker caught: a guard written with `exists unit u` also matched the parent
  unit `Bank`. Practitioners will make the same mistake, so the quantifier's range needs to be
  obvious in the syntax. One option is to quantify over leaf units by default.
- Recovery plans can be valid but undesirable. The shortest repair sometimes makes the HR person an
  approver and moves them to another branch, because the policy does not forbid it. Plans are
  useful policy feedback in their own right.

**Scale.** Every predicate is unary, so people with identical access are interchangeable.
- The snapshot is compressed to a cutoff number of people per access profile.
- Snapshot searches run only for invariants whose inductive check failed.
- Events are applied to one person per profile.

On `branches.acc`, 5,000 people (13 profiles) took 32 s and 50,000 people took 37 s; the remaining
time is solver work over 94 representatives. The cutoff argument (bisimulation up to counting
thresholds) must be written down and proved. Reporting lines between people would add a binary
relation, keep the logic in EPR, but break this compression.

## Follow-up: reporting lines and unit-scoped permissions

Both corpus extensions are now implemented.
- **S1** ("create vendor and pay *that* vendor") remains per-object.
- **Company-code-style scoping is now expressible.**
- **D3/D8 (accounts)** remain open.

| Construct | Logic | Decidable? | Example findings |
| --- | --- | --- | --- |
| Unit-scoped permissions | still monadic (one predicate per permission and unit) | yes | A head-office rule checks only head-office grants: real. The same rules at the parent unit: latent |
| Reporting lines (`manages`, bounded `is above`) | binary relation | yes in EPR; ∀∃ flagged | A reassign rule can create a cycle and puts clerks under approvers. A reorganization does the same with nobody choosing it |
| ∀∃ over reporting lines ("every initiator has an independent approver") | outside EPR | no guarantee | proved by Z3 in 0.2 s anyway |

A new distinction emerged from the scoped example: a counterexample to induction that is not
reachable from the snapshot can be **latent**. It needs authority nobody holds yet, so it is not a
sign of a weak invariant. The report now names both possibilities.

# Governor

Governor is a research prototype for modeling and checking identity and access management (IAM)
policies. It describes not only who can access a service, but also who may change that access,
what must remain true, and what happens when people leave or other events occur. It is aimed at
questions such as: **can an administrator give one person both payment initiation and approval,
or leave a critical task without enough qualified people?**

The checker uses Z3 to examine rules against possible valid organizations, rather than only
checking the people in a supplied snapshot. A failing check includes a counterexample: a valid
state and an action that breaks an invariant. With a snapshot, Governor also searches for a
short sequence of administrative actions that reaches a violation. The core semantics and parts
of the checker are mechanized in Lean. This is a research prototype, not a production IAM system.

## Getting started

You need Python 3.11 or newer and [uv](https://docs.astral.sh/uv/). From this directory
(`prototype/`), install the dependencies and run the payments example:

```sh
uv sync
uv run governor check examples/payments.acc --snapshot examples/payments_snapshot.json
```

The example intentionally contains problems, so the check reports findings and exits with status
1. For example, `PaymentManager` inherits the clerk's initiation permission as well as approval;
promoting a person to that role can therefore violate the `FourEyes` invariant. The report shows
the counterexample and, when found, a path from the supplied snapshot. A check that reports no
problems exits with status 0.

Other useful commands, also run from `prototype/`:

```sh
uv run governor check examples/payments.acc                         # symbolic checks only
uv run governor check examples/payments.acc --snapshot examples/payments_snapshot.json --depth 2
uv run governor diff examples/payments.acc examples/payments_v2.acc  # compare policy versions
uv run governor export examples/payments.acc > core.json           # export the elaborated core
uv run governor --help
uv run pytest
```

`--depth` bounds the snapshot search (default: 3 administrative steps). A violation not found
within that bound is not a proof that it is unreachable. `diff` exits with status 1 when it
finds regressions. Some tests require optional datasets or a built Lean checker.

## Reading the report

The payments command above produces a matrix of admin rules against invariants, followed by
explanations. This is an abbreviated excerpt; the full output also shows the states and other
findings:

```text
Admin rules × invariants  (inductive, all states; ...)
                   FourEyes  FullControl  Coverage  OwnersDontOperate
  grant_initiate      ✓           ✓          ✓              ✓
  promote_manager     ✗           ✗          ✓              ✗

✗ promote_manager can break FourEyes
  ...
  → REAL: from the snapshot, 1 step(s) ending with promote_manager break it
```

A `✓` means the checker established that the rule preserves that invariant from every valid
state. A `✗` identifies a counterexample: a state satisfying the invariants in which the rule
can break the named invariant. `REAL` means the snapshot search also found a sequence reaching
that kind of violation; the report prints the sequence. A `?` means the solver could not decide.
A counterexample without a path within the search depth may be unreachable from the snapshot,
or may require more steps; it does not by itself establish a reachable violation.

## Reading a policy

Policies use `.acc` files. In the payments example, a service defines permissions, roles group
those permissions, invariants express required properties, and admin rules define allowed changes:

```text
service Payments { levels: initiate, approve, release }
role PaymentClerk grants Payments.initiate
invariant FourEyes: no p. p has Payments.initiate and p has Payments.approve

admin rule grant_initiate(actor, p) {
  requires actor in PaymentsOwner
  requires not p has Payments.approve
  effect p gains Payments.initiate
}
```

This excerpt omits the declaration of `PaymentsOwner`; see the complete
[`examples/payments.acc`](examples/payments.acc). A snapshot is JSON describing people and their
roles or direct permissions; see [`examples/payments_snapshot.json`](examples/payments_snapshot.json).
Permissions obtained through inherited roles count as effective access too.

The report distinguishes **preserved** checks, counterexamples to induction (a rule can break an
invariant from some valid state), and **unknown** solver results. The sanity checks also flag
inconsistent invariants, rules that cannot fire, self-grants, and roles that violate an invariant
on their own. Snapshot results describe reachability only within the chosen search depth.

## Snapshot format

A snapshot supplies a finite starting organization for `check --snapshot`. The top-level
`people` object maps each person's name to an object; an empty object represents a person with no
listed access. For example, this is a subset of the payments snapshot:

```json
{
  "people": {
    "dana":  { "roles": ["PaymentsOwner"] },
    "alice": { "roles": ["PaymentClerk"] },
    "bob":   { "direct": ["Payments.approve"] }
  }
}
```

Each person can also have these fields, when the policy declares the corresponding names:

- `roles`: role names; scoped roles use a suffix such as `Approver@Zurich`.
- `direct`: permissions granted directly, as `Service.level`.
- `unit`: the name of the person's organizational unit.
- `manager`: the name of another person listed in `people`.
- `exceptions`: an object mapping exception kinds to lists of permissions, for example
  `"exceptions": {"Emergency": ["Payments.approve"]}`.

Fields may be omitted. Roles, permissions, units, and exception kinds must exist in the policy;
manager names must exist in the snapshot. Role grants start as declared in the policy. See
[`scoped_snapshot.json`](examples/scoped_snapshot.json),
[`reporting_snapshot.json`](examples/reporting_snapshot.json), and
[`exceptions_snapshot.json`](examples/exceptions_snapshot.json) for complete examples.

## Examples to try

- [`payments.acc`](examples/payments.acc): a small policy with separation of duty and
  administrative rules. Pair it with `payments_snapshot.json`.
- [`payment_run.acc`](examples/payment_run.acc): a duty that requires enough people to perform
  different steps, even with an absence.
- [`exceptions.acc`](examples/exceptions.acc): emergency access and its expiry.
- [`scoped.acc`](examples/scoped.acc): roles and permissions scoped to organizational units.
- [`role_edits.acc`](examples/role_edits.acc): changes to the permissions a role grants.

Each has a corresponding `_snapshot.json` file. Pass it with `--snapshot` to check the starting
organization and search for reachable violations.

## What is verified

The Python CLI uses Z3 for symbolic checks and a concrete evaluator to check counterexamples.
Its snapshot search is bounded by `--depth`. A successful inductive check concerns all valid
states in the modeled semantics; it depends on the implementation and solver working correctly.

The Lean development formalizes the core semantics and proves results about it. Its separate
`governor-check` executable implements and proves soundness properties of the checker core;
the solver's `unsat` result, SMT-LIB printing, and the front end remain in its trusted base.
The Python CLI and Lean checker have different features. The
[Lean checker section](#the-lean-checker-in-progress) below describes their coverage and limits.

## Development

Run `uv sync` and `uv run pytest` from `prototype/`. Add small policies and matching snapshots to
`examples/`, and add behavioral tests to `tests/test_governor.py` as appropriate. Tests involving
third-party datasets are skipped when those datasets are absent. The Lean comparison tests are
skipped unless the corresponding Lean executables have been built; see the Lean build instructions
below. For changes to the formal core, see [`docs/formal-core.md`](docs/formal-core.md) and the
Lean tests in `tests/`.

## Where to look next

- [`examples/`](examples/): policies and snapshots, including duties, exceptions, reporting lines,
  scoped permissions, and role edits. The language overview below explains these features.
- [`src/governor/`](src/governor/): Python parser, model, symbolic and concrete checkers, and CLI.
- [`lean/`](lean/): formal semantics, proofs, and the Lean checker described below.
- [`docs/formal-core.md`](docs/formal-core.md): details of the formal core.
- [`tests/`](tests/): Python tests and comparisons with the Lean implementation.
- [`studies/`](studies/): case studies and benchmark descriptions. Some use third-party data;
  `scripts/fetch_datasets.sh` downloads it into `datasets/`, and `scripts/sap_sod.py` and
  `scripts/arbac_bench.py` regenerate the corresponding examples. Data-dependent tests are skipped
  when the data is absent.
- [`../paper/`](../paper/): the accompanying research paper source.

The guarantees have limits: snapshot search is bounded, the solver may return `unknown`, and
some language constructs fall outside the guaranteed decidable fragment. Exceptions use abstract
time, reporting-line ancestry has bounded depth, and transaction-specific approval is outside the
model. The Lean checker has a smaller feature set than the Python CLI and relies on a trusted
solver and front end, as detailed below.

## Importing real access data

Three importers turn exports from existing systems into a policy (services, roles,
inheritance) and a snapshot (who holds what). Then `governor check policy.acc --snapshot
snapshot.json` checks them against the invariants. The invariants come from a ruleset, or you
append your own with `--invariants`.

```
governor import-sap tests/fixtures/sap_export --ruleset tests/fixtures/sap_export/ruleset.json \
    --date 2025-06-01 --policy sap.acc --snapshot sap.json
governor import-entra tests/fixtures/entra_export.json --invariants my_sod.acc \
    --policy entra.acc --snapshot entra.json
governor import-csv tests/fixtures/iga_export --invariants my_sod.acc --policy iga.acc --snapshot iga.json
```

- **SAP** (`import-sap`) reads CSV exports of USR02, AGR_USERS, AGR_1251 and AGR_AGRS.
  - Locked and expired users, and assignments outside their validity dates, are left out.
  - `S_TCODE` values are expanded, including `*` patterns and ranges.
  - Composite roles inherit their children.
  - A ruleset in the `scripts/sap_sod.py` format becomes one SoD invariant per risk.
  - Only transactions are modelled.
- **Entra ID** (`import-entra`) reads one JSON file of Microsoft Graph collections.
  - Groups and activated directory roles become roles, and nested groups inherit.
  - Each application becomes a service whose levels are its app roles. App roles assigned to
    groups are role grants; those assigned to users are direct grants.
  - Disabled accounts are left out.
- **Generic CSV** (`import-csv`): roles and entitlements, role parents, assignments, direct
  entitlements and inactive identities. This is the shape IGA tools such as SailPoint export.

The fixtures under `tests/fixtures/` are synthetic. AWS IAM is not imported: deny statements,
resource scoping and conditions do not reduce to roles and permissions without losing exactly
what a check would need.

## Lean mechanization (`lean/`)

`lean/Governor/Semantics.lean` is an executable deep embedding of the compiled core. It covers
people, roles with fixed and editable grants, reporting lines, exception access, formulas with
counting, and every effect. Four results are proved:
- inductive soundness (T1),
- the single-subject lemma (T6),
- resilience levels (T7),
- the resilient Hall compilation of duties (T3, using Mathlib's Hall theorem), connected to the
  semantics: the compiled counting formulas evaluate true exactly when the duty is feasible
  despite any s absences (`Governor/Duty.lean`).

There is no `sorry`, and the proofs use only the standard axioms. The executable `governor-eval`
applies effects and evaluates formulas with the Lean semantics. `tests/test_lean_differential.py`
checks the Python implementation against it on 10,000 random cases.

```
cd lean && lake exe cache get && lake build && lake build governor-eval governor-check
# Lean 4.35.0 and Mathlib v4.35.0, both pinned; the prebuilt Mathlib cache is about 7 GB
```

### The Lean checker (in progress)

`governor-check` is the checker's core reimplemented in Lean, so that the code
that runs is the code that is proved. It reads a policy directly (the Lean front
end covers the whole `.acc` language), or the core program exported by Python:

```
lean/.lake/build/bin/governor-check examples/payments.acc .venv/bin/z3
governor export examples/payments.acc > core.json    # the Python front end, for comparison
```

- `Governor/Front/Parse.lean`, `Governor/Front/Elab.lean`: the parser and elaboration. These
  cover units and unit-scoped services and roles, duties (Hall), role abilities, exceptions,
  channels, inheritance closure and miniscoping, as `model.py` does. On Mohawk's largest
  ARBAC test (354,027 rules) parsing, elaboration and every check take 10 s. The Python front
  end could not load it in 40 minutes.
- `Governor/Check/Smt.lean`: a small SMT language with its semantics and SMT-LIB printer.
- `Governor/Check/VC.lean`: verification conditions. Symbolic states follow `applyEffect`
  effect by effect, plus the frame test and slicing.
- `Governor/Check/Sound.lean`: `preserved_sound`. If the checker reports `preserved` (by the
  frame test, or because the solver found the query unsatisfiable with any subset of the
  assumptions), then the rule keeps the invariant true from every valid state. A valid state
  here means one whose people are listed once, whose rule parameters are among the people, and
  whose role grants are editable ones. No `sorry`; standard axioms only.
- **Checked by the driver** (the theorem's side conditions): rules mention only their parameters,
  invariants are closed, and no name contains `|`, `\` or `:`, which keeps the printer injective.
- **Trusted:**
  - the solver's `unsat`;
  - the SMT-LIB printer agreeing with `denote`;
  - the front end (now in Lean, but elaboration is not proved against a source-level
    semantics: it defines what a policy means).
- `Governor/Check/Model.lean`, with `cti_sound` in `Sound.lean`: every `cti` is certified.
  The solver's model is read back as a concrete state and checked with the semantics itself:
  every invariant holds, the guard holds, and the invariant fails afterwards. The model reader
  is not trusted, because a misread model just fails the check and the pair is reported
  `unconfirmed`.

- `governor-check --all` also checks events (which may use up one level of a duty's
  resilience), admin rules in degraded mode, and events from degraded states. These are
  covered by the general theorems `query_sound` and `certifyWith_sound`, for any assumed
  formulas and goal, with the level weakenings `atLevel` and `degradedF`.

- `governor-check --sanity`: whether the invariants are jointly satisfiable (with an unsat
  core), which rules can fire, which let the actor grant to themselves, and which roles
  break an invariant on their own. Every `sat` answer is certified on the model's state.

Still Python only: the fragment report, snapshot search, `diff`, and the symmetry
and model-completion optimizations. Symmetry is why the 18-branch bank takes 252 s in Lean
against 27 s in Python; both give the same 1,038,996 verdicts.

`tests/test_lean_checker.py` compares verdicts on every example and five case studies, in
three ways: the Lean front end, the Python front end, and the Python checker. They agree on
every decided pair. Both checkers leave the same two duty pairs (approvals, treasury)
undecided.

## Language

```
service Payments { levels: initiate, approve, release }

role PaymentClerk   grants Payments.initiate
role PaymentManager grants Payments.approve  inherits PaymentClerk

invariant FourEyes:    no p. p has Payments.initiate and p has Payments.approve
invariant FullControl: no p. p has all levels of Payments
invariant Coverage:    at least 2 p. p has Payments.release

admin rule grant_approve(actor, p) {
  requires actor in PaymentsOwner
  requires not p has Payments.initiate
  effect p gains Payments.approve
}
```

- Admin rights declared on roles:

  ```
  role AppOwner
    can appoint Approver to p approved by AppOwner, manager of p outside reporting line
      when not p has Payments.initiate
    can remove Approver from p
  ```

  - Verbs: `appoint`/`remove` a role, and `grant`/`revoke` a permission.
  - Each clause becomes an admin rule with these participants:
    - an initiator in the role;
    - one approver per `approved by` entry, either a member of a role or the target's manager.
  - All participants are pairwise distinct and never the person changed. Self-approval is
    excluded by construction.
  - `outside reporting line` additionally requires that no participant is above the target.
  - Each distinct set of participant roles also gets a **staffing duty**: enough distinct people
    in those roles, surviving one absence, so the change stays possible.
- Role definitions can change:
  - `role RoleOwner can add Payments.release to Treasurer [approved by …] [when …]` and
    `can drop … from …`.
  - In plain rules and events the effects are `Treasurer now grants S.l` and
    `Treasurer no longer grants S.l`.
  - Only the (role, permission) pairs some rule can edit become part of the state. A grant added
    to a role also reaches every role that inherits it.
  - Built in: nobody taking part in an `add` may hold the role being enriched.
  - A `when` guard can do impact analysis, for example
    `when no p. p in Auditor and p has Payments.initiate`.
- Exceptions (sanctioned violations):

  ```
  exception Emergency { waives FourEyes, ReleaseApart  owned by RiskOfficer }
  exception Cover     { owned by RiskOfficer  covers duties }
  role Admin can grant Payments.approve to p as Emergency approved by RiskOfficer
  ```

  - Exception access is held separately. In snapshots, give each person `"exceptions": {"Emergency": [...]}`.
  - A waived invariant is checked on normal access only, so every violation of it is caused by a
    live exception. Every other invariant, and every guard, also sees exception access.
  - Duties count only normal access, unless a kind `covers duties`. The bank must never *need*
    emergency access to operate.
  - Each kind gets an expiry event, `Kind.expires(p)`, and the checker proves expiry is always
    safe. Its owner gets a rule, `Kind.end`, to end an exception early.
  - Time is abstract: there is no "4 hours", only "it will end, and ending it is safe".
  - Plain effects: `p gains S.l as Kind` and `p loses exception Kind`.
- Channels outside the governed rules: `channel AppConsole { grants Payments.approve  assigns Approver }`.
  Every grant through a channel is an event nobody can refuse.
- `governor diff old.acc new.acc` runs every snapshot-free check on both versions and lists what the
  change newly makes possible, what it fixes, and what remains. It exits 1 on regressions, which
  suits CI on policy changes.
- Self-approval check for plain `admin rule`s: the solver reports any rule whose acting parameter
  can be the person who gains access. It flagged 6 of the 9 hand-written example policies.
- Duties: work the organization must always be able to do.

  ```
  duty PaymentRun {
    step initiate needs Payments.initiate
    step approve  needs Payments.approve
    distinct      // different people for different steps (maker-checker)
    resilient 1   // still possible if any one person is absent
  }
  ```

  A duty compiles to counting invariants via Hall's theorem: for every subset T of steps, at
  least |T| + s people can do some step in T. That is exactly the condition for assigning the
  steps to distinct people after any s absences. A test checks it against brute force. Every
  condition is an existential count, so duties stay decidable. Admin rules are checked against
  duties like any other invariant. If duties and other invariants contradict each other, the
  sanity check names the minimal conflicting set using an unsat core.
- Events: things that happen and cannot be refused, such as
  `event leaver(p) { effect p departs }`.
  - SoD invariants must survive events as written.
  - A duty with `resilient s` only has to stay at s − 1.
  - From a snapshot, the tool searches for the shortest admin repair after each event, with one
    fresh hire available, and explains when no admin rule could repair it.
- Org structure: `unit Zurich within Bank`.
  - Snapshots give each person a `"unit"`.
  - Atoms: `p works in U` (which includes sub-units) and `p shares unit with q`.
  - Quantifiers: `forall unit u. F` and `exists unit u. F`. These range over *all* units,
    parents included, which is easy to get wrong; see `examples/branches.acc`.
  - Rule and event parameters can be units, e.g. `event transfer(p, unit u)`.
  - Effect: `p moves to u`.
  - Duties: `per unit`.
  - Units are a finite tree known when the policy is written, so every unit construct expands into
    ordinary membership atoms. People stay symbolic, and the logic stays decidable. "Everyone works
    in at most one unit" is built in.
- `p has at least k of {S.a, S.b, ...}`: the k-of-n shorthand.
- Reporting lines:
  - Snapshots give each person a `"manager"`.
  - Atoms: `m manages p`, and `m is above p` (within 4 management levels, so no transitive closure
    is needed).
  - Effect: `p reports to m`.
  - Built in: at most one line manager per person, and no management cycles of up to 4 levels.
  - Reporting lines make the logic non-monadic. Checks stay decidable while invariants avoid ∀∃
    (EPR), and the tool flags those that don't. The profile compression is switched off for
    snapshots with reporting lines.
- Unit-scoped permissions (the SAP company-code pattern):
  - `service Payments scoped by unit { ... }`.
  - `p has Payments.approve at u` holds when the permission is granted at u or at a parent unit.
  - Effects: `p joins Approver at u` and `p gains S.l at u`.
  - Roles become per-unit automatically when they grant scoped permissions or are used `at` a unit.
  - In snapshots, such roles are written `Approver@Zurich`.
  - In `per unit` duties, a scoped step counts whoever holds it *for* that unit, wherever they work.
- Formulas: `p has S.l`, `p has all levels of S`, `p in Role`, `p = q`, `p != q`, `not`, `and`,
  `or`, `forall/exists/no x, y. F`, `at least k x. F`, `at most k x. F`.
- `has` and `in` are *effective*: they include direct grants and everything inherited through
  roles.
- Effects: `p gains S.l`, `p loses S.l`, `p joins R`, `p leaves R`. `loses` removes only the
  direct grant, so access a person also gets through a role survives the revoke. Some
  counterexamples come from exactly that.

## What `check` does

1. **Fragment.** Each verification condition is
   `Inv(pre) ∧ Guard(pre) ∧ ¬I(post)` over one uninterpreted sort with unary predicates. It is in
   EPR (decidable) iff no ∃ sits under a ∀ after pushing negations inward. Invariants must
   therefore not mix quantifiers, and guards must not be ∀∃. Constant-k counting stays in the
   fragment. The role hierarchy is static, so inheritance is compiled away and the logic never
   needs transitive closure. Constructs that leave EPR are flagged.
2. **Sanity.** The invariants are jointly satisfiable, so the proofs are not vacuous, and every
   rule can fire in some valid state.
3. **Inductive check, per rule × invariant.** The tool first applies the frame rule: a rule that
   writes nothing the invariant reads preserves it, with no solver call. Otherwise it runs a
   sliced Z3 query that assumes only the invariants sharing atoms with the check, and falls back
   to all invariants when the sliced query finds a model. A counterexample to induction (CTI) is
   extracted into a concrete state and re-checked by the independent concrete evaluator, which
   acts as a differential test. It is then greedily minimized.
4. **Snapshot.** People with identical access are interchangeable, because every predicate is
   unary and counts compare only against constants. The tool therefore compresses the snapshot to
   a cutoff number of people per access profile before searching. The cutoff is the largest count
   in the policy plus the people a plan can bind. The searches run in Z3 over that finite set, and
   only for invariants whose inductive check failed: an inductive invariant cannot be broken from
   a valid state. The tool checks the JSON entitlement data against every invariant, with
   witnesses. It then searches breadth-first from the snapshot over admin actions, up to
   `--depth`. Each CTI is then classified:
   - **REAL**: the tool prints the shortest admin sequence that breaks the invariant.
   - **Unreachable within the depth**: the invariant probably needs a helper invariant. See
     `examples/four_eyes_weak.acc` versus `four_eyes_strong.acc`.

## Results so far

- `payments.acc` finds four bugs, each reachable in one step from the snapshot:
  - Promoting someone to manager gives them initiate and approve through inheritance.
  - The owner can promote themselves.
  - Revoking a direct `release` grant drops coverage below two people.
- `scripts/scale.py` runs synthetic policies of 80 services with 240 roles, 240 invariants and
  240 rules. That is 57,600 checks in about 4.6 s, of which only 480 reach the solver. The time
  does not depend on headcount.
- **Caveat:** in the synthetic policies the services are independent. Real policies share admin
  roles and have SoD rules spanning services, which will enlarge the slices.

- `payment_run.acc`: `remove_approver` can leave a single approver, which is real in one step
  from the snapshot. Guarding the rule with `at least 3 q. q has Payments.approve` fixes it.
- `impossible.acc`: the duty needs two approvers while another invariant caps approvers at one.
  The tool reports that no organization can satisfy the policy and names the two conflicting
  conditions.

- `approvals.acc` is written entirely in the role-centric syntax.
  - None of its approval conditions exclude application owners as targets, so owners can become
    operators.
  - RiskOfficer's direct `grant` breaks four-eyes.
  - The staffing duties show that nobody may appoint new application owners or risk officers:
    "who appoints the appointers?"
- `exceptions.acc`:
  - Emergency grants never break the SoD rules they waive.
  - A forgotten condition still lets two emergency grants give one person total control, which is
    not waived.
  - Expiry is always safe.
  - Ending cover early can leave a duty unstaffed.
- `payments_v2.acc` versus `payments.acc` (diff): the change fixes 4 problems, introduces 3 through
  a newly declared payments console, and leaves the inherited manager-clerk conflict in place.
- `role_edits.acc`:
  - An impact guard checks only one of the conflicts the edit can create. It misses a
    treasurer-auditor.
  - Adding a permission to Treasurer breaks SoD for a senior treasurer who only inherits the role.
  - A clean-up drop removes all release capability at once.
  - `appoint Auditor` is harmless today but becomes a path to four-eyes violations two steps
    later, after someone edits the Auditor role. Request-time checks see neither step as
    dangerous.
- `design_gap.acc` is the role-design gap SocGen's inspection report documents:
  - A role bundles a function the stated rule reserves for another role. Role lint flags it on day
    one.
  - The desk manager is a single point of failure.
- `mover.acc` / `mover_fixed.acc` model the mover pattern. A transfer to the front office that
  keeps confirmation rights is a violation nobody requested. Once the mover process strips
  unit-bound access, every check passes.
  - The example is inspired by Société Générale 2008, but SocGen's inspection report does not say
    Kerviel kept old access. It describes a role-design gap, collusion, and a manager's departure.
    See `reports/IAM practitioner evidence.md`.
- `branches.acc` has duties per branch and administration scoped to one's own branch:
  - The checker caught a guard written over `exists unit` that also matched the parent unit.
  - Most leavers are repaired within two steps, typically "HR places a new hire, the branch head
    appoints them".
  - A lost branch head cannot be replaced by anyone.
- `scripts/big_snapshot.py 50000`: a 50,000-person bank (13 access profiles) is fully checked in
  about 37 s, against 32 s for 5,000 people. The time is solver work over the compressed
  representatives, not headcount.
- `treasury.acc` is a case study encoded from DORA, NIST, AWS, Oracle and SAP guidance. See
  `studies/expressiveness.md` for the 30-item corpus, its classification and the findings.

- `reporting.acc`: line-manager provisioning, and no approving payments initiated below you.
  - An unguarded `reassign` rule, and a reorganization event, can each put a clerk under an
    approver.
  - The checker also found that `reassign` could create a management cycle.
  - `independent_approver.acc` is a ∀∃ invariant over reporting lines. It is outside EPR, yet Z3
    proves the guarded rules in 0.2 s.
- `scoped.acc`: per-branch approval authority.
  - A head-office rule appointing approvers for all branches checks only head-office-level grants,
    and is *real* from the snapshot.
  - The same rules instantiated at the parent unit are *latent*: nobody holds that authority yet.

## Status (2026-12-19)

- **Python checker:** complete. All tests pass (`uv run pytest`: 141 passed, 9 skipped, about
  14 minutes).
- **Lean checker (`governor-check`):** covers the main matrix, `--all` (events and degraded
  mode) and `--sanity`, with the whole `.acc` language parsed and elaborated in Lean.
  - `preserved` verdicts are proved sound; `cti` and `sat` answers are certified against the
    Lean semantics.
  - It matches the Python checker on every example and case study.
- **Importers:** SAP, Entra ID and generic CSV.
- **Mohawk benchmark:** 20 of 33 tests answered by the Python harness
  (`studies/mohawk_runs.log`). The rest (mixed/11, mixednocr/1–11) are not yet run. Through
  `governor-check` the largest tests' inductive matrices take about 10 s.

## Not yet done

- Compression for snapshots with reporting lines. A design was tried and set aside before its
  validation finished. In it, reporting lines form a forest, and a person's type is their
  profile plus the multiset of their reports' types, capped at the cutoff. Siblings of the same
  type are swapped by a tree automorphism, so keeping a cutoff's worth of each is the same
  argument as for profiles. The differential test (compressed vs full search on random forests)
  was too slow as written, because bounded search over full forests is quadratic in people.
- Admin rules that change the administrative rules themselves.
- A non-EPR fallback: bounded or CHC-based checks for flagged constructs.
- A proof of the compression cutoff. It is a standard argument for monadic logic with counting,
  but it is not yet written down.
- An AWS IAM importer, which needs resource scoping and deny statements in the language.
- The rest of the checker in Lean: the fragment report, snapshot search and `diff`, then
  symmetry reduction with a proof.

## Licence

Apache-2.0; see `LICENSE`. The datasets fetched by `scripts/fetch_datasets.sh` carry their own
terms.

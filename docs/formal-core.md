# Governor formal core (draft)

The semantics and the guarantees the prototype relies on, each marked by how it is established:
- **Proved:** a pen-and-paper argument given here.
- **Tested:** checked by the test suite or by the solver/concrete differential checks.
- **Conjectured:** believed true, with a proof sketch only.

This is the material for the paper's formal sections and for a Lean mechanization.

## 1. Core language

After compilation (§3), a policy consists of:

- **P**, a finite set of permissions, written `S.l`.
- **R**, a finite set of roles with a fixed inheritance order. `grants*(r)` is r's permissions
  including inherited ones; `seniors(r)` is r together with every role inheriting from it.
- **Inv**, a finite set of closed formulas: the invariants.
- **A**, a finite set of admin rules, and **E**, a finite set of events. Each has the form
  `ρ(x₁..xₙ) = ⟨guard φ(x̄), effects ē⟩`. An effect is `x gains p`, `x loses p`, `x joins r`,
  `x leaves r` or `x departs`.

Formulas are built from these atoms:

```
has(x, p)  |  in(x, r)  |  x = y  |  ⊤
```

using ¬, ∧, ∨, ∀x, ∃x, and the counting quantifiers ∃≥k x and ∃≤k x, with k a constant. Every
atom other than equality is **unary in persons**. This is the central design constraint (§4).

## 2. Semantics

**States.** A state σ = (Pers, D, M) consists of:
- a non-empty set of persons Pers,
- direct grants D ⊆ Pers × P,
- memberships M ⊆ Pers × R.

Effective holdings:
- σ ⊨ has(a, p) iff (a, p) ∈ D, or (a, r) ∈ M for some r with p ∈ grants*(r).
- σ ⊨ in(a, r) iff (a, r′) ∈ M for some r′ ∈ seniors(r).

Connectives and quantifiers are interpreted over Pers as usual. ∃≥k x.φ holds iff at least k
distinct persons satisfy φ, and ∃≤k x.φ holds iff at most k do.

**Steps.** An instance ρ(ā) is enabled in σ iff σ ⊨ φ(ā). Its effects are applied in order:
- `gains`/`loses` add or remove (a, p) in D;
- `joins`/`leaves` add or remove (a, r) in M;
- `departs` removes every fact about a.

Pers never changes; a departed person keeps no facts. Admin steps use A; event steps use E. A
**trace** is any sequence of enabled steps. Nothing outside the guards restricts admin steps, and
events have guards only to say when they can happen at all.

## 3. Compilation

These steps remove surface constructs and preserve meaning on every state.

- **Role hierarchy.** Inheritance is compiled to `grants*` and `seniors`. The hierarchy is static,
  so no transitive closure is needed in the logic.
- **Units.** Units form a finite tree U.
  - Each unit u becomes an internal role @u, with @child inheriting @parent.
  - `x works in u` becomes in(x, @u).
  - ∀unit u.φ becomes ⋀_{u∈U} φ[u], and ∃unit u.φ becomes ⋁_{u∈U} φ[u].
  - `x shares unit with y` becomes ⋁ over leaf units of (in(x, @u) ∧ in(y, @u)).
  - Rules with unit parameters are instantiated once per leaf unit.
  - `x moves to u` becomes leaving every @u′ and then joining @u.
  - The invariant OneUnitPerPerson (no person in two leaf units) is added automatically.
- **Unit-scoped services.**
  - A service `scoped by unit` has one permission S.l@u for each unit u.
  - A role is *scoped* if it grants a scoped permission, inherits from a scoped role, or is used
    `at` a unit. A scoped role becomes one role R@u per unit.
  - `has(x, S.l at u)` becomes ⋁ over v ∈ ancestors(u) ∪ {u} of has(x, S.l@v), so a grant at a
    parent unit covers its children. An unscoped `has(x, S.l)` means "at some unit".
  - Every resulting predicate is still unary.
- **Reporting lines.** These add one binary predicate, manages(x, y).
  - `x is above y` is the bounded disjunction over chains of length ≤ 4 with existential middles.
    The concrete evaluator walks the edges, and the finite encoder computes reachability level by
    level.
  - `x reports to m` updates the relation to `manages′(a, b) = (manages(a, b) ∧ b ≠ x) ∨ (a = m ∧
    b = x)`, and `departs` removes x's edges.
  - Built in: at most one manager per person, and no cycle of length ≤ 4.
- **Role admin rights.** `role R can V T to x approved by A₁..Aₙ [outside reporting line] [when φ]`
  becomes an admin rule with parameters actor, approver₁..approverₙ and x.
  - Guard: in(actor, R); each approverᵢ is in Aᵢ, or manages(approverᵢ, x) for `manager of x`.
  - All participants are pairwise distinct and ≠ x.
  - With `outside reporting line`, ¬above(participant, x) for every participant.
  - The guard also includes φ.
  - Effect: joins/leaves T, or gains/loses T, for x.
  - Each distinct multiset of participant roles adds a duty with one step per role, `distinct`,
    `resilient 1`.
  - Steps needing the same thing collapse, because a Hall condition depends only on the set of
    distinct needs.
- **Role edits.**
  - Editable pairs (r, p) are those some rule adds or drops. Each becomes a Boolean state variable
    G(r, p), set by `role_adds`/`role_drops`.
  - Effective holding gains the disjunct G(r₀, p) ∧ in(x, r₀), counting members of roles that
    inherit r₀.
  - The inheritance order stays static.
  - G is 0-ary, so the logic stays monadic and T2 is unaffected.
  - T6 (single subject) does not apply to role edits: one edit changes every holder at once.
  - Not yet in the Lean semantics.
- **Exceptions.**
  - Each kind K adds unary predicates xd_K(x, p) for exception access. They are set by `xgains`,
    cleared by `xends`, and cleared by `departs`.
  - `has` in a formula is widened by context:
    - in invariant I, to has ∨ ⋁ over kinds K not waiving I of xd_K;
    - in duties, to has ∨ ⋁ over kinds that cover duties of xd_K;
    - in guards, to has ∨ ⋁ over all kinds of xd_K.
  - So a waived invariant is checked on normal access, and any violation in effective access is
    attributable to a live exception.
  - Each kind adds the event K.expires(x) = xends, and an owner rule K.end.
  - Everything stays monadic.
  - Not yet in Lean.
- **Channels.** `channel C { grants S.l  assigns R }` adds one unguarded event per grant.
- **k-of-n.** `x has at least k of {p₁..pₙ}` becomes the disjunction over k-subsets of
  conjunctions.
- **Miniscoping.** ∀x.(φ ∨ ψ) becomes (∀x.φ) ∨ ψ when x is not free in ψ, and ∃x.(φ ∧ ψ) becomes
  (∃x.φ) ∧ ψ. Both are equivalent because Pers is non-empty.
- **Duties.** A duty has steps t₁..tₘ, each needing an atom aᵢ(x) (a permission or a role), and
  resilience s.
  - Without `distinct`, it compiles to ∃≥(1+s) x. aᵢ(x) for each i.
  - With `distinct`, it compiles to ∃≥(|T|+s) x. ⋁_{i∈T} aᵢ(x) for every non-empty T ⊆ {1..m}.
  - With `per unit`, there is one copy per leaf unit u, with each aᵢ(x) conjoined with in(x, @u).

## 4. Theorems

### T1. Inductive soundness (proved)

The verification condition for a rule ρ and an invariant I is:

```latex
VC(\rho, I) \;=\; \mathrm{Inv}(\sigma) \wedge \varphi_\rho(\sigma, \bar a) \wedge \neg I(\mathrm{post}_\rho(\sigma, \bar a))
```

**Claim.** If VC(ρ, I) is unsatisfiable for every ρ ∈ A and I ∈ Inv, then every state reachable
by admin steps from a state satisfying Inv satisfies Inv.

**Proof.** By induction on trace length. Each step starts in an Inv state, and the
unsatisfiability of the VC is exactly the inductive step. □

Counterexamples to induction (CTIs) may be unreachable. That is why the snapshot search
classifies each one as a real bug or as a sign that the invariant needs a helper.

### T2. Decidability (proved, modulo the cited classical result)

*Without reporting lines,* every VC is a sentence of **monadic first-order logic with equality**. It has unary predicates
(direct_p, member_r), the rule's parameters as constants, and quantifiers. Counting quantifiers
with constant k are expressible in that logic with k distinct witnesses. Post-states are
substituted as macros: `post(has_p)(x) = has_p(x) ∨ x = a`, and so on. The macros introduce no
new symbols.

The monadic class with equality has the finite model property, with models whose size is
bounded by 2^n times the number of variables, for n predicates (Löwenheim 1915; the exact bound
still needs checking against the reference; see Börger, Grädel & Gurevich,
*The Classical Decision Problem*). Satisfiability is therefore decidable.

Two remarks for the paper:
- **Decidability does not depend on quantifier alternation.** It holds whenever every predicate is
  unary. The EPR condition the tool reports (no ∃ under ∀ after miniscoping) matters for Z3's
  *practical* completeness: it is what MBQI decides reliably. It will matter for decidability once
  binary relations such as reporting lines are added. The tool's wording should say this rather
  than "may be undecidable".
- **With reporting lines** the VCs leave the monadic class. They are decidable when they are in
  EPR, meaning no ∃ under ∀ after miniscoping, with `is above` counting as an ∃. The tool reports
  every invariant or guard that is not. For those, decidability is not guaranteed.
  `independent_approver.acc` (∀∃) is nevertheless proved by Z3 in 0.2 s. Outside EPR means no
  guarantee, not failure.
- **Worst-case cost is exponential.** Measured costs are reported in the case study. Decidability
  is not efficiency.

### T3. Hall compilation (proved; tested by brute force)

Let N(T) be the set of persons satisfying some aᵢ with i ∈ T.

**Claim.** Suppose that, after removing any set X of s persons, the steps can be assigned to
pairwise distinct remaining persons who are each capable of their step. This holds iff
|N(T)| ≥ |T| + s for every non-empty T.

**Proof.**
- (⇐) Fix X with |X| = s. Then |N(T) \ X| ≥ |T|, so Hall's theorem gives a system of distinct
  representatives in the remaining persons.
- (⇒) Choose X ⊆ N(T) of size min(s, |N(T)|). Hall's condition after removal requires
  |N(T)| − |X| ≥ |T|. If |N(T)| < s, then N(T) \ X is empty, which is impossible for a non-empty
  T. □

Without `distinct`, the same argument applies to each step separately.
`test_hall_condition_matches_brute_force` checks the case of 3 persons, 2 steps and s = 1 against
explicit enumeration.

### T4. Pruning implied duty conditions (proved; tested)

Take T ⊆ steps containing D ⊆ T with pairwise disjoint holders, where disjointness follows from
the universal invariants. If |D| · (1 + s) ≥ |T| + s, then the condition for T follows from those
universal invariants and the single-step conditions: the holders of the steps in D are disjoint
sets, each of size at least 1 + s.

Dropping such conditions from the assumptions is sound, because assumptions only ever weaken the
VC. Dropping their checks is also sound, because the conditions they follow from are themselves
checked. The argument holds only at full strength, so degraded-level checks (T7) keep every
condition. `test_pruned_duty_conditions_are_really_implied` enumerates every 4-person state of
`payment_run.acc`.

### T5. Frame rule and slicing (proved)

- **Frame rule.** If a rule writes no atom that I reads, then post ⊨ I iff pre ⊨ I.
- **Slicing.** Assuming a subset of Inv weakens the hypothesis. An unsatisfiable sliced VC
  therefore implies the full VC is unsatisfiable. A satisfiable one is re-checked with every
  invariant, so no spurious CTI is reported. The procedure is both sound and complete.

### T6. Single-subject lemma (proved)

If every effect of a step concerns the same person, and the count's body does not read reporting
lines, then for any atomic-bodied count,
#{x | σ′ ⊨ ψ(x)} ≥ #{x | σ ⊨ ψ(x)} − 1. Only one person's atoms change. This discharges, with no
solver call, the obligation that an event leaves a resilient duty at one level lower.

### T7. Resilience levels (proved)

Inv_j is Inv with every duty condition of resilience s weakened to resilience min(j, s), so
Inv_full = Inv.

**Assume:**
1. Every admin rule preserves Inv_j for each j ∈ {full, 0, …, s_max − 1} (checks "admin" and
   "degraded mode").
2. Every event maps Inv_j into Inv_{j−1} on duty conditions, and preserves every non-duty
   invariant, for j ∈ {full, …, 1}. It also preserves the non-duty invariants from Inv_0. These
   are the checks "events" and "degraded events".

**Claim.** Start a trace in Inv_full, and suppose at most m ≤ s events occur in it. Then every
state of the trace satisfies Inv_{s−m}. In particular, every duty with resilience s stays
feasible. Recovery is any admin sequence back to Inv_full; the tool searches for one from the
snapshot.

**Proof.** By induction on the trace. Admin steps keep the level, and each event lowers it by at
most one. □

`test_rule_safe_at_full_strength_but_not_after_an_event` shows that the degraded checks are
needed. It contains an emergency rule that cannot fire at full strength but breaks four-eyes once
one approver is absent.

### T8. Compression cutoff (conjectured)

Two persons with the same atoms (the same *profile*) are indistinguishable by any formula, except
through counting.

**Claim.** Let c be the largest counting constant or quantifier block in the policy, and let d be
the search depth with maximum rule arity n. Keeping min(count, c + n(d + 1) + 1) persons per
profile preserves the answer to every bounded search from the snapshot, up to renaming persons.

**Sketch.** This is an Ehrenfeucht–Fraïssé / bisimulation argument for monadic logic with
counting up to c. Extra copies of a profile beyond the number of persons that d steps can bind,
plus c, can be matched move for move.

The argument needs every predicate to be unary. With reporting lines, compression is switched off,
because two people with the same access can differ in whom they manage. The claim must be written
out properly. Until then, any plan found on the compressed snapshot is
replayed concretely before it is reported, so soundness of the reported plans does not depend on
it. Completeness ("no attack exists") does.

### T9. Bounded search (sound by construction)

Snapshot attack and recovery plans are found by Z3 over the finite set of (compressed) persons.
Every plan is replayed by the independent concrete evaluator before it is reported, so a reported
plan is always real. "None within d steps" is exact for the compressed snapshot, and holds for the
full snapshot under T8.

## 5. Status

| Result | Status | Evidence |
| --- | --- | --- |
| T1 inductive soundness | **Mechanized** (Lean, `Governor/Soundness.lean`) | no axioms |
| T2 decidability | Proved via the monadic class | Löwenheim; EPR for Z3 practice |
| T3 Hall compilation | **Mechanized end to end** (`Governor/Hall.lean`, `Governor/Duty.lean`) | `duty_compiled_correct`: the compiled counting formulas evaluate true under `eval` exactly when the duty is feasible despite any s absences. Also covered: `duty_nondistinct_correct` (duties without `distinct`) and `atLeast_mono` (collapsing identical needs). `test_duty_compiler_matches_the_lean_definition` checks that the Python compiler emits exactly these conditions |
| T4 pruning | **Mechanized** (`Governor/Prune.lean`) | `prune_sound`: in any state where the chosen steps have disjoint holders and their single-step conditions hold, the pruned condition holds under `eval`. Disjointness itself is proved by Z3 from the universal invariants (trusted). `test_pruned_conditions_meet_the_lean_hypotheses` checks every pruning decision on 5 examples against the theorem's hypotheses. There is also an exhaustive 4-person test |
| T5 frame rule and slicing | Proved | |
| T6 single-subject lemma | **Mechanized** (`Governor/SingleSubject.lean`), for the extended semantics: no role edits, and no reporting-line atoms in the count | includes the locality and counting lemmas; the Python check caught a flipped inequality before the proof existed |
| T7 resilience levels | **Mechanized** (`Governor/Resilience.lean`) | stated abstractly over any level-indexed invariant |
| T8 compression cutoff | Conjectured | concrete replay guards soundness |
| Symbolic and concrete semantics agree | Tested | every CTI and plan is replayed concretely |
| Concrete (Python) and Lean semantics agree | Tested | 10,000 random cases per run (`tests/test_lean_differential.py`), covering reporting lines, editable role grants, exception access, random effects (including role edits, reorganizations and exception grants) applied before evaluation, and formulas with every atom |

## 6. Open problems

- **Reporting lines beyond EPR.** We need a characterization of which org-chart invariants real
  policies need, and whether they fit EPR. A compression that respects hierarchy position is also
  still missing.
- **Scoped predicates grow as |P| × |U|.** Large unit trees (hundreds of company codes) need
  slicing by unit.
- **Admin rules that change roles or rules** (meta-administration) are outside the model.
- **Time** (expiring emergency access, "without undue delay") is outside the model. The likely
  route is an expiry event with a deadline obligation.
- **Remaining mechanization.**
  - T5 (frame rule and slicing) and the remaining compilation steps (§3) are not yet mechanized:
    units, scoping, exception views and `can` clauses.
  - The Lean semantics covers the *compiled* core, which includes reporting lines (`manages`,
    bounded `above`), editable role grants, exception access and all their effects.
  - The correspondence between the Python duty compiler and Lean's `dutyCondition` is tested on
    200 random duties, not proved.
  - The Z3 encoding is trusted. Each counterexample is cross-checked concretely, but an "unsat"
    answer has no proof certificate.

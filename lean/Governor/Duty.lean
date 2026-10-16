import Governor.Semantics
import Governor.Hall

/-!
# Duties are compiled correctly

The compiler turns a `distinct` duty with steps `ι` (step `i` needs whoever
satisfies the formula `need i` with the counted variable bound to them) and
resilience `s` into one counting formula per non-empty set of steps `T`:

  at least |T| + s x. (need i₁ or need i₂ or ...)   for the steps iₖ in T

This file proves, against the deep-embedded semantics `eval`, that all of
those formulas hold in a state exactly when the duty is feasible there:
however up to `s` people are absent, the steps can be given to pairwise
distinct present people, each able to do their step.
-/

namespace Governor

open Finset

variable {Person Perm Role : Type} [DecidableEq Person] [DecidableEq Perm] [DecidableEq Role]
variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-- A formula that never holds. -/
def ff : Formula Perm Role := .not .tt

def bigOr : List (Formula Perm Role) → Formula Perm Role
  | [] => ff
  | φ :: φs => .or φ (bigOr φs)

theorem eval_bigOr (P : Policy Perm Role) (σ : State Person Perm Role) (ρ : String → Person) :
    ∀ l : List (Formula Perm Role), eval P σ ρ (bigOr l) = l.any (eval P σ ρ)
  | [] => by simp [bigOr, ff, eval]
  | φ :: l => by simp [bigOr, eval, eval_bigOr P σ ρ l]

/-- Whether `a` can do step `i`: its formula holds with `x` bound to `a`. -/
def capable (P : Policy Perm Role) (σ : State Person Perm Role) (ρ : String → Person)
    (x : String) (need : ι → Formula Perm Role) (i : ι) (a : Person) : Bool :=
  eval P σ (Env.set ρ x a) (need i)

/-- The compiled condition for the set of steps `T`. -/
noncomputable def dutyCondition (need : ι → Formula Perm Role) (x : String) (s : ℕ)
    (T : Finset ι) : Formula Perm Role :=
  .atLeast (T.card + s) x (bigOr (T.toList.map need))

/-- The people present in the state who can do step `i`. -/
def capableSet (P : Policy Perm Role) (σ : State Person Perm Role) (ρ : String → Person)
    (x : String) (need : ι → Formula Perm Role) (i : ι) : Finset Person :=
  (σ.people.filter (capable P σ ρ x need i)).toFinset

/-- What a compiled condition says: enough people can do some step in `T`. -/
theorem eval_dutyCondition (P : Policy Perm Role) (σ : State Person Perm Role)
    (ρ : String → Person) (x : String) (need : ι → Formula Perm Role) (s : ℕ)
    (hnd : σ.people.Nodup) (T : Finset ι) :
    eval P σ ρ (dutyCondition need x s T) = true ↔
      T.card + s ≤ (T.biUnion (capableSet P σ ρ x need)).card := by
  have hset : T.biUnion (capableSet P σ ρ x need)
      = (σ.people.filter
          (fun a => eval P σ (Env.set ρ x a) (bigOr (T.toList.map need)))).toFinset := by
    ext a
    simp only [mem_biUnion, capableSet, List.mem_toFinset, List.mem_filter, capable,
      eval_bigOr, List.any_map, List.any_eq_true, Finset.mem_toList, Function.comp]
    constructor
    · rintro ⟨i, hi, ha, hc⟩
      exact ⟨ha, i, hi, hc⟩
    · rintro ⟨ha, i, hi, hc⟩
      exact ⟨i, hi, ha, hc⟩
  simp only [dutyCondition, eval, decide_eq_true_eq]
  rw [hset, List.toFinset_card_of_nodup (hnd.filter _)]

theorem duty_compiled_correct (P : Policy Perm Role) (σ : State Person Perm Role)
    (ρ : String → Person) (x : String) (need : ι → Formula Perm Role) (s : ℕ)
    (hnd : σ.people.Nodup) :
    (∀ T : Finset ι, T.Nonempty → eval P σ ρ (dutyCondition need x s T) = true) ↔
    (∀ X : Finset Person, X.card ≤ s →
      ∃ f : ι → Person, Function.Injective f ∧
        ∀ i, f i ∈ σ.people ∧ capable P σ ρ x need i (f i) = true ∧ f i ∉ X) := by
  -- the count in a compiled condition is the number of people able to do some step in T
  have hcard : ∀ T : Finset ι,
      (σ.people.filter (fun a => eval P σ (Env.set ρ x a) (bigOr (T.toList.map need)))).length
        = (T.biUnion (capableSet P σ ρ x need)).card := by
    intro T
    have hset : T.biUnion (capableSet P σ ρ x need)
        = (σ.people.filter
            (fun a => eval P σ (Env.set ρ x a) (bigOr (T.toList.map need)))).toFinset := by
      ext a
      simp only [mem_biUnion, capableSet, List.mem_toFinset, List.mem_filter, capable,
        eval_bigOr, List.any_map, List.any_eq_true, Finset.mem_toList, Function.comp]
      constructor
      · rintro ⟨i, hi, ha, hc⟩
        exact ⟨ha, i, hi, hc⟩
      · rintro ⟨ha, i, hi, hc⟩
        exact ⟨i, hi, ha, hc⟩
    rw [hset, List.toFinset_card_of_nodup (hnd.filter _)]
  constructor
  · intro h X hX
    have hc : ∀ T : Finset ι, T.Nonempty → T.card + s ≤ (T.biUnion (capableSet P σ ρ x need)).card := by
      intro T hT
      have hT' := h T hT
      simp only [dutyCondition, eval, decide_eq_true_eq] at hT'
      rw [← hcard]
      exact hT'
    obtain ⟨f, hinj, hf⟩ := (hall_resilient _ s).mpr hc X hX
    refine ⟨f, hinj, fun i => ?_⟩
    have hmem := (hf i).1
    simp only [capableSet, List.mem_toFinset, List.mem_filter] at hmem
    exact ⟨hmem.1, hmem.2, (hf i).2⟩
  · intro h T hT
    have hfeas : ∀ X : Finset Person, X.card ≤ s →
        ∃ f : ι → Person, Function.Injective f ∧
          ∀ i, f i ∈ capableSet P σ ρ x need i ∧ f i ∉ X := by
      intro X hX
      obtain ⟨f, hinj, hf⟩ := h X hX
      refine ⟨f, hinj, fun i => ⟨?_, (hf i).2.2⟩⟩
      simp only [capableSet, List.mem_toFinset, List.mem_filter]
      exact ⟨(hf i).1, (hf i).2.1⟩
    have hge := (hall_resilient (capableSet P σ ρ x need) s).mp hfeas T hT
    simp only [dutyCondition, eval, decide_eq_true_eq]
    rw [hcard]
    exact hge

/-! ## Duties without `distinct`, and collapsing identical needs -/

/-- Without `distinct`, each step is compiled separately to "at least 1 + s
capable people": that holds exactly when, however up to `s` people are
absent, every step still has a capable present person. -/
theorem duty_nondistinct_correct (P : Policy Perm Role) (σ : State Person Perm Role)
    (ρ : String → Person) (x : String) (φ : Formula Perm Role) (s : ℕ) (hnd : σ.people.Nodup) :
    eval P σ ρ (.atLeast (1 + s) x φ) = true ↔
    (∀ X : Finset Person, X.card ≤ s →
      ∃ a ∈ σ.people, eval P σ (Env.set ρ x a) φ = true ∧ a ∉ X) := by
  have key := duty_compiled_correct (ι := Unit) P σ ρ x (fun _ => φ) s hnd
  have hcond : ∀ T : Finset Unit, T.Nonempty → T = Finset.univ := by
    intro T hT
    ext u
    obtain ⟨v, hv⟩ := hT
    cases u; cases v
    simp [hv]
  have huniv : eval P σ ρ (dutyCondition (fun _ => φ) x s (Finset.univ : Finset Unit))
      = eval P σ ρ (.atLeast (1 + s) x φ) := by
    simp [dutyCondition, eval, Finset.toList_singleton, bigOr, ff, Nat.add_comm]
  constructor
  · intro h X hX
    have hall : ∀ T : Finset Unit, T.Nonempty →
        eval P σ ρ (dutyCondition (fun _ => φ) x s T) = true := by
      intro T hT
      rw [hcond T hT, huniv]
      exact h
    obtain ⟨f, _, hf⟩ := key.mp hall X hX
    exact ⟨f (), (hf ()).1, (hf ()).2.1, (hf ()).2.2⟩
  · intro h
    have hfeas : ∀ X : Finset Person, X.card ≤ s →
        ∃ f : Unit → Person, Function.Injective f ∧
          ∀ i, f i ∈ σ.people ∧ capable P σ ρ x (fun _ => φ) i (f i) = true ∧ f i ∉ X := by
      intro X hX
      obtain ⟨a, ha, hc, hx⟩ := h X hX
      exact ⟨fun _ => a, fun u v _ => by cases u; cases v; rfl, fun _ => ⟨ha, hc, hx⟩⟩
    have := key.mpr hfeas Finset.univ Finset.univ_nonempty
    rw [huniv] at this
    exact this

/-- Steps with identical needs collapse: a condition with the same body and
a count at least as large implies the other, so the compiler keeps only the
strongest condition for each set of distinct needs. -/
theorem atLeast_mono (P : Policy Perm Role) (σ : State Person Perm Role) (ρ : String → Person)
    (x : String) (φ ψ : Formula Perm Role) (j k : ℕ) (hjk : j ≤ k)
    (hsame : ∀ a, eval P σ (Env.set ρ x a) φ = eval P σ (Env.set ρ x a) ψ)
    (h : eval P σ ρ (.atLeast k x ψ) = true) : eval P σ ρ (.atLeast j x φ) = true := by
  simp only [eval, decide_eq_true_eq] at h ⊢
  have : σ.people.filter (fun a => eval P σ (Env.set ρ x a) φ)
      = σ.people.filter (fun a => eval P σ (Env.set ρ x a) ψ) := by
    congr 1
    funext a
    exact hsame a
  rw [this]
  omega

end Governor

import Mathlib.Combinatorics.Hall.Basic

/-!
# T3: compiling duties with Hall's theorem

A duty has steps `ι`; `N i` is the finite set of people able to do step `i`.
The duty is *feasible despite any `s` absences* when, for every set `X` of at
most `s` absent people, the steps can be given to pairwise distinct capable
people outside `X`. The compiler replaces that by one counting condition per
non-empty set of steps: `|T| + s ≤ |N(T)|`. This file proves the two agree.
-/

namespace Governor

open Finset

variable {ι α : Type*} [Fintype ι] [DecidableEq ι] [DecidableEq α]

/-- Removing absentees commutes with collecting capable people. -/
theorem biUnion_sdiff_eq (T : Finset ι) (N : ι → Finset α) (X : Finset α) :
    T.biUnion (fun i => N i \ X) = T.biUnion N \ X := by
  ext a
  simp only [mem_biUnion, mem_sdiff]
  constructor
  · rintro ⟨i, hi, ha, hx⟩
    exact ⟨⟨i, hi, ha⟩, hx⟩
  · rintro ⟨⟨i, hi, ha⟩, hx⟩
    exact ⟨i, hi, ha, hx⟩

theorem hall_resilient (N : ι → Finset α) (s : ℕ) :
    (∀ X : Finset α, X.card ≤ s →
      ∃ f : ι → α, Function.Injective f ∧ ∀ i, f i ∈ N i ∧ f i ∉ X) ↔
    (∀ T : Finset ι, T.Nonempty → T.card + s ≤ (T.biUnion N).card) := by
  constructor
  · -- feasible despite absences ⇒ the counting conditions
    intro hfeas T hT
    set U := T.biUnion N with hU
    by_cases hs : s ≤ U.card
    · obtain ⟨X, hXU, hXc⟩ := exists_subset_card_eq hs
      obtain ⟨f, hinj, hf⟩ := hfeas X hXc.le
      have himg : T.image f ⊆ U \ X := by
        intro a ha
        obtain ⟨i, hi, rfl⟩ := mem_image.mp ha
        exact mem_sdiff.mpr ⟨mem_biUnion.mpr ⟨i, hi, (hf i).1⟩, (hf i).2⟩
      have hcard := card_le_card himg
      rw [card_image_of_injective _ hinj, card_sdiff_of_subset hXU, hXc] at hcard
      omega
    · -- fewer than s capable people: absent them all and nobody is left
      obtain ⟨f, _, hf⟩ := hfeas U (by omega)
      obtain ⟨i, hi⟩ := hT
      exact absurd (mem_biUnion.mpr ⟨i, hi, (hf i).1⟩) (hf i).2
  · -- the counting conditions ⇒ feasible despite absences (Hall)
    intro hcount X hX
    have hall : ∀ T : Finset ι, T.card ≤ (T.biUnion fun i => N i \ X).card := by
      intro T
      rcases T.eq_empty_or_nonempty with rfl | hT
      · simp
      · rw [biUnion_sdiff_eq]
        have h1 := hcount T hT
        have h2 := le_card_sdiff X (T.biUnion N)
        omega
    obtain ⟨f, hinj, hf⟩ := (all_card_le_biUnion_card_iff_exists_injective _).mp hall
    exact ⟨f, hinj, fun i => mem_sdiff.mp (hf i)⟩

end Governor

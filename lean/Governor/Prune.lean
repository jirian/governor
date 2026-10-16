import Governor.Duty
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# T4: pruning implied duty conditions

The tool drops the compiled condition for a set of steps `T` when `T`
contains steps `D` whose capable people are pairwise disjoint (proved by the
solver from the SoD invariants) and `|D| * (1 + s) ≥ |T| + s`. Then the
condition follows from the single-step conditions, which are kept: the
holders of the steps in `D` are disjoint sets of at least `1 + s` people.
Only valid at full strength, which is why degraded-mode checks keep every
condition.
-/

namespace Governor

open Finset

variable {Person Perm Role : Type} [DecidableEq Person] [DecidableEq Perm] [DecidableEq Role]
variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-- The combinatorial core. -/
theorem prune_card (N : ι → Finset Person) (s : ℕ) (T D : Finset ι) (hDT : D ⊆ T)
    (hdisj : ∀ i ∈ D, ∀ j ∈ D, i ≠ j → Disjoint (N i) (N j))
    (hsingle : ∀ i ∈ D, 1 + s ≤ (N i).card)
    (hbound : T.card + s ≤ D.card * (1 + s)) :
    T.card + s ≤ (T.biUnion N).card := by
  have hsub : D.biUnion N ⊆ T.biUnion N := biUnion_subset_biUnion_of_subset_left N hDT
  have hsum : (D.biUnion N).card = D.sum (fun i => (N i).card) := card_biUnion hdisj
  have hlow : D.card * (1 + s) ≤ D.sum (fun i => (N i).card) := by
    have := card_nsmul_le_sum D (fun i => (N i).card) (1 + s) hsingle
    exact this
  have := card_le_card hsub
  omega

/-- T4 against the semantics: in any state where the steps of `D` have
disjoint capable people and their single-step conditions hold, the pruned
condition for `T` holds too. -/
theorem prune_sound (P : Policy Perm Role) (σ : State Person Perm Role) (ρ : String → Person)
    (x : String) (need : ι → Formula Perm Role) (s : ℕ) (hnd : σ.people.Nodup)
    (T D : Finset ι) (hDT : D ⊆ T) (hbound : T.card + s ≤ D.card * (1 + s))
    (hdisj : ∀ i ∈ D, ∀ j ∈ D, i ≠ j → ∀ a ∈ σ.people,
      ¬ (capable P σ ρ x need i a = true ∧ capable P σ ρ x need j a = true))
    (hsingle : ∀ i ∈ D, eval P σ ρ (dutyCondition need x s {i}) = true) :
    eval P σ ρ (dutyCondition need x s T) = true := by
  rw [eval_dutyCondition P σ ρ x need s hnd]
  apply prune_card (capableSet P σ ρ x need) s T D hDT
  · intro i hi j hj hij
    rw [Finset.disjoint_left]
    intro a hai haj
    simp only [capableSet, List.mem_toFinset, List.mem_filter] at hai haj
    exact hdisj i hi j hj hij a hai.1 ⟨hai.2, haj.2⟩
  · intro i hi
    have h := (eval_dutyCondition P σ ρ x need s hnd {i}).mp (hsingle i hi)
    simpa [Nat.add_comm] using h
  · exact hbound

end Governor

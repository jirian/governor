import Governor.Semantics

/-!
# T1: inductive soundness

If every admin rule preserves the invariants from every state that satisfies
them (the per-rule check the tool discharges with Z3), then every state
reachable from a valid state is valid.
-/

namespace Governor

variable {Person Perm Role : Type} [DecidableEq Person] [DecidableEq Perm] [DecidableEq Role]

theorem inductive_soundness (P : Policy Perm Role) (rules : List (Rule Perm Role))
    (I : List (Formula Perm Role))
    (hind : ∀ r ∈ rules, ∀ (σ : State Person Perm Role) ρ,
      Inv P I σ → r.enabled P σ ρ → Inv P I (applyAll σ ρ r.effects))
    {σ₀ σ : State Person Perm Role} (h₀ : Inv P I σ₀) (hr : Reach P rules σ₀ σ) :
    Inv P I σ := by
  induction hr with
  | refl => exact h₀
  | step _ hstep ih =>
    obtain ⟨r, hmem, ρ, hen, rfl⟩ := hstep
    exact hind r hmem _ ρ ih hen

end Governor

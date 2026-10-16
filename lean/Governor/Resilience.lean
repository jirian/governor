/-!
# T7: resilience levels

`Inv j` is the invariant with every duty weakened to resilience `j`. Admin
steps must preserve every level; an unrefusable event may lower the level by
one. Then any run with at most `s` events, starting at level `s`, stays at
level `s - (number of events)`, so every duty stays feasible.
-/

namespace Governor

/-- A run that counts its events. -/
inductive Run {S : Type} (adm evt : S → S → Prop) : S → S → Nat → Prop
  | refl (σ) : Run adm evt σ σ 0
  | admin {σ₀ σ σ' n} : Run adm evt σ₀ σ n → adm σ σ' → Run adm evt σ₀ σ' n
  | event {σ₀ σ σ' n} : Run adm evt σ₀ σ n → evt σ σ' → Run adm evt σ₀ σ' (n + 1)

theorem resilience {S : Type} (Inv : Nat → S → Prop) (adm evt : S → S → Prop)
    (hadm : ∀ j σ σ', Inv j σ → adm σ σ' → Inv j σ')
    (hevt : ∀ j σ σ', Inv (j + 1) σ → evt σ σ' → Inv j σ')
    {s : Nat} {σ₀ σ : S} {m : Nat}
    (h₀ : Inv s σ₀) (hrun : Run adm evt σ₀ σ m) (hm : m ≤ s) :
    Inv (s - m) σ := by
  induction hrun with
  | refl => simpa using h₀
  | admin _ hstep ih => exact hadm _ _ _ (ih hm) hstep
  | @event _ _ n _ hstep ih =>
    have hlev : s - n = (s - (n + 1)) + 1 := by omega
    have h := ih (by omega)
    rw [hlev] at h
    exact hevt _ _ _ h hstep

end Governor

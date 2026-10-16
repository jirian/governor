import Governor.Semantics

/-!
# T6: the single-subject lemma

If every effect of a step concerns the same person `a` and none edits a
role, then for any count
whose body only talks about the counted person (no quantifiers), the number
of persons satisfying it drops by at most one. This is what lets the tool
discharge "an event keeps a resilient duty within one level" without a
solver call.
-/

namespace Governor

variable {Person Perm Role : Type} [DecidableEq Person] [DecidableEq Perm] [DecidableEq Role]

/-! ## Effects never change who exists -/

theorem applyEffect_people (σ : State Person Perm Role) (ρ : String → Person)
    (e : Effect Perm Role) : (applyEffect σ ρ e).people = σ.people := by
  cases e <;> rfl

theorem applyAll_people (ρ : String → Person) :
    ∀ (es : List (Effect Perm Role)) (σ : State Person Perm Role),
      (applyAll σ ρ es).people = σ.people
  | [], _ => rfl
  | e :: es, σ => by
    simp only [applyAll, List.foldl_cons]
    have := applyAll_people ρ es (applyEffect σ ρ e)
    simp only [applyAll] at this
    rw [this, applyEffect_people]

/-! ## Locality: effects about `a` leave everyone else's facts alone -/

/-- What a person-local effect leaves unchanged for everyone else. Role
edits are excluded: they change every holder of the role at once. -/
def Unchanged (σ' σ : State Person Perm Role) (b : Person) : Prop :=
  σ'.direct b = σ.direct b ∧ σ'.member b = σ.member b ∧ σ'.xdirect b = σ.xdirect b ∧
    σ'.rgrant = σ.rgrant

theorem applyEffect_local (σ : State Person Perm Role) (ρ : String → Person)
    (e : Effect Perm Role) (b : Person) (hb : b ≠ ρ e.subject) (hnr : e.isRoleEdit = false) :
    Unchanged (applyEffect σ ρ e) σ b := by
  cases e <;> simp_all [Unchanged, applyEffect, Effect.subject, Effect.isRoleEdit] <;> rfl

theorem applyAll_local (ρ : String → Person) (a b : Person) (hab : b ≠ a) :
    ∀ (es : List (Effect Perm Role)) (σ : State Person Perm Role),
      (∀ e ∈ es, ρ e.subject = a ∧ e.isRoleEdit = false) →
      Unchanged (applyAll σ ρ es) σ b
  | [], _, _ => ⟨rfl, rfl, rfl, rfl⟩
  | e :: es, σ, hsub => by
    simp only [applyAll, List.foldl_cons]
    have hrest := applyAll_local ρ a b hab es (applyEffect σ ρ e)
      (fun e' he' => hsub e' (List.mem_cons_of_mem _ he'))
    simp only [applyAll] at hrest
    have he := applyEffect_local σ ρ e b
      (by rw [(hsub e (List.mem_cons_self ..)).1]; exact hab) (hsub e (List.mem_cons_self ..)).2
    exact ⟨hrest.1.trans he.1, hrest.2.1.trans he.2.1, hrest.2.2.1.trans he.2.2.1,
      hrest.2.2.2.trans he.2.2.2⟩

/-- A quantifier-free formula that only mentions the variable `y` and no
reporting lines (a reorganization changes facts about two people). -/
def unary (y : String) : Formula Perm Role → Bool
  | .has x _ => decide (x = y)
  | .inRole x _ => decide (x = y)
  | .xhas x _ _ => decide (x = y)
  | .eq x z => decide (x = y) && decide (z = y)
  | .tt => true
  | .not φ => unary y φ
  | .and φ ψ => unary y φ && unary y ψ
  | .or φ ψ => unary y φ && unary y ψ
  | _ => false

theorem eval_local (P : Policy Perm Role) (σ σ' : State Person Perm Role)
    (y : String) (ρ : String → Person) (hu : Unchanged σ' σ (ρ y)) :
    ∀ φ : Formula Perm Role, unary y φ = true → eval P σ' ρ φ = eval P σ ρ φ
  | .has x p, h => by
    obtain ⟨hd, hm, _, hg⟩ := hu
    simp only [unary, decide_eq_true_eq] at h
    subst h
    simp [eval, holds, hd, hm, hg]
  | .xhas x p k, h => by
    obtain ⟨_, _, hx, _⟩ := hu
    simp only [unary, decide_eq_true_eq] at h
    subst h
    simp [eval, hx]
  | .inRole x r, h => by
    obtain ⟨_, hm, _, _⟩ := hu
    simp only [unary, decide_eq_true_eq] at h
    subst h
    simp [eval, inRole, hm]
  | .eq _ _, _ => rfl
  | .tt, _ => rfl
  | .not φ, h => by
    simp only [unary] at h
    simp [eval, eval_local P σ σ' y ρ hu φ h]
  | .and φ ψ, h => by
    simp only [unary, Bool.and_eq_true] at h
    simp [eval, eval_local P σ σ' y ρ hu φ h.1, eval_local P σ σ' y ρ hu ψ h.2]
  | .or φ ψ, h => by
    simp only [unary, Bool.and_eq_true] at h
    simp [eval, eval_local P σ σ' y ρ hu φ h.1, eval_local P σ σ' y ρ hu ψ h.2]
  | .all _ _, h | .ex _ _, h | .atLeast _ _ _, h | .atMost _ _ _, h
  | .manages _ _, h | .above _ _ _, h => by
    simp [unary] at h

/-! ## Counting -/

/-- How often `a` occurs in a list. -/
def occ (a : Person) : List Person → Nat
  | [] => 0
  | b :: l => (if b = a then 1 else 0) + occ a l

theorem filter_length_le (f g : Person → Bool) (a : Person) (h : ∀ b, b ≠ a → f b = g b) :
    ∀ l : List Person, (l.filter f).length ≤ (l.filter g).length + occ a l
  | [] => by simp [occ]
  | b :: l => by
    have ih := filter_length_le f g a h l
    by_cases hb : b = a
    · subst hb
      cases hf : f b <;> cases hg : g b <;> simp [List.filter_cons, hf, hg, occ] <;> omega
    · have hfg := h b hb
      cases hf : f b <;> simp [List.filter_cons, hf, ← hfg, occ, hb] <;> omega

theorem occ_le_one (a : Person) : ∀ l : List Person, l.Nodup → occ a l ≤ 1
  | [], _ => by simp [occ]
  | b :: l, hnd => by
    rw [List.nodup_cons] at hnd
    have hrest := occ_le_one a l hnd.2
    by_cases hb : b = a
    · subst hb
      have hz : occ b l = 0 := occ_zero b l hnd.1
      simp [occ, hz]
    · simp [occ, hb, hrest]
where
  occ_zero (a : Person) : ∀ l : List Person, a ∉ l → occ a l = 0
    | [], _ => rfl
    | c :: l, hn => by
      simp only [List.mem_cons, not_or] at hn
      simp [occ, Ne.symm hn.1, occ_zero a l hn.2]

/-! ## The lemma -/

theorem single_subject (P : Policy Perm Role) (σ : State Person Perm Role)
    (ρ : String → Person) (es : List (Effect Perm Role)) (a : Person)
    (hsub : ∀ e ∈ es, ρ e.subject = a ∧ e.isRoleEdit = false) (hnd : σ.people.Nodup)
    (k : Nat) (y : String) (φ : Formula Perm Role) (hφ : unary y φ = true)
    (ρ' : String → Person) (h : eval P σ ρ' (.atLeast (k + 1) y φ) = true) :
    eval P (applyAll σ ρ es) ρ' (.atLeast k y φ) = true := by
  simp only [eval, decide_eq_true_eq] at h ⊢
  rw [applyAll_people]
  have hfg : ∀ b, b ≠ a →
      eval P σ (Env.set ρ' y b) φ = eval P (applyAll σ ρ es) (Env.set ρ' y b) φ := by
    intro b hb
    have hloc := applyAll_local ρ a b hb es σ hsub
    have hy : Env.set ρ' y b y = b := by simp [Env.set]
    exact (eval_local P σ (applyAll σ ρ es) y (Env.set ρ' y b) (by rw [hy]; exact hloc) φ hφ).symm
  have hle := filter_length_le _ _ a hfg σ.people
  have h1 := occ_le_one a σ.people hnd
  omega

end Governor

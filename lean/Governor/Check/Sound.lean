import Mathlib
import Governor.Check.VC
import Governor.Check.Model

/-!
# Soundness of the verification conditions

If the solver reports a query unsatisfiable, the rule preserves the invariant
(`preserved_sound`). The proof builds, from any concrete state, a model of the
query's pre-state: the domain is the state's people, and each function symbol
is read off the state. Then

* the pre-state symbols represent the state (`rep_pre`);
* each symbolic effect represents the concrete effect (`rep_applyEffect`);
* each encoded formula means what `eval` says (`encode_correct`),

so a state where the rule breaks the invariant would satisfy the query.
-/

namespace Governor.Check
open Governor

/-! ## The model of a state -/

section
variable (σ : State String String String)

/-- The domain: the state's people. -/
abbrev Dom := {a : String // a ∈ σ.people}

def model : Interp (Dom σ) where
  fn
    | .d p, [a] => σ.direct a.val p
    | .m r, [a] => σ.member a.val r
    | .rel, [a, b] => σ.manages a.val b.val
    | .g r p, [] => σ.rgrant r p
    | .x k p, [a] => σ.xdirect a.val k p
    | _, _ => false

end

/-! ## Symbolic states represent concrete ones -/

section
variable {σ : State String String String} (ρ : String → String) (xs : List String)

/-- `ν` gives each parameter in `xs` the person `ρ` gives it. -/
def Agree (ν : V → Dom σ) : Prop := ∀ x ∈ xs, (ν (pv x)).val = ρ x

/-- `S` means `τ` (over the people of `σ`) under every `ν` that agrees with `ρ`. -/
def Rep (S : Sym) (τ : State String String String) : Prop :=
  ∀ ν : V → Dom σ, Agree ρ xs ν →
    (∀ a p, denote (model σ) ν (S.direct a p) ↔ τ.direct (ν a).val p = true) ∧
    (∀ a r, denote (model σ) ν (S.member a r) ↔ τ.member (ν a).val r = true) ∧
    (∀ a b, denote (model σ) ν (S.manages a b) ↔ τ.manages (ν a).val (ν b).val = true) ∧
    (∀ r p, denote (model σ) ν (S.rgrant r p) ↔ τ.rgrant r p = true) ∧
    (∀ a k p, denote (model σ) ν (S.xdirect a k p) ↔ τ.xdirect (ν a).val k p = true)

/-- Editable grants are the only role grants in force. -/
def GrantsWF (E : List (String × String)) (τ : State String String String) : Prop :=
  ∀ r p, τ.rgrant r p = true → (r, p) ∈ E

theorem rep_pre (E : List (String × String)) (hwf : GrantsWF E σ) :
    Rep ρ xs (σ := σ) (preSym E) σ := by
  intro ν _
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> intros <;> simp [preSym, denote, model]
  rename_i r p
  by_cases h : (r, p) ∈ E
  · simp [h, denote]
  · have : σ.rgrant r p = false := by
      cases hσ : σ.rgrant r p
      · rfl
      · exact absurd (hwf r p hσ) h
    simp [h, denote, this]

theorem denote_eq_pv {ν : V → Dom σ} (hν : Agree ρ xs ν) {x : String} (hx : x ∈ xs) (a : V) :
    denote (model σ) ν (.eq a (pv x)) ↔ (ν a).val = ρ x := by
  simp only [denote, ← hν x hx]
  exact Subtype.ext_iff

theorem rep_applyEffect {S : Sym} {τ : State String String String} (h : Rep ρ xs (σ := σ) S τ)
    (e : E) (he : ∀ x ∈ Effect.vars e, x ∈ xs) :
    Rep ρ xs (σ := σ) (applyEffectS S e) (applyEffect τ ρ e) := by
  intro ν hν
  obtain ⟨hd, hm, hr, hg, hx⟩ := h ν hν
  cases e with
  | gains x p =>
    have := denote_eq_pv ρ xs hν (he x (by simp [Effect.vars]))
    refine ⟨?_, hm, hr, hg, hx⟩
    intro a q
    by_cases hq : q = p <;> simp [applyEffectS, applyEffect, hq, hd, this]
  | loses x p =>
    have := denote_eq_pv ρ xs hν (he x (by simp [Effect.vars]))
    refine ⟨?_, hm, hr, hg, hx⟩
    intro a q
    by_cases hq : q = p <;> simp [applyEffectS, applyEffect, hq, hd, this]
  | joins x r =>
    have := denote_eq_pv ρ xs hν (he x (by simp [Effect.vars]))
    refine ⟨hd, ?_, hr, hg, hx⟩
    intro a s
    by_cases hs : s = r <;> simp [applyEffectS, applyEffect, hs, hm, this]
  | leaves x r =>
    have := denote_eq_pv ρ xs hν (he x (by simp [Effect.vars]))
    refine ⟨hd, ?_, hr, hg, hx⟩
    intro a s
    by_cases hs : s = r <;> simp [applyEffectS, applyEffect, hs, hm, this]
  | departs x =>
    have := denote_eq_pv ρ xs hν (he x (by simp [Effect.vars]))
    refine ⟨?_, ?_, ?_, hg, ?_⟩ <;> intros <;> simp [applyEffectS, applyEffect, hd, hm, hr, hx, this]
  | reports x m =>
    have h1 := denote_eq_pv ρ xs hν (he x (by simp [Effect.vars]))
    have h2 := denote_eq_pv ρ xs hν (he m (by simp [Effect.vars]))
    refine ⟨hd, hm, ?_, hg, hx⟩
    intro a b
    simp [applyEffectS, applyEffect, hr, h1, h2]
  | roleAdds r p =>
    refine ⟨hd, hm, hr, ?_, hx⟩
    intro rr q
    by_cases h : rr = r ∧ q = p
    · obtain ⟨rfl, rfl⟩ := h; simp [applyEffectS, applyEffect, denote]
    · simp [applyEffectS, applyEffect, h, hg]
  | roleDrops r p =>
    refine ⟨hd, hm, hr, ?_, hx⟩
    intro rr q
    by_cases h : rr = r ∧ q = p
    · obtain ⟨rfl, rfl⟩ := h; simp [applyEffectS, applyEffect, denote]
    · simp [applyEffectS, applyEffect, h, hg]; tauto
  | xgains x p k =>
    have := denote_eq_pv ρ xs hν (he x (by simp [Effect.vars]))
    refine ⟨hd, hm, hr, hg, ?_⟩
    intro a kk q
    by_cases h : kk = k ∧ q = p
    · obtain ⟨rfl, rfl⟩ := h; simp [applyEffectS, applyEffect, hx, this]
    · simp [applyEffectS, applyEffect, h, hx]; tauto
  | xends x k =>
    have := denote_eq_pv ρ xs hν (he x (by simp [Effect.vars]))
    refine ⟨hd, hm, hr, hg, ?_⟩
    intro a kk q
    by_cases h : kk = k <;> simp [applyEffectS, applyEffect, h, hx, this]

theorem rep_applyAll {S : Sym} {τ : State String String String} (h : Rep ρ xs (σ := σ) S τ)
    (es : List E) (he : ∀ e ∈ es, ∀ x ∈ Effect.vars e, x ∈ xs) :
    Rep ρ xs (σ := σ) (applyAllS S es) (applyAll τ ρ es) := by
  induction es generalizing S τ with
  | nil => simpa [applyAllS, applyAll] using h
  | cons e es ih =>
    simp only [applyAllS, applyAll, List.foldl_cons]
    exact ih (rep_applyEffect ρ xs h e (he e (by simp))) (fun e' he' => he e' (by simp [he']))

end

/-! ## Binders -/

/-- `v` is not a binder numbered `n` or above. -/
def Fresh (n : Nat) (v : V) : Prop := ∀ m, v = .b m → m < n

theorem Fresh.mono {n n' : Nat} {v : V} (h : Fresh n v) (hle : n ≤ n') : Fresh n' v :=
  fun m hm => lt_of_lt_of_le (h m hm) hle

theorem Fresh.ne {n : Nat} {v : V} (h : Fresh n v) : v ≠ bv n := by
  intro hv; exact absurd (h n hv) (lt_irrefl n)

theorem pv_ne_bv (x : String) (n : Nat) : pv x ≠ bv n := by simp [pv, bv]

/-- Set several variables at once. -/
def setMany {D : Type} (ν : V → D) : List V → List D → V → D
  | w :: ws, d :: ds => setMany (Env.set ν w d) ws ds
  | _, _ => ν

theorem setMany_not_mem {D : Type} (ν : V → D) (ws : List V) (ds : List D) (v : V)
    (hv : v ∉ ws) : setMany ν ws ds v = ν v := by
  induction ws generalizing ν ds with
  | nil => cases ds <;> rfl
  | cons w ws ih =>
    cases ds with
    | nil => rfl
    | cons d ds =>
      simp only [setMany]
      rw [ih _ _ (fun h => hv (List.mem_cons_of_mem _ h))]
      simp [Env.set, show v ≠ w from fun h => hv (h ▸ List.mem_cons_self)]

theorem map_setMany {D : Type} (ν : V → D) (ws : List V) (ds : List D) (hws : ws.Nodup)
    (hlen : ds.length = ws.length) : ws.map (setMany ν ws ds) = ds := by
  induction ws generalizing ν ds with
  | nil => cases ds <;> simp_all
  | cons w ws ih =>
    cases ds with
    | nil => simp at hlen
    | cons d ds =>
      simp only [List.nodup_cons] at hws
      simp only [List.map_cons, setMany]
      rw [setMany_not_mem _ _ _ _ hws.1, ih _ _ hws.2 (by simpa using hlen)]
      simp [Env.set]

theorem denote_exs {D : Type} (M : Interp D) (ν : V → D) (ws : List V) (body : Smt) :
    denote M ν (exs ws body) ↔ ∃ ds : List D, ds.length = ws.length ∧ denote M (setMany ν ws ds) body := by
  induction ws generalizing ν with
  | nil => simp [exs, setMany]
  | cons w ws ih =>
    simp only [exs, List.foldr_cons] at ih ⊢
    simp only [denote, ih]
    constructor
    · rintro ⟨d, ds, hl, hb⟩; exact ⟨d :: ds, by simp [hl], hb⟩
    · rintro ⟨_ | ⟨d, ds⟩, hl, hb⟩
      · simp at hl
      · exact ⟨d, ds, by simpa using hl, hb⟩

theorem denote_distinctS {D : Type} (M : Interp D) (ν : V → D) (ws : List V) :
    denote M ν (distinctS ws) ↔ (ws.map ν).Nodup := by
  induction ws with
  | nil => simp [distinctS, denote]
  | cons w ws ih =>
    simp only [distinctS, denote_and', denote_every, ih, List.map_cons, List.nodup_cons,
      List.mem_map, denote]
    constructor
    · rintro ⟨h, hn⟩; exact ⟨fun ⟨v, hv, he⟩ => h v hv he.symm, hn⟩
    · rintro ⟨h, hn⟩; exact ⟨fun v hv he => h ⟨v, hv, he.symm⟩, hn⟩

/-- Counting over a list without duplicates: at least `k` satisfy `g` exactly
when there are `k` distinct ones that do. -/
theorem le_filter_length_iff {α : Type} [DecidableEq α] (l : List α) (hl : l.Nodup) (g : α → Bool)
    (k : Nat) :
    k ≤ (l.filter g).length ↔ ∃ L : List {a // a ∈ l}, L.length = k ∧ L.Nodup ∧ ∀ d ∈ L, g d.val := by
  constructor
  · intro hk
    let A := l.attach.filter (fun d => g d.val)
    have hA : A.length = (l.filter g).length := by
      have : A.map Subtype.val = l.filter g := by
        have h := List.filter_map (f := Subtype.val) (p := g) (l := l.attach)
        simp only [List.attach_map_subtype_val] at h
        rw [h]; rfl
      rw [← this, List.length_map]
    refine ⟨A.take k, by simp [hA, hk], (hl.attach.filter _).sublist (List.take_sublist _ _), ?_⟩
    · intro d hd
      have := List.mem_of_mem_take hd
      simpa [A] using this
  · rintro ⟨L, rfl, hL, hg⟩
    have hsub : L.map Subtype.val ⊆ l.filter g := by
      intro a ha
      obtain ⟨d, hd, rfl⟩ := List.mem_map.1 ha
      exact List.mem_filter.2 ⟨d.2, hg d hd⟩
    have := (List.subperm_of_subset (hL.map Subtype.val_injective) hsub).length_le
    simpa using this

/-! ## Encoded formulas mean what `eval` says -/

section
variable {σ : State String String String} (ρ : String → String) (xs : List String)

theorem agree_set {ν : V → Dom σ} (h : Agree ρ xs ν) (n : Nat) (d : Dom σ) :
    Agree ρ xs (Env.set ν (bv n) d) := by
  intro x hx; simp only [Env.set, pv_ne_bv, ite_false]; exact h x hx

theorem agree_setMany {ν : V → Dom σ} (h : Agree ρ xs ν) (ws : List V) (hws : ∀ w ∈ ws, ∃ m, w = bv m)
    (ds : List (Dom σ)) : Agree ρ xs (setMany ν ws ds) := by
  intro x hx
  rw [setMany_not_mem]
  · exact h x hx
  · intro hm; obtain ⟨m, hm⟩ := hws _ hm; exact pv_ne_bv x m hm

variable (P : Policy String String) {S : Sym} {τ : State String String String}
  (hrep : Rep ρ xs (σ := σ) S τ) (hp : τ.people = σ.people)
include hrep

theorem holdsS_correct {ν : V → Dom σ} (hν : Agree ρ xs ν) (a : V) (p : String) :
    denote (model σ) ν (holdsS P S a p) ↔ holds P τ (ν a).val p = true := by
  obtain ⟨hd, hm, -, hg, -⟩ := hrep ν hν
  simp [holdsS, holds, hd, hm, hg, List.any_eq_true]

theorem inRoleS_correct {ν : V → Dom σ} (hν : Agree ρ xs ν) (a : V) (r : String) :
    denote (model σ) ν (inRoleS P S a r) ↔ inRole P τ (ν a).val r = true := by
  obtain ⟨-, hm, -, -, -⟩ := hrep ν hν
  simp [inRoleS, Governor.inRole, hm, List.any_eq_true]

include hp

theorem aboveS_correct (d : Nat) : ∀ (n : Nat) (u l : V) (ν : V → Dom σ), Agree ρ xs ν →
    Fresh n u → Fresh n l →
    (denote (model σ) ν (aboveS S n d u l) ↔ aboveB τ d (ν u).val (ν l).val = true) := by
  induction d with
  | zero => intros; simp [aboveS, aboveB, denote]
  | succ d ih =>
    intro n u l ν hν hu hl
    obtain ⟨-, -, hr, -, -⟩ := hrep ν hν
    have hstep : ∀ m : Dom σ,
        denote (model σ) (Env.set ν (bv n) m) (Smt.and' (S.manages (bv n) l) (aboveS S (n + 1) d u (bv n)))
          ↔ (τ.manages m.val (ν l).val = true ∧ aboveB τ d (ν u).val m.val = true) := by
      intro m
      have hν' := agree_set ρ xs hν n m
      obtain ⟨-, -, hr', -, -⟩ := hrep _ hν'
      have e1 : Env.set ν (bv n) m (bv n) = m := by simp [Env.set]
      have e2 : Env.set ν (bv n) m l = ν l := by simp [Env.set, hl.ne]
      have e3 : Env.set ν (bv n) m u = ν u := by simp [Env.set, hu.ne]
      rw [denote_and', hr', ih (n + 1) u (bv n) _ hν' (hu.mono (by omega))
        (fun k hk => by simp [bv] at hk; omega), e1, e2, e3]
    simp only [aboveS, denote_or', hr, denote, hstep, aboveB, Bool.or_eq_true, List.any_eq_true,
      Bool.and_eq_true, hp]
    constructor
    · rintro (h | ⟨m, hm⟩)
      · exact Or.inl h
      · exact Or.inr ⟨m.val, m.2, hm⟩
    · rintro (h | ⟨m, hmem, hm⟩)
      · exact Or.inl h
      · exact Or.inr ⟨⟨m, hmem⟩, hm⟩

end

/-- Binder names for `k` counting witnesses, starting at `n`. -/
theorem ws_facts (n k : Nat) :
    let ws := (List.range k).map fun i => bv (n + i)
    ws.Nodup ∧ ws.length = k ∧ (∀ w ∈ ws, ∃ m, w = bv m) ∧
      (∀ w ∈ ws, Fresh (n + k) w) ∧ (∀ v, Fresh n v → v ∉ ws) := by
  intro ws
  refine ⟨?_, by simp [ws], ?_, ?_, ?_⟩
  · exact (List.nodup_range).map (fun i j h => by simpa [bv] using h)
  · intro w hw; obtain ⟨i, -, rfl⟩ := List.mem_map.1 hw; exact ⟨_, rfl⟩
  · intro w hw m hm
    obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hw
    simp [bv] at hm; simp at hi; omega
  · intro v hv hmem
    obtain ⟨i, -, rfl⟩ := List.mem_map.1 hmem
    have := hv (n + i) rfl; omega

section
variable {σ : State String String String} (ρ : String → String) (xs : List String)
  (P : Policy String String) {S : Sym} {τ : State String String String}
  (hrep : Rep ρ xs (σ := σ) S τ) (hp : τ.people = σ.people) (hnd : σ.people.Nodup)
include hrep hp

omit hrep hp in
/-- The counting encoding: `k` pairwise distinct witnesses, each satisfying
the body, with the body's correctness as a hypothesis. -/
theorem count_correct (φ : F) (k n m : Nat) (hm : m = n + k) (x : String) (η : String → V)
    (ν : V → Dom σ) (hν : Agree ρ xs ν) (hη : ∀ y, Fresh n (η y))
    (ih : ∀ (n : Nat) (η : String → V) (ν : V → Dom σ), Agree ρ xs ν → (∀ y, Fresh n (η y)) →
      (denote (model σ) ν (encode P S n η φ) ↔ eval P τ (fun y => (ν (η y)).val) φ = true)) :
    denote (model σ) ν (exs ((List.range k).map fun i => bv (n + i))
        (Smt.and' (distinctS ((List.range k).map fun i => bv (n + i)))
          (Smt.every ((List.range k).map fun i => bv (n + i)) fun w => encode P S m (Env.set η x w) φ)))
      ↔ ∃ L : List (Dom σ), L.length = k ∧ L.Nodup ∧
          ∀ d ∈ L, eval P τ (Governor.Env.set (fun y => (ν (η y)).val) x d.val) φ = true := by
  subst hm
  obtain ⟨hnd_ws, hlen, hb, hfr, hnot⟩ := ws_facts n k
  set ws := (List.range k).map fun i => bv (n + i)
  rw [denote_exs]
  simp only [denote_and', denote_distinctS, denote_every]
  have hval : ∀ ds : List (Dom σ), ∀ w ∈ ws,
      (denote (model σ) (setMany ν ws ds) (encode P S (n + k) (Env.set η x w) φ) ↔
        eval P τ (Governor.Env.set (fun y => (ν (η y)).val) x (setMany ν ws ds w).val) φ = true) := by
    intro ds w hw
    rw [ih (n + k) _ _ (agree_setMany ρ xs hν ws hb ds)]
    · congr! 2; funext y
      by_cases hy : y = x
      · subst hy; simp [Env.set, Governor.Env.set]
      · simp [Env.set, Governor.Env.set, hy, setMany_not_mem _ _ _ _ (hnot _ (hη y))]
    · intro y; by_cases hy : y = x
      · subst hy; simp only [Env.set, ite_true]; exact hfr w hw
      · simp only [Env.set, hy, ite_false]; exact (hη y).mono (by omega)
  constructor
  · rintro ⟨ds, hds, hnodup, hall⟩
    rw [map_setMany ν ws ds hnd_ws hds] at hnodup
    refine ⟨ds, hds.trans hlen, hnodup, ?_⟩
    intro d hd
    rw [← map_setMany ν ws ds hnd_ws hds] at hd
    obtain ⟨w, hw, rfl⟩ := List.mem_map.1 hd
    exact (hval ds w hw).1 (hall w hw)
  · rintro ⟨L, hL, hLn, hLg⟩
    have hL' : L.length = ws.length := hL.trans hlen.symm
    refine ⟨L, hL', ?_, ?_⟩
    · rw [map_setMany ν ws L hnd_ws hL']; exact hLn
    · intro w hw
      rw [hval L w hw]
      have hmem : setMany ν ws L w ∈ ws.map (setMany ν ws L) := List.mem_map_of_mem hw
      rw [map_setMany ν ws L hnd_ws hL'] at hmem
      exact hLg _ hmem

include hnd in
theorem encode_correct (φ : F) : ∀ (n : Nat) (η : String → V) (ν : V → Dom σ),
    Agree ρ xs ν → (∀ y, Fresh n (η y)) →
    (denote (model σ) ν (encode P S n η φ) ↔ eval P τ (fun y => (ν (η y)).val) φ = true) := by
  induction φ with
  | has x p => intro n η ν hν _; exact holdsS_correct ρ xs P hrep hν _ p
  | inRole x r => intro n η ν hν _; exact inRoleS_correct ρ xs P hrep hν _ r
  | eq x y => intro n η ν hν _; simp [encode, eval, denote, Subtype.ext_iff]
  | tt => intro n η ν _ _; simp [encode, eval, denote]
  | not φ ih => intro n η ν hν hη; simp [encode, eval, ih n η ν hν hη]
  | and φ ψ ih₁ ih₂ =>
    intro n η ν hν hη; simp [encode, eval, ih₁ n η ν hν hη, ih₂ n η ν hν hη]
  | or φ ψ ih₁ ih₂ =>
    intro n η ν hν hη; simp [encode, eval, ih₁ n η ν hν hη, ih₂ n η ν hν hη]
  | all x φ ih =>
    intro n η ν hν hη
    have key : ∀ d : Dom σ, denote (model σ) (Env.set ν (bv n) d) (encode P S (n + 1) (Env.set η x (bv n)) φ)
        ↔ eval P τ (Governor.Env.set (fun y => (ν (η y)).val) x d.val) φ = true := by
      intro d
      rw [ih (n + 1) _ _ (agree_set ρ xs hν n d)]
      · congr! 2; funext y
        by_cases hy : y = x
        · subst hy; simp [Env.set, Governor.Env.set]
        · simp [Env.set, Governor.Env.set, hy, (hη y).ne]
      · intro y; by_cases hy : y = x
        · subst hy; intro m hm; simp [Env.set, bv] at hm; omega
        · simp only [Env.set, hy, ite_false]; exact (hη y).mono (by omega)
    simp only [encode, denote, key, eval, List.all_eq_true, hp]
    exact ⟨fun h a ha => h ⟨a, ha⟩, fun h d => h d.val d.2⟩
  | ex x φ ih =>
    intro n η ν hν hη
    have key : ∀ d : Dom σ, denote (model σ) (Env.set ν (bv n) d) (encode P S (n + 1) (Env.set η x (bv n)) φ)
        ↔ eval P τ (Governor.Env.set (fun y => (ν (η y)).val) x d.val) φ = true := by
      intro d
      rw [ih (n + 1) _ _ (agree_set ρ xs hν n d)]
      · congr! 2; funext y
        by_cases hy : y = x
        · subst hy; simp [Env.set, Governor.Env.set]
        · simp [Env.set, Governor.Env.set, hy, (hη y).ne]
      · intro y; by_cases hy : y = x
        · subst hy; intro m hm; simp [Env.set, bv] at hm; omega
        · simp only [Env.set, hy, ite_false]; exact (hη y).mono (by omega)
    simp only [encode, denote, key, eval, List.any_eq_true, hp]
    exact ⟨fun ⟨d, h⟩ => ⟨d.val, d.2, h⟩, fun ⟨a, ha, h⟩ => ⟨⟨a, ha⟩, h⟩⟩
  | atLeast k x φ ih =>
    intro n η ν hν hη
    simp only [encode]
    rw [count_correct ρ xs P φ k n (n + k) rfl x η ν hν hη ih]
    simp only [eval, decide_eq_true_iff, hp]
    rw [le_filter_length_iff σ.people hnd]
  | atMost k x φ ih =>
    intro n η ν hν hη
    simp only [encode, denote_not']
    rw [count_correct ρ xs P φ (k + 1) n (n + k + 1) (by omega) x η ν hν hη ih]
    simp only [eval, decide_eq_true_iff, hp]
    rw [← le_filter_length_iff σ.people hnd
      (fun a => eval P τ (Governor.Env.set (fun y => (ν (η y)).val) x a) φ) (k + 1)]
    omega
  | manages x y =>
    intro n η ν hν _; obtain ⟨-, -, hr, -, -⟩ := hrep ν hν; simp [encode, eval, hr]
  | above d x y =>
    intro n η ν hν hη; simp only [encode, eval]
    exact aboveS_correct ρ xs hrep hp d n _ _ ν hν (hη x) (hη y)
  | xhas x p k =>
    intro n η ν hν _; obtain ⟨-, -, -, -, hx⟩ := hrep ν hν; simp [encode, eval, hx]

end

/-! ## Free variables -/

theorem eval_congr (P : Policy String String) (τ : State String String String) (φ : F) :
    ∀ ρ₁ ρ₂ : String → String, (∀ y ∈ fv φ, ρ₁ y = ρ₂ y) → eval P τ ρ₁ φ = eval P τ ρ₂ φ := by
  induction φ with
  | not φ ih => intro ρ₁ ρ₂ h; simp [eval, ih ρ₁ ρ₂ h]
  | and φ ψ ih₁ ih₂ =>
    intro ρ₁ ρ₂ h
    simp only [eval, ih₁ ρ₁ ρ₂ (fun y hy => h y (by simp [fv, hy])),
      ih₂ ρ₁ ρ₂ (fun y hy => h y (by simp [fv, hy]))]
  | or φ ψ ih₁ ih₂ =>
    intro ρ₁ ρ₂ h
    simp only [eval, ih₁ ρ₁ ρ₂ (fun y hy => h y (by simp [fv, hy])),
      ih₂ ρ₁ ρ₂ (fun y hy => h y (by simp [fv, hy]))]
  | all x φ ih | ex x φ ih | atLeast k x φ ih | atMost k x φ ih =>
    intro ρ₁ ρ₂ h
    have h' : ∀ a, ∀ y ∈ fv φ, Governor.Env.set ρ₁ x a y = Governor.Env.set ρ₂ x a y := by
      intro a y hy
      by_cases hyx : y = x
      · simp [Governor.Env.set, hyx]
      · simp only [Governor.Env.set, hyx, ite_false]; exact h y (by simp [fv, hy, hyx])
    have hf : (fun a => eval P τ (Governor.Env.set ρ₁ x a) φ) =
        (fun a => eval P τ (Governor.Env.set ρ₂ x a) φ) := funext fun a => ih _ _ (h' a)
    simp only [eval, hf]
  | _ => intro ρ₁ ρ₂ h; simp_all [fv, eval]

/-! ## The verdict -/

theorem applyAll_people (σ : State String String String) (ρ : String → String) (es : List E) :
    (applyAll σ ρ es).people = σ.people := by
  induction es generalizing σ with
  | nil => rfl
  | cons e es ih =>
    simp only [applyAll, List.foldl_cons] at ih ⊢
    rw [ih]; cases e <;> rfl

/-- What the solver claims when it answers `unsat`. -/
def Unsat (t : Smt) : Prop := ∀ (D : Type) (M : Interp D) (ν : V → D), Nonempty D → ¬ denote M ν t

/-- A rule is well formed when its guard and effects mention only its parameters. -/
def NamedRule.WF (R : NamedRule) : Prop :=
  (∀ g ∈ R.rule.guard, ∀ y ∈ fv g, y ∈ R.params) ∧
  (∀ e ∈ R.rule.effects, ∀ x ∈ Effect.vars e, x ∈ R.params)

theorem NamedRule.wfB_spec (R : NamedRule) (h : R.wfB = true) : R.WF := by
  simp only [NamedRule.wfB, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at h
  exact ⟨h.1, h.2⟩

/-- **Soundness of `preserved`.** If the checker reports `preserved` for rule `R`
and invariant `φ` (by the frame test, or because the solver found the query,
with any subset of the assumptions, unsatisfiable), then from every valid
state, `R` with parameters among the people leaves `φ` true. -/
theorem preserved_sound (pr : Program) (R : NamedRule) (hR : R.WF) (φ : F)
    (hφ : φ ∈ pr.invariants.map Prod.snd) (hclosed : ∀ ψ ∈ pr.invariants.map Prod.snd, fv ψ = [])
    (hverdict : (query pr R φ).framed = true ∨
      ∃ sub, (∀ a ∈ sub, a ∈ (query pr R φ).assumptions) ∧ Unsat ((query pr R φ).formulaOf sub))
    (σ : State String String String) (ρ : String → String) (hnd : σ.people.Nodup)
    (hne : σ.people ≠ []) (hpar : ∀ x ∈ R.params, ρ x ∈ σ.people)
    (hgw : GrantsWF pr.editable σ) (hinv : Inv pr.policy (pr.invariants.map Prod.snd) σ)
    (hen : R.rule.enabled pr.policy σ ρ) :
    ∀ ρ', eval pr.policy (applyAll σ ρ R.rule.effects) ρ' φ = true := by
  obtain ⟨d₀, hd₀⟩ := List.exists_mem_of_ne_nil _ hne
  let dflt : Dom σ := ⟨d₀, hd₀⟩
  let ν : V → Dom σ := fun
    | .p x => if h : ρ x ∈ σ.people then ⟨ρ x, h⟩ else dflt
    | .b _ => dflt
  have hν : Agree ρ R.params ν := by
    intro x hx; simp [ν, pv, hpar x hx]
  have hfresh : ∀ y, Fresh 0 (pv y) := by intro y m hm; simp [pv] at hm
  let ρν : String → String := fun y => (ν (pv y)).val
  let pre := preSym pr.editable
  have hpre : Rep ρ R.params (σ := σ) pre σ := rep_pre ρ R.params pr.editable hgw
  have hpost := rep_applyAll ρ R.params hpre R.rule.effects hR.2
  have hpeople := applyAll_people σ ρ R.rule.effects
  -- The goal in the post-state, through the encoding.
  have hgoal : denote (model σ) ν (query pr R φ).goalPost ↔
      eval pr.policy (applyAll σ ρ R.rule.effects) ρν φ = true :=
    encode_correct ρ R.params pr.policy hpost hpeople hnd φ 0 pv ν hν hfresh
  have hgoalPre : denote (model σ) ν (query pr R φ).goalPre ↔ eval pr.policy σ ρν φ = true :=
    encode_correct ρ R.params pr.policy hpre rfl hnd φ 0 pv ν hν hfresh
  -- φ is closed, so its value does not depend on the environment.
  have hφc := hclosed φ hφ
  have closed_env : ∀ ρ₁ ρ₂, eval pr.policy (applyAll σ ρ R.rule.effects) ρ₁ φ =
      eval pr.policy (applyAll σ ρ R.rule.effects) ρ₂ φ :=
    fun ρ₁ ρ₂ => eval_congr _ _ φ ρ₁ ρ₂ (by simp [hφc])
  intro ρ'
  rw [closed_env ρ' ρν]
  rcases hverdict with hframe | ⟨sub, hsub, hunsat⟩
  · -- Frame: the post-state goal is the pre-state goal, which holds.
    have : (query pr R φ).goalPre = (query pr R φ).goalPost := by
      simpa [Query.framed] using hframe
    rw [← hgoal, ← this, hgoalPre]
    exact hinv φ hφ ρν
  · by_contra hbad
    apply hunsat (Dom σ) (model σ) ν ⟨dflt⟩
    simp only [Query.formulaOf, denote_and', denote_every, denote_not', hgoal, hbad, id]
    refine ⟨?_, ?_, by simp⟩
    · intro a ha
      have ha := hsub a ha
      simp only [query, queryWith, preInvs, List.mem_map] at ha
      obtain ⟨⟨n, ψ⟩, hψ, rfl⟩ := ha
      rw [encode_correct ρ R.params pr.policy hpre rfl hnd ψ 0 pv ν hν hfresh]
      exact hinv ψ (List.mem_map.2 ⟨_, hψ, rfl⟩) ρν
    · simp only [query, queryWith, denote_every]
      intro g hg
      rw [encode_correct ρ R.params pr.policy hpre rfl hnd g 0 pv ν hν hfresh]
      rw [eval_congr _ _ g ρν ρ (fun y hy => hν y (hR.1 g hg y hy))]
      exact hen g hg

/-- **Soundness of `cti`.** A passing `certify` is a genuine counterexample: a
valid state (people listed once, parameters among them, every invariant true)
where the rule is enabled and the invariant fails afterwards. -/
theorem cti_sound (pr : Program) (R : NamedRule) (φ : F)
    (hclosed : ∀ ψ ∈ pr.invariants.map Prod.snd, fv ψ = [])
    (σ : State String String String) (ρ : String → String) (h : certify pr R φ σ ρ = true) :
    σ.people.Nodup ∧ (∀ x ∈ R.params, ρ x ∈ σ.people) ∧
      Inv pr.policy (pr.invariants.map Prod.snd) σ ∧ R.rule.enabled pr.policy σ ρ ∧
      ∃ ρ', eval pr.policy (applyAll σ ρ R.rule.effects) ρ' φ = false := by
  simp only [certify, certifyWith, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
    List.contains_iff_mem, Bool.not_eq_true'] at h
  obtain ⟨⟨⟨⟨hnd, hpar⟩, hinv⟩, hguard⟩, hgoal⟩ := h
  refine ⟨hnd, hpar, ?_, hguard, ρ, hgoal⟩
  intro ψ hψ ρ'
  rw [eval_congr _ _ _ ρ' ρ (by simp [hclosed _ hψ])]
  exact hinv _ hψ

/-- States read from a model only grant editable pairs to roles. -/
theorem model_state_grantsWF (M : Model) (E : List (String × String)) :
    GrantsWF E (M.state E) := by
  intro r p h
  simp only [Model.state, Bool.and_eq_true, List.contains_iff_mem] at h
  exact h.1

/-! ## Any assumptions, any goal

The same argument with the assumed formulas and the goal as parameters. It
covers events (assumptions: the invariants; goal: one weakened by a level of
resilience) and degraded mode (both at a reduced level). -/

/-- **Soundness of `preserved`, general form.** For closed assumptions `A` and
a closed goal: if the checker reports `preserved` and a valid state satisfies
`A` and the goal, the rule leaves the goal true. -/
theorem query_sound (pr : Program) (R : NamedRule) (hR : R.WF) (A : List F) (goal : F)
    (hclosed : ∀ ψ ∈ A, fv ψ = []) (hgc : fv goal = [])
    (hverdict : (queryFor pr A R goal).framed = true ∨
      ∃ sub, (∀ a ∈ sub, a ∈ (queryFor pr A R goal).assumptions) ∧
        Unsat ((queryFor pr A R goal).formulaOf sub))
    (σ : State String String String) (ρ : String → String) (hnd : σ.people.Nodup)
    (hne : σ.people ≠ []) (hpar : ∀ x ∈ R.params, ρ x ∈ σ.people)
    (hgw : GrantsWF pr.editable σ) (hA : ∀ ψ ∈ A, ∀ ρ, eval pr.policy σ ρ ψ = true)
    (hpreGoal : ∀ ρ, eval pr.policy σ ρ goal = true)
    (hen : R.rule.enabled pr.policy σ ρ) :
    ∀ ρ', eval pr.policy (applyAll σ ρ R.rule.effects) ρ' goal = true := by
  obtain ⟨d₀, hd₀⟩ := List.exists_mem_of_ne_nil _ hne
  let dflt : Dom σ := ⟨d₀, hd₀⟩
  let ν : V → Dom σ := fun
    | .p x => if h : ρ x ∈ σ.people then ⟨ρ x, h⟩ else dflt
    | .b _ => dflt
  have hν : Agree ρ R.params ν := by
    intro x hx; simp [ν, pv, hpar x hx]
  have hfresh : ∀ y, Fresh 0 (pv y) := by intro y m hm; simp [pv] at hm
  let ρν : String → String := fun y => (ν (pv y)).val
  have hpre : Rep ρ R.params (σ := σ) (preSym pr.editable) σ := rep_pre ρ R.params pr.editable hgw
  have hpost := rep_applyAll ρ R.params hpre R.rule.effects hR.2
  have hpeople := applyAll_people σ ρ R.rule.effects
  have hgoal : denote (model σ) ν (encode pr.policy (applyAllS (preSym pr.editable) R.rule.effects) 0 pv goal) ↔
      eval pr.policy (applyAll σ ρ R.rule.effects) ρν goal = true :=
    encode_correct ρ R.params pr.policy hpost hpeople hnd goal 0 pv ν hν hfresh
  have hgoalPre : denote (model σ) ν (encode pr.policy (preSym pr.editable) 0 pv goal) ↔
      eval pr.policy σ ρν goal = true :=
    encode_correct ρ R.params pr.policy hpre rfl hnd goal 0 pv ν hν hfresh
  have closed_env : ∀ ρ₁ ρ₂, eval pr.policy (applyAll σ ρ R.rule.effects) ρ₁ goal =
      eval pr.policy (applyAll σ ρ R.rule.effects) ρ₂ goal :=
    fun ρ₁ ρ₂ => eval_congr _ _ goal ρ₁ ρ₂ (by simp [hgc])
  intro ρ'
  rw [closed_env ρ' ρν]
  rcases hverdict with hframe | ⟨sub, hsub, hunsat⟩
  · have : encode pr.policy (preSym pr.editable) 0 pv goal =
        encode pr.policy (applyAllS (preSym pr.editable) R.rule.effects) 0 pv goal :=
      by have h := hframe
         simp only [Query.framed, queryFor, queryWith] at h
         exact of_decide_eq_true h
    rw [← hgoal, ← this, hgoalPre]
    exact hpreGoal ρν
  · by_contra hbad
    apply hunsat (Dom σ) (model σ) ν ⟨dflt⟩
    simp only [Query.formulaOf, queryFor, queryWith, denote_and', denote_every, denote_not', hgoal,
      hbad, id]
    refine ⟨?_, ?_, by simp⟩
    · intro a ha
      have ha := hsub a ha
      simp only [queryFor, queryWith, List.mem_map] at ha
      obtain ⟨ψ, hψ, rfl⟩ := ha
      rw [encode_correct ρ R.params pr.policy hpre rfl hnd ψ 0 pv ν hν hfresh]
      exact hA ψ hψ ρν
    · intro g hg
      rw [encode_correct ρ R.params pr.policy hpre rfl hnd g 0 pv ν hν hfresh]
      rw [eval_congr _ _ g ρν ρ (fun y hy => hν y (hR.1 g hg y hy))]
      exact hen g hg

/-- Lowering a lower bound keeps it true. -/
theorem eval_atLeast_mono (P : Policy String String) (τ : State String String String)
    (ρ : String → String) {k k' : Nat} (hk : k' ≤ k) (x : String) (b : F)
    (h : eval P τ ρ (.atLeast k x b) = true) : eval P τ ρ (.atLeast k' x b) = true := by
  simp only [eval, decide_eq_true_eq] at h ⊢; omega

/-- An event's goal follows from the invariant in the pre-state. -/
theorem eval_degraded (P : Policy String String) (τ : State String String String)
    (ρ : String → String) (s : Nat) (φ : F) (h : eval P τ ρ φ = true) :
    eval P τ ρ (degradedF s φ) = true := by
  unfold degradedF
  split
  · split
    · exact eval_atLeast_mono P τ ρ (by omega) _ _ h
    · exact h
  · exact h

/-- A lower resilience level is weaker. -/
theorem eval_atLevel_mono (P : Policy String String) (τ : State String String String)
    (ρ : String → String) (s l l' : Nat) (hl : l' ≤ l) (φ : F)
    (h : eval P τ ρ (atLevel s (some l) φ) = true) : eval P τ ρ (atLevel s (some l') φ) = true := by
  unfold atLevel at h ⊢
  split at h
  · rename_i k x b heq
    cases heq
    split
    · simpa [*] using h
    · split at h
      · simp_all
      · exact eval_atLeast_mono P τ ρ (by omega) _ _ h
  · rename_i hn
    split
    · rename_i k x b heq
      cases heq
      exact (hn l k x b rfl rfl).elim
    · exact h

/-- **Soundness of `cti`, general form**, for any assumptions. -/
theorem certifyWith_sound (pr : Program) (A : List F) (R : NamedRule) (φ : F)
    (hclosed : ∀ ψ ∈ A, fv ψ = [])
    (σ : State String String String) (ρ : String → String) (h : certifyWith pr A R φ σ ρ = true) :
    σ.people.Nodup ∧ (∀ x ∈ R.params, ρ x ∈ σ.people) ∧
      (∀ ψ ∈ A, ∀ ρ', eval pr.policy σ ρ' ψ = true) ∧ R.rule.enabled pr.policy σ ρ ∧
      ∃ ρ', eval pr.policy (applyAll σ ρ R.rule.effects) ρ' φ = false := by
  simp only [certifyWith, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
    List.contains_iff_mem, Bool.not_eq_true'] at h
  obtain ⟨⟨⟨⟨hnd, hpar⟩, hinv⟩, hguard⟩, hgoal⟩ := h
  refine ⟨hnd, hpar, ?_, hguard, ρ, hgoal⟩
  intro ψ hψ ρ'
  rw [eval_congr _ _ _ ρ' ρ (by simp [hclosed _ hψ])]
  exact hinv _ hψ

end Governor.Check

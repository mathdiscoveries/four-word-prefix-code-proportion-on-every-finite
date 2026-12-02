/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import FourWordPrefixCodeProportionOnEveryFinite.Woryna.Steps
public import FourWordPrefixCodeProportionOnEveryFinite.Woryna.Limit
public import FourWordPrefixCodeProportionOnEveryFinite.Woryna.Sardinas

set_option autoImplicit false

/-! Counts of uniquely decodable and prefix tuples, over any finite index
type, and their behaviour when one word is added. -/

@[expose] public section

namespace FourWordPrefixCodeProportionOnEveryFinite.Woryna

/-- Tuples of words over `Fin b` with given lengths. -/
abbrev Tup (b : ℕ) {ι : Type*} (L : ι → ℕ) :=
  (i : ι) → {w : List (Fin b) // w.length = L i}

/-- The words of a tuple. -/
abbrev Tup.val {b : ℕ} {ι : Type*} {L : ι → ℕ} (c : Tup b L) :
    ι → List (Fin b) := fun i => (c i).val

/-- Prefix-free words. -/
def PF {α ι : Type*} (c : ι → List α) : Prop := ∀ i j, c i <+: c j → i = j

instance finWord (b n : ℕ) : Finite {w : List (Fin b) // w.length = n} :=
  inferInstanceAs (Finite (List.Vector (Fin b) n))

noncomputable instance fintypeWord (b n : ℕ) :
    Fintype {w : List (Fin b) // w.length = n} := Fintype.ofFinite _

noncomputable def udN (b : ℕ) {ι : Type*} (L : ι → ℕ) : ℕ :=
  Nat.card {c : Tup b L // Function.Injective (cat c.val)}

noncomputable def prN (b : ℕ) {ι : Type*} (L : ι → ℕ) : ℕ :=
  Nat.card {c : Tup b L // PF c.val}

section Relabel

variable {b : ℕ} {ι κ : Type*}

theorem tup_val_congr {L : κ → ℕ} (c : Tup b L) {i j : κ} (h : i = j) :
    (c i).val = (c j).val := by
  subst h; rfl

/-- Relabelling of tuples. -/
def tupEquiv (b : ℕ) (e : ι ≃ κ) (L : κ → ℕ) : Tup b L ≃ Tup b (L ∘ e) where
  toFun c := fun i => c (e i)
  invFun d := fun k => ⟨(d (e.symm k)).val, by
    rw [(d (e.symm k)).property]; simp⟩
  left_inv c := by
    funext k
    apply Subtype.ext
    exact tup_val_congr c (e.apply_symm_apply k)
  right_inv d := by
    funext i
    apply Subtype.ext
    exact tup_val_congr d (e.symm_apply_apply i)

theorem injective_cat_comp {α : Type*} (e : ι ≃ κ) (c : κ → List α) :
    Function.Injective (cat (c ∘ e)) ↔ Function.Injective (cat c) := by
  have h : cat (c ∘ e) = cat c ∘ List.map e := by
    funext s; simp [cat, List.map_map]
  rw [h]
  constructor
  · intro hi s t hst
    have : (cat c ∘ List.map e) (s.map e.symm) =
        (cat c ∘ List.map e) (t.map e.symm) := by
      simpa [Function.comp_def, List.map_map] using hst
    have := congrArg (List.map e) (hi this)
    simpa [List.map_map] using this
  · intro hi
    exact hi.comp (List.map_injective_iff.mpr e.injective)

theorem udN_comp (b : ℕ) (e : ι ≃ κ) (L : κ → ℕ) : udN b (L ∘ e) = udN b L := by
  symm
  apply Nat.card_congr
  refine Equiv.subtypeEquiv (tupEquiv b e L) fun c => ?_
  exact (injective_cat_comp e c.val).symm

theorem prN_comp (b : ℕ) (e : ι ≃ κ) (L : κ → ℕ) : prN b (L ∘ e) = prN b L := by
  symm
  apply Nat.card_congr
  refine Equiv.subtypeEquiv (tupEquiv b e L) fun c => ?_
  constructor
  · intro h i j hij
    exact e.injective (h _ _ hij)
  · intro h i j hij
    have := h (e.symm i) (e.symm j) (by
      change (c (e (e.symm i))).val <+: (c (e (e.symm j))).val
      rw [tup_val_congr c (e.apply_symm_apply i),
        tup_val_congr c (e.apply_symm_apply j)]
      exact hij)
    simpa using this

end Relabel

section Option

variable {b : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Lengths with one word added. -/
def optLen (L : ι → ℕ) (N : ℕ) : Option ι → ℕ
  | none => N
  | some i => L i

def optEquiv (b : ℕ) (L : ι → ℕ) (N : ℕ) :
    Tup b (optLen L N) ≃ Tup b L × {w : List (Fin b) // w.length = N} where
  toFun c := (fun i => c (some i), c none)
  invFun x := fun o => match o with
    | none => x.2
    | some i => x.1 i
  left_inv c := by funext o; cases o <;> rfl
  right_inv x := rfl

theorem val_optEquiv_symm (L : ι → ℕ) (N : ℕ) (c : Tup b L)
    (w : {w : List (Fin b) // w.length = N}) :
    Tup.val ((optEquiv b L N).symm (c, w)) = ext c.val w.val := by
  funext o; cases o <;> rfl

open Classical in
theorem card_word_filter (N : ℕ) (p : List (Fin b) → Prop) :
    Nat.card {w : {w : List (Fin b) // w.length = N} // p w.val} =
      ((words (Fin b) N).filter p).card := by
  rw [← Nat.card_eq_finsetCard]
  refine Nat.card_congr ⟨fun w => ⟨w.1.1, ?_⟩, fun w => ⟨⟨w.1, ?_⟩, ?_⟩, ?_, ?_⟩
  · rw [Finset.mem_filter, mem_words]; exact ⟨w.1.2, w.2⟩
  · have := w.2; rw [Finset.mem_filter, mem_words] at this; exact this.1
  · have := w.2; rw [Finset.mem_filter, mem_words] at this; exact this.2
  · intro w; rfl
  · intro w; rfl

open Classical in
/-- Counting tuples with one word added, fibre by fibre. -/
theorem card_opt (L : ι → ℕ) (N : ℕ) (P : (Option ι → List (Fin b)) → Prop) :
    Nat.card {c : Tup b (optLen L N) // P c.val} =
      ∑ c : Tup b L, ((words (Fin b) N).filter fun w => P (ext c.val w)).card := by
  have e1 : {c : Tup b (optLen L N) // P c.val} ≃
      {x : Tup b L × {w : List (Fin b) // w.length = N} //
        P (ext x.1.val x.2.val)} :=
    Equiv.subtypeEquiv (optEquiv b L N) fun c => by
      rw [← val_optEquiv_symm, Prod.mk.eta, Equiv.symm_apply_apply]
  have e2 : {x : Tup b L × {w : List (Fin b) // w.length = N} //
        P (ext x.1.val x.2.val)} ≃
      Σ c : Tup b L, {w : {w : List (Fin b) // w.length = N} //
        P (ext c.val w.val)} :=
    ⟨fun x => ⟨x.1.1, x.1.2, x.2⟩, fun y => ⟨(y.1, y.2.1), y.2.2⟩,
      fun _ => rfl, fun _ => rfl⟩
  rw [Nat.card_congr (e1.trans e2), Nat.card_sigma]
  exact Finset.sum_congr rfl fun c _ =>
    card_word_filter N (fun w => P (ext c.val w))

theorem cat_comp_some (c : Option ι → List (Fin b)) (s : List ι) :
    cat (fun i => c (some i)) s = cat c (s.map some) := by
  simp [cat, Function.comp_def]

theorem injective_of_ext {c : ι → List (Fin b)} {w : List (Fin b)}
    (h : Function.Injective (cat (ext c w))) : Function.Injective (cat c) := by
  intro s t hst
  have := h (a₁ := s.map some) (a₂ := t.map some)
    (by rw [cat_ext_map_some, cat_ext_map_some, hst])
  exact List.map_injective_iff.mpr (Option.some_injective ι) this

theorem PF_ext_iff {c : ι → List (Fin b)} {w : List (Fin b)}
    (hlen : ∀ i, (c i).length ≤ w.length) :
    PF (ext c w) ↔ PF c ∧ ∀ i, ¬ c i <+: w := by
  constructor
  · intro h
    refine ⟨fun i j hij => ?_, fun i hi => ?_⟩
    · exact Option.some_injective _ (h (some i) (some j) hij)
    · exact absurd (h (some i) none hi) (by simp)
  · rintro ⟨h1, h2⟩ o o' ho
    cases o with
    | none =>
      cases o' with
      | none => rfl
      | some j =>
        exfalso
        have hw : w <+: c j := ho
        have : w = c j := hw.eq_of_length (le_antisymm hw.length_le (hlen j))
        exact h2 j (this ▸ List.prefix_refl _)
    | some i =>
      cases o' with
      | none => exact absurd ho (h2 i)
      | some j => rw [h1 i j ho]

theorem card_tup_ud (L : ι → ℕ) :
    (udN b L : ℝ) = ∑ c : Tup b L,
      @ite ℝ (Function.Injective (cat c.val)) (Classical.dec _) 1 0 := by
  classical
  rw [udN, Nat.card_eq_fintype_card, Fintype.card_subtype, Finset.card_filter]
  push_cast
  exact Finset.sum_congr rfl fun c _ => by congr

theorem card_tup_pr (L : ι → ℕ) :
    (prN b L : ℝ) = ∑ c : Tup b L,
      @ite ℝ (PF c.val) (Classical.dec _) 1 0 := by
  classical
  rw [prN, Nat.card_eq_fintype_card, Fintype.card_subtype, Finset.card_filter]
  push_cast
  exact Finset.sum_congr rfl fun c _ => by congr

/-- The real Kraft sum. -/
noncomputable def kr (b : ℕ) {ι : Type*} [Fintype ι] (L : ι → ℕ) : ℝ :=
  ∑ i, ((b : ℝ) ^ L i)⁻¹

/-- **(F1), one step.** -/
theorem prN_opt (hb : 2 ≤ b) (L : ι → ℕ) (N : ℕ) (hN : ∀ i, L i ≤ N) :
    (prN b (optLen L N) : ℝ) = prN b L * ((b : ℝ) ^ N * (1 - kr b L)) := by
  classical
  have hb0 : (b : ℝ) ≠ 0 := by exact_mod_cast (by omega : b ≠ 0)
  rw [card_tup_pr L, prN, card_opt L N PF, Finset.sum_mul]
  push_cast
  refine Finset.sum_congr rfl fun c _ => ?_
  have hlen : ∀ i, (c.val i).length = L i := fun i => (c i).property
  by_cases hc : PF c.val
  · rw [if_pos hc, one_mul]
    have hfil : ((words (Fin b) N).filter fun w => PF (ext c.val w)) =
        (words (Fin b) N).filter fun v => ∀ i, ¬ c.val i <+: v := by
      refine Finset.filter_congr fun w hw => ?_
      rw [mem_words] at hw
      rw [PF_ext_iff fun i => by rw [hlen i, hw]; exact hN i]
      exact ⟨fun h => h.2, fun h => ⟨hc, h⟩⟩
    rw [hfil]
    have h := card_prefix_extensions c.val N
      (fun i => by rw [hlen i]; exact hN i) (fun i j hij h => hij (hc i j h))
    simp only [hlen, Fintype.card_fin] at h
    have hR : (((words (Fin b) N).filter fun v => ∀ i, ¬ c.val i <+: v).card : ℝ)
        + ∑ i, (b : ℝ) ^ (N - L i) = (b : ℝ) ^ N := by exact_mod_cast h
    have hs : ∑ i, (b : ℝ) ^ (N - L i) = (b : ℝ) ^ N * kr b L := by
      rw [kr, Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => pow_sub₀ _ hb0 (hN i)
    rw [hs] at hR
    linarith
  · rw [if_neg hc, zero_mul]
    have : ((words (Fin b) N).filter fun w => PF (ext c.val w)) = ∅ := by
      refine Finset.filter_eq_empty_iff.mpr fun w hw h => hc ?_
      rw [mem_words] at hw
      exact ((PF_ext_iff fun i => by rw [hlen i, hw]; exact hN i).mp h).1
    rw [this]; simp

/-- **(F3), one step**; (F2) is the case without the subtracted term. -/
theorem udN_opt_le (L : ι → ℕ) (hL : ∀ i, 0 < L i) (N : ℕ) :
    (udN b (optLen L N) : ℝ) ≤ udN b L * ((b : ℝ) ^ N - (comps L N N).card) := by
  classical
  rw [card_tup_ud L, udN,
    card_opt L N (fun c => Function.Injective (cat c)), Finset.sum_mul]
  push_cast
  refine Finset.sum_le_sum fun c _ => ?_
  have hlen : (fun i => (c.val i).length) = L := funext fun i => (c i).property
  by_cases hc : Function.Injective (cat c.val)
  · rw [if_pos hc, one_mul]
    have h := card_comps_add_extending_le hc
      (fun i => by rw [(c i).property]; exact hL i) N
    rw [hlen, Fintype.card_fin] at h
    have hR : ((comps L N N).card : ℝ) + (((words (Fin b) N).filter
        fun w => Function.Injective (cat (ext c.val w))).card : ℝ) ≤
        (b : ℝ) ^ N := by exact_mod_cast h
    linarith
  · rw [if_neg hc, zero_mul]
    have : ((words (Fin b) N).filter
        fun w => Function.Injective (cat (ext c.val w))) = ∅ :=
      Finset.filter_eq_empty_iff.mpr fun w _ h => hc (injective_of_ext h)
    rw [this]; simp

/-- **Corollary 2.1**, lower half of the limit. -/
theorem eventually_udN_opt_ge (hb : 2 ≤ b) (L : ι → ℕ) (hL : ∀ i, 0 < L i)
    (hK : kr b L < 1) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ N in Filter.atTop,
      (udN b L : ℝ) * ((1 - ε) * (b : ℝ) ^ N) ≤ udN b (optLen L N) := by
  classical
  have hev : ∀ᶠ N in Filter.atTop, ∀ c : Tup b L,
      Function.Injective (cat c.val) →
      (((words (Fin b) N).filter
        fun w => ¬ Function.Injective (cat (ext c.val w))).card : ℝ) ≤
        ε * (b : ℝ) ^ N := by
    rw [Filter.eventually_all]
    intro c
    by_cases hc : Function.Injective (cat c.val)
    · have := eventually_extends (α := Fin b) (by simpa using hb) hc
        (fun i => by rw [(c i).property]; exact hL i)
        (by simpa [kr, (c _).property] using hK) hε
      filter_upwards [this] with N hN _
      simpa using hN
    · exact Filter.Eventually.of_forall fun N h => absurd h hc
  filter_upwards [hev] with N hN
  rw [card_tup_ud L, udN,
    card_opt L N (fun c => Function.Injective (cat c)), Finset.sum_mul]
  push_cast
  refine Finset.sum_le_sum fun c _ => ?_
  by_cases hc : Function.Injective (cat c.val)
  · rw [if_pos hc, one_mul]
    have h1 := hN c hc
    have h2 := Finset.card_filter_add_card_filter_not (s := words (Fin b) N)
      (fun w => Function.Injective (cat (ext c.val w)))
    rw [card_words, Fintype.card_fin] at h2
    have h3 : (((words (Fin b) N).filter
        fun w => Function.Injective (cat (ext c.val w))).card : ℝ) +
        (((words (Fin b) N).filter
        fun w => ¬ Function.Injective (cat (ext c.val w))).card : ℝ) =
        (b : ℝ) ^ N := by exact_mod_cast h2
    linarith
  · rw [if_neg hc, zero_mul]
    positivity

end Option

end FourWordPrefixCodeProportionOnEveryFinite.Woryna

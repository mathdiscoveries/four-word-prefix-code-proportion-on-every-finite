/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import FourWordPrefixCodeProportionOnEveryFinite.Woryna.Factor

set_option autoImplicit false

/-! Counting the words that fail the hypotheses of Lemma 2. -/

@[expose] public section

namespace FourWordPrefixCodeProportionOnEveryFinite.Woryna

variable {α : Type*} [Fintype α] [DecidableEq α]

/-- All words of length `n`. -/
def words (α : Type*) [Fintype α] [DecidableEq α] (n : ℕ) : Finset (List α) :=
  (Finset.univ : Finset (List.Vector α n)).image List.Vector.toList

@[simp] theorem mem_words {n : ℕ} {w : List α} :
    w ∈ words α n ↔ w.length = n := by
  simp only [words, Finset.mem_image, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨v, rfl⟩; exact v.toList_length
  · intro h; exact ⟨⟨w, h⟩, rfl⟩

theorem card_words (n : ℕ) : (words α n).card = Fintype.card α ^ n := by
  rw [words, Finset.card_image_of_injective _ List.Vector.toList_injective,
    Finset.card_univ, card_vector]

/-- Words with a factor in `F`. -/
theorem card_filter_factor_le (F : Finset (List α)) (k N : ℕ) (hk : k ≤ N)
    (hF : ∀ v ∈ F, v.length = k) :
    ((words α N).filter fun w => ∃ v ∈ F, v <:+: w).card ≤
      (N - k + 1) * F.card * Fintype.card α ^ (N - k) := by
  have hsub : ((words α N).filter fun w => ∃ v ∈ F, v <:+: w) ⊆
      (Finset.range (N - k + 1)).biUnion fun p =>
        (words α p ×ˢ F ×ˢ words α (N - k - p)).image
          fun x => x.1 ++ x.2.1 ++ x.2.2 := by
    intro w hw
    rw [Finset.mem_filter, mem_words] at hw
    obtain ⟨hwN, v, hv, l, r, rfl⟩ := hw
    simp only [List.length_append, hF v hv] at hwN
    rw [Finset.mem_biUnion]
    refine ⟨l.length, by rw [Finset.mem_range]; omega, ?_⟩
    rw [Finset.mem_image]
    refine ⟨(l, v, r), ?_, rfl⟩
    simp only [Finset.mem_product, mem_words, hv, true_and]
    omega
  refine le_trans (Finset.card_le_card hsub) ?_
  refine le_trans Finset.card_biUnion_le ?_
  calc _ ≤ ∑ p ∈ Finset.range (N - k + 1),
        F.card * Fintype.card α ^ (N - k) := by
        refine Finset.sum_le_sum fun p hp => ?_
        rw [Finset.mem_range] at hp
        refine le_trans Finset.card_image_le ?_
        rw [Finset.card_product, Finset.card_product, card_words, card_words]
        apply le_of_eq
        have : N - k = p + (N - k - p) := by omega
        conv_rhs => rw [this, pow_add]
        ring
    _ = _ := by simp; ring

theorem prefix_replicate {x v w : List α} (hw : w = x ++ v) (hv : v <+: w) :
    ∀ (n : ℕ) (u : List α), u <+: w → u.length ≤ n * x.length →
      u <+: (List.replicate n x).flatten := by
  intro n
  induction n with
  | zero =>
    intro u _ hu
    rw [List.length_eq_zero_iff.mp (by omega : u.length = 0)]
    exact List.nil_prefix
  | succ n ih =>
    intro u hu hlen
    rw [List.replicate_succ, List.flatten_cons]
    by_cases h : u.length ≤ x.length
    · have : u <+: x := List.prefix_of_prefix_length_le hu ⟨v, hw.symm⟩ h
      exact this.trans (List.prefix_append _ _)
    · have hxu : x <+: u :=
        List.prefix_of_prefix_length_le ⟨v, hw.symm⟩ hu (by omega)
      obtain ⟨u', rfl⟩ := hxu
      rw [hw] at hu
      have h1 : u' <+: v := (List.prefix_append_right_inj x).mp hu
      rw [List.length_append, Nat.succ_mul] at hlen
      exact (List.prefix_append_right_inj x).mpr
        (ih u' (h1.trans hv) (by omega))

/-- Words with a border of length in `[k, N)`. -/
theorem card_filter_border_le (hα : 2 ≤ Fintype.card α) (k N : ℕ) (hk : k ≤ N)
    [DecidablePred fun w : List α => ∃ v, v <+: w ∧ v <:+ w ∧
      v.length < w.length ∧ k ≤ v.length] :
    ((words α N).filter fun w => ∃ v, v <+: w ∧ v <:+ w ∧
        v.length < w.length ∧ k ≤ v.length).card ≤
      2 * Fintype.card α ^ (N - k) := by
  have hsub : ((words α N).filter fun w => ∃ v, v <+: w ∧ v <:+ w ∧
        v.length < w.length ∧ k ≤ v.length) ⊆
      (Finset.range (N - k + 1)).biUnion fun d =>
        (words α d).image fun x => (List.replicate N x).flatten.take N := by
    intro w hw
    rw [Finset.mem_filter, mem_words] at hw
    obtain ⟨hwN, v, hp, ⟨x, hx⟩, hlt, hkv⟩ := hw
    have hl := congrArg List.length hx
    rw [List.length_append] at hl
    rw [Finset.mem_biUnion]
    refine ⟨x.length, by rw [Finset.mem_range]; omega, ?_⟩
    rw [Finset.mem_image]
    refine ⟨x, by simp, ?_⟩
    have := prefix_replicate hx.symm hp N w (List.prefix_refl w)
      (by rw [hwN]; exact Nat.le_mul_of_pos_right _ (by omega))
    rw [List.prefix_iff_eq_take] at this
    rw [← hwN]; rw [hwN] at this ⊢; exact this.symm
  have hgeom : ∀ n : ℕ, ∑ d ∈ Finset.range (n + 1), Fintype.card α ^ d ≤
      2 * Fintype.card α ^ n := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Finset.sum_range_succ, pow_succ]
      nlinarith [Nat.zero_le (Fintype.card α ^ n)]
  refine le_trans (Finset.card_le_card hsub) ?_
  refine le_trans Finset.card_biUnion_le ?_
  refine le_trans (Finset.sum_le_sum fun d _ => Finset.card_image_le) ?_
  simp only [card_words]
  exact hgeom _

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- **Lemma 2, count.** The words of length `N` that do not extend `c`. -/
theorem card_not_extending_le (hα : 2 ≤ Fintype.card α) {c : ι → List α}
    (hc : Function.Injective (cat c)) (h0 : ∀ i, 0 < (c i).length) {R k N : ℕ}
    (hR : ∀ i, (c i).length ≤ R) (hk : 1 ≤ k) (hN : 3 * k ≤ N + 2)
    (F : Finset (List α)) (hF : F = (factors c R k).filter (·.length = k))
    [DecidablePred fun w => ¬ Function.Injective (cat (ext c w))] :
    ((words α N).filter fun w => ¬ Function.Injective (cat (ext c w))).card ≤
      (N - k + 1) * F.card * Fintype.card α ^ (N - k) +
        2 * Fintype.card α ^ (N - k) := by
  classical
  have hkN : k ≤ N := by omega
  have hFk : ∀ v ∈ F, v.length = k := by
    intro v hv; rw [hF, Finset.mem_filter] at hv; exact hv.2
  refine le_trans ?_ (Nat.add_le_add (card_filter_factor_le F k N hkN hFk)
    (card_filter_border_le hα k N hkN))
  refine le_trans (Finset.card_le_card ?_) (Finset.card_union_le _ _)
  intro w hw
  rw [Finset.mem_filter, mem_words] at hw
  obtain ⟨hwN, hbad⟩ := hw
  rw [Finset.mem_union, Finset.mem_filter, Finset.mem_filter, mem_words]
  by_contra hcon
  rw [not_or] at hcon
  apply hbad
  refine ext_injective (k := k) hc ?_ ?_ (by omega) hk
  · intro s v hv hvw
    by_contra hlen
    push Not at hlen
    apply hcon.1
    have htk : (v.take k).length = k := by simp; omega
    have hpre : v.take k <:+: v := (List.take_prefix k v).isInfix
    refine ⟨hwN, v.take k, ?_, hpre.trans hvw⟩
    rw [hF, Finset.mem_filter]
    exact ⟨mem_factors h0 hR hk (hpre.trans hv) htk, htk⟩
  · intro v hp hs hlt
    by_contra hlen
    push Not at hlen
    exact hcon.2 ⟨hwN, v, hp, hs, hlt, hlen⟩

end FourWordPrefixCodeProportionOnEveryFinite.Woryna

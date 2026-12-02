/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import FourWordPrefixCodeProportionOnEveryFinite.Woryna.Count

set_option autoImplicit false

/-! Word-level forms of (F1) and (F3). -/

@[expose] public section

namespace FourWordPrefixCodeProportionOnEveryFinite.Woryna

variable {α ι : Type*} [Fintype α] [DecidableEq α] [Fintype ι] [DecidableEq ι]

theorem card_words_with_prefix (x : List α) (N : ℕ) (h : x.length ≤ N) :
    ((words α N).filter fun v => x <+: v).card =
      Fintype.card α ^ (N - x.length) := by
  have : ((words α N).filter fun v => x <+: v) =
      (words α (N - x.length)).image (x ++ ·) := by
    ext v
    simp only [Finset.mem_filter, mem_words, Finset.mem_image]
    constructor
    · rintro ⟨hv, y, rfl⟩
      exact ⟨y, by rw [List.length_append] at hv; omega, rfl⟩
    · rintro ⟨y, hy, rfl⟩
      exact ⟨by rw [List.length_append]; omega, List.prefix_append _ _⟩
  rw [this, Finset.card_image_of_injective _ (List.append_right_injective x),
    card_words]

/-- (F1), one step: the last word of a prefix code avoids disjoint sets. -/
theorem card_prefix_extensions (c : ι → List α) (N : ℕ)
    (hN : ∀ i, (c i).length ≤ N) (hc : ∀ i j, i ≠ j → ¬ c i <+: c j) :
    ((words α N).filter fun v => ∀ i, ¬ c i <+: v).card +
      ∑ i, Fintype.card α ^ (N - (c i).length) = Fintype.card α ^ N := by
  have hbad : ((words α N).filter fun v => ¬ ∀ i, ¬ c i <+: v) =
      Finset.univ.biUnion fun i => (words α N).filter fun v => c i <+: v := by
    ext v
    simp only [Finset.mem_filter, Finset.mem_biUnion, Finset.mem_univ, true_and,
      not_forall, not_not]
    constructor
    · rintro ⟨hv, i, hi⟩; exact ⟨i, hv, hi⟩
    · rintro ⟨i, hv, hi⟩; exact ⟨hv, i, hi⟩
  have hcard : ((words α N).filter fun v => ¬ ∀ i, ¬ c i <+: v).card =
      ∑ i, Fintype.card α ^ (N - (c i).length) := by
    rw [hbad, Finset.card_biUnion]
    · exact Finset.sum_congr rfl fun i _ => card_words_with_prefix _ _ (hN i)
    · intro i _ j _ hij
      change Disjoint (Finset.filter _ _) (Finset.filter _ _)
      rw [Finset.disjoint_left]
      intro v hi hj
      rw [Finset.mem_filter] at hi hj
      rcases List.prefix_or_prefix_of_prefix hi.2 hj.2 with h | h
      · exact hc i j hij h
      · exact hc j i (Ne.symm hij) h
  rw [← hcard, Finset.card_filter_add_card_filter_not, card_words]

/-- (F3), one step: the products of length `N` are distinct and none of them
extends `c`. -/
theorem card_comps_add_extending_le {c : ι → List α}
    (hc : Function.Injective (cat c)) (h0 : ∀ i, 0 < (c i).length) (N : ℕ)
    [DecidablePred fun w => Function.Injective (cat (ext c w))] :
    (comps (fun i => (c i).length) N N).card +
      ((words α N).filter fun w => Function.Injective (cat (ext c w))).card ≤
        Fintype.card α ^ N := by
  rw [← card_words (α := α) N,
    ← Finset.card_image_of_injective (comps (fun i => (c i).length) N N) hc,
    ← Finset.card_union_of_disjoint]
  · refine Finset.card_le_card (Finset.union_subset ?_ (Finset.filter_subset _ _))
    intro v hv
    rw [Finset.mem_image] at hv
    obtain ⟨s, hs, rfl⟩ := hv
    rw [mem_words, length_cat]
    exact (mem_comps h0 N N le_rfl s).mp hs
  · rw [Finset.disjoint_left]
    intro v hv hv'
    rw [Finset.mem_image] at hv
    obtain ⟨s, -, rfl⟩ := hv
    rw [Finset.mem_filter] at hv'
    have h : cat (ext c (cat c s)) [none] = cat (ext c (cat c s)) (s.map some) := by
      rw [cat_ext_map_some]; simp [cat, ext]
    have := hv'.2 h
    have hm : (none : Option ι) ∈ s.map some := this ▸ List.mem_singleton_self _
    simp at hm

end FourWordPrefixCodeProportionOnEveryFinite.Woryna

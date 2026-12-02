/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import FourWordPrefixCodeProportionOnEveryFinite.OneStep

set_option autoImplicit false

/-! The paper's Lemma `lem:oneletter`: `j` one-letter words and one word `w`
of length `c` form a uniquely decodable tuple exactly when the letters are
distinct and `w` has a letter outside them. The "if" direction is a closed set
of dangling suffixes (Sardinas–Patterson, `Woryna.Dangling`): the suffixes
`w.drop k`, `k ≥ 1`, whose cut-off prefix `w.take k` uses only the letters. -/

@[expose] public section

namespace FourWordPrefixCodeProportionOnEveryFinite

open Woryna

variable {b : ℕ}

/-- If `w.drop k`, `k ≥ 1`, is a prefix of `w`, a property of the first `k`
letters of `w` holds for every letter of `w`. -/
theorem forall_mem_of_drop_prefix {α : Type*} (Q : α → Prop) {w : List α} {k : ℕ}
    (hk1 : 1 ≤ k) (hk : ∀ a ∈ w.take k, Q a) (hp : w.drop k <+: w) : ∀ a ∈ w, Q a := by
  have key : ∀ n (hn : n < w.length), Q (w[n]'hn) := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      intro hn
      by_cases hnk : n < k
      · apply hk
        have h1 : n < (w.take k).length := by simp; omega
        have h2 := List.getElem_mem h1
        rwa [List.getElem_take] at h2
      · have h1 : n - k < (w.drop k).length := by simp; omega
        have h2 := hp.getElem h1
        rw [List.getElem_drop] at h2
        have h3 : w[n] = w[n - k] := by
          rw [← h2]
          congr 1
          omega
        rw [h3]
        exact ih (n - k) (by omega) _
  intro a ha
  obtain ⟨n, hn, rfl⟩ := List.mem_iff_getElem.mp ha
  exact key n hn

section Letters

variable {j : ℕ} (x : Fin j → List (Fin b))

theorem exists_cat_eq_of_letters (w : List (Fin b)) (h : ∀ a ∈ w, ∃ i, x i = [a]) :
    ∃ s : List (Fin j), cat x s = w := by
  induction w with
  | nil => exact ⟨[], rfl⟩
  | cons a w ih =>
    obtain ⟨i, hi⟩ := h a List.mem_cons_self
    obtain ⟨s, hs⟩ := ih fun a' ha' => h a' (List.mem_cons_of_mem _ ha')
    refine ⟨i :: s, ?_⟩
    rw [← hs]
    simp [cat, hi]

open Classical in
/-- The dangling suffixes of one-letter words `x` and a word `w` with a letter
outside them. -/
theorem dangling_letters (hx : ∀ i, (x i).length = 1) (w : List (Fin b)) (hw : w ≠ [])
    (hinj : Function.Injective x) (hbad : ¬ ∀ a ∈ w, ∃ i, x i = [a]) :
    Dangling (ext x w) (((List.range w.length).filter
      fun k => decide (1 ≤ k ∧ ∀ a ∈ w.take k, ∃ i, x i = [a])).map w.drop) := by
  have hlt : ∀ k, (∀ a ∈ w.take k, ∃ i, x i = [a]) → k < w.length := by
    intro k hk
    by_contra hcon
    exact hbad (by rwa [List.take_of_length_le (by omega)] at hk)
  have hmem : ∀ d, d ∈ ((List.range w.length).filter
      fun k => decide (1 ≤ k ∧ ∀ a ∈ w.take k, ∃ i, x i = [a])).map w.drop ↔
      ∃ k, 1 ≤ k ∧ (∀ a ∈ w.take k, ∃ i, x i = [a]) ∧ w.drop k = d := by
    intro d
    simp only [List.mem_map, List.mem_filter, List.mem_range, decide_eq_true_eq]
    constructor
    · rintro ⟨k, ⟨_, h1, h2⟩, rfl⟩
      exact ⟨k, h1, h2, rfl⟩
    · rintro ⟨k, h1, h2, rfl⟩
      exact ⟨k, ⟨hlt k h2, h1, h2⟩, rfl⟩
  have hwl : 1 ≤ w.length := by
    rcases w with _ | ⟨a, w⟩
    · exact absurd rfl hw
    · simp
  have hxa : ∀ i, ∃ a, x i = [a] := fun i => List.length_eq_one_iff.mp (hx i)
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro o
    cases o with
    | none => exact hw
    | some i =>
      intro h
      have := hx i
      rw [show x i = [] from h] at this
      simp at this
  · intro h
    obtain ⟨k, _, hk, hd⟩ := (hmem []).mp h
    have h1 := hlt k hk
    have h2 := congrArg List.length hd
    rw [List.length_drop, List.length_nil] at h2
    omega
  · intro o o' hne hp
    cases o with
    | none =>
      cases o' with
      | none => exact absurd rfl hne
      | some i =>
        exfalso
        have hp' : w <+: x i := hp
        have hwx : w = x i := hp'.eq_of_length (by have := hx i; have := hp'.length_le; omega)
        obtain ⟨a, ha⟩ := hxa i
        apply hbad
        intro a' ha'
        rw [hwx, ha, List.mem_singleton] at ha'
        exact ⟨i, by rw [ha, ha']⟩
    | some i =>
      cases o' with
      | none =>
        have hp' : x i <+: w := hp
        show w.drop (x i).length ∈ _
        rw [hmem, hx i]
        refine ⟨1, le_rfl, ?_, rfl⟩
        intro a' ha'
        have ht : x i = w.take 1 := by
          have := List.prefix_iff_eq_take.mp hp'
          rwa [hx i] at this
        rw [← ht] at ha'
        obtain ⟨a, ha⟩ := hxa i
        rw [ha, List.mem_singleton] at ha'
        exact ⟨i, by rw [ha, ha']⟩
      | some i' =>
        exfalso
        have hp' : x i <+: x i' := hp
        have := hinj (hp'.eq_of_length (by rw [hx i, hx i']))
        exact hne (by rw [this])
  · intro d hd o hp
    obtain ⟨k, hk1, hk, rfl⟩ := (hmem d).mp hd
    have hkl := hlt k hk
    exfalso
    cases o with
    | none =>
      have hp' : w.drop k <+: w := hp
      exact hbad (forall_mem_of_drop_prefix _ hk1 hk hp')
    | some i =>
      have hp' : w.drop k <+: x i := hp
      have hdx : w.drop k = x i := hp'.eq_of_length (by
        have h1 := hp'.length_le
        rw [List.length_drop, hx i] at h1 ⊢
        omega)
      obtain ⟨a, ha⟩ := hxa i
      apply hbad
      intro a' ha'
      rw [← List.take_append_drop k w, hdx, ha] at ha'
      rcases List.mem_append.mp ha' with h | h
      · exact hk a' h
      · rw [List.mem_singleton] at h
        exact ⟨i, by rw [ha, h]⟩
  · intro d hd o hp
    obtain ⟨k, hk1, hk, rfl⟩ := (hmem d).mp hd
    have hkl := hlt k hk
    cases o with
    | none =>
      exfalso
      have hp' : w <+: w.drop k := hp
      have := hp'.length_le
      rw [List.length_drop] at this
      omega
    | some i =>
      have hp' : x i <+: w.drop k := hp
      show (w.drop k).drop (x i).length ∈ _
      rw [hmem, hx i, List.drop_drop]
      refine ⟨k + 1, by omega, ?_, rfl⟩
      have ht : x i = (w.drop k).take 1 := by
        have := List.prefix_iff_eq_take.mp hp'
        rwa [hx i] at this
      intro a' ha'
      rw [List.take_add, ← ht] at ha'
      rcases List.mem_append.mp ha' with h | h
      · exact hk a' h
      · obtain ⟨a, ha⟩ := hxa i
        rw [ha, List.mem_singleton] at h
        exact ⟨i, by rw [ha, h]⟩

theorem injective_ext_letters (hx : ∀ i, (x i).length = 1) (w : List (Fin b)) (hw : w ≠ []) :
    Function.Injective (cat (ext x w)) ↔
      Function.Injective x ∧ ¬ ∀ a ∈ w, ∃ i, x i = [a] := by
  constructor
  · intro h
    refine ⟨fun i i' hii => ?_, fun hall => ?_⟩
    · have := h (a₁ := [some i]) (a₂ := [some i']) (by simp [cat, ext, hii])
      simpa using this
    · obtain ⟨s, hs⟩ := exists_cat_eq_of_letters x w hall
      have := h (a₁ := [none]) (a₂ := s.map some) (by
        rw [cat_ext_map_some, hs]
        simp [cat, ext])
      have hm : (none : Option (Fin j)) ∈ s.map some := this ▸ List.mem_singleton_self _
      simp at hm
  · rintro ⟨hinj, hbad⟩
    exact (dangling_letters x hx w hw hinj hbad).injective

end Letters

/-! ### Counts -/

theorem injective_cat_iff_ones {j : ℕ} (v : Fin j → List (Fin b))
    (hx : ∀ i, (v i).length = 1) : Function.Injective (cat v) ↔ Function.Injective v := by
  constructor
  · intro h i i' hii
    have := h (a₁ := [i]) (a₂ := [i']) (by simp [cat, hii])
    simpa using this
  · intro h
    refine PF.injective (fun i i' hp => h (hp.eq_of_length (by rw [hx i, hx i']))) ?_
    intro i hi
    have := hx i
    rw [hi] at this
    simp at this

theorem pr_replicate_one (hb : 2 ≤ b) :
    ∀ i : ℕ, i ≤ b → pr b (List.replicate i 1) = (b.descFactorial i : ℝ)
  | 0, _ => by simp [pr_nil]
  | i + 1, hi => by
    have hb0 : (b : ℝ) ≠ 0 := by exact_mod_cast (by omega : b ≠ 0)
    rw [List.replicate_succ, pr_cons hb (fun a ha => (List.eq_of_mem_replicate ha).le),
      pr_replicate_one hb i (by omega), K_ones', Nat.descFactorial_succ]
    push_cast [Nat.cast_sub (by omega : i ≤ b)]
    field_simp

theorem prN_ones (hb : 2 ≤ b) {j : ℕ} (hjb : j ≤ b) :
    prN b (fun _ : Fin j => 1) = b.descFactorial j := by
  have h := pr_replicate_one hb j hjb
  rw [← List.ofFn_const, pr_ofFn] at h
  exact_mod_cast h

theorem udN_ones (hb : 2 ≤ b) {j : ℕ} (hjb : j ≤ b) :
    udN b (fun _ : Fin j => 1) = b.descFactorial j := by
  rw [← prN_ones hb hjb]
  exact le_antisymm (udN_le_prN_const' _ 1 fun _ => rfl) (prN_le_udN _ fun _ => one_pos)

open Classical in
/-- Words of length `c` over the `j` letters of an injective tuple. -/
theorem card_words_letters {j : ℕ} (x : Fin j → List (Fin b)) (hx : ∀ i, (x i).length = 1)
    (hinj : Function.Injective x) (c : ℕ) :
    ((words (Fin b) c).filter fun w => ∀ a ∈ w, ∃ i, x i = [a]).card = j ^ c := by
  have hxa : ∀ i, ∃ a, x i = [a] := fun i => List.length_eq_one_iff.mp (hx i)
  choose y hy using hxa
  have hyinj : Function.Injective y := by
    intro i i' h
    apply hinj
    rw [hy i, hy i', h]
  have hcat : ∀ s : List (Fin j), cat x s = s.map y := by
    intro s
    induction s with
    | nil => rfl
    | cons i s ih =>
      simp only [cat, List.map_cons, List.flatten_cons] at ih ⊢
      rw [ih, hy i]
      rfl
  have e : ((words (Fin b) c).filter fun w => ∀ a ∈ w, ∃ i, x i = [a]) =
      (words (Fin j) c).image (List.map y) := by
    ext w
    simp only [Finset.mem_filter, mem_words, Finset.mem_image]
    constructor
    · rintro ⟨hl, h⟩
      obtain ⟨s, hs⟩ := exists_cat_eq_of_letters x w h
      rw [hcat] at hs
      refine ⟨s, ?_, hs⟩
      rw [← hl, ← hs, List.length_map]
    · rintro ⟨s, hs, rfl⟩
      refine ⟨by rw [List.length_map, hs], fun a ha => ?_⟩
      obtain ⟨i, _, rfl⟩ := List.mem_map.mp ha
      exact ⟨i, hy i⟩
  rw [e, Finset.card_image_of_injective _ (List.map_injective_iff.mpr hyinj), card_words,
    Fintype.card_fin]

open Classical in
theorem udN_opt_ones (hb : 2 ≤ b) {j : ℕ} (hjb : j ≤ b) (c : ℕ) (hc : 1 ≤ c) :
    udN b (optLen (fun _ : Fin j => 1) c) = b.descFactorial j * (b ^ c - j ^ c) := by
  rw [udN_opt_eq_sum]
  have hterm : ∀ v : Tup b (fun _ : Fin j => 1),
      ((words (Fin b) c).filter fun w => Function.Injective (cat (ext v.val w))).card =
        if Function.Injective v.val then b ^ c - j ^ c else 0 := by
    intro v
    have hx : ∀ i, (v.val i).length = 1 := fun i => (v i).property
    have hfil : ((words (Fin b) c).filter fun w => Function.Injective (cat (ext v.val w))) =
        (words (Fin b) c).filter fun w =>
          Function.Injective v.val ∧ ¬ ∀ a ∈ w, ∃ i, v.val i = [a] := by
      refine Finset.filter_congr fun w hw => ?_
      rw [mem_words] at hw
      exact injective_ext_letters v.val hx w (by
        intro h
        rw [h] at hw
        simp at hw
        omega)
    rw [hfil]
    split_ifs with hv
    · have h2 := Finset.card_filter_add_card_filter_not (s := words (Fin b) c)
        (fun w => ∀ a ∈ w, ∃ i, v.val i = [a])
      rw [card_words, Fintype.card_fin, card_words_letters v.val hx hv c] at h2
      have e : ((words (Fin b) c).filter fun w =>
          Function.Injective v.val ∧ ¬ ∀ a ∈ w, ∃ i, v.val i = [a]) =
          (words (Fin b) c).filter fun w => ¬ ∀ a ∈ w, ∃ i, v.val i = [a] :=
        Finset.filter_congr fun w _ => ⟨fun h => h.2, fun h => ⟨hv, h⟩⟩
      rw [e]
      omega
    · rw [Finset.card_eq_zero]
      exact Finset.filter_eq_empty_iff.mpr fun w _ h => hv h.1
  have hcard : (Finset.univ.filter fun v : Tup b (fun _ : Fin j => 1) =>
      Function.Injective v.val).card = b.descFactorial j := by
    rw [← udN_ones hb hjb, udN_eq_card]
    exact congrArg Finset.card (Finset.filter_congr fun v _ =>
      (injective_cat_iff_ones v.val fun i => (v i).property).symm)
  rw [Finset.sum_congr rfl fun v _ => hterm v, Finset.sum_ite, Finset.sum_const_zero,
    add_zero, Finset.sum_const, smul_eq_mul, hcard]

theorem one_letter_words (b j c : ℕ) (hb : 2 ≤ b) (hj : 1 ≤ j) (hjb : j < b)
    (hc : 1 ≤ c) :
    (∀ u : Code b (j + 1) (Fin.snoc (α := fun _ => ℕ) (fun _ : Fin j => 1) c),
      IsUD u ↔ (Function.Injective fun i : Fin j => (u (Fin.castSucc i)).toList) ∧
        ¬ ∀ a ∈ (u (Fin.last j)).toList, ∃ i : Fin j, (u (Fin.castSucc i)).toList = [a]) ∧
    (udCount b (j + 1) (Fin.snoc (α := fun _ => ℕ) (fun _ : Fin j => 1) c) : ℚ) =
      (b.factorial : ℚ) / ((b - j).factorial : ℚ) * ((b : ℚ) ^ c - (j : ℚ) ^ c) ∧
    (prCount b (j + 1) (Fin.snoc (α := fun _ => ℕ) (fun _ : Fin j => 1) c) : ℚ) =
      (b.factorial : ℚ) / ((b - j).factorial : ℚ) * (b : ℚ) ^ c * (1 - (j : ℚ) / b) := by
  have hdesc : (b.descFactorial j : ℚ) = (b.factorial : ℚ) / ((b - j).factorial : ℚ) := by
    rw [eq_div_iff (by exact_mod_cast (Nat.factorial_pos _).ne'), mul_comm]
    exact_mod_cast Nat.factorial_mul_descFactorial hjb.le
  refine ⟨fun u => ?_, ?_, ?_⟩
  · rw [isUD_iff_ext]
    refine injective_ext_letters _ (fun i => ?_) _ ?_
    · have := List.Vector.toList_length (u (Fin.castSucc i))
      simp [this]
    · intro h
      have := List.Vector.toList_length (u (Fin.last j))
      rw [h] at this
      simp at this
      omega
  · rw [udCount_eq, udN_snoc, udN_opt_ones hb hjb.le c hc, ← hdesc]
    have hjc : j ^ c ≤ b ^ c := Nat.pow_le_pow_left hjb.le c
    push_cast [Nat.cast_sub hjc]
    ring
  · rw [prCount_snoc b j hb hj (fun _ => 1) (fun _ => one_pos) c (fun _ => hc), prCount_eq,
      prN_ones hb hjb.le, ← hdesc]
    have hs : slack b j (fun _ : Fin j => 1) = 1 - (j : ℚ) / b := by
      simp [slack, kraft, div_eq_mul_inv]
    rw [hs]
    ring

end FourWordPrefixCodeProportionOnEveryFinite

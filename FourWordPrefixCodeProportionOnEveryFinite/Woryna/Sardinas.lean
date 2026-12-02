/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import FourWordPrefixCodeProportionOnEveryFinite.Woryna.Extend

set_option autoImplicit false

/-! A finite certificate of unique decodability (dangling suffixes), and the
trivial certificate of its failure. -/

@[expose] public section

namespace FourWordPrefixCodeProportionOnEveryFinite.Woryna

variable {α ι : Type*}

/-- `D` contains the dangling suffixes of `c`, is closed under the step, and
does not contain the empty word. -/
structure Dangling (c : ι → List α) (D : List (List α)) : Prop where
  ne_nil : ∀ i, c i ≠ []
  nil_notMem : [] ∉ D
  start : ∀ i j, i ≠ j → c i <+: c j → (c j).drop (c i).length ∈ D
  longer : ∀ d ∈ D, ∀ i, d <+: c i → (c i).drop d.length ∈ D
  shorter : ∀ d ∈ D, ∀ i, c i <+: d → d.drop (c i).length ∈ D

theorem Dangling.no_match {c : ι → List α} {D : List (List α)}
    (h : Dangling c D) : ∀ (n : ℕ) (s t : List ι) (d : List α), d ∈ D →
      s.length + t.length ≤ n → d ++ cat c s = cat c t → False := by
  intro n
  induction n with
  | zero =>
    intro s t d hd hn he
    have ht : t = [] := List.length_eq_zero_iff.mp (by omega)
    subst ht
    have : d = [] := by
      have h' : d ++ cat c s = [] := by simpa [cat] using he
      exact (List.append_eq_nil_iff.mp h').1
    exact h.nil_notMem (this ▸ hd)
  | succ n ih =>
    intro s t d hd hn he
    cases t with
    | nil =>
      have : d = [] := by
        have h' : d ++ cat c s = [] := by simpa [cat] using he
        exact (List.append_eq_nil_iff.mp h').1
      exact h.nil_notMem (this ▸ hd)
    | cons j t =>
      have he' : d ++ cat c s = c j ++ cat c t := by simpa [cat] using he
      simp only [List.length_cons] at hn
      rcases List.append_eq_append_iff.mp he' with ⟨e, h1, h2⟩ | ⟨e, h1, h2⟩
      · have hm := h.longer d hd j ⟨e, h1.symm⟩
        rw [h1, List.drop_left] at hm
        exact ih t s e hm (by omega) h2.symm
      · have hm := h.shorter d hd j ⟨e, h1.symm⟩
        rw [h1, List.drop_left] at hm
        exact ih s t e hm (by omega) h2.symm

theorem Dangling.injective {c : ι → List α} {D : List (List α)}
    (h : Dangling c D) : Function.Injective (cat c) := by
  intro s
  induction s with
  | nil =>
    intro t ht
    cases t with
    | nil => rfl
    | cons j t =>
      have h' : c j ++ cat c t = [] := by simpa [cat] using ht.symm
      exact absurd (List.append_eq_nil_iff.mp h').1 (h.ne_nil j)
  | cons i s ih =>
    intro t ht
    cases t with
    | nil =>
      have h' : c i ++ cat c s = [] := by simpa [cat] using ht
      exact absurd (List.append_eq_nil_iff.mp h').1 (h.ne_nil i)
    | cons j t =>
      have he : c i ++ cat c s = c j ++ cat c t := by simpa [cat] using ht
      by_cases hij : i = j
      · subst hij
        rw [ih (List.append_cancel_left he)]
      · exfalso
        rcases List.append_eq_append_iff.mp he with ⟨e, h1, h2⟩ | ⟨e, h1, h2⟩
        · have hm := h.start i j hij ⟨e, h1.symm⟩
          rw [h1, List.drop_left] at hm
          exact h.no_match _ t s e hm le_rfl h2.symm
        · have hm := h.start j i (Ne.symm hij) ⟨e, h1.symm⟩
          rw [h1, List.drop_left] at hm
          exact h.no_match _ s t e hm le_rfl h2.symm

theorem not_injective_of_collision {c : ι → List α} {s t : List ι}
    (hne : s ≠ t) (h : cat c s = cat c t) : ¬ Function.Injective (cat c) :=
  fun hi => hne (hi h)

end FourWordPrefixCodeProportionOnEveryFinite.Woryna

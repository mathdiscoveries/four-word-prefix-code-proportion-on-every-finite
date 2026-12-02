/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import Mathlib.Analysis.SpecificLimits.Normed
public import Mathlib.Data.List.Infix
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.Vector
public import Mathlib.Data.Set.Card
public import Mathlib.SetTheory.Cardinal.Finite
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.GCongr
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.IntervalCases
public import Mathlib.InformationTheory.Coding.KraftMcMillan
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Data.List.Sort
public import Mathlib.Data.List.GetD
public import Mathlib.Data.PNat.Basic
public import Mathlib.Data.Set.Finite.Lattice
public import Mathlib.Data.Nat.Factorial.Basic
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Tactic.FunProp

set_option autoImplicit false

/-! Lemma 2, combinatorial half: a word without long borders and without long
factors of `C^*` extends a uniquely decodable tuple `C`. -/

@[expose] public section

namespace FourWordPrefixCodeProportionOnEveryFinite.Woryna

variable {α ι : Type*}

/-- Concatenation of the words with the given indices. -/
abbrev cat (c : ι → List α) (s : List ι) : List α := (s.map c).flatten

/-- The tuple `c` with the word `w` added at index `none`. -/
def ext (c : ι → List α) (w : List α) : Option ι → List α
  | none => w
  | some i => c i

theorem cat_ext_map_some (c : ι → List α) (w : List α) (s : List ι) :
    cat (ext c w) (s.map some) = cat c s := by
  simp [cat, ext, Function.comp_def]

/-- `w` has no factor of length at least `k` in common with a product. -/
def NoFactor (c : ι → List α) (k : ℕ) (w : List α) : Prop :=
  ∀ (s : List ι) (v : List α), v <:+: cat c s → v <:+: w → v.length < k

/-- Every border of `w` has length less than `k`. -/
def NoBorder (k : ℕ) (w : List α) : Prop :=
  ∀ v : List α, v <+: w → v <:+ w → v.length < w.length → v.length < k

variable {c : ι → List α} {w : List α} {k : ℕ}

theorem no_window (ha : NoFactor c k w) (hb : NoBorder k w)
    (hN : 3 * k ≤ w.length + 2) (hk : 1 ≤ k) :
    ∀ (t : List (Option ι)) (w₁ w₂ u : List α) (s : List ι),
      w = w₁ ++ w₂ → w₁.length < k → u <:+ cat c s →
      (u ≠ [] ∨ w₁ ≠ []) → w₂ <+: u ++ cat (ext c w) t → False := by
  have core : ∀ (w₁ w₂ u : List α) (s : List ι), w = w₁ ++ w₂ →
      w₁.length < k → u <:+ cat c s → w₂ <+: u → False := by
    intro w₁ w₂ u s hw h1 hu hp
    have h := ha s w₂ (hp.isInfix.trans hu.isInfix) ⟨w₁, [], by simp [hw]⟩
    have hl := congrArg List.length hw
    simp only [List.length_append] at hl
    omega
  intro t
  induction t with
  | nil =>
    intro w₁ w₂ u s hw h1 hu _ hp
    exact core w₁ w₂ u s hw h1 hu (by simpa [cat] using hp)
  | cons x t ih =>
    intro w₁ w₂ u s hw h1 hu hne hp
    cases x with
    | some i =>
      refine ih w₁ w₂ (u ++ c i) (s ++ [i]) hw h1 ?_ ?_ ?_
      · obtain ⟨a, ha'⟩ := hu
        exact ⟨a, by simp [cat, ← ha']⟩
      · rcases hne with h | h
        · left; simp [h]
        · exact Or.inr h
      · simpa [cat, ext] using hp
    | none =>
      have hp' : w₂ <+: u ++ (w ++ cat (ext c w) t) := by
        simpa [cat, ext] using hp
      by_cases hlen : w₂.length ≤ u.length
      · exact core w₁ w₂ u s hw h1 hu
          (List.prefix_of_prefix_length_le hp' (List.prefix_append _ _) hlen)
      · have huw : u <+: w₂ :=
          List.prefix_of_prefix_length_le (List.prefix_append _ _) hp'
            (by omega)
        obtain ⟨w₃, rfl⟩ := huw
        have h3 : w₃ <+: w ++ cat (ext c w) t :=
          (List.prefix_append_right_inj u).mp hp'
        have hl := congrArg List.length hw
        simp only [List.length_append] at hl
        have h3' : w₃ <+: w :=
          List.prefix_of_prefix_length_le h3 (List.prefix_append _ _)
            (by omega)
        have hpos : 0 < u.length + w₁.length := by
          rcases hne with h | h
          · have := List.length_pos_of_ne_nil h; omega
          · have := List.length_pos_of_ne_nil h; omega
        have hs : w₃ <:+ w := ⟨w₁ ++ u, by rw [hw]; simp⟩
        have hbk := hb w₃ h3' hs (by omega)
        have huk := ha s u hu.isInfix ⟨w₁, w₃, by rw [hw]; simp⟩
        omega

/-- In any factorization, an occurrence of `w` that starts where a token of
another factorization starts is itself a token. -/
theorem token_of_occurrence (ha : NoFactor c k w) (hb : NoBorder k w)
    (hN : 3 * k ≤ w.length + 2) (hk : 1 ≤ k) :
    ∀ (t : List (Option ι)) (l r : List α),
      cat (ext c w) t = l ++ (w ++ r) →
      ∃ t₁ t₂, t = t₁ ++ none :: t₂ ∧ cat (ext c w) t₁ = l ∧
        cat (ext c w) t₂ = r := by
  have hw0 : 0 < w.length := by omega
  intro t
  induction t with
  | nil =>
    intro l r h
    have := congrArg List.length h
    simp [cat] at this
    omega
  | cons x t ih =>
    intro l r h
    have h' : ext c w x ++ cat (ext c w) t = l ++ (w ++ r) := by
      simpa [cat] using h
    by_cases hlen : (ext c w x).length ≤ l.length
    · have hp : ext c w x <+: l :=
        List.prefix_of_prefix_length_le ⟨_, h'⟩ ⟨_, rfl⟩ hlen
      obtain ⟨l', rfl⟩ := hp
      rw [List.append_assoc, List.append_cancel_left_eq] at h'
      obtain ⟨t₁, t₂, rfl, h1, h2⟩ := ih l' r h'
      exact ⟨x :: t₁, t₂, by simp, by simp [cat, ← h1], h2⟩
    · have hp : l <+: ext c w x :=
        List.prefix_of_prefix_length_le ⟨_, rfl⟩ ⟨_, h'⟩ (by omega)
      obtain ⟨e, he⟩ := hp
      rw [← he, List.append_assoc, List.append_cancel_left_eq] at h'
      have hlen' : 0 < e.length := by
        have := congrArg List.length he
        simp only [List.length_append] at this
        omega
      cases x with
      | none =>
        have hwe : l ++ e = w := by simpa [ext] using he
        by_cases hl : l = []
        · subst hl
          have hew : e = w := by simpa using hwe
          subst hew
          exact ⟨[], t, by simp, by simp [cat],
            by simpa using h'⟩
        · exfalso
          have hl0 := List.length_pos_of_ne_nil hl
          have hL := congrArg List.length hwe
          simp only [List.length_append] at hL
          have hpre : e <+: w :=
            List.prefix_of_prefix_length_le ⟨_, h'⟩ ⟨_, rfl⟩ (by omega)
          have hek := hb e hpre ⟨l, hwe⟩ (by omega)
          obtain ⟨w₂, hw₂⟩ := hpre
          refine no_window ha hb hN hk t e w₂ [] [] hw₂.symm hek
            (by simp [cat]) (Or.inr (List.ne_nil_of_length_pos hlen')) ?_
          have h2 : e ++ (w₂ ++ r) = e ++ cat (ext c w) t := by
            rw [h', ← List.append_assoc, hw₂]
          exact ⟨r, by simpa using List.append_cancel_left h2⟩
      | some i =>
        exfalso
        have hwe : l ++ e = c i := by simpa [ext] using he
        refine no_window ha hb hN hk t [] w e [i] (by simp) (Nat.lt_of_lt_of_le Nat.zero_lt_one hk)
          ⟨l, by simp [cat, hwe]⟩
          (Or.inl (List.ne_nil_of_length_pos hlen')) ⟨r, h'.symm⟩

theorem exists_map_some {t : List (Option ι)} (h : none ∉ t) :
    ∃ s : List ι, t = s.map some := by
  induction t with
  | nil => exact ⟨[], rfl⟩
  | cons x t ih =>
    simp only [List.mem_cons, not_or] at h
    obtain ⟨s, rfl⟩ := ih h.2
    cases x with
    | none => exact absurd rfl h.1
    | some i => exact ⟨i :: s, rfl⟩

/-- **Lemma 2, combinatorial half.** -/
theorem ext_injective (hc : Function.Injective (cat c)) (ha : NoFactor c k w)
    (hb : NoBorder k w) (hN : 3 * k ≤ w.length + 2) (hk : 1 ≤ k) :
    Function.Injective (cat (ext c w)) := by
  have key : ∀ (n : ℕ) (s t : List (Option ι)), s.length ≤ n →
      cat (ext c w) s = cat (ext c w) t → s = t := by
    intro n
    induction n with
    | zero =>
      intro s t hs h
      have hs0 : s = [] := List.length_eq_zero_iff.mp (by omega)
      subst hs0
      by_cases ht : none ∈ t
      · obtain ⟨t₁, t₂, rfl⟩ := List.append_of_mem ht
        have := congrArg List.length h
        simp [cat, ext] at this
        omega
      · obtain ⟨t', rfl⟩ := exists_map_some ht
        have h0 : cat c [] = cat c t' := by
          rw [← cat_ext_map_some c w t', ← h]; simp [cat]
        rw [← hc h0]; rfl
    | succ n ih =>
      intro s t hs h
      by_cases hsn : none ∈ s
      · obtain ⟨s₁, s₂, rfl⟩ := List.append_of_mem hsn
        have hocc : cat (ext c w) t =
            cat (ext c w) s₁ ++ (w ++ cat (ext c w) s₂) := by
          rw [← h]; simp [cat, ext]
        obtain ⟨t₁, t₂, rfl, h1, h2⟩ :=
          token_of_occurrence ha hb hN hk t _ _ hocc
        simp only [List.length_append, List.length_cons] at hs
        rw [ih s₁ t₁ (by omega) h1.symm, ih s₂ t₂ (by omega) h2.symm]
      · by_cases htn : none ∈ t
        · obtain ⟨t₁, t₂, rfl⟩ := List.append_of_mem htn
          have hocc : cat (ext c w) s =
              cat (ext c w) t₁ ++ (w ++ cat (ext c w) t₂) := by
            rw [h]; simp [cat, ext]
          obtain ⟨s₁, s₂, rfl, _, _⟩ :=
            token_of_occurrence ha hb hN hk s _ _ hocc
          simp at hsn
        · obtain ⟨s', rfl⟩ := exists_map_some hsn
          obtain ⟨t', rfl⟩ := exists_map_some htn
          rw [cat_ext_map_some, cat_ext_map_some] at h
          rw [hc h]
  exact fun s t h => key s.length s t le_rfl h

end FourWordPrefixCodeProportionOnEveryFinite.Woryna

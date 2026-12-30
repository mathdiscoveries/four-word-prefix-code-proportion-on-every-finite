/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import FourWordPrefixCodeProportionOnEveryFinite.Woryna.Lists
public import Mathlib.Data.List.GetD

set_option autoImplicit false

/-! The finite count for (3, 2, 1) used in Theorem A, by kernel evaluation of explicit
collisions and explicit sets of dangling suffixes. -/

@[expose] public section

namespace FourWordPrefixCodeProportionOnEveryFinite.Woryna

/-- All binary words of length `n`. -/
def binWords : ℕ → List (List (Fin 2))
  | 0 => [[]]
  | n + 1 => (binWords n).flatMap fun w => [0 :: w, 1 :: w]

theorem mem_binWords : ∀ {n : ℕ} {w : List (Fin 2)}, w.length = n → w ∈ binWords n
  | 0, w, h => by simp [List.length_eq_zero_iff.mp h, binWords]
  | n + 1, [], h => by simp at h
  | n + 1, a :: w, h => by
    simp only [binWords, List.mem_flatMap]
    refine ⟨w, mem_binWords (by simpa using h), ?_⟩
    have : a = 0 ∨ a = 1 := by omega
    rcases this with rfl | rfl <;> simp

/-- All tuples of binary words with the given lengths. -/
def binTuples : List ℕ → List (List (List (Fin 2)))
  | [] => [[]]
  | a :: l => (binWords a).flatMap fun w => (binTuples l).map (w :: ·)

theorem mem_binTuples : ∀ {l : List ℕ} {T : List (List (Fin 2))},
    T.map List.length = l → T ∈ binTuples l
  | [], T, h => by simp at h; simp [h, binTuples]
  | a :: l, [], h => by simp at h
  | a :: l, w :: T, h => by
    simp only [List.map_cons, List.cons.injEq] at h
    simp only [binTuples, List.mem_flatMap, List.mem_map]
    exact ⟨w, mem_binWords h.1, T, mem_binTuples h.2, rfl⟩

/-- Concatenation of words of a list of words. -/
def catL {n : ℕ} (T : List (List (Fin 2))) (s : List (Fin n)) : List (Fin 2) :=
  (s.map fun i => T.getD i.val []).flatten

/-- No pair in the list collides. -/
def free {n : ℕ} (P : List (List (Fin n) × List (Fin n)))
    (T : List (List (Fin 2))) : Bool :=
  P.all fun p => !(catL T p.1 == catL T p.2)

theorem ud_le_of_pairs (l : List ℕ)
    (P : List (List (Fin l.length) × List (Fin l.length)))
    (hP : ∀ p ∈ P, p.1 ≠ p.2) :
    ud 2 l ≤ ((binTuples l).filter (free P)).length := by
  classical
  have key : udN 2 l.get ≤ ((binTuples l).filter (free P)).toFinset.card := by
    rw [udN, ← Nat.card_eq_finsetCard]
    refine Nat.card_le_card_of_injective
      (fun c => ⟨List.ofFn c.1.val, ?_⟩) ?_
    · rw [List.mem_toFinset, List.mem_filter]
      have hget : ∀ s : List (Fin l.length),
          catL (List.ofFn c.1.val) s = cat c.1.val s := by
        intro s
        simp only [catL, cat]
        congr 1
        refine List.map_congr_left fun i _ => ?_
        rw [List.getD_eq_getElem _ _ (by simp)]
        simp
      refine ⟨mem_binTuples ?_, ?_⟩
      · rw [List.map_ofFn]
        have : (List.length ∘ c.1.val) = l.get := funext fun i => (c.1 i).property
        rw [this, List.ofFn_get]
      · rw [free, List.all_eq_true]
        intro p hp
        rw [hget, hget]
        have : cat c.1.val p.1 ≠ cat c.1.val p.2 := fun h => hP p hp (c.2 h)
        simpa using this
    · intro c c' h
      apply Subtype.ext
      funext i
      apply Subtype.ext
      have h' : List.ofFn c.1.val = List.ofFn c'.1.val := congrArg Subtype.val h
      exact congrFun (List.ofFn_injective h') i
  rw [ud]
  exact_mod_cast key.trans (List.toFinset_card_le _)

/-- Decidable form of `Dangling` for a list of words. -/
def danglingB (n : ℕ) (T D : List (List (Fin 2))) : Bool :=
  decide (∀ i : Fin n, T.getD i.val [] ≠ []) && decide (([] : List (Fin 2)) ∉ D) &&
  decide (∀ i j : Fin n, i ≠ j → T.getD i.val [] <+: T.getD j.val [] →
    (T.getD j.val []).drop (T.getD i.val []).length ∈ D) &&
  decide (∀ d ∈ D, ∀ i : Fin n, d <+: T.getD i.val [] →
    (T.getD i.val []).drop d.length ∈ D) &&
  decide (∀ d ∈ D, ∀ i : Fin n, T.getD i.val [] <+: d →
    d.drop (T.getD i.val []).length ∈ D)

theorem length_le_ud (l : List ℕ) (G : List (List (List (Fin 2)) × List (List (Fin 2))))
    (hnd : (G.map Prod.fst).Nodup)
    (hG : ∀ g ∈ G, g.1.map List.length = l ∧ danglingB l.length g.1 g.2 = true) :
    (G.length : ℝ) ≤ ud 2 l := by
  classical
  have key : (G.map Prod.fst).toFinset.card ≤ udN 2 l.get := by
    rw [udN, ← Nat.card_eq_finsetCard]
    have hex : ∀ T : ((G.map Prod.fst).toFinset : Set (List (List (Fin 2)))),
        T.1.map List.length = l ∧
        Function.Injective (cat fun i : Fin l.length => T.1.getD i.val []) := by
      rintro ⟨T, hT⟩
      rw [Finset.mem_coe, List.mem_toFinset, List.mem_map] at hT
      obtain ⟨g, hg, rfl⟩ := hT
      obtain ⟨h1, h2⟩ := hG g hg
      refine ⟨h1, ?_⟩
      simp only [danglingB, Bool.and_eq_true, decide_eq_true_eq] at h2
      exact Dangling.injective
        ⟨h2.1.1.1.1, h2.1.1.1.2, h2.1.1.2, h2.1.2, h2.2⟩
    have hlen : ∀ (T : List (List (Fin 2))) (h : T.map List.length = l)
        (i : Fin l.length), (T.getD i.val []).length = l.get i := by
      intro T h i
      subst h
      rw [List.getD_eq_getElem _ _ (by simpa using i.isLt)]
      simp
    refine Nat.card_le_card_of_injective
      (fun T => ⟨fun i => ⟨T.1.getD i.val [], hlen T.1 (hex T).1 i⟩, (hex T).2⟩) ?_
    intro T T' h
    apply Subtype.ext
    have h1 := (hex T).1
    have h2 := (hex T').1
    have e1 : T.1.length = l.length := by rw [← h1]; simp
    have e2 : T'.1.length = l.length := by rw [← h2]; simp
    refine List.ext_getElem (by rw [e1, e2]) fun i hi hi' => ?_
    have := congrArg (fun c => (c.1 ⟨i, by omega⟩).val) h
    simpa [List.getD_eq_getElem, hi, hi'] using this
  rw [List.toFinset_card_of_nodup hnd, List.length_map] at key
  rw [ud]
  exact_mod_cast key

/-- Colliding index lists for lengths `(3,2,1)`. -/
def pairs3 : List (List (Fin 3) × List (Fin 3)) :=
  [([1, 2], [2, 1]),
   ([0], [1, 2]),
   ([0], [2, 1]),
   ([0], [2, 2, 2]),
   ([0, 0], [1, 1, 1]),
   ([0, 2, 1], [1, 0, 2]),
   ([1, 2, 0], [2, 0, 1]),
   ([0, 2], [2, 2, 1]),
   ([2, 0], [1, 2, 2])]

/-- The uniquely decodable binary codes with lengths `(3,2,1)`, each with a
closed set of dangling suffixes. -/
def good3 : List (List (List (Fin 2)) × List (List (Fin 2))) :=
  [([[0, 0, 0], [0, 1], [1]], []),
   ([[0, 0, 0], [1, 0], [1]], [[0], [0, 0]]),
   ([[0, 0, 1], [0, 1], [1]], []),
   ([[0, 0, 1], [1, 0], [1]], [[0], [0, 1]]),
   ([[0, 0, 1], [1, 1], [0]], [[0, 1], [1]]),
   ([[0, 1, 0], [0, 0], [1]], []),
   ([[0, 1, 0], [1, 1], [0]], [[1, 0]]),
   ([[0, 1, 1], [0, 0], [1]], []),
   ([[0, 1, 1], [0, 1], [0]], [[1], [1, 1]]),
   ([[0, 1, 1], [1, 0], [0]], [[1, 1]]),
   ([[1, 0, 0], [0, 1], [1]], [[0, 0]]),
   ([[1, 0, 0], [1, 0], [1]], [[0], [0, 0]]),
   ([[1, 0, 0], [1, 1], [0]], []),
   ([[1, 0, 1], [0, 0], [1]], [[0, 1]]),
   ([[1, 0, 1], [1, 1], [0]], []),
   ([[1, 1, 0], [0, 0], [1]], [[0], [1, 0]]),
   ([[1, 1, 0], [0, 1], [0]], [[1], [1, 0]]),
   ([[1, 1, 0], [1, 0], [0]], []),
   ([[1, 1, 1], [0, 1], [0]], [[1], [1, 1]]),
   ([[1, 1, 1], [1, 0], [0]], [])]

theorem count3 : ((binTuples [3, 2, 1]).filter (free pairs3)).length = 20 := by
  decide +kernel

theorem ud_321 : ud 2 [3, 2, 1] = 20 := by
  apply le_antisymm
  · have h := ud_le_of_pairs [3, 2, 1] pairs3 (by decide +kernel)
    have h3 := count3
    have : (((binTuples [3, 2, 1]).filter (free pairs3)).length : ℝ) = 20 := by
      exact_mod_cast h3
    exact h.trans this.le
  · have h := length_le_ud [3, 2, 1] good3 (by decide +kernel) (by decide +kernel)
    have : (good3.length : ℝ) = 20 := by norm_num [good3]
    rwa [this] at h

end FourWordPrefixCodeProportionOnEveryFinite.Woryna

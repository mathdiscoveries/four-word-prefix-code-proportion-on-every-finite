/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import FourWordPrefixCodeProportionOnEveryFinite.Main
public import FourWordPrefixCodeProportionOnEveryFinite.Density
public import FourWordPrefixCodeProportionOnEveryFinite.OneLetter
public import FourWordPrefixCodeProportionOnEveryFinite.TwoFamilies

set_option autoImplicit false

/-! Tests of the Spec definitions: non-vacuity of the hypotheses of every
theorem with binders, and for each definition a value it must take and a value
it must not take. -/

@[expose] public section

namespace FourWordPrefixCodeProportionOnEveryFinite

open Woryna

/-! ### Profiles used below -/

/-- One word of length `1`. -/
def sOne : Fin 1 → ℕ := fun _ => 1
/-- Two words of length `1`. -/
def sTwo : Fin 2 → ℕ := fun _ => 1
/-- Three words of length `1`. -/
def sThree : Fin 3 → ℕ := fun _ => 1
/-- Lengths `(1, 2)`. -/
def sStair : Fin 2 → ℕ := fun i => i.val + 1
/-- Lengths `(3, 2, 1)`. -/
def sCore : Fin 3 → ℕ := fun i => 3 - i.val
/-- Lengths `(1, 2, 3, 3)`. -/
def sFour : Fin 4 → ℕ := fun i => if i.val = 3 then 3 else i.val + 1


/-! ### Kraft sum and slack -/

theorem kraft_sOne : kraft 2 1 sOne = 1 / 2 := by
  simp [kraft, sOne]

theorem kraft_sTwo : kraft 2 2 sTwo = 1 := by
  simp [kraft, sTwo]

theorem kraft_sThree : kraft 2 3 sThree = 3 / 2 := by
  simp [kraft, sThree]; norm_num

theorem kraft_sOne_ne : kraft 2 1 sOne ≠ 1 := by
  rw [kraft_sOne]; norm_num

theorem slack_sOne : slack 2 1 sOne = 1 / 2 := by
  rw [slack, kraft_sOne]; norm_num

theorem slack_sTwo_not_pos : ¬ 0 < slack 2 2 sTwo := by
  rw [slack, kraft_sTwo]; norm_num

/-! ### Codes -/

/-- The words `0` and `1`. -/
def codeGood : Code 2 2 sTwo := fun i => ⟨[i], rfl⟩
/-- The word `0` at both indices. -/
def codeEqual : Code 2 2 sTwo := fun _ => ⟨[0], rfl⟩
/-- The words `0` and `01`. -/
def codeSuffix : Code 2 2 sStair := fun i =>
  ⟨if i.val = 0 then [0] else [0, 1], by
    rcases (by omega : i.val = 0 ∨ i.val = 1) with h | h <;> simp [sStair, h]⟩

/-- A code with profile `(1, 2)` whose second word is `01`. -/
theorem code_stair_second : ∃ w : Code 2 2 sStair, (w 1).toList = [0, 1] :=
  ⟨codeSuffix, rfl⟩

/-- Two words of length `0` over two letters: one tuple only. -/
theorem code_zero_lengths (w w' : Code 2 2 fun _ => 0) : w = w' := by
  funext i
  exact List.Vector.eq _ _ (by
    rw [List.eq_nil_of_length_eq_zero (List.Vector.toList_length (w i)),
      List.eq_nil_of_length_eq_zero (List.Vector.toList_length (w' i))])

theorem codeGood_prefix : IsPrefixFree codeGood := by
  rintro i j hij ⟨s, hs⟩
  have h : i :: s = [j] := hs
  exact hij (List.cons.inj h).1

theorem codeGood_ud : IsUD codeGood := by
  intro s t h
  have e : ∀ u : List (Fin 2), (u.map fun i => (codeGood i).toList).flatten = u := by
    intro u
    induction u with
    | nil => rfl
    | cons a u ih =>
      rw [List.map_cons, List.flatten_cons, ih]; rfl
  rwa [e, e] at h

/-- Equal words at two indices are a legal code tuple, but not prefix-free. -/
theorem codeEqual_not_prefix : ¬ IsPrefixFree codeEqual := fun h =>
  h 0 1 (by decide) ⟨[], rfl⟩

/-- Two different codes of one profile: `Code` is not a one-point type. -/
theorem code_not_subsingleton : ¬ ∀ w w' : Code 2 2 sTwo, w = w' := by
  intro h
  have := congrArg (fun w : Code 2 2 sTwo => (w 1).toList) (h codeGood codeEqual)
  exact absurd this (by decide)

/-- Equal words at two indices are not uniquely decodable. -/
theorem codeEqual_not_ud : ¬ IsUD codeEqual := by
  intro h
  have := h [0] [1] rfl
  exact absurd this (by decide)

/-- `(0, 01)` is uniquely decodable and not prefix-free. -/
theorem codeSuffix_ud : IsUD codeSuffix := by
  intro s t h
  have hinj : Function.Injective (cat fun i : Fin 2 =>
      if i.val = 0 then ([0] : List (Fin 2)) else [0, 1]) :=
    Dangling.injective (D := [[1]])
      ⟨by decide, by decide, by decide, by decide, by decide⟩
  exact hinj h

theorem codeSuffix_not_prefix : ¬ IsPrefixFree codeSuffix := fun h =>
  h 0 1 (by decide) ⟨[1], rfl⟩

/-! ### Counts and ratio -/

theorem udCount_sCore : udCount 2 3 sCore = 20 := by
  have h := ud_ofFn (b := 2) sCore
  rw [show List.ofFn sCore = [3, 2, 1] from rfl, ud_321] at h
  rw [udCount_eq]
  exact_mod_cast h.symm

theorem prCount_sCore : prCount 2 3 sCore = 8 := by
  have h := pr_ofFn (b := 2) sCore
  rw [show List.ofFn sCore = [3, 2, 1] from rfl, pr_321] at h
  rw [prCount_eq]
  exact_mod_cast h.symm

theorem udCount_sCore_ne_prCount : udCount 2 3 sCore ≠ prCount 2 3 sCore := by
  rw [udCount_sCore, prCount_sCore]; norm_num

theorem rho_sCore : rho 2 3 sCore = 2 / 5 := by
  rw [rho, udCount_sCore, prCount_sCore]; norm_num

theorem rho_sCore_ne : rho 2 3 sCore ≠ 1 := by
  rw [rho_sCore]; norm_num

/-! ### Admissibility and infimum -/

theorem admissible_sCore : Admissible 2 3 sCore := by
  refine ⟨?_, by rw [udCount_sCore]; norm_num⟩
  intro i; have := i.isLt; simp only [sCore]; omega

/-- Kraft sum exactly `1` is admissible. -/
theorem admissible_sTwo : Admissible 2 2 sTwo := by
  rw [admissible_iff le_rfl, show List.ofFn sTwo = [1, 1] from rfl]
  refine ⟨by intro a ha; simp at ha; omega, ?_⟩
  simp only [K_cons, K_nil]; norm_num

theorem admissible_sFour : Admissible 2 4 sFour := by
  rw [admissible_iff le_rfl, show List.ofFn sFour = [1, 2, 3, 3] from rfl]
  refine ⟨by intro a ha; simp at ha; omega, ?_⟩
  simp only [K_cons, K_nil]; norm_num

theorem not_admissible_sThree : ¬ Admissible 2 3 sThree := by
  rw [admissible_iff le_rfl, show List.ofFn sThree = [1, 1, 1] from rfl]
  rintro ⟨_, h⟩
  simp only [K_cons, K_nil] at h
  norm_num at h

theorem not_admissible_zero : ¬ Admissible 2 1 fun _ => 0 := fun h =>
  absurd (h.1 0) (lt_irrefl 0)

theorem xi_two_four_affirmative : xi 2 4 = 1 / 24 := xi_two_four

theorem xi_three_four : xi 3 4 = 1 / 9 := by
  rw [xi_four 3 le_rfl]; norm_num

theorem xi_two_four_ne : xi 2 4 ≠ 1 := by
  rw [xi_two_four]; norm_num

/-! ### One instance of every theorem with binders -/

theorem xi_four_witness : 3 ≤ 3 ∧ xi 3 4 = (1 - 2 / ((3 : ℕ) : ℝ)) ^ 2 :=
  ⟨le_rfl, xi_four 3 le_rfl⟩

theorem xi_four_lt_rho_witness : xi 2 4 < rho 2 4 sFour :=
  xi_four_lt_rho 2 le_rfl sFour admissible_sFour

theorem xi_succ_witness : xi 2 2 = sInf {r : ℝ | ∃ L : Fin 1 → ℕ,
    (∀ i, 0 < L i) ∧ kraft 2 1 L < 1 ∧ r = slack 2 1 L * rho 2 1 L} :=
  xi_succ 2 1 le_rfl le_rfl

theorem slack_mul_rho_le_witness : ∃ L : Fin 1 → ℕ, (∀ i, 0 < L i) ∧
    kraft 2 1 L < 1 ∧ slack 2 1 L * rho 2 1 L ≤ rho 2 2 sTwo :=
  slack_mul_rho_le 2 1 le_rfl sTwo admissible_sTwo

theorem exists_rho_snoc_lt_witness :
    ∃ c : ℕ, Admissible 2 2 (Fin.snoc (α := fun _ => ℕ) sOne c) ∧
      rho 2 2 (Fin.snoc (α := fun _ => ℕ) sOne c) <
        slack 2 1 sOne * rho 2 1 sOne + 1 :=
  exists_rho_snoc_lt 2 1 le_rfl sOne (fun _ => one_pos)
    (by rw [kraft_sOne]; norm_num) 1 one_pos

/-! ### Non-vacuity: every hypothesis list of a Spec theorem is satisfiable -/

theorem xi_four_nonvacuous : ∃ (b : ℕ) (_ : 3 ≤ b), True :=
  ⟨3, le_rfl, trivial⟩

theorem xi_four_lt_rho_nonvacuous :
    ∃ (b : ℕ) (_ : 2 ≤ b) (L : Fin 4 → ℕ) (_ : Admissible b 4 L), True :=
  ⟨2, le_rfl, sFour, admissible_sFour, trivial⟩

theorem xi_succ_nonvacuous : ∃ (b m : ℕ) (_ : 2 ≤ b) (_ : 1 ≤ m), True :=
  ⟨2, 1, le_rfl, le_rfl, trivial⟩

theorem slack_mul_rho_le_nonvacuous :
    ∃ (b m : ℕ) (_ : 2 ≤ b) (L' : Fin (m + 1) → ℕ) (_ : Admissible b (m + 1) L'),
      True :=
  ⟨2, 1, le_rfl, sTwo, admissible_sTwo, trivial⟩

theorem exists_rho_snoc_lt_nonvacuous :
    ∃ (b m : ℕ) (_ : 2 ≤ b) (L : Fin m → ℕ) (_ : ∀ i, 0 < L i)
      (_ : kraft b m L < 1) (ε : ℚ) (_ : 0 < ε), True :=
  ⟨2, 1, le_rfl, sOne, fun _ => one_pos, by rw [kraft_sOne]; norm_num, 1, one_pos,
    trivial⟩

/-! ### Non-vacuity of the paper-lemma theorems (lem:basic to prop:lower) -/

/-- A one-word code: one word of length `1`. -/
def codeOne : Code 2 1 sOne := fun _ => ⟨[0], rfl⟩

theorem codeOne_prefix : IsPrefixFree codeOne := fun i j h => absurd (Subsingleton.elim i j) h

theorem isUD_subtuple_and_of_isPrefixFree_nonvacuous :
    ∃ (b m : ℕ) (_ : 2 ≤ b) (_ : 1 ≤ m) (L : Fin m → ℕ) (_ : ∀ i, 0 < L i)
      (_ : Code b m L), True :=
  ⟨2, 1, le_rfl, le_rfl, sOne, fun _ => one_pos, codeOne, trivial⟩

theorem prCount_snoc_nonvacuous :
    ∃ (b m : ℕ) (_ : 2 ≤ b) (_ : 1 ≤ m) (P : Fin m → ℕ) (_ : ∀ i, 0 < P i) (c : ℕ)
      (_ : ∀ i, P i ≤ c), True :=
  ⟨2, 1, le_rfl, le_rfl, sOne, fun _ => one_pos, 1, fun _ => le_rfl, trivial⟩

theorem kraft_mcmillan_tfae_nonvacuous :
    ∃ (b m : ℕ) (_ : 2 ≤ b) (_ : 1 ≤ m) (L : Fin m → ℕ) (_ : ∀ i, 0 < L i), True :=
  ⟨2, 1, le_rfl, le_rfl, sOne, fun _ => one_pos, trivial⟩

theorem one_step_bound_nonvacuous :
    ∃ (b m : ℕ) (_ : 2 ≤ b) (_ : 1 ≤ m) (P : Fin m → ℕ) (_ : ∀ i, 0 < P i) (c : ℕ)
      (_ : ∀ i, P i ≤ c) (_ : Admissible b (m + 1) (Fin.snoc (α := fun _ => ℕ) P c)),
      True := by
  have hsnoc : (Fin.snoc (α := fun _ => ℕ) sOne 1 : Fin 2 → ℕ) = sTwo := by
    funext i
    fin_cases i <;> rfl
  exact ⟨2, 1, le_rfl, le_rfl, sOne, fun _ => one_pos, 1, fun _ => le_rfl,
    hsnoc ▸ admissible_sTwo, trivial⟩

theorem tendsto_card_extending_nonvacuous :
    ∃ (b m : ℕ) (_ : 2 ≤ b) (_ : 1 ≤ m) (L : Fin m → ℕ) (_ : ∀ i, 0 < L i)
      (C : Code b m L) (_ : IsUD C) (_ : kraft b m L < 1), True :=
  ⟨2, 1, le_rfl, le_rfl, sOne, fun _ => one_pos, codeOne,
    (isUD_subtuple_and_of_isPrefixFree 2 1 le_rfl le_rfl sOne (fun _ => one_pos)
      codeOne).2 codeOne_prefix, by rw [kraft_sOne]; norm_num, trivial⟩

theorem one_letter_words_nonvacuous :
    ∃ (b j c : ℕ) (_ : 2 ≤ b) (_ : 1 ≤ j) (_ : j < b) (_ : 1 ≤ c), True :=
  ⟨2, 1, 1, le_rfl, le_rfl, by norm_num, le_rfl, trivial⟩

theorem three_word_lower_bound_nonvacuous :
    ∃ (b : ℕ) (_ : 2 ≤ b) (P : Fin 3 → ℕ) (_ : ∀ i, 0 < P i) (_ : kraft b 3 P < 1),
      True :=
  ⟨2, le_rfl, sCore, fun i => by fin_cases i <;> decide, by
    simp [kraft, sCore, Fin.sum_univ_three]; norm_num, trivial⟩

end FourWordPrefixCodeProportionOnEveryFinite

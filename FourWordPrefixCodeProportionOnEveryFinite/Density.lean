/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import FourWordPrefixCodeProportionOnEveryFinite.OneStep
public import Mathlib.Data.Nat.Fib.Basic

set_option autoImplicit false

/-! Lemmas `lem:density` and `lem:binary` and Proposition `prop:lower`
on the core definitions. The density limit uses `eventually_extends`;
the binary counts and the three-word bound are the counts and case analysis
of `Four.lean`. -/

@[expose] public section

namespace FourWordPrefixCodeProportionOnEveryFinite

open Woryna

variable {b : ℕ}

/-! ### `lem:density` -/

/-- `{C, w}` is uniquely decodable exactly when `w` extends `C`. -/
theorem extends_iff_injective {m : ℕ} {L : Fin m → ℕ} (C : Code b m L) {c : ℕ}
    (w : List.Vector (Fin b) c) :
    (∃ u : Code b (m + 1) (Fin.snoc (α := fun _ => ℕ) L c),
      (∀ i : Fin m, (u (Fin.castSucc i)).toList = (C i).toList) ∧
      (u (Fin.last m)).toList = w.toList ∧ IsUD u) ↔
    Function.Injective (cat (ext (fun i => (C i).toList) w.toList)) := by
  constructor
  · rintro ⟨u, hu1, hu2, hu⟩
    rw [isUD_iff_ext] at hu
    have e : ext (fun i : Fin m => (u (Fin.castSucc i)).toList) (u (Fin.last m)).toList =
        ext (fun i => (C i).toList) w.toList := by
      funext o
      cases o with
      | none => exact hu2
      | some i => exact hu1 i
    rwa [e] at hu
  · intro h
    have hw := List.Vector.toList_length w
    refine ⟨snocTup C w.toList hw, fun i => snocTup_castSucc C w.toList hw i,
      snocTup_last C w.toList hw, ?_⟩
    rw [isUD_iff_ext]
    have e : ext (fun i : Fin m => (snocTup C w.toList hw (Fin.castSucc i)).toList)
        (snocTup C w.toList hw (Fin.last m)).toList = ext (fun i => (C i).toList) w.toList := by
      funext o
      cases o with
      | none => exact snocTup_last C w.toList hw
      | some i => exact snocTup_castSucc C w.toList hw i
    rwa [e]

open Classical in
theorem card_extending_cast {m : ℕ} {L : Fin m → ℕ} (C : Code b m L) (c : ℕ) :
    (Nat.card {w : List.Vector (Fin b) c //
        ∃ u : Code b (m + 1) (Fin.snoc (α := fun _ => ℕ) L c),
          (∀ i : Fin m, (u (Fin.castSucc i)).toList = (C i).toList) ∧
          (u (Fin.last m)).toList = w.toList ∧ IsUD u} : ℝ) =
      (b : ℝ) ^ c - (((words (Fin b) c).filter
        fun w => ¬ Function.Injective (cat (ext (fun i => (C i).toList) w))).card : ℝ) := by
  have e1 : Nat.card {w : List.Vector (Fin b) c //
        ∃ u : Code b (m + 1) (Fin.snoc (α := fun _ => ℕ) L c),
          (∀ i : Fin m, (u (Fin.castSucc i)).toList = (C i).toList) ∧
          (u (Fin.last m)).toList = w.toList ∧ IsUD u} =
      ((words (Fin b) c).filter
        fun w => Function.Injective (cat (ext (fun i => (C i).toList) w))).card := by
    rw [← card_word_filter]
    exact Nat.card_congr (Equiv.subtypeEquivRight fun w => extends_iff_injective C w)
  have e2 := Finset.card_filter_add_card_filter_not (s := words (Fin b) c)
    (fun w => Function.Injective (cat (ext (fun i => (C i).toList) w)))
  rw [card_words, Fintype.card_fin] at e2
  have e3 : ((((words (Fin b) c).filter
        fun w => Function.Injective (cat (ext (fun i => (C i).toList) w))).card : ℕ) : ℝ) +
      ((((words (Fin b) c).filter
        fun w => ¬ Function.Injective (cat (ext (fun i => (C i).toList) w))).card : ℕ) : ℝ) =
      (b : ℝ) ^ c := by exact_mod_cast e2
  rw [e1]
  linarith

theorem tendsto_card_extending (b m : ℕ) (hb : 2 ≤ b) (hm : 1 ≤ m) (L : Fin m → ℕ)
    (hL : ∀ i, 0 < L i) (C : Code b m L) (hC : IsUD C) (hK : kraft b m L < 1) :
    Filter.Tendsto (fun c : ℕ => (Nat.card {w : List.Vector (Fin b) c //
        ∃ u : Code b (m + 1) (Fin.snoc (α := fun _ => ℕ) L c),
          (∀ i : Fin m, (u (Fin.castSucc i)).toList = (C i).toList) ∧
          (u (Fin.last m)).toList = w.toList ∧ IsUD u} : ℝ) / (b : ℝ) ^ c)
      Filter.atTop (nhds 1) := by
  classical
  let _ := hm
  have hα : 2 ≤ Fintype.card (Fin b) := by simpa using hb
  have hc : Function.Injective (cat fun i => (C i).toList) := hC
  have h0 : ∀ i, 0 < ((fun i => (C i).toList) i).length := fun i => by
    simpa [List.Vector.toList_length] using hL i
  have hK' : ∑ i, ((Fintype.card (Fin b) : ℝ) ^ ((fun i => (C i).toList) i).length)⁻¹ < 1 := by
    have h := (K_lt_one_iff L).mpr hK
    rw [K_ofFn] at h
    simpa [kr, List.Vector.toList_length] using h
  have hb0 : (0 : ℝ) < b := by exact_mod_cast (by omega : 0 < b)
  rw [Filter.tendsto_congr fun c => by rw [card_extending_cast C c]]
  refine tendsto_order.2 ⟨fun a ha => ?_, fun a ha => ?_⟩
  · have hε : 0 < (1 - a) / 2 := by linarith
    filter_upwards [eventually_extends hα hc h0 hK' hε] with c hc'
    simp only [Fintype.card_fin] at hc'
    have hB : 0 < (b : ℝ) ^ c := by positivity
    rw [lt_div_iff₀ hB]
    nlinarith
  · filter_upwards with c
    have hB : 0 < (b : ℝ) ^ c := by positivity
    rw [div_lt_iff₀ hB]
    have : (0 : ℝ) ≤ (((words (Fin b) c).filter
        fun w => ¬ Function.Injective (cat (ext (fun i => (C i).toList) w))).card : ℝ) :=
      Nat.cast_nonneg _
    nlinarith

/-! ### `lem:binary` -/

theorem cN_21_rec (n : ℕ) : cN [2, 1] n + cN [2, 1] (n + 1) ≤ cN [2, 1] (n + 2) := by
  have hp : ∀ i, 0 < [2, 1].get i := pos_21.get
  let i0 : Fin [2, 1].length := ⟨0, by decide⟩
  let i1 : Fin [2, 1].length := ⟨1, by decide⟩
  unfold cN
  rw [← Finset.card_image_of_injective (s := comps [2, 1].get n n)
      (List.cons_injective (a := i0)),
    ← Finset.card_image_of_injective (s := comps [2, 1].get (n + 1) (n + 1))
      (List.cons_injective (a := i1)),
    ← Finset.card_union_of_disjoint]
  · apply Finset.card_le_card
    intro s hs
    rw [mem_comps hp _ _ le_rfl]
    rcases Finset.mem_union.mp hs with h | h
    · obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp h
      rw [mem_comps hp _ _ le_rfl] at ht
      simp only [List.map_cons, List.sum_cons, ht]
      change 2 + n = n + 2
      omega
    · obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp h
      rw [mem_comps hp _ _ le_rfl] at ht
      simp only [List.map_cons, List.sum_cons, ht]
      change 1 + (n + 1) = n + 2
      omega
  · rw [Finset.disjoint_left]
    intro s h1 h2
    obtain ⟨t, -, rfl⟩ := Finset.mem_image.mp h1
    obtain ⟨t', -, h⟩ := Finset.mem_image.mp h2
    have := (List.cons.inj h).1
    exact absurd (congrArg Fin.val this) (by decide)

theorem fib_le_cN_21 : ∀ n : ℕ, Nat.fib (n + 1) ≤ cN [2, 1] n
  | 0 => by decide +kernel
  | 1 => by decide +kernel
  | n + 2 => by
    have h0 := fib_le_cN_21 n
    have h1 := fib_le_cN_21 (n + 1)
    show Nat.fib ((n + 1) + 2) ≤ cN [2, 1] (n + 2)
    rw [Nat.fib_add_two]
    exact le_trans (add_le_add h0 h1) (cN_21_rec n)

theorem ofFn_12 : List.ofFn ![1, 2] = [1, 2] := rfl

theorem ofFn_12c (c : ℕ) : List.ofFn ![1, 2, c] = [1, 2, c] := rfl

theorem perm_12c (c : ℕ) : List.Perm [1, 2, c] [c, 2, 1] := by
  have h := (List.reverse_perm [1, 2, c]).symm
  exact h

theorem ud_12c (c : ℕ) : (udCount 2 3 ![1, 2, c] : ℝ) = ud 2 [c, 2, 1] := by
  rw [udCount_eq, ← ud_ofFn, ofFn_12c, ud_perm (perm_12c c)]

theorem ud_21_eq : ud 2 [2, 1] = 6 := le_antisymm ud_21_le le_ud_21

theorem binary_one_two :
    (udCount 2 2 ![1, 2] = 6 ∧ ∀ c : ℕ, 2 ≤ c → prCount 2 3 ![1, 2, c] = 2 ^ c) ∧
    (∀ c : ℕ, 1 ≤ c →
      (udCount 2 3 ![1, 2, c] : ℤ) ≤ 6 * (2 ^ c - (Nat.fib (c + 1) : ℤ))) ∧
    udCount 2 3 ![1, 2, 3] ≤ 20 := by
  refine ⟨⟨?_, fun c hc => ?_⟩, fun c _ => ?_, ?_⟩
  · have h : (udCount 2 2 ![1, 2] : ℝ) = 6 := by
      rw [udCount_eq, ← ud_ofFn, ofFn_12, ud_perm (List.Perm.swap 2 1 []), ud_21_eq]
    exact_mod_cast h
  · have h : (prCount 2 3 ![1, 2, c] : ℝ) = ((2 ^ c : ℕ) : ℝ) := by
      rw [prCount_eq, ← pr_ofFn, ofFn_12c, pr_perm (perm_12c c),
        pr_cons (by norm_num) (by intro a ha; simp at ha; omega), pr_21, K_21]
      push_cast
      ring
    exact_mod_cast h
  · have hle := ud_cons_le (b := 2) (N := c) pos_21
    rw [ud_21_eq] at hle
    have hf : ((Nat.fib (c + 1) : ℕ) : ℝ) ≤ cN [2, 1] c := by
      exact_mod_cast fib_le_cN_21 c
    have h : ((udCount 2 3 ![1, 2, c] : ℤ) : ℝ) ≤
        ((6 * (2 ^ c - (Nat.fib (c + 1) : ℤ)) : ℤ) : ℝ) := by
      push_cast
      rw [ud_12c]
      push_cast at hle
      linarith
    exact_mod_cast h
  · have h : (udCount 2 3 ![1, 2, 3] : ℝ) ≤ 20 := by
      rw [ud_12c, ud_321]
    exact_mod_cast h

/-! ### `prop:lower` -/

theorem f_four_111 : slack 4 3 (fun _ => 1) * rho 4 3 (fun _ => 1) = 1 / 4 := by
  have hρ : ((rho 4 3 (fun _ => 1) : ℚ) : ℝ) = 1 := by
    rw [← ρ_ofFn]
    have e : List.ofFn (fun _ : Fin 3 => 1) = [1, 1, 1] := rfl
    rw [e]
    exact le_antisymm (ρ_le_one (by intro a ha; simp at ha; omega)) ρ_four_111
  have hρ' : rho 4 3 (fun _ => 1) = 1 := by exact_mod_cast hρ
  rw [hρ']
  simp [slack, kraft]
  norm_num

theorem three_word_lower_bound (b : ℕ) (hb : 2 ≤ b) (P : Fin 3 → ℕ)
    (hP : ∀ i, 0 < P i) (hK : kraft b 3 P < 1) :
    (if b = 2 then (1 / 24 : ℚ) else (1 - 2 / (b : ℚ)) ^ 2) ≤ slack b 3 P * rho b 3 P ∧
      (slack b 3 P * rho b 3 P = (if b = 2 then (1 / 24 : ℚ) else (1 - 2 / (b : ℚ)) ^ 2) ↔
        b = 4 ∧ P = fun _ => 1) := by
  obtain ⟨l', hperm, hd⟩ := exists_desc (List.ofFn P)
  have hlen : l'.length = 3 := by rw [← hperm.length_eq, List.length_ofFn]
  have hp' : Pos l' := fun a ha => (pos_ofFn_iff P).mpr hP a (hperm.mem_iff.mpr ha)
  have hK' : K b l' < 1 := by rw [← K_perm hperm]; exact (K_lt_one_iff P).mpr hK
  have hf : ((slack b 3 P * rho b 3 P : ℚ) : ℝ) = (1 - K b l') * ρ b l' := by
    rw [Rat.cast_mul, ← fval_ofFn, K_perm hperm, ρ_perm hperm]
  have h111 : b = 4 → P = (fun _ => 1) →
      slack b 3 P * rho b 3 P = (if b = 2 then (1 / 24 : ℚ) else (1 - 2 / (b : ℚ)) ^ 2) := by
    rintro rfl rfl
    rw [f_four_111]
    norm_num
  have key : (if b = 2 then (1 / 24 : ℚ) else (1 - 2 / (b : ℚ)) ^ 2) <
      slack b 3 P * rho b 3 P ∨ (b = 4 ∧ P = fun _ => 1) := by
    rcases (show b = 2 ∨ 3 ≤ b by omega) with rfl | hb3
    · left
      simp only [↓reduceIte]
      have h := lower_two l' hlen hp' hd hK'
      rw [← hf] at h
      have h' : ((1 / 24 : ℚ) : ℝ) < ((slack 2 3 P * rho 2 3 P : ℚ) : ℝ) := by
        simpa only [Rat.cast_div, Rat.cast_one, Rat.cast_ofNat] using h
      exact_mod_cast h'
    · obtain ⟨c, y, a, rfl⟩ := List.length_eq_three.mp hlen
      rcases lower_three hb3 hp' hd hK' with h | ⟨h4, he⟩
      · left
        have hbne : b ≠ 2 := by omega
        simp only [hbne, ↓reduceIte]
        rw [← hf] at h
        have h' : (((1 - 2 / (b : ℚ)) ^ 2 : ℚ) : ℝ) <
            ((slack b 3 P * rho b 3 P : ℚ) : ℝ) := by
          simpa only [Rat.cast_pow, Rat.cast_sub, Rat.cast_one, Rat.cast_div,
            Rat.cast_ofNat, Rat.cast_natCast] using h
        exact_mod_cast h'
      · right
        refine ⟨h4, funext fun i => ?_⟩
        have hi : P i ∈ [c, y, a] := hperm.subset (List.mem_ofFn.mpr ⟨i, rfl⟩)
        rw [he] at hi
        simpa using hi
  rcases key with h | h
  · refine ⟨h.le, ⟨fun he => absurd he.symm h.ne, fun hr => ?_⟩⟩
    exact absurd (h111 hr.1 hr.2).symm h.ne
  · have he := h111 h.1 h.2
    exact ⟨he.symm.le, ⟨fun _ => h, fun _ => he⟩⟩

end FourWordPrefixCodeProportionOnEveryFinite

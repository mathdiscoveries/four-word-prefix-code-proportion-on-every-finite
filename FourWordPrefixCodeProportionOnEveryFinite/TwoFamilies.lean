/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import FourWordPrefixCodeProportionOnEveryFinite.Main
public import FourWordPrefixCodeProportionOnEveryFinite.Density
public import FourWordPrefixCodeProportionOnEveryFinite.OneLetter

set_option autoImplicit false

/-! Section `sec:b4`: the two extremal families at four letters,
`![1, 1, 1, d]` and `![1, 1, c, d]`, both approaching `1 / 4` without
attaining it. -/

@[expose] public section

namespace FourWordPrefixCodeProportionOnEveryFinite

open Woryna Filter

theorem snoc_ones_three (d : ℕ) :
    Fin.snoc (α := fun _ => ℕ) (fun _ : Fin 3 => 1) d = ![1, 1, 1, d] := by
  funext i
  fin_cases i <;> rfl

theorem snoc_ones_two (c : ℕ) :
    Fin.snoc (α := fun _ => ℕ) (fun _ : Fin 2 => 1) c = ![1, 1, c] := by
  funext i
  fin_cases i <;> rfl

theorem snoc_11c (c d : ℕ) :
    Fin.snoc (α := fun _ => ℕ) (![1, 1, c] : Fin 3 → ℕ) d = ![1, 1, c, d] := by
  funext i
  fin_cases i <;> rfl

theorem kraft_four_11c_lt_one {c : ℕ} (hc : 2 ≤ c) :
    kraft 4 3 ![1, 1, c] < 1 := by
  rw [kraft, Fin.sum_univ_three]
  change ((4 : ℚ)⁻¹) ^ 1 + ((4 : ℚ)⁻¹) ^ 1 + ((4 : ℚ)⁻¹) ^ c < 1
  have hpc : ((4 : ℚ)⁻¹) ^ c ≤ ((4 : ℚ)⁻¹) ^ 2 :=
    pow_le_pow_of_le_one (by norm_num) (by norm_num) hc
  norm_num at hpc ⊢
  linarith

theorem kraft_four_11cd_lt_one {c d : ℕ} (hc : 2 ≤ c) (hd : 1 ≤ d) :
    kraft 4 4 ![1, 1, c, d] < 1 := by
  rw [kraft, Fin.sum_univ_four]
  change ((4 : ℚ)⁻¹) ^ 1 + ((4 : ℚ)⁻¹) ^ 1 + ((4 : ℚ)⁻¹) ^ c + ((4 : ℚ)⁻¹) ^ d < 1
  have hpc : ((4 : ℚ)⁻¹) ^ c ≤ ((4 : ℚ)⁻¹) ^ 2 :=
    pow_le_pow_of_le_one (by norm_num) (by norm_num) hc
  have hpd : ((4 : ℚ)⁻¹) ^ d ≤ ((4 : ℚ)⁻¹) ^ 1 :=
    pow_le_pow_of_le_one (by norm_num) (by norm_num) hd
  norm_num at hpc hpd ⊢
  linarith

theorem rho_four_111d (d : ℕ) (hd : 1 ≤ d) :
    rho 4 4 ![1, 1, 1, d] = 1 / (4 * (1 - (3 / 4 : ℚ) ^ d)) := by
  have h1 := one_letter_words 4 3 d (by omega) (by omega) (by omega) hd
  have hud := h1.2.1
  have hpr := h1.2.2
  rw [snoc_ones_three] at hud hpr
  have hf4 : Nat.factorial 4 = 24 := rfl
  have hf1 : Nat.factorial (4 - 3) = 1 := rfl
  rw [hf4, hf1] at hud hpr
  have hud' : (udCount 4 4 ![1, 1, 1, d] : ℚ) = 24 * ((4 : ℚ) ^ d - (3 : ℚ) ^ d) := by
    rw [hud]; ring
  have hpr' : (prCount 4 4 ![1, 1, 1, d] : ℚ) = 6 * (4 : ℚ) ^ d := by
    rw [hpr]; ring
  have h34lt : (3 : ℚ) ^ d < (4 : ℚ) ^ d :=
    pow_lt_pow_left₀ (by norm_num : (3 : ℚ) < 4) (by norm_num) (by omega)
  have h4ne : (4 : ℚ) ^ d ≠ 0 := by positivity
  have hsub1 : (4 : ℚ) ^ d - (3 : ℚ) ^ d ≠ 0 := sub_ne_zero.mpr h34lt.ne'
  have hdivlt : (3 : ℚ) ^ d / (4 : ℚ) ^ d < 1 := (div_lt_one (by positivity)).mpr h34lt
  have hsub2 : 1 - (3 : ℚ) ^ d / (4 : ℚ) ^ d ≠ 0 := sub_ne_zero.mpr hdivlt.ne'
  rw [rho, hpr', hud', div_pow]
  field_simp [h4ne, hsub1, hsub2]
  ring

theorem rho_four_111d_strictAnti (d₁ d₂ : ℕ) (hd₁ : 1 ≤ d₁) (hlt : d₁ < d₂) :
    rho 4 4 ![1, 1, 1, d₂] < rho 4 4 ![1, 1, 1, d₁] := by
  rw [rho_four_111d d₂ (by omega), rho_four_111d d₁ hd₁]
  have hd2 : d₂ = d₁ + (d₂ - d₁) := by omega
  have hdiff_ne : d₂ - d₁ ≠ 0 := by omega
  have hk_lt : (3 / 4 : ℚ) ^ (d₂ - d₁) < 1 := by
    rw [div_pow, div_lt_one (by positivity)]
    exact pow_lt_pow_left₀ (by norm_num : (3 : ℚ) < 4) (by norm_num) hdiff_ne
  have hpow_pos : (0 : ℚ) < (3 / 4 : ℚ) ^ d₁ := by positivity
  have hpow : (3 / 4 : ℚ) ^ d₂ < (3 / 4 : ℚ) ^ d₁ := by
    rw [hd2, pow_add]
    nlinarith
  have hd1_lt : (3 / 4 : ℚ) ^ d₁ < 1 := by
    rw [div_pow, div_lt_one (by positivity)]
    exact pow_lt_pow_left₀ (by norm_num : (3 : ℚ) < 4) (by norm_num) (by omega)
  have hpos1 : (0 : ℚ) < 4 * (1 - (3 / 4 : ℚ) ^ d₁) := by linarith
  have hpos2 : (0 : ℚ) < 4 * (1 - (3 / 4 : ℚ) ^ d₂) := by linarith
  rw [div_lt_div_iff₀ hpos2 hpos1]
  linarith

theorem tendsto_rho_four_111d :
    Filter.Tendsto (fun d : ℕ => ((rho 4 4 ![1, 1, 1, d] : ℚ) : ℝ)) Filter.atTop
      (nhds (1 / 4 : ℝ)) := by
  have hpow : Filter.Tendsto (fun d : ℕ => (3 / 4 : ℝ) ^ d) Filter.atTop (nhds 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  have hsub : Filter.Tendsto (fun d : ℕ => (1 : ℝ) - (3 / 4 : ℝ) ^ d) Filter.atTop
      (nhds (1 - 0)) := tendsto_const_nhds.sub hpow
  have hmul : Filter.Tendsto (fun d : ℕ => (4 : ℝ) * (1 - (3 / 4 : ℝ) ^ d)) Filter.atTop
      (nhds (4 * (1 - 0))) := tendsto_const_nhds.mul hsub
  have hdiv : Filter.Tendsto (fun d : ℕ => (1 : ℝ) / (4 * (1 - (3 / 4 : ℝ) ^ d))) Filter.atTop
      (nhds (1 / (4 * (1 - 0)))) := tendsto_const_nhds.div hmul (by norm_num)
  rw [show (1 : ℝ) / (4 * (1 - 0)) = 1 / 4 by norm_num] at hdiv
  refine hdiv.congr' ?_
  filter_upwards [Filter.eventually_ge_atTop 1] with d hd
  rw [rho_four_111d d hd]
  push_cast
  rfl

theorem f_four_11c_gt (c : ℕ) (hc : 2 ≤ c) :
    (1 / 4 : ℚ) < slack 4 3 ![1, 1, c] * rho 4 3 ![1, 1, c] := by
  have hpos : ∀ i : Fin 3, 0 < (![1, 1, c] : Fin 3 → ℕ) i := fun i => by
    fin_cases i <;> dsimp <;> omega
  obtain ⟨hle, heq⟩ := three_word_lower_bound 4 (by omega) ![1, 1, c] hpos
    (kraft_four_11c_lt_one hc)
  have hval : (if (4 : ℕ) = 2 then (1 / 24 : ℚ) else (1 - 2 / ((4 : ℕ) : ℚ)) ^ 2) = 1 / 4 := by
    norm_num
  rw [hval] at hle heq
  refine lt_of_le_of_ne hle fun h => ?_
  have h1 := (heq.mp h.symm).2
  have h2 := congrFun h1 2
  change c = 1 at h2
  omega

theorem f_four_11c_eq (c : ℕ) (hc : 1 ≤ c) :
    slack 4 3 ![1, 1, c] * rho 4 3 ![1, 1, c] =
      (1 / 2 - (1 / 4 : ℚ) ^ c) / (2 * (1 - (1 / 2 : ℚ) ^ c)) := by
  have h1 := one_letter_words 4 2 c (by omega) (by omega) (by omega) hc
  have hud := h1.2.1
  have hpr := h1.2.2
  rw [snoc_ones_two] at hud hpr
  have hf4 : Nat.factorial 4 = 24 := rfl
  have hf2 : Nat.factorial (4 - 2) = 2 := rfl
  rw [hf4, hf2] at hud hpr
  have hud' : (udCount 4 3 ![1, 1, c] : ℚ) = 12 * ((4 : ℚ) ^ c - (2 : ℚ) ^ c) := by
    rw [hud]; ring
  have hpr' : (prCount 4 3 ![1, 1, c] : ℚ) = 6 * (4 : ℚ) ^ c := by
    rw [hpr]; ring
  have hslack : slack 4 3 ![1, 1, c] = 1 / 2 - (1 / 4 : ℚ) ^ c := by
    rw [slack, kraft, Fin.sum_univ_three]
    change 1 - (((4 : ℚ)⁻¹) ^ 1 + ((4 : ℚ)⁻¹) ^ 1 + ((4 : ℚ)⁻¹) ^ c) = 1 / 2 - (1 / 4 : ℚ) ^ c
    rw [one_div]
    ring
  have h24lt : (2 : ℚ) ^ c < (4 : ℚ) ^ c :=
    pow_lt_pow_left₀ (by norm_num : (2 : ℚ) < 4) (by norm_num) (by omega)
  have hsub1 : (4 : ℚ) ^ c - (2 : ℚ) ^ c ≠ 0 := sub_ne_zero.mpr h24lt.ne'
  have h12lt : (1 : ℚ) ^ c < (2 : ℚ) ^ c :=
    pow_lt_pow_left₀ (by norm_num : (1 : ℚ) < 2) (by norm_num) (by omega)
  rw [one_pow] at h12lt
  have h2ne : (2 : ℚ) ^ c ≠ 0 := by positivity
  have hdivlt : (1 : ℚ) / (2 : ℚ) ^ c < 1 := (div_lt_one (by positivity)).mpr h12lt
  have hsub2 : 1 - (1 : ℚ) / (2 : ℚ) ^ c ≠ 0 := sub_ne_zero.mpr hdivlt.ne'
  have h4eq : (4 : ℚ) ^ c = (2 : ℚ) ^ c * (2 : ℚ) ^ c := by
    rw [← mul_pow]; norm_num
  have hhalf : (1 / 2 : ℚ) ^ c = 1 / (2 : ℚ) ^ c := by rw [one_div_pow]
  rw [hslack, rho, hpr', hud', hhalf]
  set A : ℚ := 1 / 2 - (1 / 4 : ℚ) ^ c
  rw [h4eq] at hsub1 ⊢
  field_simp [h2ne, hsub1, hsub2]
  ring

theorem tendsto_f_four_11c :
    Filter.Tendsto (fun c : ℕ => ((slack 4 3 ![1, 1, c] * rho 4 3 ![1, 1, c] : ℚ) : ℝ))
      Filter.atTop (nhds (1 / 4 : ℝ)) := by
  have h14 : Filter.Tendsto (fun c : ℕ => (1 / 4 : ℝ) ^ c) Filter.atTop (nhds 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  have h12 : Filter.Tendsto (fun c : ℕ => (1 / 2 : ℝ) ^ c) Filter.atTop (nhds 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  have hnum : Filter.Tendsto (fun c : ℕ => (1 / 2 : ℝ) - (1 / 4 : ℝ) ^ c) Filter.atTop
      (nhds (1 / 2 - 0)) := tendsto_const_nhds.sub h14
  have hden : Filter.Tendsto (fun c : ℕ => (2 : ℝ) * (1 - (1 / 2 : ℝ) ^ c)) Filter.atTop
      (nhds (2 * (1 - 0))) := tendsto_const_nhds.mul (tendsto_const_nhds.sub h12)
  have hdiv : Filter.Tendsto
      (fun c : ℕ => ((1 / 2 : ℝ) - (1 / 4 : ℝ) ^ c) / (2 * (1 - (1 / 2 : ℝ) ^ c)))
      Filter.atTop (nhds ((1 / 2 - 0) / (2 * (1 - 0)))) :=
    hnum.div hden (by norm_num)
  rw [show ((1 / 2 : ℝ) - 0) / (2 * (1 - 0)) = 1 / 4 by norm_num] at hdiv
  refine hdiv.congr' ?_
  filter_upwards [Filter.eventually_ge_atTop 1] with c hc
  rw [f_four_11c_eq c hc]
  push_cast
  rfl

theorem tendsto_rho_four_11cd (c : ℕ) (hc : 2 ≤ c) :
    Filter.Tendsto (fun d : ℕ => ((rho 4 4 ![1, 1, c, d] : ℚ) : ℝ)) Filter.atTop
      (nhds ((slack 4 3 ![1, 1, c] * rho 4 3 ![1, 1, c] : ℚ) : ℝ)) := by
  let P : Fin 3 → ℕ := ![1, 1, c]
  have hpos : ∀ i : Fin 3, 0 < P i := fun i => by fin_cases i <;> dsimp [P] <;> omega
  have hl : Pos (List.ofFn P) := (pos_ofFn_iff P).mpr hpos
  have hK : K 4 (List.ofFn P) < 1 := (K_lt_one_iff P).mpr (kraft_four_11c_lt_one hc)
  have hfun : (fun d : ℕ => ((rho 4 4 ![1, 1, c, d] : ℚ) : ℝ)) =
      fun d : ℕ => ρ 4 (d :: List.ofFn P) := by
    funext d
    rw [← snoc_11c c d, rho_snoc_cast P d]
  have hlim : ((slack 4 3 P * rho 4 3 P : ℚ) : ℝ) =
      (1 - K 4 (List.ofFn P)) * ρ 4 (List.ofFn P) := by
    rw [Rat.cast_mul, ← fval_ofFn]
  set L : ℝ := (1 - K 4 (List.ofFn P)) * ρ 4 (List.ofFn P) with hLdef
  have hLpos : 0 < L := by
    have h1 : 0 < 1 - K 4 (List.ofFn P) := by linarith
    have h2 : 0 < ρ 4 (List.ofFn P) := ρ_pos (by omega) hl hK.le
    rw [hLdef]
    exact mul_pos h1 h2
  rw [hfun, hlim]
  refine tendsto_order.2 ⟨fun a ha => ?_, fun a ha => ?_⟩
  · filter_upwards [eventually_K_cons_lt' (b := 4) (by omega) hK,
      Filter.eventually_ge_atTop c] with d hdK hdc
    have hmax : ∀ x ∈ List.ofFn P, x ≤ d := by
      intro x hx
      obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hx
      fin_cases i <;> dsimp [P] <;> omega
    have hge := ρ_cons_ge (b := 4) (by omega) hl (by omega : 0 < d) hmax hdK.le
    rw [mul_comm] at hge
    linarith
  · have ha0 : 0 < a := hLpos.trans ha
    set ε : ℝ := (a - L) / (2 * a) with hεdef
    have hε0 : 0 < ε := div_pos (by linarith) (by linarith)
    have hε1 : ε < 1 := by
      rw [hεdef, div_lt_one (by linarith)]
      linarith
    have h1ε : 0 < 1 - ε := by linarith
    have hstrict : L / (1 - ε) < a := by
      rw [div_lt_iff₀ h1ε]
      have hmul : a * (1 - ε) = (a + L) / 2 := by
        rw [hεdef]
        field_simp
        ring
      linarith
    filter_upwards [eventually_ρ_cons_le (b := 4) (by omega) hl hK hε0 hε1] with d hd
    rw [mul_comm (ρ 4 (List.ofFn P))] at hd
    exact lt_of_le_of_lt hd hstrict

theorem two_families_at_four :
    (∀ d : ℕ, 1 ≤ d → rho 4 4 ![1, 1, 1, d] = 1 / (4 * (1 - (3 / 4 : ℚ) ^ d))) ∧
    (∀ d₁ d₂ : ℕ, 1 ≤ d₁ → d₁ < d₂ → rho 4 4 ![1, 1, 1, d₂] < rho 4 4 ![1, 1, 1, d₁]) ∧
    Filter.Tendsto (fun d : ℕ => ((rho 4 4 ![1, 1, 1, d] : ℚ) : ℝ)) Filter.atTop
      (nhds (1 / 4 : ℝ)) ∧
    (∀ c : ℕ, 2 ≤ c → (1 / 4 : ℚ) < slack 4 3 ![1, 1, c] * rho 4 3 ![1, 1, c]) ∧
    Filter.Tendsto (fun c : ℕ => ((slack 4 3 ![1, 1, c] * rho 4 3 ![1, 1, c] : ℚ) : ℝ))
      Filter.atTop (nhds (1 / 4 : ℝ)) ∧
    (∀ c : ℕ, 2 ≤ c → Filter.Tendsto (fun d : ℕ => ((rho 4 4 ![1, 1, c, d] : ℚ) : ℝ))
      Filter.atTop (nhds ((slack 4 3 ![1, 1, c] * rho 4 3 ![1, 1, c] : ℚ) : ℝ))) ∧
    ((∀ d : ℕ, 1 ≤ d → (1 / 4 : ℚ) < rho 4 4 ![1, 1, 1, d]) ∧
      (∀ c d : ℕ, 2 ≤ c → 1 ≤ d → (1 / 4 : ℚ) < rho 4 4 ![1, 1, c, d])) := by
  refine ⟨rho_four_111d, rho_four_111d_strictAnti, tendsto_rho_four_111d, f_four_11c_gt,
    tendsto_f_four_11c, tendsto_rho_four_11cd, fun d hd => ?_, fun c d hc hd => ?_⟩
  · rw [rho_four_111d d hd]
    have h34lt : (3 : ℚ) ^ d < (4 : ℚ) ^ d :=
      pow_lt_pow_left₀ (by norm_num : (3 : ℚ) < 4) (by norm_num) (by omega)
    have hdivlt : (3 / 4 : ℚ) ^ d < 1 := by
      rw [div_pow, div_lt_one (by positivity)]
      exact h34lt
    have hpow_pos : (0 : ℚ) < (3 / 4 : ℚ) ^ d := by positivity
    have hpos : (0 : ℚ) < 4 * (1 - (3 / 4 : ℚ) ^ d) := by linarith
    rw [div_lt_div_iff₀ (by norm_num : (0 : ℚ) < 4) hpos]
    linarith
  · have hpos : ∀ i : Fin 4, 0 < (![1, 1, c, d] : Fin 4 → ℕ) i := fun i => by
      fin_cases i <;> dsimp <;> omega
    have hadm : Admissible 4 4 ![1, 1, c, d] :=
      (admissible_iff (b := 4) (by omega) ![1, 1, c, d]).mpr
        ⟨(pos_ofFn_iff ![1, 1, c, d]).mpr hpos,
          ((K_lt_one_iff ![1, 1, c, d]).mpr (kraft_four_11cd_lt_one hc hd)).le⟩
    have hlt := xi_four_lt_rho 4 (by omega) ![1, 1, c, d] hadm
    rw [xi_four 4 (by omega)] at hlt
    have h14 : ((1 / 4 : ℚ) : ℝ) < ((rho 4 4 ![1, 1, c, d] : ℚ) : ℝ) := by
      norm_num at hlt ⊢
      exact hlt
    exact_mod_cast h14

end FourWordPrefixCodeProportionOnEveryFinite

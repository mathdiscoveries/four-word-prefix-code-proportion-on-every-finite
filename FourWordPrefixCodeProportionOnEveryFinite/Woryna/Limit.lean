/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import FourWordPrefixCodeProportionOnEveryFinite.Woryna.Count

set_option autoImplicit false

/-! The limit in Corollary 2.1 says that almost every long word extends a fixed
finite uniquely decodable tuple `c` of nonempty words over a finite alphabet of
size at least two when the Kraft sum is below one. -/

@[expose] public section

namespace FourWordPrefixCodeProportionOnEveryFinite.Woryna

open Filter Topology

variable {α ι : Type*} [Fintype α] [DecidableEq α] [Fintype ι] [DecidableEq ι]

theorem exists_growth_rate (L : ι → ℕ) {b : ℝ} (hb : 1 < b)
    (hK : ∑ i, (b ^ L i)⁻¹ < 1) :
    ∃ β : ℝ, 1 ≤ β ∧ β < b ∧ ∑ i, (β ^ L i)⁻¹ ≤ 1 := by
  have hcont : ContinuousAt (fun x : ℝ => ∑ i, (x ^ L i)⁻¹) b := by
    refine tendsto_finset_sum _ fun i _ => ?_
    exact ((continuous_pow (L i)).continuousAt).inv₀
      (pow_ne_zero _ (by linarith))
  have h1 : ∀ᶠ x in 𝓝[<] b, ∑ i, (x ^ L i)⁻¹ < 1 :=
    (hcont.eventually_lt continuousAt_const hK).filter_mono nhdsWithin_le_nhds
  have h2 : ∀ᶠ x in 𝓝[<] b, x ∈ Set.Ioo 1 b := Ioo_mem_nhdsLT hb
  obtain ⟨β, hβ, hβ'⟩ := (h1.and h2).exists
  exact ⟨β, hβ'.1.le, hβ'.2, hβ.le⟩

/-- **Corollary 2.1, word form.** -/
theorem eventually_extends (hα : 2 ≤ Fintype.card α) {c : ι → List α}
    (hc : Function.Injective (cat c)) (h0 : ∀ i, 0 < (c i).length)
    (hK : ∑ i, ((Fintype.card α : ℝ) ^ (c i).length)⁻¹ < 1)
    [DecidablePred fun w => ¬ Function.Injective (cat (ext c w))]
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ N in atTop, (((words α N).filter
      fun w => ¬ Function.Injective (cat (ext c w))).card : ℝ) ≤
        ε * (Fintype.card α : ℝ) ^ N := by
  set b : ℝ := (Fintype.card α : ℝ) with hbdef
  have hb2 : (2 : ℝ) ≤ b := by rw [hbdef]; exact_mod_cast hα
  have hb0 : 0 < b := by linarith
  obtain ⟨β, hβ1, hβb, hβS⟩ :=
    exists_growth_rate (fun i => (c i).length) (by linarith) hK
  set R : ℕ := ∑ i, (c i).length with hR
  have hRi : ∀ i, (c i).length ≤ R := fun i =>
    Finset.single_le_sum (f := fun i => (c i).length)
      (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
  set M : ℝ := (R + 1) * (2 * R + 1) * β ^ (2 * R) with hM
  have hM0 : 0 ≤ M := by rw [hM]; positivity
  have hq0 : 0 ≤ β / b := by positivity
  have hq1 : β / b < 1 := by rw [div_lt_one hb0]; exact hβb
  have hlim : Tendsto (fun k : ℕ => (2 * M) * ((k : ℝ) * (β / b) ^ k) +
      (3 * M) * (β / b) ^ k + 2 * (1 / b) ^ k) atTop (𝓝 0) := by
    have t1 := (tendsto_self_mul_const_pow_of_lt_one hq0 hq1).const_mul (2 * M)
    have t2 := (tendsto_pow_atTop_nhds_zero_of_lt_one hq0 hq1).const_mul (3 * M)
    have t3 := (tendsto_pow_atTop_nhds_zero_of_lt_one (r := 1 / b)
      (by positivity) (by rw [div_lt_one hb0]; linarith)).const_mul 2
    simpa using (t1.add t2).add t3
  have hdiv : Tendsto (fun N : ℕ => N / 3) atTop atTop :=
    Nat.tendsto_div_const_atTop (by norm_num)
  have hev := (hlim.comp hdiv).eventually (gt_mem_nhds hε)
  filter_upwards [hev, eventually_ge_atTop 3] with N hN hN3
  set k := N / 3 with hk
  have hk1 : 1 ≤ k := by omega
  have hkN : k ≤ N := by omega
  have hcount := card_not_extending_le hα hc h0 hRi hk1
    (by omega : 3 * k ≤ N + 2) _ rfl
  have hF : ((((factors c R k).filter (·.length = k)).card : ℕ) : ℝ) ≤
      M * β ^ k :=
    le_trans (Nat.cast_le.mpr (Finset.card_filter_le _ _))
      (card_factors_le h0 hβ1 hβS)
  have hNk : ((N - k + 1 : ℕ) : ℝ) ≤ 2 * k + 3 := by
    have : N - k + 1 ≤ 2 * k + 3 := by omega
    exact_mod_cast this
  have hpow : b ^ N = b ^ k * b ^ (N - k) := by
    rw [← pow_add]; congr 1; omega
  calc (((words α N).filter
        fun w => ¬ Function.Injective (cat (ext c w))).card : ℝ)
      ≤ ((N - k + 1 : ℕ) : ℝ) *
          ((((factors c R k).filter (·.length = k)).card : ℕ) : ℝ) *
          b ^ (N - k) + 2 * b ^ (N - k) := by
        rw [hbdef]; exact_mod_cast hcount
    _ ≤ (2 * k + 3) * (M * β ^ k) * b ^ (N - k) + 2 * b ^ (N - k) := by
        gcongr
    _ = ((2 * M) * ((k : ℝ) * (β / b) ^ k) + (3 * M) * (β / b) ^ k +
          2 * (1 / b) ^ k) * b ^ N := by
        rw [hpow, div_pow, div_pow, one_pow]
        have : b ^ k ≠ 0 := by positivity
        field_simp
    _ ≤ ε * b ^ N := by
        have := hN.le
        simp only [Function.comp] at this
        gcongr

end FourWordPrefixCodeProportionOnEveryFinite.Woryna

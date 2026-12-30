/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import FourWordPrefixCodeProportionOnEveryFinite.Reduction
public import Mathlib.Tactic.LinearCombination

set_option autoImplicit false

/-! Theorem A: the four-word infimum for every alphabet, and non-attainment.

Lower bounds are for `(1 - K) ρ` on three-word profiles, split into six
cases, with the chain of Lemma 1 steps in place of the closed form
of `ρ(a, b)`. The profile `(1,1,c)` uses the count of index sequences
(`cN ≥ 2^c`), binary `(1,2,c)` uses `cN ≥ 5` for `c ≥ 4` and the exact count
`|UD_2(1,2,3)| = 20`. Upper bounds are the two-step bound `xi_add_le'` (from Theorem B) at the
profiles `(1,1)` and, for two letters, `(1,2)`. -/

@[expose] public section

namespace FourWordPrefixCodeProportionOnEveryFinite

open Woryna

variable {b : ℕ}

/-! ### Facts shared with the Woryna package (its `TheoremA` and `TheoremB`) -/

theorem K_ones' (b j : ℕ) : K b (List.replicate j 1) = j / b := by
  rw [K_replicate, pow_one, div_eq_mul_inv]

/-- Uniquely decodable words of one common length are prefix-free. -/
theorem udN_le_prN_const' {ι : Type*} [Fintype ι] (L : ι → ℕ) (a : ℕ)
    (hL : ∀ i, L i = a) : udN b L ≤ prN b L := by
  refine Nat.card_le_card_of_injective (fun c => ⟨c.1, fun i j hij => ?_⟩) ?_
  · have hlen : (c.1.val i).length = (c.1.val j).length := by
      rw [(c.1 i).property, (c.1 j).property, hL, hL]
    have heq : c.1.val i = c.1.val j := hij.eq_of_length hlen
    have := c.2 (a₁ := [i]) (a₂ := [j]) (by simpa [cat] using heq)
    simpa using this
  · intro c c' h
    exact Subtype.ext (congrArg (fun x => x.val) h)

theorem one_le_ρ_ones' (hb : 2 ≤ b) {j : ℕ} (hj : j < b) :
    1 ≤ ρ b (List.replicate j 1) := by
  have hb0 : (0 : ℝ) < b := by exact_mod_cast (by omega : 0 < b)
  have hjb : ((j : ℕ) : ℝ) < b := by exact_mod_cast hj
  have hK : K b (List.replicate j 1) ≤ 1 := by
    rw [K_ones', div_le_one hb0]; exact hjb.le
  rw [ρ, one_le_div (ud_pos hb (pos_replicate' j 1 one_pos) hK), ud, pr]
  exact_mod_cast udN_le_prN_const' _ 1 fun i =>
    List.eq_of_mem_replicate (List.get_mem _ i)

theorem pow_le_cN_ones' (j N : ℕ) : j ^ N ≤ cN (List.replicate j 1) N := by
  have hp := pos_replicate' j 1 one_pos
  have hone : ∀ i, (List.replicate j 1).get i = 1 := fun i =>
    List.eq_of_mem_replicate (List.get_mem _ i)
  have hsub : words (Fin (List.replicate j 1).length) N ⊆
      comps (List.replicate j 1).get N N := by
    intro s hs
    rw [mem_words] at hs
    rw [mem_comps hp.get N N le_rfl]
    have : s.map (List.replicate j 1).get = s.map fun _ => 1 :=
      List.map_congr_left fun i _ => hone i
    rw [this]; simp [hs]
  have := Finset.card_le_card hsub
  rw [card_words, Fintype.card_fin] at this
  calc j ^ N = (List.replicate j 1).length ^ N := by rw [List.length_replicate]
    _ ≤ _ := this

theorem cN_mono' {l : List ℕ} (hp : Pos l) (h1 : 1 ∈ l) (n : ℕ) :
    cN l n ≤ cN l (n + 1) := by
  obtain ⟨i, hi⟩ := List.mem_iff_get.mp h1
  rw [cN, cN]
  refine Finset.card_le_card_of_injOn (List.cons i) ?_ ?_
  · intro s hs
    rw [Finset.mem_coe, mem_comps hp.get _ _ le_rfl] at hs ⊢
    simp only [List.map_cons, List.sum_cons, hi, hs]
    omega
  · intro s _ t _ h
    exact (List.cons.inj h).2

theorem cN_le_of_le' {l : List ℕ} (hp : Pos l) (h1 : 1 ∈ l) {m n : ℕ} (h : m ≤ n) :
    cN l m ≤ cN l n :=
  monotone_nat_of_le_succ (fun k => cN_mono' hp h1 k) h

theorem c_1_2' : cN [1] 2 = 1 := by decide +kernel

theorem c_21_4' : cN [2, 1] 4 = 5 := by decide +kernel

/-! ### Kraft sums and the binary counts -/

theorem K_three (b c y a : ℕ) :
    K b [c, y, a] = ((b : ℝ)⁻¹) ^ a + ((b : ℝ)⁻¹) ^ y + ((b : ℝ)⁻¹) ^ c := by
  simp only [K_cons, K_nil, inv_pow]; ring

theorem K_two (b y a : ℕ) :
    K b [y, a] = ((b : ℝ)⁻¹) ^ a + ((b : ℝ)⁻¹) ^ y := by
  simp only [K_cons, K_nil, inv_pow]; ring

theorem K_one (b a : ℕ) : K b [a] = ((b : ℝ)⁻¹) ^ a := by
  simp only [K_cons, K_nil, inv_pow]; ring

theorem pos_one : Pos [1] := by intro a ha; simp at ha; omega

theorem pos_21 : Pos [2, 1] := by intro a ha; simp at ha; omega

theorem ud_one_le : ud 2 [1] ≤ 2 := by
  have h := ud_cons_le' (b := 2) (N := 1) (l := []) (by intro a ha; simp at ha)
  rw [ud_nil] at h; norm_num at h; exact h

theorem ud_21_le : ud 2 [2, 1] ≤ 6 := by
  have h := ud_cons_le (b := 2) (N := 2) pos_one
  rw [c_1_2'] at h; have := ud_one_le; norm_num at h; linarith

/-- The six uniquely decodable binary pairs of lengths `(2, 1)`, each with a
closed set of dangling suffixes. -/
def good21 : List (List (List (Fin 2)) × List (List (Fin 2))) :=
  [([[0, 1], [0]], [[1]]),
   ([[1, 0], [0]], []),
   ([[1, 1], [0]], []),
   ([[0, 0], [1]], []),
   ([[0, 1], [1]], []),
   ([[1, 0], [1]], [[0]])]

theorem le_ud_21 : 6 ≤ ud 2 [2, 1] := by
  have h := length_le_ud [2, 1] good21 (by decide +kernel) (by decide +kernel)
  have h6 : (good21.length : ℝ) = 6 := by norm_num [good21]
  rwa [h6] at h

theorem pr_21 : pr 2 [2, 1] = 4 := by
  (repeat rw [pr_cons (by norm_num) (by intro a ha; simp at ha <;> omega)]) <;>
    (simp only [pr_nil, K_cons, K_nil]; norm_num)

theorem pr_321 : pr 2 [3, 2, 1] = 8 := by
  (repeat rw [pr_cons (by norm_num) (by intro a ha; simp at ha <;> omega)]) <;>
    (simp only [pr_nil, K_cons, K_nil]; norm_num)

theorem ρ_21 : ρ 2 [2, 1] = 2 / 3 := by
  rw [ρ, pr_21, le_antisymm ud_21_le le_ud_21]; norm_num

theorem ρ_321 : ρ 2 [3, 2, 1] = 2 / 5 := by
  rw [ρ, pr_321, ud_321]; norm_num

theorem K_21 : K 2 [2, 1] = 3 / 4 := by
  simp only [K_cons, K_nil]; norm_num

theorem K_321 : K 2 [3, 2, 1] = 7 / 8 := by
  simp only [K_cons, K_nil]; norm_num

/-! ### The chain of Lemma 1 steps on three words -/

theorem one_le_ρ_single (hb : 2 ≤ b) {a : ℕ} (ha : 0 < a) (hK : K b [a] ≤ 1) :
    1 ≤ ρ b [a] := by
  have h := ρ_cons_ge hb (l := []) (N := a) (fun x hx => by simp at hx) ha
    (by simp) hK
  have h0 : ρ b [] = 1 := by rw [ρ, pr_nil, ud_nil, div_one]
  rw [h0, K_nil] at h
  linarith

theorem chain_three (hb : 2 ≤ b) {c y a : ℕ} (hp : Pos [c, y, a])
    (hd : Desc [c, y, a]) (hK : K b [c, y, a] < 1) :
    (1 - K b [c, y, a]) * ((1 - K b [y, a]) * (1 - K b [a])) ≤
      (1 - K b [c, y, a]) * ρ b [c, y, a] := by
  have hd1 := List.pairwise_cons.mp hd
  have hd2 := List.pairwise_cons.mp hd1.2
  have hK2 := K_lt_one_of_cons hb hK.le
  have hK1 := K_lt_one_of_cons hb hK2.le
  have hpa : Pos [a] := pos_tail (pos_tail hp)
  have hpy : Pos [y, a] := pos_tail hp
  have h1 := one_le_ρ_single hb (hpa a (by simp)) hK1.le
  have h2 := ρ_cons_ge hb hpa (hpy y (by simp)) (fun x hx => hd2.1 x hx) hK2.le
  have h3 := ρ_cons_ge hb hpy (hp c (by simp)) (fun x hx => hd1.1 x hx) hK.le
  have e1 : 0 ≤ 1 - K b [a] := by linarith
  have e2 : 0 ≤ 1 - K b [y, a] := by linarith
  have e3 : 0 ≤ 1 - K b [c, y, a] := by linarith
  have h4 : 1 - K b [a] ≤ ρ b [y, a] := by
    nlinarith [mul_le_mul_of_nonneg_right h1 e1]
  have h5 : (1 - K b [y, a]) * (1 - K b [a]) ≤ ρ b [c, y, a] := by
    nlinarith [mul_le_mul_of_nonneg_right h4 e2]
  exact mul_le_mul_of_nonneg_left h5 e3

/-- The same chain from bounds on the three slacks. -/
theorem chain_bound (hb : 2 ≤ b) {c y a : ℕ} (hp : Pos [c, y, a])
    (hd : Desc [c, y, a]) (hK : K b [c, y, a] < 1) {x z w : ℝ}
    (hx0 : 0 ≤ x) (hz0 : 0 ≤ z) (hw0 : 0 ≤ w)
    (hx : x ≤ 1 - K b [c, y, a]) (hz : z ≤ 1 - K b [y, a]) (hw : w ≤ 1 - K b [a]) :
    x * (z * w) ≤ (1 - K b [c, y, a]) * ρ b [c, y, a] := by
  refine le_trans ?_ (chain_three hb hp hd hK)
  exact mul_le_mul hx (mul_le_mul hz hw hw0 (hz0.trans hz)) (mul_nonneg hz0 hw0)
    (hx0.trans hx)

/-! ### Three-word profiles over at least three letters -/

theorem nat_key {b c : ℕ} (hb : 3 ≤ b) (hc : 1 ≤ c) (h4 : ¬ (b = 4 ∧ c = 1))
    (h3 : ¬ (b = 3 ∧ c = 1)) : b + 2 * 2 ^ c < 2 ^ c * b := by
  rcases Nat.lt_or_ge c 2 with hc2 | hc2
  · have hc1 : c = 1 := by omega
    subst hc1
    rw [pow_one]
    omega
  · have h4' : 4 ≤ 2 ^ c := by
      calc 4 = 2 ^ 2 := by norm_num
        _ ≤ 2 ^ c := Nat.pow_le_pow_right (by norm_num) hc2
    nlinarith

/-- The profile `(1,1,c)`. -/
theorem lower_11 (hb : 3 ≤ b) {c : ℕ} (hp : Pos [c, 1, 1])
    (hK : K b [c, 1, 1] < 1) :
    (1 - 2 / (b : ℝ)) ^ 2 < (1 - K b [c, 1, 1]) * ρ b [c, 1, 1] ∨
      (b = 4 ∧ c = 1) := by
  have hb2 : 2 ≤ b := by omega
  have hb0 : (0 : ℝ) < b := by exact_mod_cast (by omega : 0 < b)
  have hB : (3 : ℝ) ≤ b := by exact_mod_cast hb
  have hc0 : 0 < c := hp c (by simp)
  have hp11 : Pos [1, 1] := pos_tail hp
  obtain ⟨t, ht⟩ : ∃ t : ℝ, t = (b : ℝ)⁻¹ := ⟨_, rfl⟩
  have ht0 : 0 < t := by rw [ht]; exact inv_pos.mpr hb0
  have htb : t * b = 1 := by rw [ht]; exact inv_mul_cancel₀ hb0.ne'
  have hK3 : K b [c, 1, 1] = 2 * t + t ^ c := by rw [K_three, ← ht]; ring
  have hK2 : K b [1, 1] = 2 * t := by rw [K_two, ← ht]; ring
  have e11 : List.replicate 2 1 = [1, 1] := rfl
  have h11 : 1 ≤ ρ b [1, 1] := by
    have h := one_le_ρ_ones' hb2 (j := 2) (by omega)
    rwa [e11] at h
  have hcN : (2 : ℝ) ^ c ≤ cN [1, 1] c := by
    have h := pow_le_cN_ones' 2 c
    rw [e11] at h
    exact_mod_cast h
  by_cases hex : b = 4 ∧ c = 1
  · exact Or.inr hex
  left
  have h3 : ¬ (b = 3 ∧ c = 1) := by
    rintro ⟨rfl, rfl⟩
    rw [hK3] at hK
    push_cast at htb
    rw [pow_one] at hK
    linarith
  have hnat := nat_key hb hc0 hex h3
  have hnatR : (b : ℝ) + 2 * 2 ^ c < 2 ^ c * b := by exact_mod_cast hnat
  obtain ⟨hden, hρ⟩ := ρ_cons_ge' hb2 hp11 hc0
    (by intro x hx; simp at hx; omega) hK.le
  rw [hK2, ← inv_pow, ← ht] at hρ
  rw [← inv_pow, ← ht] at hden
  rw [hK3] at hK ⊢
  have h2b : 2 / (b : ℝ) = 2 * t := by rw [ht, div_eq_mul_inv]
  rw [h2b]
  obtain ⟨s, hs⟩ : ∃ s : ℝ, s = t ^ c := ⟨_, rfl⟩
  have hs0 : 0 < s := by rw [hs]; positivity
  obtain ⟨P, hP⟩ : ∃ P : ℝ, P = 1 - 2 * t := ⟨_, rfl⟩
  obtain ⟨R, hR⟩ : ∃ R : ℝ, R = ρ b [c, 1, 1] := ⟨_, rfl⟩
  obtain ⟨q, hq⟩ : ∃ q : ℝ, q = ((cN [1, 1] c : ℕ) : ℝ) := ⟨_, rfl⟩
  rw [← hs, ← hq] at hden
  rw [← hs, ← hq, ← hP, ← hR] at hρ
  rw [← hq] at hcN
  rw [← hs] at hK
  rw [← hs, ← hP, ← hR]
  have hR0 : 0 ≤ R := by rw [hR]; exact ρ_nonneg b _
  have hPs : 0 < P - s := by rw [hP]; linarith
  have hP0 : 0 < P := by linarith
  -- `2^c P > 1`
  have hX : 1 < (2 : ℝ) ^ c * P := by
    have e : ((2 : ℝ) ^ c * P - 1) * b = (2 : ℝ) ^ c * b - 2 * 2 ^ c - b := by
      rw [hP]; linear_combination (-2 * (2 : ℝ) ^ c) * htb
    have hpos : 0 < ((2 : ℝ) ^ c * P - 1) * b := by rw [e]; linarith
    by_contra hcon
    push Not at hcon
    nlinarith
  have h1 : P ≤ R * (1 - q * s) := by
    have h := (div_le_iff₀ hden).mp hρ
    nlinarith [mul_le_mul_of_nonneg_right h11 hP0.le]
  have hD : 1 - q * s ≤ 1 - 2 ^ c * s := by
    nlinarith [mul_le_mul_of_nonneg_right hcN hs0.le]
  have hD' : 0 < 1 - 2 ^ c * s := lt_of_lt_of_le hden hD
  have h2 : P ≤ R * (1 - 2 ^ c * s) :=
    h1.trans (mul_le_mul_of_nonneg_left hD hR0)
  have k1 : (P - s) * P ≤ (P - s) * (R * (1 - 2 ^ c * s)) :=
    mul_le_mul_of_nonneg_left h2 hPs.le
  have k2 : P * s < P * s * (2 ^ c * P) :=
    lt_mul_of_one_lt_right (mul_pos hP0 hs0) hX
  have k3 : P ^ 2 * (1 - 2 ^ c * s) < (P - s) * R * (1 - 2 ^ c * s) := by
    nlinarith [k1, k2]
  have k4 := lt_of_mul_lt_mul_right k3 hD'.le
  have e5 : 1 - (2 * t + s) = P - s := by rw [hP]; ring
  rw [e5]
  exact k4

/-- The lower bound for three words over at least three letters, with the only
profile where it is not strict. -/
theorem lower_three (hb : 3 ≤ b) {c y a : ℕ} (hp : Pos [c, y, a])
    (hd : Desc [c, y, a]) (hK : K b [c, y, a] < 1) :
    (1 - 2 / (b : ℝ)) ^ 2 < (1 - K b [c, y, a]) * ρ b [c, y, a] ∨
      (b = 4 ∧ [c, y, a] = [1, 1, 1]) := by
  have hb2 : 2 ≤ b := by omega
  have hb0 : (0 : ℝ) < b := by exact_mod_cast (by omega : 0 < b)
  have hB : (3 : ℝ) ≤ b := by exact_mod_cast hb
  have hd1 := List.pairwise_cons.mp hd
  have hd2 := List.pairwise_cons.mp hd1.2
  have hay : a ≤ y := hd2.1 a (by simp)
  have hyc : y ≤ c := hd1.1 y (by simp)
  have ha0 : 0 < a := hp a (by simp)
  obtain ⟨t, ht⟩ : ∃ t : ℝ, t = (b : ℝ)⁻¹ := ⟨_, rfl⟩
  have ht0 : 0 < t := by rw [ht]; exact inv_pos.mpr hb0
  have htb : t * b = 1 := by rw [ht]; exact inv_mul_cancel₀ hb0.ne'
  have ht3 : t ≤ 1 / 3 := by nlinarith
  have h2b : 2 / (b : ℝ) = 2 * t := by rw [ht, div_eq_mul_inv]
  have hpow : ∀ n : ℕ, 2 ≤ n → t ^ n ≤ t ^ 2 := fun n hn =>
    pow_le_pow_of_le_one ht0.le (by linarith) hn
  rcases (show 2 ≤ a ∨ a = 1 by omega) with ha | rfl
  · left
    have p1 := hpow a ha
    have p2 := hpow y (by omega)
    have p3 := hpow c (by omega)
    have hsq : t ^ 2 ≤ t / 3 := by nlinarith
    have h := chain_bound hb2 hp hd hK (x := 1 - t) (z := 1 - t) (w := 1 - t)
      (by linarith) (by linarith) (by linarith)
      (by rw [K_three, ← ht]; linarith) (by rw [K_two, ← ht]; linarith)
      (by rw [K_one, ← ht]; linarith)
    rw [h2b]
    refine lt_of_lt_of_le ?_ h
    have e : (1 - t) * ((1 - t) * (1 - t)) - (1 - 2 * t) ^ 2 =
        t * (1 - t - t ^ 2) := by ring
    have hpos : 0 < t * (1 - t - t ^ 2) := mul_pos ht0 (by nlinarith)
    linarith
  · rcases (show 2 ≤ y ∨ y = 1 by omega) with hy | rfl
    · left
      have p2 := hpow y hy
      have p3 := hpow c (by omega)
      have hsq : t ^ 2 ≤ t / 3 := by nlinarith
      have h := chain_bound hb2 hp hd hK (x := 1 - t - 2 * t ^ 2)
        (z := 1 - t - t ^ 2) (w := 1 - t)
        (by linarith) (by linarith) (by linarith)
        (by rw [K_three, ← ht, pow_one]; linarith)
        (by rw [K_two, ← ht, pow_one]; linarith)
        (by rw [K_one, ← ht, pow_one])
      rw [h2b]
      refine lt_of_lt_of_le ?_ h
      have e : (1 - t - 2 * t ^ 2) * ((1 - t - t ^ 2) * (1 - t)) -
          (1 - 2 * t) ^ 2 = (1 - 2 * t) * t * ((1 - t) ^ 2 + t ^ 3) := by ring
      have hpos : 0 < (1 - 2 * t) * t * ((1 - t) ^ 2 + t ^ 3) := by
        have h1 : 0 < 1 - 2 * t := by linarith
        positivity
      linarith
    · rcases lower_11 hb hp hK with h | ⟨h4, hc⟩
      · exact Or.inl h
      · exact Or.inr ⟨h4, by rw [hc]⟩

theorem ρ_four_111 : 1 ≤ ρ 4 [1, 1, 1] := by
  have e : List.replicate 3 1 = [1, 1, 1] := rfl
  have h := one_le_ρ_ones' (b := 4) (by norm_num) (j := 3) (by norm_num)
  rwa [e] at h

theorem K_four_111 : K 4 [1, 1, 1] = 3 / 4 := by
  simp only [K_cons, K_nil]; norm_num

theorem lower_three_le (hb : 3 ≤ b) (l : List ℕ) (hl : l.length = 3) (hp : Pos l)
    (hd : Desc l) (hK : K b l < 1) :
    (1 - 2 / (b : ℝ)) ^ 2 ≤ (1 - K b l) * ρ b l := by
  obtain ⟨c, y, a, rfl⟩ := List.length_eq_three.mp hl
  rcases lower_three hb hp hd hK with h | ⟨rfl, he⟩
  · exact h.le
  · rw [he, K_four_111]
    have h := ρ_four_111
    norm_num
    linarith

/-! ### Three-word profiles over two letters -/

/-- The binary profile `(1,2,c)` with `c ≥ 4`. -/
theorem lower_12c {c : ℕ} (hc : 4 ≤ c) (hK : K 2 [c, 2, 1] < 1) :
    (1 : ℝ) / 24 < (1 - K 2 [c, 2, 1]) * ρ 2 [c, 2, 1] := by
  obtain ⟨hden, hρ⟩ := ρ_cons_ge' (b := 2) le_rfl pos_21 (show 0 < c by omega)
    (by intro x hx; simp at hx; omega) hK.le
  have hcN : (5 : ℝ) ≤ cN [2, 1] c := by
    have h := cN_le_of_le' pos_21 (by simp) hc
    rw [c_21_4'] at h
    exact_mod_cast h
  have hK3 : K 2 [c, 2, 1] = 3 / 4 + (((2 : ℕ) : ℝ) ^ c)⁻¹ := by rw [K_cons, K_21]
  rw [ρ_21, K_21] at hρ
  rw [hK3]
  obtain ⟨s, hs⟩ : ∃ s : ℝ, s = (((2 : ℕ) : ℝ) ^ c)⁻¹ := ⟨_, rfl⟩
  obtain ⟨q, hq⟩ : ∃ q : ℝ, q = ((cN [2, 1] c : ℕ) : ℝ) := ⟨_, rfl⟩
  obtain ⟨R, hR⟩ : ∃ R : ℝ, R = ρ 2 [c, 2, 1] := ⟨_, rfl⟩
  rw [← hs, ← hq] at hden
  rw [← hs, ← hq, ← hR] at hρ
  rw [← hq] at hcN
  rw [← hs, ← hR]
  have hs0 : 0 < s := by rw [hs]; positivity
  have hR0 : 0 ≤ R := by rw [hR]; exact ρ_nonneg 2 _
  have h1 := (div_le_iff₀ hden).mp hρ
  have hD : 1 - q * s ≤ 1 - 5 * s := by
    nlinarith [mul_le_mul_of_nonneg_right hcN hs0.le]
  have h2 : 1 / 6 ≤ R * (1 - 5 * s) := by
    have := mul_le_mul_of_nonneg_left hD hR0
    linarith
  have hRs : 0 ≤ R * s := mul_nonneg hR0 hs0.le
  have hRpos : 0 < R := by nlinarith
  have hRs' : 0 < R * s := mul_pos hRpos hs0
  nlinarith

theorem lower_two (l : List ℕ) (hl : l.length = 3) (hp : Pos l) (hd : Desc l)
    (hK : K 2 l < 1) : (1 : ℝ) / 24 < (1 - K 2 l) * ρ 2 l := by
  obtain ⟨c, y, a, rfl⟩ := List.length_eq_three.mp hl
  have hd1 := List.pairwise_cons.mp hd
  have hd2 := List.pairwise_cons.mp hd1.2
  have hay : a ≤ y := hd2.1 a (by simp)
  have hyc : y ≤ c := hd1.1 y (by simp)
  have ha0 : 0 < a := hp a (by simp)
  obtain ⟨t, ht⟩ : ∃ t : ℝ, t = ((2 : ℕ) : ℝ)⁻¹ := ⟨_, rfl⟩
  have ht2 : t = 1 / 2 := by rw [ht]; norm_num
  have hpow : ∀ n m : ℕ, m ≤ n → t ^ n ≤ t ^ m := fun n m hn =>
    pow_le_pow_of_le_one (by rw [ht2]; norm_num) (by rw [ht2]; norm_num) hn
  have ht4 : t ^ 2 = 1 / 4 := by rw [ht2]; norm_num
  have ht8 : t ^ 3 = 1 / 8 := by rw [ht2]; norm_num
  have htpos : ∀ n : ℕ, 0 < t ^ n := fun n => by rw [ht2]; positivity
  rcases (show 2 ≤ a ∨ a = 1 by omega) with ha | rfl
  · have p1 := hpow a 2 ha
    have p2 := hpow y 2 (by omega)
    have p3 := hpow c 2 (by omega)
    have h := chain_bound (b := 2) le_rfl hp hd hK (x := 1 / 4) (z := 1 / 2)
      (w := 3 / 4) (by norm_num) (by norm_num) (by norm_num)
      (by rw [K_three, ← ht]; linarith) (by rw [K_two, ← ht]; linarith)
      (by rw [K_one, ← ht]; linarith)
    refine lt_of_lt_of_le ?_ h
    norm_num
  · rcases (show 3 ≤ y ∨ y = 2 ∨ y = 1 by omega) with hy | rfl | rfl
    · have p2 := hpow y 3 hy
      have p3 := hpow c 3 (by omega)
      have h := chain_bound (b := 2) le_rfl hp hd hK (x := 1 / 4) (z := 3 / 8)
        (w := 1 / 2) (by norm_num) (by norm_num) (by norm_num)
        (by rw [K_three, ← ht, pow_one]; linarith)
        (by rw [K_two, ← ht, pow_one]; linarith)
        (by rw [K_one, ← ht, pow_one]; linarith)
      refine lt_of_lt_of_le ?_ h
      norm_num
    · rcases (show c = 2 ∨ c = 3 ∨ 4 ≤ c by omega) with rfl | rfl | hc
      · exfalso
        rw [K_three, ← ht, pow_one] at hK
        linarith
      · rw [K_321, ρ_321]
        norm_num
      · exact lower_12c hc hK
    · exfalso
      rw [K_three, ← ht, pow_one] at hK
      have := htpos c
      linarith

/-! ### Theorem A -/

theorem xi_four_upper (hb : 3 ≤ b) : xi b 4 ≤ (1 - 2 / (b : ℝ)) ^ 2 := by
  have hb2 : 2 ≤ b := by omega
  have hb0 : (0 : ℝ) < b := by exact_mod_cast (by omega : 0 < b)
  have hB : (3 : ℝ) ≤ b := by exact_mod_cast hb
  have hp : Pos [1, 1] := by intro a ha; simp at ha; omega
  have hK : K b [1, 1] = 2 / b := by
    have h := K_ones' b 2
    have e : List.replicate 2 1 = [1, 1] := rfl
    rw [e] at h
    exact_mod_cast h
  have hlt : K b [1, 1] < 1 := by rw [hK, div_lt_one hb0]; linarith
  have h : xi b 4 ≤ (1 - K b [1, 1]) ^ 2 * ρ b [1, 1] :=
    xi_add_le' hb2 2 (l := [1, 1]) (by norm_num) hp hlt
  rw [hK] at h
  exact h.trans (mul_le_of_le_one_right (by positivity) (ρ_le_one hp))

theorem xi_four_value (hb : 3 ≤ b) : xi b 4 = (1 - 2 / (b : ℝ)) ^ 2 :=
  le_antisymm (xi_four_upper hb)
    (le_xi_succ_of (by omega) (m := 3) fun l hl hp hd hK =>
      lower_three_le hb l hl hp hd hK)

theorem xi_two_four_value : xi 2 4 = 1 / 24 := by
  apply le_antisymm
  · have h : xi 2 4 ≤ (1 - K 2 [2, 1]) ^ 2 * ρ 2 [2, 1] :=
      xi_add_le' le_rfl 2 (l := [2, 1]) (by norm_num) pos_21
        (by rw [K_21]; norm_num)
    rw [K_21, ρ_21] at h
    norm_num at h
    linarith
  · exact le_xi_succ_of le_rfl (m := 3) fun l hl hp hd hK =>
      (lower_two l hl hp hd hK).le

/-- The one profile whose three-word bound is an equality. -/
theorem lt_ρ_four_111 {N : ℕ} (hp : Pos [N, 1, 1, 1]) (hK : K 4 [N, 1, 1, 1] ≤ 1) :
    (1 : ℝ) / 4 < ρ 4 [N, 1, 1, 1] := by
  have hN : 0 < N := hp N (by simp)
  obtain ⟨hden, hρ⟩ := ρ_cons_ge' (b := 4) (by norm_num) (pos_tail hp) hN
    (by intro x hx; simp at hx; omega) hK
  have h111 := ρ_four_111
  have hcN : (1 : ℝ) ≤ cN [1, 1, 1] N := by
    have h := pow_le_cN_ones' 3 N
    have e : List.replicate 3 1 = [1, 1, 1] := rfl
    rw [e] at h
    have h1 : 1 ≤ 3 ^ N := Nat.one_le_pow _ _ (by norm_num)
    exact_mod_cast h1.trans h
  rw [K_four_111] at hρ
  obtain ⟨s, hs⟩ : ∃ s : ℝ, s = (((4 : ℕ) : ℝ) ^ N)⁻¹ := ⟨_, rfl⟩
  obtain ⟨q, hq⟩ : ∃ q : ℝ, q = ((cN [1, 1, 1] N : ℕ) : ℝ) := ⟨_, rfl⟩
  obtain ⟨R, hR⟩ : ∃ R : ℝ, R = ρ 4 [N, 1, 1, 1] := ⟨_, rfl⟩
  rw [← hs, ← hq] at hden
  rw [← hs, ← hq, ← hR] at hρ
  rw [← hq] at hcN
  rw [← hR]
  have hs0 : 0 < s := by rw [hs]; positivity
  have h1 := (div_le_iff₀ hden).mp hρ
  have hqs : 0 < q * s := mul_pos (by linarith) hs0
  by_contra hcon
  push Not at hcon
  nlinarith

theorem xi_four_lt_rho_value (hb : 2 ≤ b) (L : Fin 4 → ℕ) (hL : Admissible b 4 L) :
    xi b 4 < ((rho b 4 L : ℚ) : ℝ) := by
  obtain ⟨hp, hK⟩ := (admissible_iff hb L).mp hL
  obtain ⟨l', hperm, hd⟩ := exists_desc (List.ofFn L)
  have hlen : l'.length = 4 := by rw [← hperm.length_eq, List.length_ofFn]
  have hp' : Pos l' := fun a ha => hp a (hperm.mem_iff.mpr ha)
  have hK' : K b l' ≤ 1 := by rwa [← K_perm hperm]
  rw [← ρ_ofFn, ρ_perm hperm]
  cases l' with
  | nil => simp at hlen
  | cons N l =>
    have hl : l.length = 3 := by simpa using hlen
    have hd1 := List.pairwise_cons.mp hd
    have hKl := K_lt_one_of_cons hb hK'
    have hρ := ρ_cons_ge hb (pos_tail hp') (hp' N List.mem_cons_self)
      (fun x hx => hd1.1 x hx) hK'
    rcases (show b = 2 ∨ 3 ≤ b by omega) with rfl | hb3
    · rw [xi_two_four_value]
      have h := lower_two l hl (pos_tail hp') hd1.2 hKl
      rw [mul_comm] at hρ
      exact h.trans_le hρ
    · rw [xi_four_value hb3]
      obtain ⟨c, y, a, rfl⟩ := List.length_eq_three.mp hl
      rcases lower_three hb3 (pos_tail hp') hd1.2 hKl with h | ⟨rfl, he⟩
      · rw [mul_comm] at hρ
        exact h.trans_le hρ
      · rw [he] at hp' hK' ⊢
        have h := lt_ρ_four_111 hp' hK'
        refine lt_of_eq_of_lt ?_ h
        norm_num

end FourWordPrefixCodeProportionOnEveryFinite

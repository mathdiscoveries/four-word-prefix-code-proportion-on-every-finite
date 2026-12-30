/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import Mathlib.Data.Vector.Basic
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.SetTheory.Cardinal.Finite
public import Mathlib.Data.List.TFAE
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Data.Nat.Fib.Basic
public import Mathlib.Data.Nat.Factorial.Basic
public import Mathlib.Topology.Instances.Real.Lemmas

set_option autoImplicit false

/-! Main statements: Woryna's four-word infimum and the longest-word
reduction (Woryna 2018 conventions, arXiv:1804.02531).
Codes are ordered tuples over the alphabet `Fin b`. The supporting lemmas
(labels `lem:basic` to `prop:lower`, together with the two extremal four-letter
families) follow the six main theorems; the standing assumptions `b ≥ 2` and
positive lengths are explicit hypotheses there. -/

@[expose] public section
namespace FourWordPrefixCodeProportionOnEveryFinite

/-- A tuple of words with length profile `L`. -/
abbrev Code (b m : ℕ) (L : Fin m → ℕ) := (i : Fin m) → List.Vector (Fin b) (L i)

/-- Unique decodability: `{1..m}^* → X^*`, `i ↦ w i`, is injective. -/
def IsUD {b m : ℕ} {L : Fin m → ℕ} (w : Code b m L) : Prop :=
  ∀ s t : List (Fin m), (s.map fun i => (w i).toList).flatten =
    (t.map fun i => (w i).toList).flatten → s = t

/-- No word is a prefix of the word at another index (equal words count). -/
def IsPrefixFree {b m : ℕ} {L : Fin m → ℕ} (w : Code b m L) : Prop :=
  ∀ i j, i ≠ j → ¬ (w i).toList <+: (w j).toList

noncomputable def udCount (b m : ℕ) (L : Fin m → ℕ) : ℕ :=
  Nat.card {w : Code b m L // IsUD w}
noncomputable def prCount (b m : ℕ) (L : Fin m → ℕ) : ℕ :=
  Nat.card {w : Code b m L // IsPrefixFree w}

/-- Kraft sum and slack. -/
def kraft (b m : ℕ) (L : Fin m → ℕ) : ℚ := ∑ i, ((b : ℚ)⁻¹) ^ L i
def slack (b m : ℕ) (L : Fin m → ℕ) : ℚ := 1 - kraft b m L

/-- The proportion of prefix codes among uniquely decodable codes. -/
noncomputable def rho (b m : ℕ) (L : Fin m → ℕ) : ℚ :=
  (prCount b m L : ℚ) / udCount b m L

/-- A profile of positive lengths with at least one uniquely decodable code. -/
def Admissible (b m : ℕ) (L : Fin m → ℕ) : Prop :=
  (∀ i, 0 < L i) ∧ 0 < udCount b m L

/-- Woryna's `ξ_{b,m}`. -/
noncomputable def xi (b m : ℕ) : ℝ :=
  sInf {r : ℝ | ∃ L : Fin m → ℕ, Admissible b m L ∧ r = rho b m L}

/-- Theorem A (1). -/
theorem xi_two_four : xi 2 4 = 1 / 24 := by sorry

/-- Theorem A (2). -/
theorem xi_four (b : ℕ) (hb : 3 ≤ b) : xi b 4 = (1 - 2 / (b : ℝ)) ^ 2 := by sorry

/-- Theorem A (3): no admissible four-word profile attains the infimum. -/
theorem xi_four_lt_rho (b : ℕ) (hb : 2 ≤ b) (L : Fin 4 → ℕ)
    (hL : Admissible b 4 L) : xi b 4 < rho b 4 L := by sorry

/-- Theorem B: the longest-word reduction. -/
theorem xi_succ (b m : ℕ) (hb : 2 ≤ b) (hm : 1 ≤ m) :
    xi b (m + 1) = sInf {r : ℝ | ∃ L : Fin m → ℕ, (∀ i, 0 < L i) ∧
      kraft b m L < 1 ∧ r = slack b m L * rho b m L} := by sorry

/-- Theorem B (i): existential finitary lower bound (proved in `Reduction.lean` by sorting `L'` and deleting a longest entry). -/
theorem slack_mul_rho_le (b m : ℕ) (hb : 2 ≤ b) (L' : Fin (m + 1) → ℕ)
    (hL' : Admissible b (m + 1) L') : ∃ L : Fin m → ℕ, (∀ i, 0 < L i) ∧
      kraft b m L < 1 ∧ slack b m L * rho b m L ≤ rho b (m + 1) L' := by sorry

/-- Theorem B (ii): density. -/
theorem exists_rho_snoc_lt (b m : ℕ) (hb : 2 ≤ b) (L : Fin m → ℕ)
    (hpos : ∀ i, 0 < L i) (hK : kraft b m L < 1) (ε : ℚ) (hε : 0 < ε) :
    ∃ c : ℕ, Admissible b (m + 1) (Fin.snoc (α := fun _ => ℕ) L c) ∧
      rho b (m + 1) (Fin.snoc (α := fun _ => ℕ) L c) <
        slack b m L * rho b m L + ε := by sorry

/-! ### Supporting lemmas and extremal families -/

/-- Lemma `lem:basic` (sub-tuples and prefix codes): (a) every sub-tuple
`(w_{i_1}, ..., w_{i_k})`, `i_1 < ... < i_k`, of a uniquely decodable code is
uniquely decodable; (b) a prefix code is uniquely decodable. -/
theorem isUD_subtuple_and_of_isPrefixFree (b m : ℕ) (hb : 2 ≤ b) (hm : 1 ≤ m)
    (L : Fin m → ℕ) (hL : ∀ i, 0 < L i) (w : Code b m L) :
    (IsUD w → ∀ (k : ℕ) (f : Fin k → Fin m), StrictMono f →
      IsUD (fun j => w (f j) : Code b k fun j => L (f j))) ∧
    (IsPrefixFree w → IsUD w) := by sorry

/-- Lemma `lem:prcount` (prefix extensions): for `c ≥ max_i a_i`,
`|PR_b(P, c)| = b^c σ_b(P) |PR_b(P)|`. -/
theorem prCount_snoc (b m : ℕ) (hb : 2 ≤ b) (hm : 1 ≤ m) (P : Fin m → ℕ)
    (hP : ∀ i, 0 < P i) (c : ℕ) (hc : ∀ i, P i ≤ c) :
    (prCount b (m + 1) (Fin.snoc (α := fun _ => ℕ) P c) : ℚ) =
      (b : ℚ) ^ c * slack b m P * prCount b m P := by sorry

/-- Lemma `lem:kraft` (Kraft and McMillan): `UD_b(L) ≠ ∅`, `PR_b(L) ≠ ∅` and
`K_b(L) ≤ 1` are equivalent. -/
theorem kraft_mcmillan_tfae (b m : ℕ) (hb : 2 ≤ b) (hm : 1 ≤ m) (L : Fin m → ℕ)
    (hL : ∀ i, 0 < L i) :
    List.TFAE [∃ w : Code b m L, IsUD w, ∃ w : Code b m L, IsPrefixFree w,
      kraft b m L ≤ 1] := by sorry

/-- Lemma `lem:onestep` (one-step bound), for `m ≥ 1`, `c ≥ max_i a_i` and
`(P, c)` admissible: (a) `σ_b(P) ≥ b^{-c} > 0`, `|UD_b(P, c)| ≤ b^c |UD_b(P)|`
and `|PR_b(P, c)| = b^c σ_b(P) |PR_b(P)|`; (b) `ρ_b(P, c) ≥ σ_b(P) ρ_b(P)`,
with equality exactly when every `w ∈ X^c` extends every code in `UD_b(P)`
to a code in `UD_b(P, c)`; (c) if some `a_i = 1`, then
`|UD_b(P, c)| ≤ (b^c - 1) |UD_b(P)|` and `ρ_b(P, c) > σ_b(P) ρ_b(P)`. -/
theorem one_step_bound (b m : ℕ) (hb : 2 ≤ b) (hm : 1 ≤ m) (P : Fin m → ℕ)
    (hP : ∀ i, 0 < P i) (c : ℕ) (hc : ∀ i, P i ≤ c)
    (hadm : Admissible b (m + 1) (Fin.snoc (α := fun _ => ℕ) P c)) :
    (((b : ℚ) ^ c)⁻¹ ≤ slack b m P ∧ 0 < ((b : ℚ) ^ c)⁻¹ ∧
      udCount b (m + 1) (Fin.snoc (α := fun _ => ℕ) P c) ≤ b ^ c * udCount b m P ∧
      (prCount b (m + 1) (Fin.snoc (α := fun _ => ℕ) P c) : ℚ) =
        (b : ℚ) ^ c * slack b m P * prCount b m P) ∧
    (slack b m P * rho b m P ≤ rho b (m + 1) (Fin.snoc (α := fun _ => ℕ) P c) ∧
      (rho b (m + 1) (Fin.snoc (α := fun _ => ℕ) P c) = slack b m P * rho b m P ↔
        ∀ v : Code b m P, IsUD v → ∀ w : List.Vector (Fin b) c,
          ∀ u : Code b (m + 1) (Fin.snoc (α := fun _ => ℕ) P c),
            (∀ i : Fin m, (u (Fin.castSucc i)).toList = (v i).toList) →
            (u (Fin.last m)).toList = w.toList → IsUD u)) ∧
    ((∃ i, P i = 1) →
      (udCount b (m + 1) (Fin.snoc (α := fun _ => ℕ) P c) : ℚ) ≤
          ((b : ℚ) ^ c - 1) * udCount b m P ∧
        slack b m P * rho b m P < rho b (m + 1) (Fin.snoc (α := fun _ => ℕ) P c)) := by
  sorry

/-- Lemma `lem:density`: for a uniquely decodable code `C = (v_1, ..., v_m)`,
`m ≥ 1`, with `K_b(C) < 1`, the number `E_c` of `w ∈ X^c` for which `(C, w)`
is uniquely decodable satisfies `E_c / b^c → 1`. -/
theorem tendsto_card_extending (b m : ℕ) (hb : 2 ≤ b) (hm : 1 ≤ m) (L : Fin m → ℕ)
    (hL : ∀ i, 0 < L i) (C : Code b m L) (hC : IsUD C) (hK : kraft b m L < 1) :
    Filter.Tendsto (fun c : ℕ => (Nat.card {w : List.Vector (Fin b) c //
        ∃ u : Code b (m + 1) (Fin.snoc (α := fun _ => ℕ) L c),
          (∀ i : Fin m, (u (Fin.castSucc i)).toList = (C i).toList) ∧
          (u (Fin.last m)).toList = w.toList ∧ IsUD u} : ℝ) / (b : ℝ) ^ c)
      Filter.atTop (nhds 1) := by sorry

/-- Lemma `lem:oneletter` (one-letter words and one long word), for
`1 ≤ j < b` and `c ≥ 1`: a tuple `(x_1, ..., x_j, w)`, `x_i ∈ X`, `w ∈ X^c`, is
uniquely decodable exactly when the `x_i` are distinct and `w ∉ {x_1, ..., x_j}^c`;
hence `|UD_b(1^j, c)| = b!/(b-j)! (b^c - j^c)` and
`|PR_b(1^j, c)| = b!/(b-j)! b^c (1 - j/b)`. -/
theorem one_letter_words (b j c : ℕ) (hb : 2 ≤ b) (hj : 1 ≤ j) (hjb : j < b)
    (hc : 1 ≤ c) :
    (∀ u : Code b (j + 1) (Fin.snoc (α := fun _ => ℕ) (fun _ : Fin j => 1) c),
      IsUD u ↔ (Function.Injective fun i : Fin j => (u (Fin.castSucc i)).toList) ∧
        ¬ ∀ a ∈ (u (Fin.last j)).toList, ∃ i : Fin j, (u (Fin.castSucc i)).toList = [a]) ∧
    (udCount b (j + 1) (Fin.snoc (α := fun _ => ℕ) (fun _ : Fin j => 1) c) : ℚ) =
      (b.factorial : ℚ) / ((b - j).factorial : ℚ) * ((b : ℚ) ^ c - (j : ℚ) ^ c) ∧
    (prCount b (j + 1) (Fin.snoc (α := fun _ => ℕ) (fun _ : Fin j => 1) c) : ℚ) =
      (b.factorial : ℚ) / ((b - j).factorial : ℚ) * (b : ℚ) ^ c * (1 - (j : ℚ) / b) := by
  sorry

/-- Lemma `lem:binary` (binary profile `(1, 2, c)`), with `F_n` the Fibonacci
numbers (`F_1 = F_2 = 1`): (a) `|UD_2(1, 2)| = 6` and `|PR_2(1, 2, c)| = 2^c`
for `c ≥ 2`; (b) `|UD_2(1, 2, c)| ≤ 6 (2^c - F_{c+1})` for every `c ≥ 1`;
(c) `|UD_2(1, 2, 3)| ≤ 20`. -/
theorem binary_one_two :
    (udCount 2 2 ![1, 2] = 6 ∧ ∀ c : ℕ, 2 ≤ c → prCount 2 3 ![1, 2, c] = 2 ^ c) ∧
    (∀ c : ℕ, 1 ≤ c →
      (udCount 2 3 ![1, 2, c] : ℤ) ≤ 6 * (2 ^ c - (Nat.fib (c + 1) : ℤ))) ∧
    udCount 2 3 ![1, 2, 3] ≤ 20 := by sorry

/-- Proposition `prop:lower` (three-word lower bound): with `T(2) = 1/24` and
`T(b) = (1 - 2/b)^2` for `b ≥ 3`, every three-word profile `P` with
`K_b(P) < 1` has `σ_b(P) ρ_b(P) ≥ T(b)`, with equality exactly when `b = 4` and
`P = (1, 1, 1)`. -/
theorem three_word_lower_bound (b : ℕ) (hb : 2 ≤ b) (P : Fin 3 → ℕ)
    (hP : ∀ i, 0 < P i) (hK : kraft b 3 P < 1) :
    (if b = 2 then (1 / 24 : ℚ) else (1 - 2 / (b : ℚ)) ^ 2) ≤ slack b 3 P * rho b 3 P ∧
      (slack b 3 P * rho b 3 P = (if b = 2 then (1 / 24 : ℚ) else (1 - 2 / (b : ℚ)) ^ 2) ↔
        b = 4 ∧ P = fun _ => 1) := by sorry

/-- Section `sec:b4` (the two families at four letters), with
`f_4(L) = σ_4(L) ρ_4(L)`: (1) `ρ_4(1, 1, 1, d) = 1 / (4 (1 - (3/4)^d))` for
`d ≥ 1`; (2) it decreases strictly in `d ≥ 1`; (3) it tends to `1/4`;
(4) `f_4(1, 1, c) > 1/4` for `c ≥ 2`; (5) `f_4(1, 1, c) → 1/4`;
(6) `ρ_4(1, 1, c, d) → f_4(1, 1, c)` as `d → ∞`, for every `c ≥ 2`;
(7) neither family attains `1/4`. -/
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
      (∀ c d : ℕ, 2 ≤ c → 1 ≤ d → (1 / 4 : ℚ) < rho 4 4 ![1, 1, c, d])) := by sorry

end FourWordPrefixCodeProportionOnEveryFinite

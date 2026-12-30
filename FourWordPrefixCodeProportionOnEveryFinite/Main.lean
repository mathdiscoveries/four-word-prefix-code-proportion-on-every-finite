/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import FourWordPrefixCodeProportionOnEveryFinite.Four

set_option autoImplicit false

/-! Proved implementation counterparts of the first six theorem statements in `Challenge.lean` (re-exported by `Solution.lean`). -/

@[expose] public section

namespace FourWordPrefixCodeProportionOnEveryFinite

/-- Theorem A (1). -/
theorem xi_two_four : xi 2 4 = 1 / 24 := xi_two_four_value

/-- Theorem A (2). -/
theorem xi_four (b : ℕ) (hb : 3 ≤ b) : xi b 4 = (1 - 2 / (b : ℝ)) ^ 2 :=
  xi_four_value hb

/-- Theorem A (3): no admissible four-word profile attains the infimum. -/
theorem xi_four_lt_rho (b : ℕ) (hb : 2 ≤ b) (L : Fin 4 → ℕ)
    (hL : Admissible b 4 L) : xi b 4 < rho b 4 L :=
  xi_four_lt_rho_value hb L hL

/-- Theorem B: the longest-word reduction. -/
theorem xi_succ (b m : ℕ) (hb : 2 ≤ b) (hm : 1 ≤ m) :
    xi b (m + 1) = sInf {r : ℝ | ∃ L : Fin m → ℕ, (∀ i, 0 < L i) ∧
      kraft b m L < 1 ∧ r = slack b m L * rho b m L} :=
  xi_succ_eq hb hm

/-- Theorem B (i): existential finitary lower bound (proved in `Reduction.lean` by sorting `L'` and deleting a longest entry). -/
theorem slack_mul_rho_le (b m : ℕ) (hb : 2 ≤ b) (L' : Fin (m + 1) → ℕ)
    (hL' : Admissible b (m + 1) L') : ∃ L : Fin m → ℕ, (∀ i, 0 < L i) ∧
      kraft b m L < 1 ∧ slack b m L * rho b m L ≤ rho b (m + 1) L' :=
  exists_slack_mul_rho_le hb m L' hL'

/-- Theorem B (ii): density. -/
theorem exists_rho_snoc_lt (b m : ℕ) (hb : 2 ≤ b) (L : Fin m → ℕ)
    (hpos : ∀ i, 0 < L i) (hK : kraft b m L < 1) (ε : ℚ) (hε : 0 < ε) :
    ∃ c : ℕ, Admissible b (m + 1) (Fin.snoc (α := fun _ => ℕ) L c) ∧
      rho b (m + 1) (Fin.snoc (α := fun _ => ℕ) L c) <
        slack b m L * rho b m L + ε :=
  exists_rho_snoc_lt' hb m L hpos hK ε hε

end FourWordPrefixCodeProportionOnEveryFinite

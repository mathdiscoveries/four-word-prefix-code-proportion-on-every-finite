/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import Mathlib.Data.Vector.Basic
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.SetTheory.Cardinal.Finite

set_option autoImplicit false

/-! Core definitions, matching `Challenge.lean` with no theorems: ordered
codes over `Fin b`, unique decodability, prefix-freeness, the counts, Kraft
sum, slack, the ratio `rho`, admissibility and Woryna's `xi`. -/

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

end FourWordPrefixCodeProportionOnEveryFinite

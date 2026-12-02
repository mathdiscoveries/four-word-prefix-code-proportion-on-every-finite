/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import FourWordPrefixCodeProportionOnEveryFinite.Defs
public import FourWordPrefixCodeProportionOnEveryFinite.Woryna.Finite

set_option autoImplicit false

/-! The specification definitions in terms of the list counts of the Woryna
library: codes are its tuples, unique decodability is injectivity of
concatenation, and `xi` is an infimum over lists of lengths. -/

@[expose] public section

namespace FourWordPrefixCodeProportionOnEveryFinite

open Woryna InformationTheory

variable {b : ℕ}

theorem udCount_eq {m : ℕ} (L : Fin m → ℕ) : udCount b m L = udN b L := rfl

theorem isPrefixFree_iff {m : ℕ} {L : Fin m → ℕ} (w : Code b m L) :
    IsPrefixFree w ↔ PF fun i => (w i).toList :=
  ⟨fun h i j hij => Classical.byContradiction fun hne => h i j hne hij,
    fun h i j hne hij => hne (h i j hij)⟩

theorem prCount_eq {m : ℕ} (L : Fin m → ℕ) : prCount b m L = prN b L := by
  unfold prCount prN
  exact Nat.card_congr (Equiv.subtypeEquivRight isPrefixFree_iff)

theorem kraft_cast {m : ℕ} (L : Fin m → ℕ) : ((kraft b m L : ℚ) : ℝ) = kr b L := by
  simp only [kraft, kr, Rat.cast_sum, Rat.cast_pow, Rat.cast_inv, Rat.cast_natCast,
    inv_pow]

theorem slack_cast {m : ℕ} (L : Fin m → ℕ) :
    ((slack b m L : ℚ) : ℝ) = 1 - kr b L := by
  rw [slack, Rat.cast_sub, Rat.cast_one, kraft_cast]

theorem rho_cast {m : ℕ} (L : Fin m → ℕ) :
    ((rho b m L : ℚ) : ℝ) = (prN b L : ℝ) / udN b L := by
  rw [rho, Rat.cast_div, Rat.cast_natCast, Rat.cast_natCast, prCount_eq, udCount_eq]

theorem get_ofFn_comp {n : ℕ} (g : Fin n → ℕ) (h : (List.ofFn g).length = n) :
    (List.ofFn g).get = g ∘ finCongr h := by
  funext i
  rw [List.get_eq_getElem, List.getElem_ofFn]
  rfl

theorem ud_ofFn {m : ℕ} (L : Fin m → ℕ) : ud b (List.ofFn L) = udN b L := by
  rw [ud, get_ofFn_comp L List.length_ofFn, udN_comp]

theorem pr_ofFn {m : ℕ} (L : Fin m → ℕ) : pr b (List.ofFn L) = prN b L := by
  rw [pr, get_ofFn_comp L List.length_ofFn, prN_comp]

theorem K_ofFn {m : ℕ} (L : Fin m → ℕ) : K b (List.ofFn L) = kr b L := by
  rw [K, get_ofFn_comp L List.length_ofFn]
  simp only [kr]
  exact Equiv.sum_comp (finCongr List.length_ofFn) fun i => ((b : ℝ) ^ L i)⁻¹

theorem ρ_ofFn {m : ℕ} (L : Fin m → ℕ) :
    ρ b (List.ofFn L) = ((rho b m L : ℚ) : ℝ) := by
  rw [ρ, ud_ofFn, pr_ofFn, rho_cast]

theorem fval_ofFn {m : ℕ} (L : Fin m → ℕ) :
    (1 - K b (List.ofFn L)) * ρ b (List.ofFn L) =
      ((slack b m L : ℚ) : ℝ) * ((rho b m L : ℚ) : ℝ) := by
  rw [K_ofFn, ρ_ofFn, slack_cast]

theorem pos_ofFn_iff {m : ℕ} (L : Fin m → ℕ) : Pos (List.ofFn L) ↔ ∀ i, 0 < L i := by
  constructor
  · intro h i
    exact h _ (List.mem_ofFn.mpr ⟨i, rfl⟩)
  · intro h a ha
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp ha
    exact h i

theorem K_lt_one_iff {m : ℕ} (L : Fin m → ℕ) :
    K b (List.ofFn L) < 1 ↔ kraft b m L < 1 := by
  rw [K_ofFn, ← kraft_cast]
  constructor <;> intro h <;> exact_mod_cast h

theorem exists_ofFn_eq {m : ℕ} (l : List ℕ) (h : l.length = m) :
    ∃ L : Fin m → ℕ, List.ofFn L = l := by
  subst h
  exact ⟨l.get, List.ofFn_get l⟩

/-- McMillan's inequality, indexed form, from Mathlib's set form (as in the
Woryna package's `Main`). -/
theorem kr_le_one_of_injective' (hb : 2 ≤ b) {ι : Type*} [Fintype ι]
    {c : ι → List (Fin b)} (hc : Function.Injective (cat c)) :
    ∑ i, ((b : ℝ) ^ (c i).length)⁻¹ ≤ 1 := by
  classical
  have : Nonempty (Fin b) := ⟨⟨0, by omega⟩⟩
  have hinj : Function.Injective c := by
    intro i j hij
    have := hc (a₁ := [i]) (a₂ := [j]) (by simpa [cat] using hij)
    simpa using this
  have hlift : ∀ L : List (List (Fin b)),
      (∀ w ∈ L, w ∈ ((Finset.univ.image c : Finset _) : Set (List (Fin b)))) →
      ∃ s : List ι, L = s.map c := by
    intro L
    induction L with
    | nil => intro _; exact ⟨[], rfl⟩
    | cons w L ih =>
      intro h
      obtain ⟨s, rfl⟩ := ih fun x hx => h x (List.mem_cons_of_mem _ hx)
      have hw := h w List.mem_cons_self
      simp only [Finset.coe_image, Finset.coe_univ, Set.image_univ,
        Set.mem_range] at hw
      obtain ⟨i, rfl⟩ := hw
      exact ⟨i :: s, rfl⟩
  have hud : IsUniquelyDecodable
      ((Finset.univ.image c : Finset _) : Set (List (Fin b))) := by
    intro L₁ L₂ h₁ h₂ h
    obtain ⟨s, rfl⟩ := hlift L₁ h₁
    obtain ⟨t, rfl⟩ := hlift L₂ h₂
    rw [hc (a₁ := s) (a₂ := t) h]
  have h := hud.finsetSum_one_div_card_pow_length_le_one
  rw [Finset.sum_image fun i _ j _ hij => hinj hij] at h
  simpa [one_div, Fintype.card_fin, inv_pow] using h

/-- Admissibility as positive lengths with Kraft sum at most one. -/
theorem admissible_iff (hb : 2 ≤ b) {m : ℕ} (L : Fin m → ℕ) :
    Admissible b m L ↔ Pos (List.ofFn L) ∧ K b (List.ofFn L) ≤ 1 := by
  rw [Admissible, pos_ofFn_iff]
  refine and_congr_right fun hp => ⟨fun h => ?_, fun h => ?_⟩
  · rw [udCount_eq] at h
    obtain ⟨⟨c⟩, _⟩ := Nat.card_pos_iff.mp h
    have := kr_le_one_of_injective' hb c.2
    rw [K_ofFn, kr]
    simpa [Tup.val, (c.1 _).property] using this
  · have := ud_pos hb ((pos_ofFn_iff L).mpr hp) h
    rw [ud_ofFn] at this
    rw [udCount_eq]
    exact_mod_cast this

/-- `xi` as an infimum over lists of lengths. -/
theorem xi_eq (hb : 2 ≤ b) (m : ℕ) :
    xi b m = sInf {x : ℝ | ∃ l : List ℕ, l.length = m ∧ Pos l ∧ K b l ≤ 1 ∧
      x = ρ b l} := by
  rw [xi]
  congr 1
  ext x
  constructor
  · rintro ⟨L, hL, rfl⟩
    obtain ⟨hp, hK⟩ := (admissible_iff hb L).mp hL
    exact ⟨List.ofFn L, List.length_ofFn, hp, hK, (ρ_ofFn L).symm⟩
  · rintro ⟨l, rfl, hp, hK, rfl⟩
    refine ⟨l.get, ?_, ?_⟩
    · rw [admissible_iff hb, List.ofFn_get]; exact ⟨hp, hK⟩
    · rw [← ρ_ofFn, List.ofFn_get]

end FourWordPrefixCodeProportionOnEveryFinite

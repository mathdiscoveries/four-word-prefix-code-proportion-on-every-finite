/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import FourWordPrefixCodeProportionOnEveryFinite.Four
public import Mathlib.Data.List.TFAE
public import Mathlib.Tactic.TFAE

set_option autoImplicit false

/-! Lemmas `lem:basic`, `lem:prcount`, `lem:kraft`, and `lem:onestep`
on the core definitions. A word is added at the end of a
profile with `Fin.snoc`; the counts move to the list API through
`finSuccEquivLast`, which sends the last index to `none`. -/

@[expose] public section

namespace FourWordPrefixCodeProportionOnEveryFinite

open Woryna

variable {b : ℕ}

/-! ### Adding a word at the end -/

theorem optLen_eq_snoc {m : ℕ} (P : Fin m → ℕ) (c : ℕ) :
    optLen P c = Fin.snoc (α := fun _ => ℕ) P c ∘ finSuccEquivLast.symm := by
  funext o
  cases o <;> simp [optLen]

theorem udN_snoc {m : ℕ} (P : Fin m → ℕ) (c : ℕ) :
    udN b (Fin.snoc (α := fun _ => ℕ) P c) = udN b (optLen P c) := by
  rw [optLen_eq_snoc, udN_comp]

theorem prN_snoc {m : ℕ} (P : Fin m → ℕ) (c : ℕ) :
    prN b (Fin.snoc (α := fun _ => ℕ) P c) = prN b (optLen P c) := by
  rw [optLen_eq_snoc, prN_comp]

theorem udCount_snoc_cast {m : ℕ} (P : Fin m → ℕ) (c : ℕ) :
    (udCount b (m + 1) (Fin.snoc (α := fun _ => ℕ) P c) : ℝ) =
      ud b (c :: List.ofFn P) := by
  rw [udCount_eq, ← ud_ofFn, ud_perm (ofFn_snoc_perm P c)]

theorem prCount_snoc_cast {m : ℕ} (P : Fin m → ℕ) (c : ℕ) :
    (prCount b (m + 1) (Fin.snoc (α := fun _ => ℕ) P c) : ℝ) =
      pr b (c :: List.ofFn P) := by
  rw [prCount_eq, ← pr_ofFn, pr_perm (ofFn_snoc_perm P c)]

theorem rho_snoc_cast {m : ℕ} (P : Fin m → ℕ) (c : ℕ) :
    ((rho b (m + 1) (Fin.snoc (α := fun _ => ℕ) P c) : ℚ) : ℝ) =
      ρ b (c :: List.ofFn P) := by
  rw [← ρ_ofFn, ρ_perm (ofFn_snoc_perm P c)]

theorem le_of_mem_ofFn {m : ℕ} {P : Fin m → ℕ} {c : ℕ} (hc : ∀ i, P i ≤ c) :
    ∀ a ∈ List.ofFn P, a ≤ c := by
  intro a ha
  obtain ⟨i, rfl⟩ := List.mem_ofFn.mp ha
  exact hc i

/-- The words of a code with one more index, with the last index first:
unique decodability does not see the order. -/
theorem isUD_iff_ext {m : ℕ} {L : Fin (m + 1) → ℕ} (u : Code b (m + 1) L) :
    IsUD u ↔ Function.Injective (cat (ext (fun i : Fin m => (u (Fin.castSucc i)).toList)
      (u (Fin.last m)).toList)) := by
  have h : ext (fun i : Fin m => (u (Fin.castSucc i)).toList) (u (Fin.last m)).toList =
      (fun i => (u i).toList) ∘ finSuccEquivLast.symm := by
    funext o
    cases o with
    | none =>
      show (u (Fin.last m)).toList =
        (fun i => (u i).toList) (finSuccEquivLast.symm (none : Option (Fin m)))
      rw [finSuccEquivLast_symm_none]
    | some i =>
      show (u (Fin.castSucc i)).toList = (fun i => (u i).toList) (finSuccEquivLast.symm (some i))
      rw [finSuccEquivLast_symm_some]
  rw [h, injective_cat_comp]
  rfl

/-! ### `lem:basic` -/

theorem isUD_subtuple_and_of_isPrefixFree (b m : ℕ) (hb : 2 ≤ b) (hm : 1 ≤ m)
    (L : Fin m → ℕ) (hL : ∀ i, 0 < L i) (w : Code b m L) :
    (IsUD w → ∀ (k : ℕ) (f : Fin k → Fin m), StrictMono f →
      IsUD (fun j => w (f j) : Code b k fun j => L (f j))) ∧
    (IsPrefixFree w → IsUD w) := by
  have _ := hb
  have _ := hm
  refine ⟨fun hw k f hf s t hst => ?_, fun hw => ?_⟩
  · have h := hw (s.map f) (t.map f) (by simpa [List.map_map, Function.comp_def] using hst)
    exact List.map_injective_iff.mpr hf.injective h
  · have hpf := (isPrefixFree_iff w).mp hw
    have hinj := hpf.injective fun i h => by
      have h1 := List.Vector.toList_length (w i)
      rw [h] at h1
      have := hL i
      simp at h1
      omega
    intro s t hst
    exact hinj hst

/-! ### `lem:prcount` -/

theorem prCount_snoc (b m : ℕ) (hb : 2 ≤ b) (hm : 1 ≤ m) (P : Fin m → ℕ)
    (hP : ∀ i, 0 < P i) (c : ℕ) (hc : ∀ i, P i ≤ c) :
    (prCount b (m + 1) (Fin.snoc (α := fun _ => ℕ) P c) : ℚ) =
      (b : ℚ) ^ c * slack b m P * prCount b m P := by
  have _ := hm
  have _ := hP
  have h : ((prCount b (m + 1) (Fin.snoc (α := fun _ => ℕ) P c) : ℚ) : ℝ) =
      (((b : ℚ) ^ c * slack b m P * prCount b m P : ℚ) : ℝ) := by
    push_cast
    rw [prCount_snoc_cast, pr_cons hb (le_of_mem_ofFn hc), slack_cast, ← K_ofFn,
      prCount_eq, ← pr_ofFn]
    ring
  exact_mod_cast h

/-! ### `lem:kraft` -/

theorem kraft_mcmillan_tfae (b m : ℕ) (hb : 2 ≤ b) (hm : 1 ≤ m) (L : Fin m → ℕ)
    (hL : ∀ i, 0 < L i) :
    List.TFAE [∃ w : Code b m L, IsUD w, ∃ w : Code b m L, IsPrefixFree w,
      kraft b m L ≤ 1] := by
  tfae_have 1 → 3 := by
    rintro ⟨w, hw⟩
    have h0 : 0 < udCount b m L := by
      unfold udCount
      exact Nat.card_pos_iff.mpr ⟨⟨⟨w, hw⟩⟩, inferInstance⟩
    have h : Admissible b m L := ⟨hL, h0⟩
    have h2 := ((admissible_iff hb L).mp h).2
    rw [K_ofFn, ← kraft_cast] at h2
    exact_mod_cast h2
  tfae_have 3 → 2 := by
    intro h
    have hK : K b (List.ofFn L) ≤ 1 := by
      rw [K_ofFn, ← kraft_cast]
      exact_mod_cast h
    have h1 := pr_pos' hb hK
    rw [pr_ofFn, ← prCount_eq] at h1
    have h2 : 0 < prCount b m L := by exact_mod_cast h1
    unfold prCount at h2
    obtain ⟨⟨w, hw⟩⟩ := (Nat.card_pos_iff.mp h2).1
    exact ⟨w, hw⟩
  tfae_have 2 → 1 := fun ⟨w, hw⟩ =>
    ⟨w, (isUD_subtuple_and_of_isPrefixFree b m hb hm L hL w).2 hw⟩
  tfae_finish

/-! ### `lem:onestep` -/

open Classical in
theorem udN_opt_eq_sum {m : ℕ} (P : Fin m → ℕ) (c : ℕ) :
    udN b (optLen P c) = ∑ v : Tup b P,
      ((words (Fin b) c).filter fun w => Function.Injective (cat (ext v.val w))).card :=
  card_opt P c fun x => Function.Injective (cat x)

open Classical in
theorem udN_eq_card {m : ℕ} (P : Fin m → ℕ) :
    udN b P = (Finset.univ.filter fun v : Tup b P => Function.Injective (cat v.val)).card := by
  rw [udN, Nat.card_eq_fintype_card, Fintype.card_subtype]

open Classical in
/-- Equality in the count of one-word extensions: every word of length `c`
extends every uniquely decodable tuple. -/
theorem udN_opt_eq_iff {m : ℕ} (P : Fin m → ℕ) (c : ℕ) :
    udN b (optLen P c) = udN b P * b ^ c ↔
      ∀ v : Tup b P, Function.Injective (cat v.val) →
        ∀ w : List (Fin b), w.length = c → Function.Injective (cat (ext v.val w)) := by
  have hzero : ∀ v ∈ Finset.univ.filter (fun v : Tup b P => ¬ Function.Injective (cat v.val)),
      ((words (Fin b) c).filter fun w => Function.Injective (cat (ext v.val w))).card = 0 := by
    intro v hv
    rw [Finset.mem_filter] at hv
    rw [Finset.card_eq_zero]
    exact Finset.filter_eq_empty_iff.mpr fun w _ h => hv.2 (injective_of_ext h)
  have hle : ∀ v ∈ Finset.univ.filter (fun v : Tup b P => Function.Injective (cat v.val)),
      ((words (Fin b) c).filter fun w => Function.Injective (cat (ext v.val w))).card ≤
        b ^ c := by
    intro v _
    have := Finset.card_filter_le (words (Fin b) c)
      fun w => Function.Injective (cat (ext v.val w))
    rw [card_words, Fintype.card_fin] at this
    exact this
  rw [udN_opt_eq_sum, ← Finset.sum_filter_add_sum_filter_not Finset.univ
      (fun v : Tup b P => Function.Injective (cat v.val)),
    Finset.sum_eq_zero hzero, add_zero, udN_eq_card, ← smul_eq_mul, ← Finset.sum_const,
    Finset.sum_eq_sum_iff_of_le hle]
  constructor
  · intro h v hv w hw
    have h1 := h v (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv⟩)
    have h2 : (Finset.filter (fun w => Function.Injective (cat (ext v.val w)))
        (words (Fin b) c)).card = (words (Fin b) c).card := by
      rw [card_words, Fintype.card_fin]; exact h1
    exact Finset.card_filter_eq_iff.mp h2 w (mem_words.mpr hw)
  · intro h v hv
    rw [Finset.mem_filter] at hv
    have h2 : (Finset.filter (fun w => Function.Injective (cat (ext v.val w)))
        (words (Fin b) c)).card = (words (Fin b) c).card :=
      Finset.card_filter_eq_iff.mpr fun w hw => h v hv.2 w (mem_words.mp hw)
    rw [card_words, Fintype.card_fin] at h2
    exact h2

/-- The tuple with words `v` and then `w`. -/
def snocTup {m : ℕ} {P : Fin m → ℕ} {c : ℕ} (v : Tup b P) (w : List (Fin b))
    (hw : w.length = c) : Code b (m + 1) (Fin.snoc (α := fun _ => ℕ) P c) := fun i =>
  ⟨ext v.val w (finSuccEquivLast i), by
    induction i using Fin.lastCases with
    | last => simp [ext, hw]
    | cast j => simp [ext, (v j).property]⟩

theorem snocTup_castSucc {m : ℕ} {P : Fin m → ℕ} {c : ℕ} (v : Tup b P) (w : List (Fin b))
    (hw : w.length = c) (i : Fin m) :
    (snocTup v w hw (Fin.castSucc i)).toList = v.val i := by
  change ext v.val w (finSuccEquivLast (Fin.castSucc i)) = v.val i
  rw [finSuccEquivLast_castSucc]
  rfl

theorem snocTup_last {m : ℕ} {P : Fin m → ℕ} {c : ℕ} (v : Tup b P) (w : List (Fin b))
    (hw : w.length = c) : (snocTup v w hw (Fin.last m)).toList = w := by
  change ext v.val w (finSuccEquivLast (Fin.last m)) = w
  rw [finSuccEquivLast_last]
  rfl

/-- The extension condition of `lem:onestep` (b), on tuples. -/
theorem extends_iff {m : ℕ} (P : Fin m → ℕ) (c : ℕ) :
    (∀ v : Code b m P, IsUD v → ∀ w : List.Vector (Fin b) c,
        ∀ u : Code b (m + 1) (Fin.snoc (α := fun _ => ℕ) P c),
          (∀ i : Fin m, (u (Fin.castSucc i)).toList = (v i).toList) →
          (u (Fin.last m)).toList = w.toList → IsUD u) ↔
      ∀ v : Tup b P, Function.Injective (cat v.val) →
        ∀ w : List (Fin b), w.length = c → Function.Injective (cat (ext v.val w)) := by
  constructor
  · intro h v hv w hw
    have hu := h v hv ⟨w, hw⟩ (snocTup v w hw) (fun i => snocTup_castSucc v w hw i)
      (snocTup_last v w hw)
    have := (isUD_iff_ext _).mp hu
    have e : ext (fun i : Fin m => (snocTup v w hw (Fin.castSucc i)).toList)
        (snocTup v w hw (Fin.last m)).toList = ext v.val w := by
      funext o
      cases o with
      | none => exact snocTup_last v w hw
      | some i => exact snocTup_castSucc v w hw i
    rwa [e] at this
  · intro h v hv w u hv' hw'
    rw [isUD_iff_ext]
    have e : ext (fun i : Fin m => (u (Fin.castSucc i)).toList) (u (Fin.last m)).toList =
        ext (Tup.val (b := b) v) w.toList := by
      funext o
      cases o with
      | none => exact hw'
      | some i => exact hv' i
    rw [e]
    exact h v hv w.toList (List.Vector.toList_length w)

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
  have hp : Pos (List.ofFn P) := (pos_ofFn_iff P).mpr hP
  have hcl : ∀ a ∈ List.ofFn P, a ≤ c := le_of_mem_ofFn hc
  have hb0 : (0 : ℝ) < b := by exact_mod_cast (by omega : 0 < b)
  have hB : (0 : ℝ) < (b : ℝ) ^ c := by positivity
  have hK' := ((admissible_iff hb _).mp hadm).2
  have hKc : K b (c :: List.ofFn P) ≤ 1 := by rwa [← K_perm (ofFn_snoc_perm P c)]
  have hc0 : 0 < c := by
    have := hadm.1 (Fin.last m)
    simpa using this
  have hKl : K b (List.ofFn P) < 1 := K_lt_one_of_cons hb hKc
  have hslack : ((slack b m P : ℚ) : ℝ) = 1 - K b (List.ofFn P) := by
    rw [slack_cast, K_ofFn]
  have hsl : ((b : ℝ) ^ c)⁻¹ ≤ 1 - K b (List.ofFn P) := by
    rw [K_cons] at hKc; linarith
  have hud : (udCount b m P : ℝ) = ud b (List.ofFn P) := by rw [udCount_eq, ud_ofFn]
  have hrho : ((rho b m P : ℚ) : ℝ) = ρ b (List.ofFn P) := (ρ_ofFn P).symm
  have hρc := ρ_cons_ge hb hp hc0 hcl hKc
  have hu' := ud_pos hb hp hKl.le
  -- (a)
  have ha1 : ((b : ℚ) ^ c)⁻¹ ≤ slack b m P := by
    have : ((((b : ℚ) ^ c)⁻¹ : ℚ) : ℝ) ≤ ((slack b m P : ℚ) : ℝ) := by
      rw [hslack]; push_cast; exact hsl
    exact_mod_cast this
  have ha3 : udCount b (m + 1) (Fin.snoc (α := fun _ => ℕ) P c) ≤ b ^ c * udCount b m P := by
    have h := ud_cons_le' (b := b) (N := c) hp
    have : (udCount b (m + 1) (Fin.snoc (α := fun _ => ℕ) P c) : ℝ) ≤
        ((b ^ c * udCount b m P : ℕ) : ℝ) := by
      rw [udCount_snoc_cast]
      push_cast
      rw [hud]
      linarith [mul_comm ((b : ℝ) ^ c) (ud b (List.ofFn P))]
    exact_mod_cast this
  refine ⟨⟨ha1, by positivity, ha3, prCount_snoc b m hb hm P hP c hc⟩, ⟨?_, ?_⟩, ?_⟩
  · -- (b), the inequality
    have : ((slack b m P * rho b m P : ℚ) : ℝ) ≤
        ((rho b (m + 1) (Fin.snoc (α := fun _ => ℕ) P c) : ℚ) : ℝ) := by
      rw [Rat.cast_mul, hslack, hrho, rho_snoc_cast,
        mul_comm (1 - K b (List.ofFn P)) (ρ b (List.ofFn P))]
      exact hρc
    exact_mod_cast this
  · -- (b), the equality case
    rw [extends_iff, ← udN_opt_eq_iff, ← udN_snoc]
    have hu := ud_pos hb (pos_cons hc0 hp) hKc
    have hpl := pr_pos' (b := b) hb hKl.le
    have hs : 0 < 1 - K b (List.ofFn P) := by linarith
    have key : ρ b (c :: List.ofFn P) = ρ b (List.ofFn P) * (1 - K b (List.ofFn P)) ↔
        ud b (c :: List.ofFn P) = ud b (List.ofFn P) * (b : ℝ) ^ c := by
      rw [ρ, ρ, pr_cons hb hcl, div_mul_eq_mul_div, div_eq_div_iff hu.ne' hu'.ne']
      constructor
      · intro h
        have h2 : (pr b (List.ofFn P) * (1 - K b (List.ofFn P))) *
            ((b : ℝ) ^ c * ud b (List.ofFn P)) =
            (pr b (List.ofFn P) * (1 - K b (List.ofFn P))) * ud b (c :: List.ofFn P) := by
          linear_combination h
        have h3 := mul_left_cancel₀ (mul_pos hpl hs).ne' h2
        linear_combination (-1 : ℝ) * h3
      · intro h
        rw [h]; ring
    have e1 : ((rho b (m + 1) (Fin.snoc (α := fun _ => ℕ) P c) : ℚ) =
        slack b m P * rho b m P) ↔
        ρ b (c :: List.ofFn P) = ρ b (List.ofFn P) * (1 - K b (List.ofFn P)) := by
      rw [← Rat.cast_inj (α := ℝ), Rat.cast_mul, hslack, hrho, rho_snoc_cast,
        mul_comm (1 - K b (List.ofFn P)) (ρ b (List.ofFn P))]
    have e2 : udN b (Fin.snoc (α := fun _ => ℕ) P c) = udN b P * b ^ c ↔
        ud b (c :: List.ofFn P) = ud b (List.ofFn P) * (b : ℝ) ^ c := by
      rw [ud_ofFn, ← udCount_snoc_cast, udCount_eq]
      norm_cast
    exact e1.trans (key.trans e2.symm)
  · -- (c)
    rintro ⟨i, hi⟩
    have h1 : 1 ∈ List.ofFn P := List.mem_ofFn.mpr ⟨i, hi⟩
    have hcN0 : cN (List.ofFn P) 0 = 1 := by simp [cN, comps]
    have hcN : (1 : ℝ) ≤ cN (List.ofFn P) c := by
      have := cN_le_of_le' hp h1 (Nat.zero_le c)
      rw [hcN0] at this
      exact_mod_cast this
    have hle := ud_cons_le (b := b) (N := c) hp
    refine ⟨?_, ?_⟩
    · have : ((udCount b (m + 1) (Fin.snoc (α := fun _ => ℕ) P c) : ℚ) : ℝ) ≤
          ((((b : ℚ) ^ c - 1) * udCount b m P : ℚ) : ℝ) := by
        push_cast
        rw [udCount_snoc_cast, hud]
        nlinarith [mul_le_mul_of_nonneg_left hcN hu'.le]
      exact_mod_cast this
    · obtain ⟨hden, hρ'⟩ := ρ_cons_ge' hb hp hc0 hcl hKc
      have hA : 0 < ρ b (List.ofFn P) * (1 - K b (List.ofFn P)) :=
        mul_pos (ρ_pos hb hp hKl.le) (by linarith)
      have hD1 : 1 - cN (List.ofFn P) c * ((b : ℝ) ^ c)⁻¹ < 1 := by
        have : 0 < (cN (List.ofFn P) c : ℝ) * ((b : ℝ) ^ c)⁻¹ :=
          mul_pos (by linarith) (by positivity)
        linarith
      have hlt : ρ b (List.ofFn P) * (1 - K b (List.ofFn P)) <
          ρ b (List.ofFn P) * (1 - K b (List.ofFn P)) /
            (1 - cN (List.ofFn P) c * ((b : ℝ) ^ c)⁻¹) := by
        rw [lt_div_iff₀ hden]
        nlinarith [mul_lt_mul_of_pos_left hD1 hA]
      have : ((slack b m P * rho b m P : ℚ) : ℝ) <
          ((rho b (m + 1) (Fin.snoc (α := fun _ => ℕ) P c) : ℚ) : ℝ) := by
        rw [Rat.cast_mul, hslack, hrho, rho_snoc_cast,
          mul_comm (1 - K b (List.ofFn P)) (ρ b (List.ofFn P))]
        exact hlt.trans_le hρ'
      exact_mod_cast this

end FourWordPrefixCodeProportionOnEveryFinite

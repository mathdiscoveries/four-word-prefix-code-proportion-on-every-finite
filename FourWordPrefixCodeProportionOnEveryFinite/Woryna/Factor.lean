/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import FourWordPrefixCodeProportionOnEveryFinite.Woryna.Extend

set_option autoImplicit false

/-! Index sequences of a given total length, and the factors of `C^*`. -/

@[expose] public section

namespace FourWordPrefixCodeProportionOnEveryFinite.Woryna

variable {α ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Index sequences of total length `l`, at most `n` indices. -/
def comps (L : ι → ℕ) : ℕ → ℕ → Finset (List ι)
  | 0, l => if l = 0 then {[]} else ∅
  | n + 1, l => if l = 0 then {[]} else
      Finset.univ.biUnion fun i =>
        if L i ≤ l then (comps L n (l - L i)).image (List.cons i) else ∅

theorem mem_comps {L : ι → ℕ} (hL : ∀ i, 0 < L i) :
    ∀ (n l : ℕ), l ≤ n → ∀ s : List ι, s ∈ comps L n l ↔ (s.map L).sum = l := by
  intro n
  induction n with
  | zero =>
    intro l hl s
    obtain rfl : l = 0 := by omega
    cases s with
    | nil => simp [comps]
    | cons i s => have := hL i; simp [comps]; omega
  | succ n ih =>
    intro l hl s
    by_cases h0 : l = 0
    · subst h0
      cases s with
      | nil => simp [comps]
      | cons i s => have := hL i; simp [comps]; omega
    · cases s with
      | nil =>
        have hn : ([] : List ι) ∉ comps L (n + 1) l := by
          simp only [comps, if_neg h0, Finset.mem_biUnion]
          rintro ⟨i, _, hi⟩
          split_ifs at hi <;> simp at hi
        refine ⟨fun h => absurd h hn, fun h => absurd ?_ h0⟩
        simpa using h.symm
      | cons i s =>
        have hi := hL i
        simp only [comps, h0, ite_false, Finset.mem_biUnion, Finset.mem_univ,
          true_and, List.map_cons, List.sum_cons]
        constructor
        · rintro ⟨j, hj⟩
          split_ifs at hj with hle
          · rw [Finset.mem_image] at hj
            obtain ⟨s', hs', heq⟩ := hj
            obtain ⟨rfl, rfl⟩ := List.cons.inj heq
            have := (ih (l - L j) (by omega) s').mp hs'
            omega
          · simp at hj
        · intro h
          refine ⟨i, ?_⟩
          rw [if_pos (by omega)]
          exact Finset.mem_image_of_mem _
            ((ih (l - L i) (by omega) s).mpr (by omega))

theorem card_comps_le {L : ι → ℕ} (hL : ∀ i, 0 < L i) {β : ℝ} (hβ : 1 ≤ β)
    (hS : ∑ i, (β ^ L i)⁻¹ ≤ 1) :
    ∀ (n l : ℕ), l ≤ n → ((comps L n l).card : ℝ) ≤ β ^ l := by
  intro n
  induction n with
  | zero =>
    intro l hl
    obtain rfl : l = 0 := by omega
    simp [comps]
  | succ n ih =>
    intro l hl
    by_cases h0 : l = 0
    · subst h0; simp [comps]
    · have hβ0 : 0 < β := by linarith
      rw [comps, if_neg h0]
      calc ((Finset.univ.biUnion fun i => if L i ≤ l then
              (comps L n (l - L i)).image (List.cons i) else ∅).card : ℝ)
          ≤ ∑ i, ((if L i ≤ l then
              (comps L n (l - L i)).image (List.cons i) else ∅).card : ℝ) := by
            exact_mod_cast Finset.card_biUnion_le
        _ ≤ ∑ i, β ^ l * (β ^ L i)⁻¹ := by
            refine Finset.sum_le_sum fun i _ => ?_
            have hi := hL i
            split_ifs with hle
            · refine le_trans (Nat.cast_le.mpr Finset.card_image_le) ?_
              refine le_trans (ih (l - L i) (by omega)) ?_
              rw [← div_eq_mul_inv, pow_sub₀ _ hβ0.ne' hle, div_eq_mul_inv]
            · simp; positivity
        _ = β ^ l * ∑ i, (β ^ L i)⁻¹ := by rw [Finset.mul_sum]
        _ ≤ β ^ l * 1 := by gcongr
        _ = β ^ l := mul_one _

/-- A factor of a product lies in a product that overshoots it by less than
one word at each end. -/
theorem exists_short_cover {c : ι → List α} {R : ℕ} (hR : ∀ i, (c i).length ≤ R)
    {v : List α} (hv : v ≠ []) :
    ∀ s : List ι, v <:+: cat c s → ∃ (s' : List ι) (l r : List α),
      cat c s' = l ++ v ++ r ∧ l.length ≤ R ∧ r.length ≤ R := by
  -- trim on the left
  have left : ∀ s : List ι, v <:+: cat c s → ∃ (s' : List ι) (l r : List α),
      cat c s' = l ++ v ++ r ∧ l.length ≤ R := by
    intro s
    induction s with
    | nil => rintro ⟨l, r, h⟩; simp [cat] at h; exact absurd h.2.1 hv
    | cons i s ih =>
      rintro ⟨l, r, h⟩
      by_cases hl : (c i).length ≤ l.length
      · have h' : l ++ (v ++ r) = c i ++ cat c s := by simpa [cat] using h
        have hp : c i <+: l :=
          List.prefix_of_prefix_length_le ⟨_, h'.symm⟩ ⟨_, rfl⟩ hl
        obtain ⟨l', rfl⟩ := hp
        rw [List.append_assoc, List.append_cancel_left_eq] at h'
        exact ih ⟨l', r, by simpa using h'⟩
      · exact ⟨i :: s, l, r, h.symm, by have := hR i; omega⟩
  -- trim on the right
  have right : ∀ (s : List ι) (l r : List α), cat c s = l ++ v ++ r →
      l.length ≤ R → ∃ (s' : List ι) (l r : List α),
      cat c s' = l ++ v ++ r ∧ l.length ≤ R ∧ r.length ≤ R := by
    intro s
    induction s using List.reverseRecOn with
    | nil => intro l r h _; simp [cat] at h; exact absurd h.2.1 hv
    | append_singleton s i ih =>
      intro l r h hl
      have h' : cat c s ++ c i = (l ++ v) ++ r := by simpa [cat] using h
      by_cases hr : (c i).length ≤ r.length
      · have hp : c i <:+ r :=
          List.suffix_of_suffix_length_le ⟨_, h'⟩ ⟨_, rfl⟩ hr
        obtain ⟨r', rfl⟩ := hp
        rw [← List.append_assoc, List.append_cancel_right_eq] at h'
        exact ih l r' h' hl
      · exact ⟨s ++ [i], l, r, h, hl, by have := hR i; omega⟩
  intro s hs
  obtain ⟨s', l, r, h, hl⟩ := left s hs
  exact right s' l r h hl

variable [DecidableEq α]

/-- A finite set containing all length-`k` factors of products. -/
def factors (c : ι → List α) (R k : ℕ) : Finset (List α) :=
  (Finset.range (R + 1)).biUnion fun p =>
    (Finset.range (2 * R + 1)).biUnion fun e =>
      (comps (fun i => (c i).length) (k + e) (k + e)).image fun s =>
        ((cat c s).drop p).take k

theorem length_cat (c : ι → List α) (s : List ι) :
    (cat c s).length = (s.map fun i => (c i).length).sum := by
  simp [cat, List.length_flatten, Function.comp_def]

theorem mem_factors {c : ι → List α} (h0 : ∀ i, 0 < (c i).length) {R k : ℕ}
    (hR : ∀ i, (c i).length ≤ R) (hk : 1 ≤ k) {s : List ι} {v : List α}
    (hv : v <:+: cat c s) (hvk : v.length = k) : v ∈ factors c R k := by
  obtain ⟨s', l, r, h, hl, hr⟩ := exists_short_cover hR
    (List.ne_nil_of_length_pos (by omega)) s hv
  have hlen := congrArg List.length h
  rw [length_cat] at hlen
  simp only [List.length_append, hvk] at hlen
  simp only [factors, Finset.mem_biUnion, Finset.mem_range, Finset.mem_image]
  refine ⟨l.length, by omega, l.length + r.length, by omega, s', ?_, ?_⟩
  · rw [mem_comps h0 _ _ le_rfl]; omega
  · rw [h, List.append_assoc, List.drop_left, ← hvk, List.take_left]

theorem card_factors_le {c : ι → List α} (h0 : ∀ i, 0 < (c i).length) {R k : ℕ}
    {β : ℝ} (hβ : 1 ≤ β) (hS : ∑ i, (β ^ (c i).length)⁻¹ ≤ 1) :
    ((factors c R k).card : ℝ) ≤
      (R + 1) * (2 * R + 1) * β ^ (2 * R) * β ^ k := by
  have hstep : ∀ e ∈ Finset.range (2 * R + 1), ∀ p : ℕ,
      (((comps (fun i => (c i).length) (k + e) (k + e)).image fun s =>
        ((cat c s).drop p).take k).card : ℝ) ≤ β ^ (2 * R) * β ^ k := by
    intro e he p
    rw [Finset.mem_range] at he
    refine le_trans (Nat.cast_le.mpr Finset.card_image_le) ?_
    refine le_trans (card_comps_le h0 hβ hS _ _ le_rfl) ?_
    rw [← pow_add]
    exact pow_le_pow_right₀ hβ (by omega)
  calc ((factors c R k).card : ℝ)
      ≤ ∑ p ∈ Finset.range (R + 1), ∑ e ∈ Finset.range (2 * R + 1),
        (((comps (fun i => (c i).length) (k + e) (k + e)).image fun s =>
          ((cat c s).drop p).take k).card : ℝ) := by
        refine le_trans (Nat.cast_le.mpr Finset.card_biUnion_le) ?_
        push_cast
        refine Finset.sum_le_sum fun p _ => ?_
        exact_mod_cast Finset.card_biUnion_le
    _ ≤ ∑ p ∈ Finset.range (R + 1), ∑ e ∈ Finset.range (2 * R + 1),
        β ^ (2 * R) * β ^ k :=
        Finset.sum_le_sum fun p _ => Finset.sum_le_sum fun e he => hstep e he p
    _ = (R + 1) * (2 * R + 1) * β ^ (2 * R) * β ^ k := by
        simp; ring

end FourWordPrefixCodeProportionOnEveryFinite.Woryna

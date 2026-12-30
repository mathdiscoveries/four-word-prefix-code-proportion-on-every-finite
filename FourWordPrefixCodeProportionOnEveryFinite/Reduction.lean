/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import FourWordPrefixCodeProportionOnEveryFinite.Bridge

set_option autoImplicit false

/-! Theorem B, the longest-word reduction, on the core definitions. The
infimum steps follow the list reduction lemmas;
Lemma 1 and the density limit (Lemma 2, Corollary 2.1) use
`ρ_cons_ge` and `eventually_ρ_cons_le`. -/

@[expose] public section

namespace FourWordPrefixCodeProportionOnEveryFinite

open Woryna

variable {b : ℕ}

theorem pos_tail {a : ℕ} {l : List ℕ} (h : Pos (a :: l)) : Pos l :=
  fun x hx => h x (List.mem_cons_of_mem _ hx)

theorem pos_cons {a : ℕ} {l : List ℕ} (ha : 0 < a) (h : Pos l) : Pos (a :: l) := by
  intro x hx
  rcases List.mem_cons.mp hx with rfl | hx
  · exact ha
  · exact h x hx

theorem K_replicate_lt' (hb : 2 ≤ b) (m : ℕ) : K b (List.replicate m (m + 1)) < 1 := by
  rw [K_replicate]
  have h : m < b ^ (m + 1) :=
    lt_trans (Nat.lt_succ_self m) (Nat.lt_pow_self (by omega))
  have hb0 : (0 : ℝ) < b := by exact_mod_cast (by omega : 0 < b)
  rw [← div_eq_mul_inv, div_lt_one (by positivity)]
  exact_mod_cast h

theorem pos_replicate' (m a : ℕ) (ha : 0 < a) : Pos (List.replicate m a) := by
  intro x hx
  rw [List.eq_of_mem_replicate hx]; exact ha

theorem xi_le_ρ (hb : 2 ≤ b) {l : List ℕ} (hp : Pos l) (hK : K b l ≤ 1) :
    xi b l.length ≤ ρ b l := by
  rw [xi_eq hb]
  refine csInf_le ⟨0, ?_⟩ ⟨l, rfl, hp, hK, rfl⟩
  rintro x ⟨l', _, _, _, rfl⟩
  exact ρ_nonneg b l'

theorem le_xi_of (hb : 2 ≤ b) {m : ℕ} {r : ℝ}
    (h : ∀ l : List ℕ, l.length = m → Pos l → Desc l → K b l ≤ 1 → r ≤ ρ b l) :
    r ≤ xi b m := by
  rw [xi_eq hb]
  refine le_csInf ⟨_, List.replicate m (m + 1), by simp,
    pos_replicate' _ _ (by omega), (K_replicate_lt' hb m).le, rfl⟩ ?_
  rintro x ⟨l, hl, hp, hK, rfl⟩
  obtain ⟨l', hperm, hd⟩ := exists_desc l
  rw [ρ_perm hperm]
  exact h l' (by rw [← hperm.length_eq, hl])
    (fun a ha => hp a (hperm.mem_iff.mpr ha)) hd (by rwa [← K_perm hperm])

/-- Lower half of Theorem B, for descending lists. -/
theorem le_xi_succ_of (hb : 2 ≤ b) {m : ℕ} {r : ℝ}
    (h : ∀ l : List ℕ, l.length = m → Pos l → Desc l → K b l < 1 →
      r ≤ (1 - K b l) * ρ b l) :
    r ≤ xi b (m + 1) := by
  refine le_xi_of hb ?_
  intro l hl hp hd hK
  cases l with
  | nil => simp at hl
  | cons N l =>
    replace hd := List.pairwise_cons.mp hd
    have hK' := K_lt_one_of_cons hb hK
    refine (h l (by simpa using hl) (pos_tail hp) hd.2 hK').trans ?_
    rw [mul_comm]
    exact ρ_cons_ge hb (pos_tail hp) (hp N List.mem_cons_self)
      (fun a ha => hd.1 a ha) hK

theorem eventually_K_cons_lt' (hb : 2 ≤ b) {l : List ℕ} (hK : K b l < 1) :
    ∀ᶠ N in Filter.atTop, K b (N :: l) < 1 := by
  have hb1 : (1 : ℝ) < b := by exact_mod_cast (by omega : 1 < b)
  have h0 : Filter.Tendsto (fun N : ℕ => ((b : ℝ)⁻¹) ^ N) Filter.atTop (nhds 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) (inv_lt_one_of_one_lt₀ hb1)
  filter_upwards [h0.eventually (gt_mem_nhds (show 0 < 1 - K b l by linarith))]
    with N hN
  rw [K_cons, ← inv_pow]; linarith

/-- Iterated longest-word upper bound, list form, on `xi`. -/
theorem xi_add_le' (hb : 2 ≤ b) : ∀ (t : ℕ) {l : List ℕ}, 1 ≤ t → Pos l →
    K b l < 1 → xi b (l.length + t) ≤ (1 - K b l) ^ t * ρ b l := by
  intro t
  induction t with
  | zero => intro l h; omega
  | succ t ih =>
    intro l _ hp hK
    have h1K : 0 < 1 - K b l := by linarith
    have hbound : ∀ ε : ℝ, 0 < ε → ε < 1 →
        xi b (l.length + (t + 1)) * (1 - ε) ≤ (1 - K b l) ^ (t + 1) * ρ b l := by
      intro ε hε hε1
      have h1ε : 0 < 1 - ε := by linarith
      obtain ⟨N, h1, h2, h3⟩ := ((eventually_ρ_cons_le hb hp hK hε hε1).and
        ((eventually_K_cons_lt' hb hK).and (Filter.eventually_ge_atTop 1))).exists
      have hp' : Pos (N :: l) := pos_cons (by omega) hp
      have hKle : K b l ≤ K b (N :: l) := by
        rw [K_cons]
        have : 0 ≤ ((b : ℝ) ^ N)⁻¹ := by positivity
        linarith
      have hx : xi b (l.length + (t + 1)) ≤ (1 - K b (N :: l)) ^ t * ρ b (N :: l) := by
        rcases Nat.eq_zero_or_pos t with rfl | ht
        · simpa using xi_le_ρ hb hp' h2.le
        · have := ih ht hp' h2
          rwa [List.length_cons, add_assoc, add_comm 1 t] at this
      have hpw : (1 - K b (N :: l)) ^ t ≤ (1 - K b l) ^ t :=
        pow_le_pow_left₀ (by linarith) (by linarith) t
      have h4 : xi b (l.length + (t + 1)) ≤
          (1 - K b l) ^ t * (ρ b l * (1 - K b l) / (1 - ε)) :=
        hx.trans (mul_le_mul hpw h1 (ρ_nonneg b _) (by positivity))
      calc xi b (l.length + (t + 1)) * (1 - ε)
          ≤ (1 - K b l) ^ t * (ρ b l * (1 - K b l) / (1 - ε)) * (1 - ε) :=
            mul_le_mul_of_nonneg_right h4 h1ε.le
        _ = (1 - K b l) ^ (t + 1) * ρ b l := by
            rw [pow_succ]; field_simp
    have hlim : Filter.Tendsto (fun ε : ℝ => xi b (l.length + (t + 1)) * (1 - ε))
        (nhdsWithin 0 (Set.Ioi 0)) (nhds (xi b (l.length + (t + 1)))) := by
      have : Filter.Tendsto (fun ε : ℝ => xi b (l.length + (t + 1)) * (1 - ε))
          (nhds 0) (nhds (xi b (l.length + (t + 1)) * (1 - 0))) :=
        (Continuous.tendsto (by fun_prop) 0)
      rw [sub_zero, mul_one] at this
      exact this.mono_left nhdsWithin_le_nhds
    refine le_of_tendsto hlim ?_
    filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < 1 by norm_num)] with ε hε
    exact hbound ε hε.1 hε.2

/-- The right side of Theorem B as a set over lists. -/
theorem rset_eq (b m : ℕ) :
    {r : ℝ | ∃ L : Fin m → ℕ, (∀ i, 0 < L i) ∧
      kraft b m L < 1 ∧ r = slack b m L * rho b m L} =
    {x : ℝ | ∃ l : List ℕ, l.length = m ∧ Pos l ∧ K b l < 1 ∧
      x = (1 - K b l) * ρ b l} := by
  ext x
  constructor
  · rintro ⟨L, hp, hK, rfl⟩
    refine ⟨List.ofFn L, List.length_ofFn, (pos_ofFn_iff L).mpr hp,
      (K_lt_one_iff L).mpr hK, ?_⟩
    exact_mod_cast (fval_ofFn L).symm
  · rintro ⟨l, rfl, hp, hK, rfl⟩
    have hf := fval_ofFn (b := b) l.get
    rw [List.ofFn_get] at hf
    refine ⟨l.get, (pos_ofFn_iff l.get).mp (by rw [List.ofFn_get]; exact hp),
      (K_lt_one_iff l.get).mp (by rw [List.ofFn_get]; exact hK), ?_⟩
    exact_mod_cast hf

/-- Theorem B. -/
theorem xi_succ_eq (hb : 2 ≤ b) {m : ℕ} (hm : 1 ≤ m) :
    xi b (m + 1) = sInf {r : ℝ | ∃ L : Fin m → ℕ, (∀ i, 0 < L i) ∧
      kraft b m L < 1 ∧ r = slack b m L * rho b m L} := by
  rw [rset_eq b m]
  have hbdd : BddBelow {x : ℝ | ∃ l : List ℕ, l.length = m ∧ Pos l ∧ K b l < 1 ∧
      x = (1 - K b l) * ρ b l} := by
    refine ⟨0, ?_⟩
    rintro x ⟨l, _, _, hK, rfl⟩
    exact mul_nonneg (by linarith) (ρ_nonneg b l)
  apply le_antisymm
  · refine le_csInf ⟨_, List.replicate m (m + 1), by simp,
      pos_replicate' _ _ (by omega), K_replicate_lt' hb m, rfl⟩ ?_
    rintro x ⟨l, rfl, hp, hK, rfl⟩
    simpa using xi_add_le' hb 1 le_rfl hp hK
  · refine le_xi_succ_of hb fun l hl hp _ hK => ?_
    exact csInf_le hbdd ⟨l, hl, hp, hK, rfl⟩

/-- Theorem B (i): existential finitary lower bound; the proof constructs the witness `L` by sorting `L'` and deleting a longest entry. -/
theorem exists_slack_mul_rho_le (hb : 2 ≤ b) (m : ℕ) (L' : Fin (m + 1) → ℕ)
    (hL' : Admissible b (m + 1) L') : ∃ L : Fin m → ℕ, (∀ i, 0 < L i) ∧
      kraft b m L < 1 ∧ slack b m L * rho b m L ≤ rho b (m + 1) L' := by
  obtain ⟨hp, hK⟩ := (admissible_iff hb L').mp hL'
  obtain ⟨l', hperm, hd⟩ := exists_desc (List.ofFn L')
  have hlen : l'.length = m + 1 := by rw [← hperm.length_eq, List.length_ofFn]
  have hp' : Pos l' := fun a ha => hp a (hperm.mem_iff.mpr ha)
  have hK' : K b l' ≤ 1 := by rwa [← K_perm hperm]
  cases l' with
  | nil => simp at hlen
  | cons N l =>
    have hd' := List.pairwise_cons.mp hd
    obtain ⟨L, hL⟩ := exists_ofFn_eq l (by simpa using hlen)
    have hKl := K_lt_one_of_cons hb hK'
    have hρ := ρ_cons_ge hb (pos_tail hp') (hp' N List.mem_cons_self)
      (fun a ha => hd'.1 a ha) hK'
    refine ⟨L, (pos_ofFn_iff L).mp (by rw [hL]; exact pos_tail hp'),
      (K_lt_one_iff L).mp (by rw [hL]; exact hKl), ?_⟩
    have h1 : ((slack b m L : ℚ) : ℝ) * ((rho b m L : ℚ) : ℝ) ≤
        ((rho b (m + 1) L' : ℚ) : ℝ) := by
      rw [← fval_ofFn, ← ρ_ofFn, ρ_perm hperm, hL, mul_comm]
      exact hρ
    exact_mod_cast h1

theorem ofFn_snoc_perm {m : ℕ} (L : Fin m → ℕ) (c : ℕ) :
    (List.ofFn (Fin.snoc (α := fun _ => ℕ) L c)).Perm (c :: List.ofFn L) := by
  rw [List.ofFn_succ', List.concat_eq_append]
  simp only [Fin.snoc_castSucc, Fin.snoc_last]
  exact List.perm_append_singleton c (List.ofFn L)

/-- Theorem B (ii): density. -/
theorem exists_rho_snoc_lt' (hb : 2 ≤ b) (m : ℕ) (L : Fin m → ℕ)
    (hpos : ∀ i, 0 < L i) (hK : kraft b m L < 1) (ε : ℚ) (hε : 0 < ε) :
    ∃ c : ℕ, Admissible b (m + 1) (Fin.snoc (α := fun _ => ℕ) L c) ∧
      rho b (m + 1) (Fin.snoc (α := fun _ => ℕ) L c) <
        slack b m L * rho b m L + ε := by
  have hp : Pos (List.ofFn L) := (pos_ofFn_iff L).mpr hpos
  have hKl : K b (List.ofFn L) < 1 := (K_lt_one_iff L).mpr hK
  have he0 : (0 : ℝ) < ε := by exact_mod_cast hε
  obtain ⟨δ, hδ⟩ : ∃ δ : ℝ, δ = (ε : ℝ) / ((ε : ℝ) + 2) := ⟨_, rfl⟩
  have hδ0 : 0 < δ := by rw [hδ]; positivity
  have hδ1 : δ < 1 := by rw [hδ, div_lt_one (by linarith)]; linarith
  obtain ⟨N, h1, h2, h3⟩ := ((eventually_ρ_cons_le hb hp hKl hδ0 hδ1).and
    ((eventually_K_cons_lt' hb hKl).and (Filter.eventually_ge_atTop 1))).exists
  have hperm := ofFn_snoc_perm L N
  have hpN : Pos (N :: List.ofFn L) := pos_cons (by omega) hp
  refine ⟨N, ?_, ?_⟩
  · rw [admissible_iff hb]
    exact ⟨fun a ha => hpN a (hperm.mem_iff.mp ha), by rw [K_perm hperm]; exact h2.le⟩
  · set A := ρ b (List.ofFn L) * (1 - K b (List.ofFn L)) with hA
    have hA0 : 0 ≤ A := mul_nonneg (ρ_nonneg b _) (by linarith)
    have hA1 : A ≤ 1 := by
      have h5 := ρ_le_one (b := b) hp
      have h6 := K_nonneg b (List.ofFn L)
      rw [hA]; nlinarith [ρ_nonneg b (List.ofFn L)]
    have h1δ : 1 - δ = 2 / ((ε : ℝ) + 2) := by
      rw [hδ, eq_div_iff (by linarith), sub_mul, div_mul_cancel₀ _ (by linarith)]
      ring
    have key : A / (1 - δ) < A + ε := by
      rw [h1δ, div_div_eq_mul_div, div_lt_iff₀ (by norm_num : (0 : ℝ) < 2)]
      nlinarith [mul_le_mul_of_nonneg_right hA1 he0.le]
    have h4 : ((rho b (m + 1) (Fin.snoc (α := fun _ => ℕ) L N) : ℚ) : ℝ) <
        ((slack b m L : ℚ) : ℝ) * ((rho b m L : ℚ) : ℝ) + ((ε : ℚ) : ℝ) := by
      rw [← ρ_ofFn, ρ_perm hperm, ← fval_ofFn, mul_comm (1 - K b (List.ofFn L))]
      exact lt_of_le_of_lt h1 key
    exact_mod_cast h4

end FourWordPrefixCodeProportionOnEveryFinite

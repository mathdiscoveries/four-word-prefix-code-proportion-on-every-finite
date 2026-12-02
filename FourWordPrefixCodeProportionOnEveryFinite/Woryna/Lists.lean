/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import FourWordPrefixCodeProportionOnEveryFinite.Woryna.Counts

set_option autoImplicit false

/-! Length profiles as lists: the same counts, and one-word steps at `::`. -/

@[expose] public section

namespace FourWordPrefixCodeProportionOnEveryFinite.Woryna

noncomputable def ud (b : ℕ) (l : List ℕ) : ℝ := udN b l.get
noncomputable def pr (b : ℕ) (l : List ℕ) : ℝ := prN b l.get
noncomputable def K (b : ℕ) (l : List ℕ) : ℝ := kr b l.get
noncomputable def ρ (b : ℕ) (l : List ℕ) : ℝ := pr b l / ud b l
/-- Number of index sequences of total length `N`. -/
def cN (l : List ℕ) (N : ℕ) : ℕ := (comps l.get N N).card

/-- All lengths positive. -/
def Pos (l : List ℕ) : Prop := ∀ a ∈ l, 0 < a

theorem Pos.get {l : List ℕ} (h : Pos l) (i : Fin l.length) : 0 < l.get i :=
  h _ (List.get_mem l i)

theorem get_cons (N : ℕ) (l : List ℕ) :
    (N :: l).get = optLen l.get N ∘ finSuccEquiv l.length := by
  funext i
  refine Fin.cases ?_ (fun j => ?_) i
  · simp [optLen]
  · simp [optLen]

theorem exists_equiv_of_perm {l l' : List ℕ} (h : l.Perm l') :
    ∃ e : Fin l.length ≃ Fin l'.length, l.get = l'.get ∘ e := by
  induction h with
  | nil => exact ⟨Equiv.refl _, rfl⟩
  | cons x _ ih =>
    rename_i l₁ l₂ _
    obtain ⟨e, he⟩ := ih
    refine ⟨(finSuccEquiv _).trans ((Equiv.optionCongr e).trans
      (finSuccEquiv _).symm), ?_⟩
    funext i
    refine Fin.cases ?_ (fun j => ?_) i
    · simp
    · have := congrFun he j
      simpa using this
  | swap x y l =>
    refine ⟨Equiv.swap (⟨0, by simp⟩ : Fin (l.length + 2)) ⟨1, by simp⟩, ?_⟩
    funext i
    rcases i with ⟨i, hi⟩
    match i, hi with
    | 0, _ => simp [Equiv.swap_apply_left]
    | 1, _ => simp [Equiv.swap_apply_right]
    | i + 2, hi =>
      have h1 : (⟨i + 2, hi⟩ : Fin (l.length + 2)) ≠ ⟨0, by simp⟩ := by simp
      have h2 : (⟨i + 2, hi⟩ : Fin (l.length + 2)) ≠ ⟨1, by simp⟩ := by simp
      have h3 := Equiv.swap_apply_of_ne_of_ne h1 h2
      simp only [Function.comp_apply]
      erw [h3]
      rfl
  | trans _ _ ih₁ ih₂ =>
    obtain ⟨e₁, h₁⟩ := ih₁
    obtain ⟨e₂, h₂⟩ := ih₂
    exact ⟨e₁.trans e₂, by rw [h₁, h₂]; rfl⟩

theorem ud_perm {b : ℕ} {l l' : List ℕ} (h : l.Perm l') : ud b l = ud b l' := by
  obtain ⟨e, he⟩ := exists_equiv_of_perm h
  rw [ud, ud, he, udN_comp]

theorem pr_perm {b : ℕ} {l l' : List ℕ} (h : l.Perm l') : pr b l = pr b l' := by
  obtain ⟨e, he⟩ := exists_equiv_of_perm h
  rw [pr, pr, he, prN_comp]

theorem K_perm {b : ℕ} {l l' : List ℕ} (h : l.Perm l') : K b l = K b l' := by
  obtain ⟨e, he⟩ := exists_equiv_of_perm h
  rw [K, K, kr, kr, he]
  exact Equiv.sum_comp e fun i => ((b : ℝ) ^ l'.get i)⁻¹

theorem ρ_perm {b : ℕ} {l l' : List ℕ} (h : l.Perm l') : ρ b l = ρ b l' := by
  rw [ρ, ρ, ud_perm h, pr_perm h]

theorem K_nil (b : ℕ) : K b [] = 0 := by simp [K, kr]

theorem K_cons (b N : ℕ) (l : List ℕ) : K b (N :: l) = K b l + ((b : ℝ) ^ N)⁻¹ := by
  rw [K, K, kr, kr, add_comm]
  exact Fin.sum_univ_succ (n := l.length)
    (fun i => ((b : ℝ) ^ ((N :: l).get i))⁻¹)

theorem K_append (b : ℕ) (l l' : List ℕ) : K b (l ++ l') = K b l + K b l' := by
  induction l with
  | nil => simp [K_nil]
  | cons a l ih => rw [List.cons_append, K_cons, K_cons, ih]; ring

theorem K_nonneg (b : ℕ) (l : List ℕ) : 0 ≤ K b l := by
  rw [K, kr]
  exact Finset.sum_nonneg fun _ _ => by positivity

theorem K_replicate (b j a : ℕ) :
    K b (List.replicate j a) = j * ((b : ℝ) ^ a)⁻¹ := by
  induction j with
  | zero => simp [K_nil]
  | succ j ih => rw [List.replicate_succ, K_cons, ih]; push_cast; ring

variable {b : ℕ}

/-- (F1). -/
theorem pr_cons (hb : 2 ≤ b) {N : ℕ} {l : List ℕ} (h : ∀ a ∈ l, a ≤ N) :
    pr b (N :: l) = pr b l * ((b : ℝ) ^ N * (1 - K b l)) := by
  rw [pr, pr, get_cons, prN_comp, prN_opt hb _ _ fun i => h _ (List.get_mem l i)]
  rfl

/-- (F3). -/
theorem ud_cons_le {N : ℕ} {l : List ℕ} (h : Pos l) :
    ud b (N :: l) ≤ ud b l * ((b : ℝ) ^ N - cN l N) := by
  rw [ud, ud, get_cons, udN_comp]
  exact udN_opt_le _ h.get N

theorem ud_nonneg (b : ℕ) (l : List ℕ) : 0 ≤ ud b l := Nat.cast_nonneg _
theorem pr_nonneg (b : ℕ) (l : List ℕ) : 0 ≤ pr b l := Nat.cast_nonneg _

/-- (F2). -/
theorem ud_cons_le' {N : ℕ} {l : List ℕ} (h : Pos l) :
    ud b (N :: l) ≤ ud b l * (b : ℝ) ^ N := by
  refine (ud_cons_le h).trans ?_
  have : (0 : ℝ) ≤ cN l N := Nat.cast_nonneg _
  exact mul_le_mul_of_nonneg_left (by linarith) (ud_nonneg b l)

theorem pr_nil : pr b [] = 1 := by
  rw [pr, prN]
  have : Nat.card {c : Tup b ([] : List ℕ).get // PF c.val} = 1 := by
    rw [Nat.card_eq_one_iff_unique]
    refine ⟨⟨fun x y => Subtype.ext (funext fun i => i.elim0)⟩,
      ⟨⟨fun i => i.elim0, fun i => i.elim0⟩⟩⟩
  rw [this]; simp

theorem ud_nil : ud b [] = 1 := by
  rw [ud, udN]
  have : Nat.card {c : Tup b ([] : List ℕ).get //
      Function.Injective (cat c.val)} = 1 := by
    rw [Nat.card_eq_one_iff_unique]
    refine ⟨⟨fun x y => Subtype.ext (funext fun i => i.elim0)⟩,
      ⟨⟨fun i => i.elim0, fun s t _ => ?_⟩⟩⟩
    have h : ∀ u : List (Fin ([] : List ℕ).length), u = [] := fun u =>
      List.eq_nil_iff_forall_not_mem.mpr fun i => i.elim0
    rw [h s, h t]
  rw [this]; simp

/-- Prefix-free nonempty words are uniquely decodable. -/
theorem PF.injective {α ι : Type*} {c : ι → List α} (h : PF c)
    (h0 : ∀ i, c i ≠ []) : Function.Injective (cat c) := by
  refine Dangling.injective (D := []) ⟨h0, by simp, ?_, by simp, by simp⟩
  intro i j hij hp
  exact absurd (h i j hp) hij

theorem prN_le_udN {ι : Type*} [Fintype ι] (L : ι → ℕ) (hL : ∀ i, 0 < L i) :
    prN b L ≤ udN b L := by
  refine Nat.card_le_card_of_injective
    (fun c => ⟨c.1, c.2.injective fun i hi => ?_⟩) ?_
  · have h1 := (c.1 i).property
    have h2 : (c.1 i).val = [] := hi
    rw [h2] at h1
    have := hL i
    simp at h1
    omega
  · intro c c' h
    exact Subtype.ext (congrArg (fun x => x.val) h)

theorem pr_le_ud {l : List ℕ} (h : Pos l) : pr b l ≤ ud b l := by
  rw [pr, ud]; exact_mod_cast prN_le_udN _ h.get

theorem ρ_le_one {l : List ℕ} (h : Pos l) : ρ b l ≤ 1 :=
  div_le_one_of_le₀ (pr_le_ud h) (ud_nonneg b l)

theorem ρ_nonneg (b : ℕ) (l : List ℕ) : 0 ≤ ρ b l :=
  div_nonneg (pr_nonneg b l) (ud_nonneg b l)

/-- Sorted from the longest word to the shortest. -/
abbrev Desc (l : List ℕ) : Prop := l.Pairwise (· ≥ ·)

theorem K_lt_one_of_cons (hb : 2 ≤ b) {N : ℕ} {l : List ℕ} (h : K b (N :: l) ≤ 1) :
    K b l < 1 := by
  rw [K_cons] at h
  have hb0 : (0 : ℝ) < b := by exact_mod_cast (by omega : 0 < b)
  have : 0 < ((b : ℝ) ^ N)⁻¹ := by positivity
  linarith

theorem pr_pos (hb : 2 ≤ b) : ∀ {l : List ℕ}, Desc l → K b l ≤ 1 → 0 < pr b l := by
  intro l
  induction l with
  | nil => intro _ _; rw [pr_nil]; norm_num
  | cons N l ih =>
    intro hd hK
    have hb0 : (0 : ℝ) < b := by exact_mod_cast (by omega : 0 < b)
    have hK' := K_lt_one_of_cons hb hK
    replace hd := List.pairwise_cons.mp hd
    rw [pr_cons hb fun a ha => hd.1 a ha]
    have h1 := ih hd.2 hK'.le
    have h2 : 0 < 1 - K b l := by linarith
    positivity

theorem exists_desc (l : List ℕ) : ∃ l', l.Perm l' ∧ Desc l' := by
  refine ⟨l.insertionSort (· ≥ ·), (List.perm_insertionSort _ l).symm, ?_⟩
  exact List.pairwise_insertionSort (· ≥ ·) l

theorem pr_pos' (hb : 2 ≤ b) {l : List ℕ} (hK : K b l ≤ 1) : 0 < pr b l := by
  obtain ⟨l', hp, hd⟩ := exists_desc l
  rw [pr_perm hp]
  exact pr_pos hb hd (by rwa [← K_perm hp])

theorem ud_pos (hb : 2 ≤ b) {l : List ℕ} (h : Pos l) (hK : K b l ≤ 1) :
    0 < ud b l := (pr_pos' hb hK).trans_le (pr_le_ud h)

theorem ρ_pos (hb : 2 ≤ b) {l : List ℕ} (h : Pos l) (hK : K b l ≤ 1) :
    0 < ρ b l := div_pos (pr_pos' hb hK) (ud_pos hb h hK)

/-- One longest word multiplies `ρ` by at least `1 - K`. -/
theorem ρ_cons_ge (hb : 2 ≤ b) {N : ℕ} {l : List ℕ} (hl : Pos l) (hN : 0 < N)
    (h : ∀ a ∈ l, a ≤ N) (hK : K b (N :: l) ≤ 1) :
    ρ b l * (1 - K b l) ≤ ρ b (N :: l) := by
  have hK' := K_lt_one_of_cons hb hK
  have hp : Pos (N :: l) := by
    intro a ha
    rcases List.mem_cons.mp ha with rfl | ha
    · exact hN
    · exact hl a ha
  have hb0 : (0 : ℝ) < b := by exact_mod_cast (by omega : 0 < b)
  have hu := ud_pos hb hp hK
  have hu' := ud_pos hb hl hK'.le
  rw [ρ, ρ, pr_cons hb h, div_mul_eq_mul_div, div_le_div_iff₀ hu' hu]
  have h2 : 0 ≤ pr b l * (1 - K b l) :=
    mul_nonneg (pr_nonneg b l) (by linarith)
  calc pr b l * (1 - K b l) * ud b (N :: l)
      ≤ pr b l * (1 - K b l) * (ud b l * (b : ℝ) ^ N) :=
        mul_le_mul_of_nonneg_left (ud_cons_le' hl) h2
    _ = pr b l * ((b : ℝ) ^ N * (1 - K b l)) * ud b l := by ring

/-- The same with the (F3) factor, for a known bound on the count of products. -/
theorem ρ_cons_ge' (hb : 2 ≤ b) {N : ℕ} {l : List ℕ} (hl : Pos l) (hN : 0 < N)
    (h : ∀ a ∈ l, a ≤ N) (hK : K b (N :: l) ≤ 1) :
    0 < 1 - cN l N * ((b : ℝ) ^ N)⁻¹ ∧
    ρ b l * (1 - K b l) / (1 - cN l N * ((b : ℝ) ^ N)⁻¹) ≤ ρ b (N :: l) := by
  have hK' := K_lt_one_of_cons hb hK
  have hp : Pos (N :: l) := by
    intro a ha
    rcases List.mem_cons.mp ha with rfl | ha
    · exact hN
    · exact hl a ha
  have hb0 : (0 : ℝ) < b := by exact_mod_cast (by omega : 0 < b)
  have hP : (0 : ℝ) < (b : ℝ) ^ N := by positivity
  have hu := ud_pos hb hp hK
  have hu' := ud_pos hb hl hK'.le
  have hle := ud_cons_le (b := b) (N := N) hl
  have hfac : (b : ℝ) ^ N - cN l N = (b : ℝ) ^ N * (1 - cN l N * ((b : ℝ) ^ N)⁻¹) := by
    field_simp
  have hpos : 0 < (b : ℝ) ^ N - cN l N := by
    by_contra hcon
    push Not at hcon
    have := mul_nonpos_of_nonneg_of_nonpos hu'.le hcon
    linarith
  have hd : 0 < 1 - cN l N * ((b : ℝ) ^ N)⁻¹ := by
    rw [hfac] at hpos
    by_contra hcon
    push Not at hcon
    have := mul_nonpos_of_nonneg_of_nonpos hP.le hcon
    linarith
  refine ⟨hd, ?_⟩
  rw [ρ, ρ, pr_cons hb h, div_mul_eq_mul_div, div_div, div_le_div_iff₀
    (mul_pos hu' hd) hu]
  have h2 : 0 ≤ pr b l * (1 - K b l) :=
    mul_nonneg (pr_nonneg b l) (by linarith)
  calc pr b l * (1 - K b l) * ud b (N :: l)
      ≤ pr b l * (1 - K b l) * (ud b l * ((b : ℝ) ^ N - cN l N)) :=
        mul_le_mul_of_nonneg_left hle h2
    _ = pr b l * ((b : ℝ) ^ N * (1 - K b l)) *
          (ud b l * (1 - cN l N * ((b : ℝ) ^ N)⁻¹)) := by rw [hfac]; ring

/-- **Corollary 2.1** for `ρ`, the half that is used. -/
theorem eventually_ρ_cons_le (hb : 2 ≤ b) {l : List ℕ} (hl : Pos l)
    (hK : K b l < 1) {ε : ℝ} (hε : 0 < ε) (hε1 : ε < 1) :
    ∀ᶠ N in Filter.atTop,
      ρ b (N :: l) ≤ ρ b l * (1 - K b l) / (1 - ε) := by
  have hev := eventually_udN_opt_ge hb l.get hl.get hK hε
  have hmax : ∀ᶠ N in Filter.atTop, ∀ a ∈ l, a ≤ N := by
    filter_upwards [Filter.eventually_ge_atTop l.sum] with N hN a ha
    exact (List.single_le_sum (by simp) a ha).trans hN
  filter_upwards [hev, hmax] with N hN hm
  have hb0 : (0 : ℝ) < b := by exact_mod_cast (by omega : 0 < b)
  have hP : (0 : ℝ) < (b : ℝ) ^ N := by positivity
  have hu' := ud_pos hb hl hK.le
  have h1 : ud b l * ((1 - ε) * (b : ℝ) ^ N) ≤ ud b (N :: l) := by
    rw [ud, ud, get_cons, udN_comp]; exact hN
  have h1ε : 0 < 1 - ε := by linarith
  have hden : 0 < ud b l * ((1 - ε) * (b : ℝ) ^ N) := by positivity
  have h2 : 0 ≤ pr b l * ((b : ℝ) ^ N * (1 - K b l)) :=
    mul_nonneg (pr_nonneg b l) (mul_nonneg hP.le (by linarith))
  rw [ρ, ρ, pr_cons hb hm]
  calc pr b l * ((b : ℝ) ^ N * (1 - K b l)) / ud b (N :: l)
      ≤ pr b l * ((b : ℝ) ^ N * (1 - K b l)) /
          (ud b l * ((1 - ε) * (b : ℝ) ^ N)) :=
        div_le_div_of_nonneg_left h2 hden h1
    _ = pr b l / ud b l * (1 - K b l) / (1 - ε) := by
        field_simp

end FourWordPrefixCodeProportionOnEveryFinite.Woryna

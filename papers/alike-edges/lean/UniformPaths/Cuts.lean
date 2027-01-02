import Mathlib

/-!
# A sum over all cuts

Nodes are joined by weighted edges, and every cut has weight `0` or at least `κ`. Then the sum of
`exp (-t W(Y))` over all cuts `Y` of positive weight is small as soon as `exp (-t κ / 4)` is much
smaller than one over the number of nodes. This is a form of Karger's bound for the number of small
cuts. The proof compares derivatives in `t`.
-/

open Finset Classical

namespace UniformPaths

section cuts

variable {E Q : Type*} [Fintype E] [Fintype Q] (p q : E → Q) (w : E → ℝ)

/-- The weight of the edges that leave `Y`. -/
noncomputable def cw (Y : Finset Q) : ℝ := ∑ e, if (p e ∈ Y ↔ q e ∈ Y) then 0 else w e

variable {p q w}

omit [Fintype Q] in
lemma cw_nonneg (hw : ∀ e, 0 ≤ w e) (Y : Finset Q) : 0 ≤ cw p q w Y :=
  sum_nonneg fun e _ => by split_ifs <;> simp [hw]

omit [Fintype Q] in
lemma cw_le_sum (hw : ∀ e, 0 ≤ w e) (Y : Finset Q) : cw p q w Y ≤ ∑ x ∈ Y, cw p q w {x} := by
  unfold cw
  rw [sum_comm]
  refine sum_le_sum fun e _ => ?_
  have h0 : ∀ x ∈ Y, (0 : ℝ) ≤ if (p e ∈ ({x} : Finset Q) ↔ q e ∈ ({x} : Finset Q)) then 0 else w e :=
    fun x _ => by split_ifs <;> simp [hw]
  split_ifs with h
  · exact sum_nonneg h0
  · by_cases hp : p e ∈ Y
    · refine le_trans ?_ (single_le_sum h0 hp)
      have : ¬ q e = p e := fun h' => h (by rw [h'])
      simp [this]
    · have hq : q e ∈ Y := by tauto
      refine le_trans ?_ (single_le_sum h0 hq)
      have : ¬ p e = q e := fun h' => h (by rw [h'])
      simp [this]

lemma sum_cw :
    ∑ x, cw p q w {x} = 2 * ∑ e, if p e = q e then 0 else w e := by
  unfold cw
  rw [sum_comm, mul_sum]
  refine sum_congr rfl fun e _ => ?_
  by_cases h : p e = q e
  · simp [h]
  · have : ∀ x, (if (p e ∈ ({x} : Finset Q) ↔ q e ∈ ({x} : Finset Q)) then 0 else w e) =
        (if p e = x then w e else 0) + if q e = x then w e else 0 := by
      intro x
      simp only [mem_singleton]
      by_cases h1 : p e = x <;> by_cases h2 : q e = x <;> simp_all
    rw [sum_congr rfl fun x _ => this x, sum_add_distrib]
    simp [h]; ring

/-- Identify the ends of an edge. -/
lemma contract (n : ℕ) (hn : Fintype.card Q = n + 1) (a b : Q) (hab : a ≠ b) (κ : ℝ)
    (hκ : ∀ Y, cw p q w Y = 0 ∨ κ ≤ cw p q w Y) (h4 : #{Y | cw p q w Y = 0} ≤ 4)
    (ha : cw p q w {a} ≠ 0) (hb : cw p q w {b} ≠ 0) :
    ∃ g : Q → {x // x ≠ b}, Fintype.card {x // x ≠ b} = n ∧
      (∀ Y, cw (g ∘ p) (g ∘ q) w Y = 0 ∨ κ ≤ cw (g ∘ p) (g ∘ q) w Y) ∧
      #{Y | cw (g ∘ p) (g ∘ q) w Y = 0} ≤ 4 ∧
      #{x | cw (g ∘ p) (g ∘ q) w {x} ≠ 0} + 1 ≤ #{x | cw p q w {x} ≠ 0} ∧
      ∀ t : ℝ, ∑ Y : Finset Q with cw p q w Y ≠ 0 ∧ (a ∈ Y ↔ b ∈ Y), Real.exp (-(t * cw p q w Y)) =
        ∑ Y with cw (g ∘ p) (g ∘ q) w Y ≠ 0, Real.exp (-(t * cw (g ∘ p) (g ∘ q) w Y)) := by
  let g : Q → {x // x ≠ b} := fun x => if h : x = b then ⟨a, hab⟩ else ⟨x, h⟩
  have gb : g b = ⟨a, hab⟩ := by simp [g]
  have gx : ∀ x (h : x ≠ b), g x = ⟨x, h⟩ := fun x h => by simp [g, h]
  let pre : Finset {x // x ≠ b} → Finset Q := fun Y => {x | g x ∈ Y}
  have hpre : ∀ Y x, x ∈ pre Y ↔ g x ∈ Y := fun Y x => by simp [pre]
  have hcw : ∀ Y, cw (g ∘ p) (g ∘ q) w Y = cw p q w (pre Y) := by
    intro Y; unfold cw; simp only [hpre, Function.comp]; congr!
  have inj : Function.Injective pre := by
    intro Y Y' h
    ext ⟨x, hx⟩
    rw [← gx x hx, ← hpre, ← hpre, h]
  refine ⟨g, ?_, fun Y => by rw [hcw]; exact hκ _, ?_, ?_, fun t => ?_⟩
  · rw [Fintype.card_subtype_compl, hn]; simp
  · refine le_trans ?_ h4
    refine card_le_card_of_injOn pre ?_ inj.injOn
    intro Y hY
    simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq] at hY ⊢
    rw [← hcw]; exact hY
  · have hbm : b ∈ ({x | cw p q w {x} ≠ 0} : Finset Q) := by simp [hb]
    rw [← card_erase_add_one hbm]
    refine Nat.add_le_add_right (card_le_card_of_injOn Subtype.val ?_ Subtype.val_injective.injOn) 1
    rintro ⟨x, hx⟩ h
    simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq, coe_erase, Set.mem_sdiff,
      Set.mem_singleton_iff] at h ⊢
    refine ⟨?_, hx⟩
    by_cases hxa : x = a
    · subst hxa; exact ha
    · rw [hcw] at h
      have : pre {⟨x, hx⟩} = {x} := by
        ext y
        rw [hpre, mem_singleton, mem_singleton]
        by_cases hy : y = b
        · subst hy; rw [gb]
          constructor
          · intro h; exact absurd (congrArg Subtype.val h).symm hxa
          · intro h; exact absurd h.symm hx
        · rw [gx y hy, Subtype.mk.injEq]
      rwa [this] at h
  · symm
    refine sum_bij (fun Y _ => pre Y) ?_ (fun _ _ _ _ h => inj h) ?_ ?_
    · intro Y hY
      simp only [mem_filter, mem_univ, true_and] at hY ⊢
      rw [hcw] at hY
      refine ⟨hY, ?_⟩
      rw [hpre, hpre, gb, gx a hab]
    · intro Y hY
      simp only [mem_filter, mem_univ, true_and] at hY
      have : pre (univ.filter fun x => x.1 ∈ Y) = Y := by
        ext x
        rw [hpre, mem_filter]
        by_cases hx : x = b
        · subst hx; rw [gb]; simpa using hY.2
        · rw [gx x hx]; simp
      refine ⟨_, ?_, this⟩
      simp only [mem_filter, mem_univ, true_and]
      rw [hcw, this]; exact hY.1
    · intro Y _; rw [hcw]

end cuts

theorem cut_sum {E : Type*} [Fintype E] (w : E → ℝ) (hw : ∀ e, 0 ≤ w e) (κ : ℝ) (hκ0 : 0 < κ)
    (n : ℕ) : ∀ (Q : Type) [Fintype Q] (p q : E → Q), Fintype.card Q = n →
    (∀ Y, cw p q w Y = 0 ∨ κ ≤ cw p q w Y) → #{Y | cw p q w Y = 0} ≤ 4 → ∀ t : ℝ, 0 ≤ t →
    ∑ Y with cw p q w Y ≠ 0, Real.exp (-(t * cw p q w Y)) ≤
      8 * ((1 + Real.exp (-(t * (κ / 4)))) ^ #{x | cw p q w {x} ≠ 0} - 1) := by
  induction n with
  | zero =>
    intro Q _ p q hn hκ h4 t ht
    have : IsEmpty Q := Fintype.card_eq_zero_iff.1 hn
    rw [sum_eq_zero, univ_eq_empty, filter_empty, card_empty, pow_zero]; · norm_num
    intro Y hY
    have : Y = ∅ := Subsingleton.elim _ _
    subst this
    simp [cw] at hY
  | succ n ih =>
    intro Q _ p q hn hκ h4 t ht
    set J : Finset Q := {x | cw p q w {x} ≠ 0} with hJ
    rcases J.eq_empty_or_nonempty with h0 | hJne
    · rw [sum_eq_zero, h0, card_empty, pow_zero]; · norm_num
      intro Y hY
      exfalso
      refine (mem_filter.1 hY).2 (le_antisymm ?_ (cw_nonneg hw _))
      refine (cw_le_sum hw Y).trans (le_of_eq (sum_eq_zero fun x _ => ?_))
      by_contra h
      have : x ∈ J := by simp [hJ, h]
      rw [h0] at this; simp at this
    obtain ⟨j, hj⟩ : ∃ j, #J = j + 1 := ⟨#J - 1, by have := hJne.card_pos; omega⟩
    rw [hj]
    let S : Finset (Finset Q) := {Y | cw p q w Y ≠ 0}
    let f : ℝ → ℝ := fun t => ∑ Y ∈ S, Real.exp (-(t * cw p q w Y))
    let f' : ℝ → ℝ := fun t => ∑ Y ∈ S, Real.exp (-(t * cw p q w Y)) * (-(cw p q w Y))
    let B : ℝ → ℝ := fun t => 8 * ((1 + Real.exp (-(t * (κ / 4)))) ^ (j + 1) - 1)
    let B' : ℝ → ℝ := fun t => 8 * ((j + 1 : ℕ) * (1 + Real.exp (-(t * (κ / 4)))) ^ j *
      (Real.exp (-(t * (κ / 4))) * (-(κ / 4))))
    have dexp : ∀ c x : ℝ, HasDerivAt (fun t => Real.exp (-(t * c))) (Real.exp (-(x * c)) * (-c)) x := by
      intro c x
      have h1 : HasDerivAt (fun t : ℝ => -(t * c)) (-c) x := by
        have := ((hasDerivAt_id x).mul_const c).fun_neg
        rw [one_mul] at this; exact this
      exact h1.exp
    have hf' : ∀ x, HasDerivAt f (f' x) x := fun x =>
      HasDerivAt.fun_sum fun Y _ => dexp _ x
    have hB' : ∀ x, HasDerivAt B (B' x) x := by
      intro x
      have h1 := (((dexp (κ / 4) x).const_add 1).pow (j + 1)).sub_const 1
      have := h1.const_mul 8
      simpa [B, B'] using this
    refine image_le_of_deriv_right_lt_deriv_boundary (f := f) (f' := f') (a := 0) (b := t)
      (fun x _ => (hf' x).continuousAt.continuousWithinAt) (fun x _ => (hf' x).hasDerivWithinAt)
      (B := B) (B' := B') ?_ hB' ?_ (x := t) ⟨ht, le_rfl⟩
    · -- at zero
      have h1 : f 0 = #S := by simp [f]
      have h2 : B 0 = 8 * (2 ^ (j + 1) - 1) := by simp [B]; norm_num
      rw [h1, h2]
      have i1 : 2 ^ #(univ \ J) ≤ 4 := by
        rw [← card_powerset]
        refine le_trans (card_le_card fun Y hY => ?_) h4
        rw [mem_powerset] at hY
        refine mem_filter.2 ⟨mem_univ _, le_antisymm ?_ (cw_nonneg hw _)⟩
        refine (cw_le_sum hw Y).trans (le_of_eq (sum_eq_zero fun x hx => ?_))
        by_contra h
        exact (mem_sdiff.1 (hY hx)).2 (by simp [hJ, h])
      have i2 : #S ≤ 4 * 2 ^ (j + 1) := by
        calc #S ≤ 2 ^ Fintype.card Q := by
              rw [← Fintype.card_finset]; exact card_le_univ _
          _ = 2 ^ #(univ \ J) * 2 ^ #J := by
              rw [← pow_add, card_sdiff_add_card_eq_card (subset_univ _), card_univ]
          _ ≤ _ := by rw [hj]; exact Nat.mul_le_mul_right _ i1
      have i3 : (#S : ℝ) ≤ 4 * 2 ^ (j + 1) := by exact_mod_cast i2
      have i4 : (2 : ℝ) ≤ 2 ^ (j + 1) := by
        rw [pow_succ]; have : (1 : ℝ) ≤ 2 ^ j := one_le_pow₀ (by norm_num)
        linarith
      linarith
    · intro x hx hfB
      set P := Real.exp (-(x * (κ / 4))) with hP
      have hP0 : 0 < P := Real.exp_pos _
      let Z : E → ℝ := fun e => ∑ Y ∈ S with (p e ∈ Y ↔ q e ∈ Y), Real.exp (-(x * cw p q w Y))
      have hZ : ∀ e, 0 < w e → p e ≠ q e → Z e ≤ 8 * ((1 + P) ^ j - 1) := by
        intro e he hpq
        have pos : ∀ z, (z = p e ∨ z = q e) → cw p q w {z} ≠ 0 := by
          intro z hz h
          have h1 := (sum_eq_zero_iff_of_nonneg (fun e _ => by split_ifs <;> simp [hw])).1 h e
            (mem_univ _)
          rcases hz with rfl | rfl
          · simp [hpq.symm] at h1; linarith
          · simp [hpq] at h1; linarith
        obtain ⟨g, g1, g2, g3, g4, g5⟩ := contract (p := p) (q := q) (w := w) n hn (p e) (q e) hpq κ
          hκ h4 (pos _ (Or.inl rfl)) (pos _ (Or.inr rfl))
        have h1 := ih _ (g ∘ p) (g ∘ q) g1 g2 g3 x hx.1
        rw [← g5] at h1
        have e1 : Z e = ∑ Y : Finset Q with cw p q w Y ≠ 0 ∧ (p e ∈ Y ↔ q e ∈ Y),
            Real.exp (-(x * cw p q w Y)) := by
          simp only [Z, S]; rw [filter_filter]
        rw [e1]
        refine h1.trans ?_
        have : (1 + P) ^ #{x | cw (g ∘ p) (g ∘ q) w {x} ≠ 0} ≤ (1 + P) ^ j :=
          pow_le_pow_right₀ (by linarith) (by rw [hJ] at hj; omega)
        linarith
      have e1 : f' x = ∑ e, w e * (Z e - f x) := by
        have e2 : ∀ e, w e * (Z e - f x) = ∑ Y ∈ S, Real.exp (-(x * cw p q w Y)) *
            (-(if (p e ∈ Y ↔ q e ∈ Y) then 0 else w e)) := by
          intro e
          simp only [Z, f]
          rw [sum_filter, ← sum_sub_distrib, mul_sum]
          refine sum_congr rfl fun Y _ => ?_
          split_ifs <;> ring
        rw [sum_congr rfl fun e _ => e2 e, sum_comm]
        refine sum_congr rfl fun Y _ => ?_
        rw [← mul_sum, sum_neg_distrib]; rfl
      have hB8 : B x = 8 * ((1 + P) ^ (j + 1) - 1) := rfl
      set D := 8 * ((1 + P) ^ j * P) with hD
      have hDpos : 0 < D := by positivity
      have e3 : f' x ≤ ∑ e, (if p e = q e then 0 else w e) * (-D) := by
        rw [e1]
        refine sum_le_sum fun e _ => ?_
        by_cases hpq : p e = q e
        · have : Z e = f x := by simp only [Z, f, hpq, filter_true]
          simp [hpq, this]
        · rw [ite_eq_right hpq]
          rcases (hw e).eq_or_lt with h | h
          · simp [← h]
          · refine mul_le_mul_of_nonneg_left ?_ h.le
            have := hZ e h hpq
            rw [hfB, hB8, hD]
            have : (1 + P) ^ (j + 1) = (1 + P) ^ j + (1 + P) ^ j * P := by ring
            linarith
      have e4 : (j + 1 : ℕ) * κ ≤ 2 * ∑ e, if p e = q e then 0 else w e := by
        rw [← sum_cw, ← hj, ← nsmul_eq_mul]
        refine (card_nsmul_le_sum J (fun x => cw p q w {x}) κ fun x hx => ?_).trans
          (sum_le_sum_of_subset_of_nonneg (subset_univ _) fun x _ _ => cw_nonneg hw _)
        exact (hκ {x}).resolve_left (by simpa [hJ] using hx)
      rw [← sum_mul] at e3
      have e5 : B' x = -((j + 1 : ℕ) * (κ / 4) * D) := by simp only [B', hD, hP]; ring
      rw [e5]
      refine e3.trans_lt ?_
      have : (0 : ℝ) < (j + 1 : ℕ) * κ := by positivity
      nlinarith

end UniformPaths

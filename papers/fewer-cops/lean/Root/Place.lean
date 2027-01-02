import Root.Turn

/-!
# Places for the cops, by a random choice
-/

open Finset
open scoped Classical

set_option linter.unusedSectionVars false

namespace Nib

lemma draw {V J : Type*} [Fintype V] (π : V → ℝ) (hπ : ∀ p, 0 ≤ π p)
    (h1 : ∑ p, π p = 1) (K : ℕ) (S : Finset J) (g : J → V → ℝ) (hg : ∀ j p, 0 ≤ g j p)
    (h : ∑ j ∈ S, (∑ p, π p * g j p) ^ K < 1) :
    ∃ P : Fin K → V, ∀ j ∈ S, ∏ i, g j (P i) < 1 := by
  have hT : ∑ P : Fin K → V, ∏ i, π (P i) = 1 := by rw [← Fintype.sum_pow, h1, one_pow]
  have hE : ∑ P : Fin K → V, (∏ i, π (P i)) * ∑ j ∈ S, ∏ i, g j (P i)
      = ∑ j ∈ S, (∑ p, π p * g j p) ^ K := by
    simp only [mul_sum]
    rw [sum_comm]
    refine sum_congr rfl fun j _ => ?_
    rw [Fintype.sum_pow]
    exact sum_congr rfl fun P _ => (prod_mul_distrib).symm
  by_contra hcon
  push_neg at hcon
  have : ∑ P : Fin K → V, (∏ i, π (P i)) * 1
      ≤ ∑ P : Fin K → V, (∏ i, π (P i)) * ∑ j ∈ S, ∏ i, g j (P i) := by
    refine sum_le_sum fun P _ => mul_le_mul_of_nonneg_left ?_ (prod_nonneg fun i _ => hπ _)
    obtain ⟨j, hj, h2⟩ := hcon P
    exact h2.trans (single_le_sum (f := fun j => ∏ i, g j (P i))
      (fun j _ => prod_nonneg fun i _ => hg _ _) hj)
  rw [hE] at this
  simp only [mul_one, hT] at this
  linarith

lemma exp_neg_le {x : ℝ} (hx : 0 ≤ x) : Real.exp (-x) ≤ 1 - x + x ^ 2 := by
  rw [Real.exp_neg]
  have h1 : 1 + x ≤ Real.exp x := by linarith [Real.add_one_le_exp x]
  refine (inv_anti₀ (by linarith) h1).trans ?_
  rw [inv_le_iff_one_le_mul₀ (by linarith)]
  nlinarith [pow_nonneg hx 3]

/-- Independent places: sums `T` with large mean and small terms are large, and no set of small
probability gets many cops. -/
lemma places {V J : Type*} [Fintype V] [Fintype J] (π : V → ℝ) (hπ : ∀ p, 0 ≤ π p) (h1 : ∑ p, π p = 1)
    (K : ℕ) (hK : 0 < K) (U : Finset J) (X : J → V → ℝ) (c ε B t : ℝ) (hc : 0 < c) (hε : 0 < ε)
    (hε1 : ε ≤ 1)
    (hX0 : ∀ u p, 0 ≤ X u p) (hXc : ∀ u p, X u p ≤ c)
    (hμ : ∀ u ∈ U, 1 - ε ≤ K * ∑ p, π p * X u p)
    (N : J → V → Prop) (hB : ∀ q, K * (∑ p, π p * if N q p then 1 else 0) ≤ B)
    (h : Fintype.card J * Real.exp (-(ε ^ 2 / c)) + Fintype.card J * Real.exp (2 * B - t) < 1) :
    ∃ P : Fin K → V, (∀ u ∈ U, 1 - 3 * ε ≤ ∑ i, X u (P i)) ∧
      ∀ q, (#(univ.filter fun i => N q (P i)) : ℝ) ≤ t := by
  have hK' : (0 : ℝ) < K := by exact_mod_cast hK
  set τ := ε / c with hτ
  have hτ0 : 0 < τ := by positivity
  let g : J ⊕ J → V → ℝ := Sum.elim (fun u p => Real.exp (τ * ((1 - 3 * ε) / K - X u p)))
    (fun q p => Real.exp ((if N q p then 1 else 0) - t / K))
  have hl : ∀ u ∈ U, (∑ p, π p * g (Sum.inl u) p) ^ K ≤ Real.exp (-(ε ^ 2 / c)) := by
    intro u hu
    set μ := ∑ p, π p * X u p with hμd
    have h2 : ∑ p, π p * g (Sum.inl u) p
        ≤ Real.exp (τ * ((1 - 3 * ε) / K)) * Real.exp (-(τ * (1 - ε) * μ)) := by
      calc _ ≤ ∑ p, Real.exp (τ * ((1 - 3 * ε) / K)) * (π p * (1 - τ * (1 - ε) * X u p)) := by
            refine sum_le_sum fun p _ => ?_
            have h3 : g (Sum.inl u) p = Real.exp (τ * ((1 - 3 * ε) / K)) * Real.exp (-(τ * X u p)) := by
              simp only [g, Sum.elim_inl]; rw [← Real.exp_add]; congr 1; ring
            rw [h3, mul_left_comm]
            refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_ (hπ p)) (Real.exp_pos _).le
            refine (exp_neg_le (mul_nonneg hτ0.le (hX0 u p))).trans ?_
            have h4 : τ * X u p ≤ ε := by
              calc _ ≤ τ * c := mul_le_mul_of_nonneg_left (hXc u p) hτ0.le
                _ = ε := by rw [hτ]; field_simp
            nlinarith [mul_nonneg hτ0.le (hX0 u p)]
        _ = Real.exp (τ * ((1 - 3 * ε) / K)) * (1 - τ * (1 - ε) * μ) := by
            rw [← mul_sum]; congr 1
            have h5 : ∀ p, π p * (1 - τ * (1 - ε) * X u p) = π p - τ * (1 - ε) * (π p * X u p) :=
              fun p => by ring
            rw [sum_congr rfl fun p _ => h5 p, sum_sub_distrib, h1, ← mul_sum]
        _ ≤ _ := by
            refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
            linarith [Real.add_one_le_exp (-(τ * (1 - ε) * μ))]
    have h0 : 0 ≤ ∑ p, π p * g (Sum.inl u) p :=
      sum_nonneg fun p _ => mul_nonneg (hπ p) (Real.exp_pos _).le
    refine (pow_le_pow_left₀ h0 h2 K).trans ?_
    rw [← Real.exp_add, ← Real.exp_nat_mul]
    apply Real.exp_le_exp.2
    have h6 := hμ u hu
    have h7 : (K : ℝ) * (τ * ((1 - 3 * ε) / K) + -(τ * (1 - ε) * μ))
        = τ * ((1 - 3 * ε) - (1 - ε) * (K * μ)) := by field_simp; ring
    have h8 : ε ^ 2 / c = τ * ε := by rw [hτ]; ring
    rw [h7, h8, ← mul_neg]
    refine mul_le_mul_of_nonneg_left ?_ hτ0.le
    nlinarith [mul_le_mul_of_nonneg_left h6 (show 0 ≤ 1 - ε by linarith)]
  have hr : ∀ q, (∑ p, π p * g (Sum.inr q) p) ^ K ≤ Real.exp (2 * B - t) := by
    intro q
    set μ := ∑ p, π p * (if N q p then (1 : ℝ) else 0) with hμd
    have h2 : ∑ p, π p * g (Sum.inr q) p ≤ Real.exp (2 * μ) * Real.exp (-(t / K)) := by
      calc _ ≤ ∑ p, (π p * (1 + 2 * if N q p then 1 else 0)) * Real.exp (-(t / K)) := by
            refine sum_le_sum fun p _ => ?_
            simp only [g, Sum.elim_inr]
            rw [sub_eq_add_neg, Real.exp_add, ← mul_assoc]
            refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ?_ (hπ p)) (Real.exp_pos _).le
            split_ifs
            · linarith [Real.exp_one_lt_d9]
            · simp
        _ = (1 + 2 * μ) * Real.exp (-(t / K)) := by
            rw [← sum_mul]; congr 1
            have h5 : ∀ p, π p * (1 + 2 * if N q p then (1 : ℝ) else 0)
                = π p + 2 * (π p * if N q p then 1 else 0) := fun p => by ring
            rw [sum_congr rfl fun p _ => h5 p, sum_add_distrib, h1, ← mul_sum]
        _ ≤ _ := by
            refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
            linarith [Real.add_one_le_exp (2 * μ)]
    have h0 : 0 ≤ ∑ p, π p * g (Sum.inr q) p :=
      sum_nonneg fun p _ => mul_nonneg (hπ p) (Real.exp_pos _).le
    refine (pow_le_pow_left₀ h0 h2 K).trans ?_
    rw [← Real.exp_add, ← Real.exp_nat_mul]
    apply Real.exp_le_exp.2
    have h7 : (K : ℝ) * (2 * μ + -(t / K)) = 2 * (K * μ) - t := by field_simp; ring
    rw [h7]; linarith [hB q]
  obtain ⟨P, hP⟩ := draw π hπ h1 K (U.disjSum univ) g
    (by rintro (u | q) p <;> exact (Real.exp_pos _).le) (by
      rw [sum_disjSum]
      refine lt_of_le_of_lt (add_le_add (sum_le_sum hl) (sum_le_sum fun q _ => hr q)) ?_
      rw [sum_const, sum_const, nsmul_eq_mul, nsmul_eq_mul, card_univ]
      refine lt_of_le_of_lt ?_ h
      gcongr
      exact card_le_univ U)
  refine ⟨P, fun u hu => ?_, fun q => ?_⟩
  · have h2 := hP (Sum.inl u) (by simpa using hu)
    simp only [g, Sum.elim_inl] at h2
    rw [← Real.exp_sum, Real.exp_lt_one_iff, ← mul_sum, sum_sub_distrib, sum_const, card_univ,
      Fintype.card_fin, nsmul_eq_mul] at h2
    have h3 : (K : ℝ) * ((1 - 3 * ε) / K) = 1 - 3 * ε := by field_simp
    rw [h3] at h2
    by_contra h4
    have : 0 < τ * (1 - 3 * ε - ∑ i, X u (P i)) := mul_pos hτ0 (by linarith)
    linarith
  · have h2 := hP (Sum.inr q) (by simp)
    simp only [g, Sum.elim_inr] at h2
    rw [← Real.exp_sum, Real.exp_lt_one_iff, sum_sub_distrib, sum_const, card_univ,
      Fintype.card_fin, nsmul_eq_mul] at h2
    have h3 : (K : ℝ) * (t / K) = t := by field_simp
    rw [h3] at h2
    have h4 : (#(univ.filter fun i => N q (P i)) : ℝ) = ∑ i, if N q (P i) then (1 : ℝ) else 0 := by
      rw [card_filter]; push_cast; rfl
    rw [h4]; linarith

end Nib

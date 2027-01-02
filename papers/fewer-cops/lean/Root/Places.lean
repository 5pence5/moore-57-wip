import Root.Pick

/-!
# Two more general random choices
-/

open Finset
open scoped Classical

set_option linter.unusedSectionVars false

namespace Nib

lemma exp_le_two {z : ℝ} (h0 : 0 ≤ z) (h1 : z ≤ 1) : Real.exp z ≤ 1 + 2 * z := by
  have h := Real.abs_exp_sub_one_sub_id_le (x := z) (by rw [abs_of_nonneg h0]; exact h1)
  have := (abs_le.1 h).2
  nlinarith

/-- Independent places: sums `X` with large mean and small terms are large, and sums `Z` of terms
at most one are not much larger than their means. -/
lemma places' {V J J' : Type*} [Fintype V] [Fintype J] [Fintype J'] (π : V → ℝ) (hπ : ∀ p, 0 ≤ π p)
    (h1 : ∑ p, π p = 1)
    (K : ℕ) (hK : 0 < K) (X : J → V → ℝ) (c ε : ℝ) (hc : 0 < c) (hε : 0 < ε) (hε1 : ε ≤ 1)
    (hX0 : ∀ u p, 0 ≤ X u p) (hXc : ∀ u p, X u p ≤ c)
    (hμ : ∀ u, 1 - ε ≤ K * ∑ p, π p * X u p)
    (Z : J' → V → ℝ) (hZ0 : ∀ q p, 0 ≤ Z q p) (hZ1 : ∀ q p, Z q p ≤ 1) (B t : J' → ℝ)
    (hB : ∀ q, K * (∑ p, π p * Z q p) ≤ B q)
    (h : Fintype.card J * Real.exp (-(ε ^ 2 / c)) + ∑ q, Real.exp (2 * B q - t q) < 1) :
    ∃ P : Fin K → V, (∀ u, 1 - 3 * ε ≤ ∑ i, X u (P i)) ∧ ∀ q, ∑ i, Z q (P i) ≤ t q := by
  have hK' : (0 : ℝ) < K := by exact_mod_cast hK
  set τ := ε / c with hτ
  have hτ0 : 0 < τ := by positivity
  let g : J ⊕ J' → V → ℝ := Sum.elim (fun u p => Real.exp (τ * ((1 - 3 * ε) / K - X u p)))
    (fun q p => Real.exp (Z q p - t q / K))
  have hl : ∀ u, (∑ p, π p * g (Sum.inl u) p) ^ K ≤ Real.exp (-(ε ^ 2 / c)) := by
    intro u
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
    have h6 := hμ u
    have h7 : (K : ℝ) * (τ * ((1 - 3 * ε) / K) + -(τ * (1 - ε) * μ))
        = τ * ((1 - 3 * ε) - (1 - ε) * (K * μ)) := by field_simp; ring
    have h8 : ε ^ 2 / c = τ * ε := by rw [hτ]; ring
    rw [h7, h8, ← mul_neg]
    refine mul_le_mul_of_nonneg_left ?_ hτ0.le
    nlinarith [mul_le_mul_of_nonneg_left h6 (show 0 ≤ 1 - ε by linarith)]
  have hr : ∀ q, (∑ p, π p * g (Sum.inr q) p) ^ K ≤ Real.exp (2 * B q - t q) := by
    intro q
    set μ := ∑ p, π p * Z q p with hμd
    have h2 : ∑ p, π p * g (Sum.inr q) p ≤ Real.exp (2 * μ) * Real.exp (-(t q / K)) := by
      calc _ ≤ ∑ p, (π p * (1 + 2 * Z q p)) * Real.exp (-(t q / K)) := by
            refine sum_le_sum fun p _ => ?_
            simp only [g, Sum.elim_inr]
            rw [sub_eq_add_neg, Real.exp_add, ← mul_assoc]
            exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
              (exp_le_two (hZ0 q p) (hZ1 q p)) (hπ p)) (Real.exp_pos _).le
        _ = (1 + 2 * μ) * Real.exp (-(t q / K)) := by
            rw [← sum_mul]; congr 1
            have h5 : ∀ p, π p * (1 + 2 * Z q p) = π p + 2 * (π p * Z q p) := fun p => by ring
            rw [sum_congr rfl fun p _ => h5 p, sum_add_distrib, h1, ← mul_sum]
        _ ≤ _ := by
            refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
            linarith [Real.add_one_le_exp (2 * μ)]
    have h0 : 0 ≤ ∑ p, π p * g (Sum.inr q) p :=
      sum_nonneg fun p _ => mul_nonneg (hπ p) (Real.exp_pos _).le
    refine (pow_le_pow_left₀ h0 h2 K).trans ?_
    rw [← Real.exp_add, ← Real.exp_nat_mul]
    apply Real.exp_le_exp.2
    have h7 : (K : ℝ) * (2 * μ + -(t q / K)) = 2 * (K * μ) - t q := by field_simp; ring
    rw [h7]; linarith [hB q]
  obtain ⟨P, hP⟩ := draw π hπ h1 K univ g
    (by rintro (u | q) p <;> exact (Real.exp_pos _).le) (by
      rw [Fintype.sum_sum_type]
      refine lt_of_le_of_lt (add_le_add (sum_le_sum fun u _ => hl u) (sum_le_sum fun q _ => hr q)) ?_
      rw [sum_const, nsmul_eq_mul, card_univ]
      exact h)
  refine ⟨P, fun u => ?_, fun q => ?_⟩
  · have h2 := hP (Sum.inl u) (mem_univ _)
    simp only [g, Sum.elim_inl] at h2
    rw [← Real.exp_sum, Real.exp_lt_one_iff, ← mul_sum, sum_sub_distrib, sum_const, card_univ,
      Fintype.card_fin, nsmul_eq_mul] at h2
    have h3 : (K : ℝ) * ((1 - 3 * ε) / K) = 1 - 3 * ε := by field_simp
    rw [h3] at h2
    by_contra h4
    have : 0 < τ * (1 - 3 * ε - ∑ i, X u (P i)) := mul_pos hτ0 (by linarith)
    linarith
  · have h2 := hP (Sum.inr q) (mem_univ _)
    simp only [g, Sum.elim_inr] at h2
    rw [← Real.exp_sum, Real.exp_lt_one_iff, sum_sub_distrib, sum_const, card_univ,
      Fintype.card_fin, nsmul_eq_mul] at h2
    have h3 : (K : ℝ) * (t q / K) = t q := by field_simp
    rw [h3] at h2
    linarith

/-- Some outcome of positive probability is at most the mean. -/
lemma exists_le_mean {ι V : Type*} [Fintype ι] [Fintype V] (W : ι → V → ℝ) (h0 : ∀ i q, 0 ≤ W i q)
    (h1 : ∀ i, ∑ q, W i q = 1) (Φ : (ι → V) → ℝ) :
    ∃ f : ι → V, (∀ i, W i (f i) ≠ 0) ∧ Φ f ≤ ∑ f : ι → V, (∏ i, W i (f i)) * Φ f := by
  set c := ∑ f : ι → V, (∏ i, W i (f i)) * Φ f with hc
  have hT : ∑ f : ι → V, ∏ i, W i (f i) = 1 := by
    have := Finset.prod_univ_sum (fun _ : ι => (univ : Finset V)) W
    rw [Fintype.piFinset_univ] at this
    rw [← this]; simp [h1]
  by_contra hcon
  push Not at hcon
  have hw0 : ∀ f : ι → V, 0 ≤ ∏ i, W i (f i) := fun f => prod_nonneg fun i _ => h0 _ _
  have h3 : ∀ f : ι → V, (∏ i, W i (f i)) * c ≤ (∏ i, W i (f i)) * Φ f := by
    intro f
    by_cases h : ∀ i, W i (f i) ≠ 0
    · exact mul_le_mul_of_nonneg_left (hcon f h).le (hw0 f)
    · push Not at h
      obtain ⟨i, hi⟩ := h
      rw [prod_eq_zero (mem_univ i) hi]; simp
  obtain ⟨f, -, hf⟩ : ∃ f ∈ (univ : Finset (ι → V)), 0 < ∏ i, W i (f i) := by
    by_contra h
    push Not at h
    have := sum_nonpos h
    linarith
  have h4 : (∏ i, W i (f i)) * c < (∏ i, W i (f i)) * Φ f :=
    mul_lt_mul_of_pos_left (hcon f fun i hi => by
      rw [prod_eq_zero (mem_univ i) hi] at hf; exact lt_irrefl _ hf) hf
  have h5 := sum_lt_sum (fun f _ => h3 f) ⟨f, mem_univ f, h4⟩
  rw [← hc, ← sum_mul, hT, one_mul] at h5
  exact lt_irrefl _ h5

/-- The mean of a product over the cops. -/
lemma mean_prod {ι V : Type*} [Fintype ι] [Fintype V] (W g : ι → V → ℝ) :
    ∑ f : ι → V, (∏ i, W i (f i)) * ∏ i, g i (f i) = ∏ i, ∑ q, W i q * g i q := by
  have := Finset.prod_univ_sum (fun _ : ι => (univ : Finset V)) (fun i q => W i q * g i q)
  rw [Fintype.piFinset_univ] at this
  rw [this]
  exact sum_congr rfl fun f _ => prod_mul_distrib.symm

/-- The mean of a term for one cop. -/
lemma mean_one {ι V : Type*} [Fintype ι] [Fintype V] (W : ι → V → ℝ)
    (h1 : ∀ i, ∑ q, W i q = 1) (j : ι) (c : V → ℝ) :
    ∑ f : ι → V, (∏ i, W i (f i)) * c (f j) = ∑ q, W j q * c q := by
  have h := mean_prod W (fun i q => if i = j then c q else 1)
  have h2 : ∀ f : ι → V, ∏ i, (if i = j then c (f i) else 1) = c (f j) := by
    intro f; rw [prod_ite_eq' univ j]; simp
  simp only [h2] at h
  rw [h, prod_eq_single j]
  · simp
  · intro i _ hi; simp [hi, h1]
  · simp

/-- Independent moves with weights for missed vertices and costs for moves. -/
lemma pick_sum {ι V : Type*} [Fintype ι] [Fintype V] (W : ι → V → ℝ) (h0 : ∀ i q, 0 ≤ W i q)
    (h1 : ∀ i, ∑ q, W i q = 1) (X : Finset V) (τ : V → ℝ) (R : ι → V → V → Prop) (c : ι → V → ℝ) :
    ∃ f : ι → V, (∀ i, W i (f i) ≠ 0) ∧
      ∑ u ∈ X.filter (fun u => ∀ i, ¬ R i (f i) u), τ u + ∑ i, c i (f i)
        ≤ ∑ u ∈ X, τ u * ∏ i, ∑ q, W i q * (if R i q u then 0 else 1)
          + ∑ i, ∑ q, W i q * c i q := by
  obtain ⟨f, hf1, hf2⟩ := exists_le_mean W h0 h1 (fun f =>
    ∑ u ∈ X, τ u * ∏ i, (if R i (f i) u then (0 : ℝ) else 1) + ∑ i, c i (f i))
  refine ⟨f, hf1, ?_⟩
  have h2 : ∑ u ∈ X.filter (fun u => ∀ i, ¬ R i (f i) u), τ u
      = ∑ u ∈ X, τ u * ∏ i, (if R i (f i) u then (0 : ℝ) else 1) := by
    rw [sum_filter]
    refine sum_congr rfl fun u _ => ?_
    by_cases h : ∀ i, ¬ R i (f i) u
    · simp [h]
    · rw [ite_eq_right h]
      push Not at h
      obtain ⟨i, hi⟩ := h
      rw [prod_eq_zero (mem_univ i) (by simp [hi]), mul_zero]
  rw [h2]
  refine hf2.trans (le_of_eq ?_)
  simp only [mul_add, sum_add_distrib, mul_sum]
  congr 1
  · rw [sum_comm]
    refine sum_congr rfl fun u _ => ?_
    rw [← mean_prod W (fun i q => if R i q u then (0 : ℝ) else 1), mul_sum]
    exact sum_congr rfl fun f _ => by ring
  · rw [sum_comm]
    exact sum_congr rfl fun i _ => mean_one W h1 i (c i)

end Nib

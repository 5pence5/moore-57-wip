import Mathlib

/-!
# Where the error lives, `A` must be large

`A` is a real symmetric matrix with nonnegative entries and `M = A^2 - c A - e - μ J`.
If `M ≠ 0` has nonnegative trace and lives on `B`, some row of `A` inside `B` has sum `t` with
`t (t + |c|) > e`.
-/

namespace Nearly
open Matrix Finset

variable {V : Type*} [Fintype V] [DecidableEq V]

theorem row_large {A M : Matrix V V ℝ} {c e m t : ℝ} (hA : Aᵀ = A) (hpos : ∀ x y, 0 ≤ A x y)
    (hM : A * A = M + c • A + e • 1 + m • of fun _ _ => 1)
    (hrow : ∀ x, ∑ y, M x y = 0) (hcomm : A * M = M * A) (htr : 0 ≤ M.trace) (hne : M ≠ 0)
    (B : Finset V) (hB : ∀ x y, x ∉ B → M x y = 0) (ht0 : 0 ≤ t)
    (ht : ∀ x ∈ B, ∑ y ∈ B, A x y ≤ t) : e < t * (t + |c|) := by
  have hMT : Mᵀ = M := by
    have h1 : M = A * A - c • A - e • 1 - m • of fun _ _ => 1 := by rw [hM]; abel
    rw [h1]
    simp only [transpose_sub, transpose_mul, hA, transpose_smul, transpose_one]; rfl
  have hH : M.IsHermitian := by
    rw [IsHermitian, conjTranspose_eq_transpose_of_trivial, hMT]
  -- a positive eigenvalue
  obtain ⟨i, hi⟩ : ∃ i, 0 < hH.eigenvalues i := by
    by_contra h; push Not at h
    have h1 := hH.trace_eq_sum_eigenvalues
    have h2 : ∑ i, hH.eigenvalues i = 0 := by
      apply le_antisymm (sum_nonpos fun i _ => h i)
      have : M.trace = ∑ i, hH.eigenvalues i := by simpa using h1
      rw [← this]; exact htr
    have h3 := (sum_eq_zero_iff_of_nonpos fun i _ => h i).1 h2
    exact hne (hH.eigenvalues_eq_zero_iff.1 (funext fun i => h3 i (mem_univ i)))
  set ν := hH.eigenvalues i
  let v : V → ℝ := hH.eigenvectorBasis i
  have hv : M *ᵥ v = ν • v := hH.mulVec_eigenvectorBasis i
  have hv0 : 0 < v ⬝ᵥ v := by
    have : v ≠ 0 := by
      intro h0
      have h1 := hH.eigenvectorBasis.orthonormal.ne_zero i
      exact h1 (by ext x; exact congrFun h0 x)
    have h2 : 0 ≤ v ⬝ᵥ v := sum_nonneg fun x _ => mul_self_nonneg _
    exact lt_of_le_of_ne h2 fun h => this (dotProduct_self_eq_zero.1 h.symm)
  have supp : ∀ u : V → ℝ, M *ᵥ u = ν • u → ∀ x, x ∉ B → u x = 0 := by
    intro u hu x hx
    have h1 := congrFun hu x
    have h2 : (M *ᵥ u) x = 0 := by
      change ∑ y, M x y * u y = 0
      exact sum_eq_zero fun y _ => by rw [hB x y hx, zero_mul]
    rw [h2] at h1
    have h3 : ν * u x = 0 := h1.symm
    exact (mul_eq_zero.1 h3).resolve_left hi.ne'
  have hsum : ∑ x, v x = 0 := by
    have h1 : ∑ x, (M *ᵥ v) x = 0 := by
      simp only [mulVec, dotProduct]
      rw [sum_comm]
      refine sum_eq_zero fun y _ => ?_
      rw [← sum_mul]
      have : ∑ x, M x y = 0 := by
        rw [← hrow y]; exact sum_congr rfl fun x _ => congrFun (congrFun hMT y) x
      rw [this, zero_mul]
    rw [show (∑ x, (M *ᵥ v) x) = ∑ x, ν * v x from sum_congr rfl fun x _ => congrFun hv x] at h1
    have h3 : ν * ∑ x, v x = 0 := by rw [mul_sum]; exact h1
    exact (mul_eq_zero.1 h3).resolve_left hi.ne'
  let w := A *ᵥ v
  have hw : M *ᵥ w = ν • w := by
    change M *ᵥ (A *ᵥ v) = ν • (A *ᵥ v)
    rw [mulVec_mulVec, ← hcomm, ← mulVec_mulVec, hv, mulVec_smul]
  have sv := supp v hv
  have sw := supp w hw
  -- the quadratic equation on `v`
  have hww : w ⬝ᵥ w = ν * (v ⬝ᵥ v) + c * (v ⬝ᵥ w) + e * (v ⬝ᵥ v) := by
    have h1 : w ⬝ᵥ w = v ⬝ᵥ ((A * A) *ᵥ v) := by
      rw [← mulVec_mulVec, dotProduct_mulVec, ← mulVec_transpose, hA, dotProduct_comm]
    have h2 : (of fun _ _ => 1 : Matrix V V ℝ) *ᵥ v = 0 := by
      funext x; change ∑ y, (1 : ℝ) * v y = 0; simp [hsum]
    rw [h1, hM]
    simp only [add_mulVec, smul_mulVec, one_mulVec, h2, hv, smul_zero, add_zero, dotProduct_add,
      dotProduct_smul, smul_eq_mul]
    rfl
  -- `A` is at most `t` on vectors supported on `B`
  have hsymm : ∀ x y, A x y = A y x := fun x y => congrFun (congrFun hA y) x
  have hwB : ∀ x, w x = ∑ y ∈ B, A x y * v y := fun x =>
    (sum_subset (subset_univ B) fun y _ hy => by rw [sv y hy, mul_zero]).symm
  have hle : w ⬝ᵥ w ≤ t ^ 2 * (v ⬝ᵥ v) := by
    have h1 : w ⬝ᵥ w = ∑ x ∈ B, w x ^ 2 := by
      rw [dotProduct, ← sum_subset (subset_univ B) fun x _ hx => by rw [sw x hx, mul_zero]]
      exact sum_congr rfl fun x _ => (sq _).symm
    have h2 : v ⬝ᵥ v = ∑ y ∈ B, v y ^ 2 := by
      rw [dotProduct, ← sum_subset (subset_univ B) fun x _ hx => by rw [sv x hx, mul_zero]]
      exact sum_congr rfl fun x _ => (sq _).symm
    have h3 : ∀ x ∈ B, w x ^ 2 ≤ t * ∑ y ∈ B, A x y * v y ^ 2 := by
      intro x hx
      rw [hwB]
      have := sum_sq_le_sum_mul_sum_of_sq_le_mul B (r := fun y => A x y * v y)
        (f := fun y => A x y) (g := fun y => A x y * v y ^ 2) (fun y _ => hpos x y)
        (fun y _ => mul_nonneg (hpos x y) (sq_nonneg _)) (fun y _ => le_of_eq (by ring))
      exact this.trans (mul_le_mul_of_nonneg_right (ht x hx)
        (sum_nonneg fun y _ => mul_nonneg (hpos x y) (sq_nonneg _)))
    rw [h1, h2]
    calc _ ≤ ∑ x ∈ B, t * ∑ y ∈ B, A x y * v y ^ 2 := sum_le_sum h3
      _ = t * ∑ y ∈ B, (∑ x ∈ B, A y x) * v y ^ 2 := by
          rw [← mul_sum, sum_comm]; congr 1
          refine sum_congr rfl fun y _ => ?_
          rw [sum_mul]; exact sum_congr rfl fun x _ => by rw [hsymm x y]
      _ ≤ t * ∑ y ∈ B, t * v y ^ 2 := by
          refine mul_le_mul_of_nonneg_left (sum_le_sum fun y hy => ?_) ht0
          exact mul_le_mul_of_nonneg_right (ht y hy) (sq_nonneg _)
      _ = _ := by rw [← mul_sum]; ring
  have habs : |v ⬝ᵥ w| ≤ t * (v ⬝ᵥ v) := by
    have h1 : (v ⬝ᵥ w) ^ 2 ≤ (v ⬝ᵥ v) * (w ⬝ᵥ w) := by
      have := sum_mul_sq_le_sq_mul_sq univ v w
      simpa only [dotProduct, sq] using this
    refine abs_le_of_sq_le_sq (h1.trans ?_) (mul_nonneg ht0 hv0.le)
    nlinarith
  have hc : c * (v ⬝ᵥ w) ≤ |c| * (t * (v ⬝ᵥ v)) :=
    (le_abs_self _).trans (by rw [abs_mul]; exact mul_le_mul_of_nonneg_left habs (abs_nonneg c))
  have h1 := mul_pos hi hv0
  have h2 : e * (v ⬝ᵥ v) < t * (t + |c|) * (v ⬝ᵥ v) := by
    have h3 : 0 ≤ |c| * (t * (v ⬝ᵥ v)) + c * (v ⬝ᵥ w) := by
      have := abs_mul c (v ⬝ᵥ w)
      have h4 := mul_le_mul_of_nonneg_left habs (abs_nonneg c)
      have h5 := neg_abs_le (c * (v ⬝ᵥ w))
      linarith
    linarith
  exact lt_of_mul_lt_mul_right h2 hv0.le

end Nearly

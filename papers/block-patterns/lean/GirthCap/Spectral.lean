import Mathlib

/-! A matrix inequality: a symmetric nonnegative matrix with no closed 3-walks, bounded square and
small energy on every coarse partition has sum of entries at most `(1/√2 + o(1)) n^{3/2}`. -/

open Finset Matrix

namespace GirthCap

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Spectral decomposition in coordinates. -/
theorem spec (B : Matrix V V ℝ) (hB : B.IsSymm) : ∃ (θ : V → ℝ) (F : Matrix V V ℝ),
    F * Fᵀ = 1 ∧ Fᵀ * F = 1 ∧ F * B = diagonal θ * F := by
  have h : B.IsHermitian := by rw [IsHermitian, conjTranspose_eq_transpose_of_trivial]; exact hB
  let F : Matrix V V ℝ := Matrix.of fun i x => h.eigenvectorBasis i x
  have h1 : F * Fᵀ = 1 := by
    ext i j
    have := h.eigenvectorBasis.inner_eq_ite i j
    rw [Matrix.mul_apply, Matrix.one_apply, ← this, PiLp.inner_apply]
    exact sum_congr rfl fun x _ => by simp [F, mul_comm]
  refine ⟨h.eigenvalues, F, h1, mul_eq_one_comm.1 h1, ?_⟩
  ext i x
  have := congrFun (h.mulVec_eigenvectorBasis i) x
  rw [diagonal_mul, Matrix.mul_apply]
  simp only [mulVec, dotProduct, Pi.smul_apply, smul_eq_mul] at this
  refine Eq.trans (sum_congr rfl fun y _ => ?_) this
  rw [← hB.apply y x, mul_comm]; rfl

section
variable {B F : Matrix V V ℝ} {θ : V → ℝ} (h1 : F * Fᵀ = 1) (h2 : Fᵀ * F = 1)
  (h3 : F * B = diagonal θ * F)
include h1 h2 h3

theorem trace_pow_eq (k : ℕ) : trace (B ^ k) = ∑ i, θ i ^ k := by
  have h : F * B ^ k = diagonal θ ^ k * F := by
    induction k with
    | zero => simp
    | succ k ih => rw [pow_succ, ← Matrix.mul_assoc, ih, Matrix.mul_assoc, h3, ← Matrix.mul_assoc, ← pow_succ]
  calc trace (B ^ k) = trace (Fᵀ * (F * B ^ k)) := by rw [← Matrix.mul_assoc, h2, Matrix.one_mul]
    _ = trace (F * B ^ k * Fᵀ) := trace_mul_comm _ _
    _ = trace (diagonal θ ^ k) := by rw [h, Matrix.mul_assoc, h1, Matrix.mul_one]
    _ = _ := by rw [diagonal_pow, trace_diagonal]; rfl

omit h1 h3 in
theorem norm_eq (w : V → ℝ) : ∑ i, (F *ᵥ w) i ^ 2 = ∑ x, w x ^ 2 := by
  have : (F *ᵥ w) ⬝ᵥ (F *ᵥ w) = w ⬝ᵥ w := by
    rw [dotProduct_mulVec, vecMul_mulVec, h2, vecMul_one]
  simpa [dotProduct, sq] using this

omit h1 in
theorem energy_eq (w : V → ℝ) : ∑ i, θ i ^ 2 * (F *ᵥ w) i ^ 2 = ∑ x, (B *ᵥ w) x ^ 2 := by
  rw [← norm_eq h2, mulVec_mulVec, h3, ← mulVec_mulVec]
  exact sum_congr rfl fun i _ => by rw [mulVec_diagonal]; ring

omit h1 in
theorem form_eq (w : V → ℝ) : w ⬝ᵥ (B *ᵥ w) = ∑ i, θ i * (F *ᵥ w) i ^ 2 := by
  have : (F *ᵥ w) ⬝ᵥ (F *ᵥ (B *ᵥ w)) = w ⬝ᵥ (B *ᵥ w) := by
    rw [dotProduct_mulVec, vecMul_mulVec, h2, vecMul_one]
  rw [← this, mulVec_mulVec, h3, ← mulVec_mulVec]
  exact sum_congr rfl fun i _ => by rw [mulVec_diagonal]; ring
end

omit [Fintype V] [DecidableEq V] in
/-- On a set where `f` varies by at most `w`, the square sum is close to that of the average. -/
theorem var_le (X : Finset V) (f : V → ℝ) {w : ℝ} (hw : ∀ x ∈ X, ∀ y ∈ X, |f x - f y| ≤ w) :
    ∑ x ∈ X, f x ^ 2 ≤ (∑ x ∈ X, f x) ^ 2 / #X + #X * w ^ 2 := by
  rcases X.eq_empty_or_nonempty with rfl | ⟨y, hy⟩
  · simp
  have hX : (0 : ℝ) < #X := by exact_mod_cast card_pos.2 ⟨y, hy⟩
  have h1 : ∑ x ∈ X, (f x - f y) ^ 2 ≤ #X * w ^ 2 := by
    rw [← nsmul_eq_mul]
    exact sum_le_card_nsmul _ _ _ fun x hx => by
      have := hw x hx y hy; rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) this 2
  have h2 : ∑ x ∈ X, (f x - f y) ^ 2 = ∑ x ∈ X, f x ^ 2 - 2 * f y * ∑ x ∈ X, f x + #X * f y ^ 2 := by
    simp only [sub_sq, sum_add_distrib, sum_sub_distrib, sum_const, nsmul_eq_mul, mul_sum]
    congr 2; exact sum_congr rfl fun x _ => by ring
  set S := ∑ x ∈ X, f x
  have h3 : 0 ≤ (S - #X * f y) ^ 2 / #X := by positivity
  have h4 : (S - #X * f y) ^ 2 / #X = S ^ 2 / #X - 2 * f y * S + #X * f y ^ 2 := by field_simp; ring
  linarith

end GirthCap

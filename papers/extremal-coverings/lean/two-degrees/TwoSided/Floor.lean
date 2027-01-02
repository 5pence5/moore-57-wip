import Mathlib
/-!
# The floor

`M` is a real symmetric matrix (in the application `M = NᵀN`, where `N` is the signed incidence
matrix on the new part).  If `p = (X - θ) q`, the trace of `p(M) q(M)` is zero and all eigenvalues
of `M` are at most `θ`, then `p(M) = 0`.  So either some eigenvalue exceeds `θ` or `p(M) = 0`.
-/
open Matrix Polynomial
namespace TwoSided
variable {n : Type*} [Fintype n] [DecidableEq n]

open scoped MatrixOrder Matrix.Norms.L2Operator in
lemma psd_factor {P : Matrix n n ℝ} (hP : P.PosSemidef) : ∃ C : Matrix n n ℝ, P = Cᴴ * C := by
  obtain ⟨C, hC⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp (Matrix.nonneg_iff_posSemidef.mpr hP)
  exact ⟨C, by rw [hC, star_eq_conjTranspose]⟩

lemma mul_eq_zero_of_trace {P B : Matrix n n ℝ} (hP : P.PosSemidef) (hB : B.IsHermitian)
    (h : (B * P * B).trace = 0) : P * B = 0 := by
  obtain ⟨C, rfl⟩ := psd_factor hP
  have h1 : ((C * B)ᴴ * (C * B)).trace = 0 := by
    rw [conjTranspose_mul, hB.eq]; simpa [Matrix.mul_assoc] using h
  have h2 : C * B = 0 := Matrix.trace_conjTranspose_mul_self_eq_zero_iff.mp h1
  rw [Matrix.mul_assoc, h2, Matrix.mul_zero]

lemma aeval_isHermitian {M : Matrix n n ℝ} (hM : M.IsHermitian) (q : ℝ[X]) :
    (aeval M q).IsHermitian := by
  induction q using Polynomial.induction_on' with
  | add p q hp hq => simpa using hp.add hq
  | monomial k a =>
    rw [aeval_monomial, ← Algebra.smul_def]
    have := hM.pow k
    unfold IsHermitian at *
    rw [conjTranspose_smul, this]; simp

/-- Even levels. -/
theorem floor {M : Matrix n n ℝ} (hM : M.IsHermitian) (θ : ℝ) (q : ℝ[X])
    (htr : (aeval M ((X - C θ) * q * q)).trace = 0) (hle : (θ • (1 : Matrix n n ℝ) - M).PosSemidef) :
    aeval M ((X - C θ) * q) = 0 := by
  have hB := aeval_isHermitian hM q
  have e : aeval M (X - C θ) = -(θ • (1 : Matrix n n ℝ) - M) := by
    simp [Algebra.algebraMap_eq_smul_one]
  have h0 : (aeval M q * (θ • (1 : Matrix n n ℝ) - M) * aeval M q).trace = 0 := by
    have : aeval M q * (θ • (1 : Matrix n n ℝ) - M) * aeval M q
        = -(aeval M ((X - C θ) * q * q)) := by
      rw [show (X - C θ) * q * q = q * (X - C θ) * q by ring, map_mul, map_mul, e, Matrix.mul_neg, Matrix.neg_mul, neg_neg]
    rw [this, trace_neg, htr, neg_zero]
  have := mul_eq_zero_of_trace hle hB h0
  rw [map_mul, e, neg_mul, this, neg_zero]

/-- Odd levels: the trace condition carries an extra factor `M = Nᵀ N`, and the conclusion is
`N p(M) = 0`. -/
theorem floor_odd {m : Type*} [Fintype m] [DecidableEq m] (N : Matrix m n ℝ) (θ : ℝ) (q : ℝ[X])
    (htr : (aeval (Nᵀ * N) (X * ((X - C θ) * q * q))).trace = 0)
    (hle : (θ • (1 : Matrix m m ℝ) - N * Nᵀ).PosSemidef) :
    N * aeval (Nᵀ * N) ((X - C θ) * q) = 0 := by
  set M := Nᵀ * N with hMdef
  have hM : M.IsHermitian := by
    unfold IsHermitian; simp [hMdef]
  have hB := aeval_isHermitian hM q
  have hB' : (aeval M q)ᵀ = aeval M q := by simpa [IsHermitian] using hB
  have e : N * aeval M (X - C θ) = -((θ • (1 : Matrix m m ℝ) - N * Nᵀ) * N) := by
    simp [Algebra.algebraMap_eq_smul_one, hMdef, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc]
  obtain ⟨D, hD⟩ := psd_factor hle
  have h1 : ((D * (N * aeval M q))ᴴ * (D * (N * aeval M q))).trace = 0 := by
    have : (D * (N * aeval M q))ᴴ * (D * (N * aeval M q))
        = -(aeval M (X * ((X - C θ) * q * q))) := by
      have a1 : (D * (N * aeval M q))ᴴ * (D * (N * aeval M q))
          = aeval M q * (Nᵀ * ((Dᴴ * D) * N)) * aeval M q := by
        simp only [conjTranspose_eq_transpose_of_trivial, transpose_mul, hB', Matrix.mul_assoc]
      have a2 : Nᵀ * ((Dᴴ * D) * N) = -(M * aeval M (X - C θ)) := by
        rw [← hD, hMdef, Matrix.mul_assoc, ← hMdef, e]; simp
      rw [a1, a2, show X * ((X - C θ) * q * q) = q * (X * (X - C θ)) * q by ring, map_mul, map_mul,
        map_mul, aeval_X]; simp
    rw [this, trace_neg, htr, neg_zero]
  have h2 : D * (N * aeval M q) = 0 := Matrix.trace_conjTranspose_mul_self_eq_zero_iff.mp h1
  rw [map_mul, ← Matrix.mul_assoc, e, hD, Matrix.neg_mul, Matrix.mul_assoc, Matrix.mul_assoc, h2,
    Matrix.mul_zero, neg_zero]
end TwoSided

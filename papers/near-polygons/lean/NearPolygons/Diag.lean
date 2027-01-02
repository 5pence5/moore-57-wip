import NearPolygons.Arith

/-!
# Diagonalising two commuting symmetric matrices, and what follows for integer matrices
-/

open Finset Polynomial Matrix Module.End

namespace NearPolygons

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- `M` is diagonal with entries `r` in the basis given by `U`, `U'`. -/
def IsDiag (U U' M : Matrix V V ℝ) (r : V → ℝ) : Prop := M = U * diagonal r * U'

lemma IsDiag.aeval {U U' M : Matrix V V ℝ} {r : V → ℝ} (hU : U * U' = 1) (h : IsDiag U U' M r)
    (q : ℝ[X]) : IsDiag U U' (aeval M q) (fun v => q.eval (r v)) := by
  have hU' : U' * U = 1 := mul_eq_one_comm.1 hU
  unfold IsDiag at *
  induction q using Polynomial.induction_on' with
  | add p q hp hq =>
    simp only [map_add, eval_add, hp, hq]
    rw [← diagonal_add, mul_add, add_mul]
  | monomial n a =>
    have : ∀ n : ℕ, M ^ n = U * diagonal (fun v => r v ^ n) * U' := by
      intro n
      induction n with
      | zero => simp [hU]
      | succ n ih =>
        rw [pow_succ, ih, h]
        calc U * diagonal (fun v => r v ^ n) * U' * (U * diagonal r * U')
            = U * diagonal (fun v => r v ^ n) * (U' * U) * diagonal r * U' := by noncomm_ring
          _ = _ := by rw [hU', mul_one, mul_assoc U, diagonal_mul_diagonal]; rfl
    rw [aeval_monomial, this, ← Algebra.smul_def, ← Matrix.smul_mul, ← Matrix.mul_smul,
      ← diagonal_smul]
    congr 3
    ext v; simp [eval_monomial]

lemma IsDiag.mul {U U' M N : Matrix V V ℝ} {r s : V → ℝ} (hU : U * U' = 1) (h : IsDiag U U' M r)
    (h2 : IsDiag U U' N s) : IsDiag U U' (M * N) (fun v => r v * s v) := by
  have hU' : U' * U = 1 := mul_eq_one_comm.1 hU
  unfold IsDiag at *
  rw [h, h2]
  calc U * diagonal r * U' * (U * diagonal s * U')
      = U * diagonal r * (U' * U) * diagonal s * U' := by noncomm_ring
    _ = _ := by rw [hU', mul_one, mul_assoc U, diagonal_mul_diagonal]

lemma IsDiag.trace {U U' M : Matrix V V ℝ} {r : V → ℝ} (hU : U * U' = 1) (h : IsDiag U U' M r) :
    M.trace = ∑ v, r v := by
  have hU' : U' * U = 1 := mul_eq_one_comm.1 hU
  rw [h, trace_mul_comm, ← mul_assoc, hU', one_mul]; simp [Matrix.trace]

lemma IsDiag.ext {U U' M : Matrix V V ℝ} {r s : V → ℝ} (hU : U * U' = 1) (h : IsDiag U U' M r)
    (h2 : IsDiag U U' M s) : r = s := by
  have hU' : U' * U = 1 := mul_eq_one_comm.1 hU
  unfold IsDiag at *
  have e : ∀ r : V → ℝ, U' * (U * diagonal r * U') * U = diagonal r := by
    intro r
    calc U' * (U * diagonal r * U') * U = (U' * U) * diagonal r * (U' * U) := by noncomm_ring
      _ = _ := by rw [hU']; simp
  have := e r
  rw [← h, h2, e s] at this
  exact (diagonal_injective this).symm

/-- The columns of `U` are eigenvectors. -/
lemma IsDiag.mulVec {U U' M : Matrix V V ℝ} {r : V → ℝ} (hU : U * U' = 1) (h : IsDiag U U' M r)
    (v : V) : M *ᵥ (fun u => U u v) = r v • (fun u => U u v) := by
  have hU' : U' * U = 1 := mul_eq_one_comm.1 hU
  have e : M * U = U * diagonal r := by rw [h, mul_assoc _ U' U, hU', mul_one]
  ext u
  have := congrFun (congrFun e u) v
  rw [Matrix.mul_apply, Matrix.mul_diagonal] at this
  simp only [Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul]
  rw [this, mul_comm]

/-- An eigenvalue is at most the largest absolute row sum. -/
lemma IsDiag.abs_le {U U' M : Matrix V V ℝ} {r : V → ℝ} (hU : U * U' = 1) (h : IsDiag U U' M r)
    {b : ℝ} (hb : ∀ u, ∑ v, |M u v| ≤ b) (v : V) : |r v| ≤ b := by
  have h1 := h.mulVec hU v
  set x : V → ℝ := fun u => U u v
  have hx : ∃ u, x u ≠ 0 := by
    by_contra hx
    push Not at hx
    have hU' : U' * U = 1 := mul_eq_one_comm.1 hU
    have := congrFun (congrFun hU' v) v
    rw [Matrix.mul_apply, one_apply_eq] at this
    rw [sum_eq_zero fun u _ => by rw [show U u v = 0 from hx u, mul_zero]] at this
    exact zero_ne_one this
  obtain ⟨u, -, hu⟩ := exists_max_image univ (fun u => |x u|) ⟨v, mem_univ _⟩
  have hpos : 0 < |x u| := by
    obtain ⟨y, hy⟩ := hx
    exact (abs_pos.2 hy).trans_le (hu y (mem_univ _))
  have h2 := congrFun h1 u
  simp only [Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul] at h2
  have : |r v| * |x u| ≤ b * |x u| := by
    rw [← abs_mul, ← h2]
    calc |∑ y, M u y * x y| ≤ ∑ y, |M u y * x y| := abs_sum_le_sum_abs _ _
      _ ≤ ∑ y, |M u y| * |x u| := sum_le_sum fun y _ => by
          rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hu y (mem_univ _)) (abs_nonneg _)
      _ = (∑ y, |M u y|) * |x u| := by rw [sum_mul]
      _ ≤ _ := by gcongr; exact hb u
  exact le_of_mul_le_mul_right this hpos

/-- Two commuting real symmetric matrices are diagonal in a common basis. -/
lemma exists_diag (A B : Matrix V V ℝ) (hA : A.IsHermitian) (hB : B.IsHermitian)
    (hAB : A * B = B * A) :
    ∃ (U U' : Matrix V V ℝ) (r s : V → ℝ), U * U' = 1 ∧ IsDiag U U' A r ∧ IsDiag U U' B s := by
  have hA' := isSymmetric_toEuclideanLin_iff.2 hA
  have hB' := isSymmetric_toEuclideanLin_iff.2 hB
  have hc : Commute (toEuclideanLin A) (toEuclideanLin B) := by
    refine LinearMap.ext fun x => ?_
    change toEuclideanLin A (toEuclideanLin B x) = toEuclideanLin B (toEuclideanLin A x)
    simp only [toLpLin_apply, Matrix.mulVec_mulVec, hAB]
  have hI0 := hA'.directSum_isInternal_of_commute hB' hc
  have hO0 := hA'.orthogonalFamily_eigenspace_inf_eigenspace hB'
  have hI := DirectSum.isInternal_ne_bot_iff.2 hI0
  have hO := hO0.comp (Subtype.val_injective (p := fun i : ℝ × ℝ =>
    (eigenspace (toEuclideanLin A) i.2 ⊓ eigenspace (toEuclideanLin B) i.1) ≠ ⊥))
  let _ := hI0.submodule_iSupIndep.fintypeNeBotOfFiniteDimensional
  have hn : Module.finrank ℝ (EuclideanSpace ℝ V) = Fintype.card V := finrank_euclideanSpace
  let b := (hI.subordinateOrthonormalBasis hn hO).reindex (Fintype.equivFin V).symm
  let x : V → ℝ × ℝ := fun v => hI.subordinateOrthonormalBasisIndex hn (Fintype.equivFin V v) hO |>.1
  have hb : ∀ v, b v ∈ (eigenspace (toEuclideanLin A) (x v).2 ⊓ eigenspace (toEuclideanLin B) (x v).1) := by
    intro v
    have := hI.subordinateOrthonormalBasis_subordinate hn (Fintype.equivFin V v) hO
    simpa [b, x] using this
  let U : Matrix V V ℝ := of fun u v => b v u
  have hU : Uᵀ * U = 1 := by
    ext i j
    have := b.inner_eq_ite i j
    rw [Matrix.mul_apply, Matrix.one_apply, ← this, PiLp.inner_apply]
    exact sum_congr rfl fun u _ => by simp [U, mul_comm]
  have hU2 : U * Uᵀ = 1 := mul_eq_one_comm.1 hU
  have key : ∀ (M : Matrix V V ℝ) (r : V → ℝ), (∀ v, toEuclideanLin M (b v) = r v • b v) →
      IsDiag U Uᵀ M r := by
    intro M r h
    have : M * U = U * diagonal r := by
      ext u v
      have := congrArg (fun y => y u) (h v)
      rw [Matrix.mul_apply, Matrix.mul_diagonal]
      simp only [U, of_apply]
      simpa [toLpLin_apply, Matrix.mulVec, dotProduct, mul_comm] using this
    unfold IsDiag
    rw [← this, mul_assoc, hU2, mul_one]
  exact ⟨U, Uᵀ, fun v => (x v).2, fun v => (x v).1, hU2,
    key A _ fun v => mem_eigenspace_iff.1 (hb v).1, key B _ fun v => mem_eigenspace_iff.1 (hb v).2⟩

end NearPolygons

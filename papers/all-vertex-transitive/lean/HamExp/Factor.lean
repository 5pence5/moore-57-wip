import HamExp.Cut

/-! A symmetric matrix as a product through its eigenvectors, with small rows. -/
open Finset Matrix
namespace HamExp
set_option linter.unusedSectionVars false
variable {V : Type} [Fintype V] [DecidableEq V]

theorem sym_factor (A : Matrix V V ℝ) (hA : A.IsSymm) {l c : ℝ}
    (hl : ∀ f : V → ℝ, |∑ x, ∑ y, f x * A x y * f y| ≤ l * ∑ x, f x ^ 2)
    (hc : 0 ≤ c) (hr : ∀ x, ∑ y, A x y ^ 2 ≤ c ^ 2) :
    ∃ (F : V → V → ℝ) (s : V → ℝ), (∀ z, |s z| ≤ 1) ∧ (∀ x y, A x y = ∑ z, s z * (F x z * F y z)) ∧
      (∀ x, ∑ z, F x z ^ 2 ≤ c) ∧ ∀ g : V → ℝ, ∑ x, (∑ z, F x z * g z) ^ 2 ≤ l * ∑ z, g z ^ 2 := by
  have hH : A.IsHermitian := by
    rw [Matrix.IsHermitian, conjTranspose_eq_transpose_of_trivial]; exact hA
  let U : Matrix V V ℝ := (hH.eigenvectorUnitary : Matrix V V ℝ)
  let ev := hH.eigenvalues
  have U1 : U * Uᵀ = 1 := by
    have := (Matrix.mem_unitaryGroup_iff).1 hH.eigenvectorUnitary.2
    rwa [star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial] at this
  have U2 : Uᵀ * U = 1 := by
    have := (Matrix.mem_unitaryGroup_iff').1 hH.eigenvectorUnitary.2
    rwa [star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial] at this
  have row : ∀ x, ∑ z, U x z ^ 2 = 1 := fun x => by
    have := congrFun (congrFun U1 x) x
    rw [Matrix.mul_apply, Matrix.one_apply_eq] at this
    rw [← this]; exact sum_congr rfl fun z _ => by rw [transpose_apply, sq]
  have col : ∀ z, ∑ x, U x z ^ 2 = 1 := fun x => by
    have := congrFun (congrFun U2 x) x
    rw [Matrix.mul_apply, Matrix.one_apply_eq] at this
    rw [← this]; exact sum_congr rfl fun z _ => by rw [transpose_apply, sq]
  have AU : ∀ x z, ∑ y, A x y * U y z = ev z * U x z := by
    intro x z
    have := congrFun (hH.mulVec_eigenvectorBasis z) x
    simpa [mulVec, dotProduct, U, ev, Matrix.IsHermitian.eigenvectorUnitary_apply] using this
  have AE : ∀ x y, A x y = ∑ z, ev z * (U x z * U y z) := by
    intro x y
    have h1 : A * U * Uᵀ = A := by rw [Matrix.mul_assoc, U1, Matrix.mul_one]
    have h2 := congrFun (congrFun h1 x) y
    rw [Matrix.mul_apply] at h2
    rw [← h2]; refine sum_congr rfl fun z _ => ?_
    rw [Matrix.mul_apply, AU, transpose_apply]; ring
  have evl : ∀ z, |ev z| ≤ l := by
    intro z
    have h1 := hl fun x => U x z
    rw [col, mul_one] at h1
    refine le_trans (le_of_eq ?_) h1
    congr 1
    calc ev z = ev z * ∑ x, U x z ^ 2 := by rw [col, mul_one]
      _ = ∑ x, U x z * (ev z * U x z) := by rw [mul_sum]; exact sum_congr rfl fun x _ => by ring
      _ = _ := sum_congr rfl fun x _ => by rw [← AU, mul_sum]; exact sum_congr rfl fun y _ => by ring
  have iso : ∀ h : V → ℝ, ∑ x, (∑ z, U x z * h z) ^ 2 = ∑ z, h z ^ 2 := by
    intro h
    have : (U *ᵥ h) ⬝ᵥ (U *ᵥ h) = h ⬝ᵥ h := by
      rw [dotProduct_mulVec, vecMul_mulVec, U2, vecMul_one]
    simpa [dotProduct, mulVec, sq] using this
  have sqe : ∀ z, √|ev z| * √|ev z| = |ev z| := fun z => Real.mul_self_sqrt (abs_nonneg _)
  refine ⟨fun x z => U x z * √|ev z|, fun z => SignType.sign (ev z), ?_, ?_, ?_, ?_⟩
  · intro z
    rcases lt_trichotomy (ev z) 0 with h | h | h <;> simp [h]
  · intro x y
    rw [AE]; refine sum_congr rfl fun z _ => ?_
    have : ((SignType.sign (ev z) : SignType) : ℝ) * |ev z| = ev z := sign_mul_abs _
    calc ev z * (U x z * U y z) = ((SignType.sign (ev z) : SignType) : ℝ) * |ev z| * (U x z * U y z) := by rw [this]
      _ = _ := by rw [← sqe]; ring
  · intro x
    have h1 : ∑ z, (ev z * U x z) ^ 2 = ∑ y, A x y ^ 2 := by
      have h2 : A *ᵥ (fun y => A x y) = fun w => ∑ z, U w z * (ev z * (ev z * U x z)) := by
        ext w
        rw [mulVec, dotProduct]
        calc ∑ y, A w y * A x y = ∑ y, ∑ z, A w y * (ev z * (U x z * U y z)) := by
              refine sum_congr rfl fun y _ => ?_
              conv_lhs => rw [AE x y, mul_sum]
          _ = ∑ z, ∑ y, A w y * (ev z * (U x z * U y z)) := sum_comm
          _ = _ := sum_congr rfl fun z _ => by
              calc ∑ y, A w y * (ev z * (U x z * U y z)) = ev z * U x z * ∑ y, A w y * U y z := by
                    rw [mul_sum]; exact sum_congr rfl fun y _ => by ring
                _ = _ := by rw [AU]; ring
      have h3 := congrFun h2 x
      rw [mulVec, dotProduct] at h3
      calc _ = ∑ z, U x z * (ev z * (ev z * U x z)) := sum_congr rfl fun z _ => by ring
        _ = ∑ y, A x y * A x y := h3.symm
        _ = _ := sum_congr rfl fun y _ => by ring
    have h2 : (∑ z, (U x z * √|ev z|) ^ 2) ^ 2 ≤ c ^ 2 := by
      have cs := sum_mul_sq_le_sq_mul_sq univ (fun z => |ev z * U x z|) (fun z => |U x z|)
      have e1 : ∑ z, |ev z * U x z| * |U x z| = ∑ z, (U x z * √|ev z|) ^ 2 := sum_congr rfl fun z _ => by
        rw [mul_pow, Real.sq_sqrt (abs_nonneg _), abs_mul, mul_assoc, ← abs_mul, ← sq, abs_sq]; ring
      simp only [sq_abs] at cs
      rw [e1, h1, row, mul_one] at cs
      exact cs.trans (hr x)
    exact le_of_sq_le_sq h2 hc |> fun h => h
  · intro g
    have h1 := iso fun z => √|ev z| * g z
    calc ∑ x, (∑ z, U x z * √|ev z| * g z) ^ 2 = ∑ x, (∑ z, U x z * (√|ev z| * g z)) ^ 2 := by
          simp only [mul_assoc]
      _ = ∑ z, (√|ev z| * g z) ^ 2 := h1
      _ ≤ _ := by
          rw [mul_sum]; refine sum_le_sum fun z _ => ?_
          rw [mul_pow, Real.sq_sqrt (abs_nonneg _)]
          exact mul_le_mul_of_nonneg_right (evl z) (sq_nonneg _)

end HamExp

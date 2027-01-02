import Mathlib

/-!
# Repairing a matrix that satisfies a quadratic equation outside a few rows and columns

`A` and `D` are symmetric and commute, and `M = A² - c A - e - D` is the error of `A`. `P` is the
projection onto a set `Q` of indices. Suppose the error vanishes outside the rows and columns of `Q`,
`M D = 0`, and the part of `A` with rows outside `Q` and columns in `Q` has a left inverse `L`.
Then `A - L M` satisfies the equation exactly, differs from `A` only inside `Q × Q`, and is the only
symmetric matrix with these two properties.
-/

namespace General
open Matrix Finset

section ring
variable {R : Type*} [Ring R]

/-- the algebra, in any ring with an involution given by `t` -/
theorem repair_ring {A D M P L Lt : R} {c e : R} (hc : ∀ x, c * x = x * c) (he : ∀ x, e * x = x * e)
    (hAD : A * D = D * A) (hM : M = A * A - c * A - e - D) (hMD : M * D = 0) (hDM : D * M = 0)
    (hQ : (1 - P) * M * (1 - P) = 0)
    (hL1 : L * P = 0) (hL2 : P * L = L) (hL : L * A * P = P)
    (hT1 : P * Lt = 0) (hT : P * A * Lt = P) :
    L * M = M * Lt ∧ P * (L * M) * P = L * M ∧
      (A - L * M) * (A - L * M) = c * (A - L * M) + e + D := by
  have hAM : A * M = M * A := by
    rw [hM]; simp only [mul_sub, sub_mul, hAD, mul_assoc, ← he A, hc A]
  have hL1' : L * (1 - P) = L := by rw [mul_sub, hL1, mul_one, sub_zero]
  have hT1' : (1 - P) * Lt = Lt := by rw [sub_mul, hT1, one_mul, sub_zero]
  have e1 : L * M * (1 - P) = 0 := by
    calc L * M * (1 - P) = L * ((1 - P) * M * (1 - P)) := by
          conv_lhs => rw [← hL1']
          simp only [mul_assoc]
      _ = 0 := by rw [hQ, mul_zero]
  have e1' : L * M * P = L * M := by
    have := e1; rw [mul_sub, mul_one, sub_eq_zero] at this; exact this.symm
  have e2 : (1 - P) * (M * Lt) = 0 := by
    calc (1 - P) * (M * Lt) = ((1 - P) * M * (1 - P)) * Lt := by
          conv_lhs => rw [← hT1']
          simp only [mul_assoc]
      _ = 0 := by rw [hQ, zero_mul]
  have e2' : P * (M * Lt) = M * Lt := by
    have := e2; rw [sub_mul, one_mul, sub_eq_zero] at this; exact this.symm
  have e0 : P * (L * M) = L * M := by rw [← mul_assoc, hL2]
  have sym : L * M = M * Lt := by
    calc L * M = L * M * P := e1'.symm
      _ = L * M * (P * A * Lt) := by rw [hT]
      _ = (L * M * P) * A * Lt := by simp only [mul_assoc]
      _ = L * (M * A) * Lt := by rw [e1']; simp only [mul_assoc]
      _ = L * A * (M * Lt) := by rw [← hAM]; simp only [mul_assoc]
      _ = L * A * P * (M * Lt) := by conv_lhs => rw [← e2']
                                     simp only [mul_assoc]
      _ = M * Lt := by rw [hL, e2']
  refine ⟨sym, by rw [e0, e1'], ?_⟩
  -- the error of the new matrix has no rows outside `Q`
  have hMP : (1 - P) * M = (1 - P) * A * (L * M) := by
    have h : (1 - P) * M * P = (1 - P) * M := by
      have := hQ; rw [mul_sub, mul_one, sub_eq_zero] at this; exact this.symm
    calc (1 - P) * M = (1 - P) * M * P := h.symm
      _ = (1 - P) * M * (P * A * Lt) := by rw [hT]
      _ = (1 - P) * M * P * (A * Lt) := by simp only [mul_assoc]
      _ = (1 - P) * (M * A) * Lt := by rw [h]; simp only [mul_assoc]
      _ = _ := by rw [← hAM, sym]; simp only [mul_assoc]
  set E := L * M with hE
  set N := A - E with hN
  set Z := N * N - c * N - e - D with hZ
  have hED : E * D = 0 := by rw [hE, mul_assoc, hMD, mul_zero]
  have hDE : D * E = 0 := by rw [sym, ← mul_assoc, hDM, zero_mul]
  have hPE : (1 - P) * E = 0 := by rw [sub_mul, one_mul, e0, sub_self]
  have hZ1 : (1 - P) * Z = 0 := by
    have : Z = M - A * E - E * N + c * E := by
      rw [hZ, hM, hN]; simp only [mul_sub, sub_mul]; abel
    rw [this, mul_add, mul_sub, mul_sub, hMP, ← mul_assoc _ E N, hPE, zero_mul, hc E,
      ← mul_assoc _ E c, hPE, zero_mul]
    simp only [mul_assoc]; abel
  have hNZ : N * Z = Z * N := by
    have h1 : N * D = D * N := by rw [hN, sub_mul, mul_sub, hED, hDE, hAD]
    rw [hZ]; simp only [mul_sub, sub_mul, h1, mul_assoc, ← he N]
    rw [← mul_assoc N c N, ← hc N, mul_assoc]
  have hLN : L * N = L * A := by
    have : L * E = 0 := by rw [← e0, ← mul_assoc, hL1, zero_mul]
    rw [hN, mul_sub, this, sub_zero]
  have hPZ : P * Z = Z := by
    have := hZ1; rw [sub_mul, one_mul, sub_eq_zero] at this; exact this.symm
  have hZ0 : Z = 0 := by
    calc Z = L * A * P * Z := by rw [hL, hPZ]
      _ = L * N * Z := by rw [mul_assoc _ P Z, hPZ, hLN]
      _ = L * (Z * N) := by rw [mul_assoc, hNZ]
      _ = L * ((1 - P) * Z) * N := by rw [← mul_assoc L (1 - P), hL1', mul_assoc]
      _ = 0 := by rw [hZ1, mul_zero, zero_mul]
  have : N * N = Z + c * N + e + D := by rw [hZ]; abel
  rw [this, hZ0, zero_add]

/-- the repaired matrix is the only one -/
theorem unique_ring {A D M P L F : R} {c e : R} (hM : M = A * A - c * A - e - D)
    (hL1 : L * P = 0) (hL : L * A * P = P) (hc : ∀ x, c * x = x * c)
    (hF1 : P * F = F) (hN : (A - F) * (A - F) = c * (A - F) + e + D) : F = L * M := by
  have h : M = A * F + F * (A - F) - c * F := by
    have : A * A - c * A - e - D = A * A - (A - F) * (A - F) - c * F := by
      rw [hN, mul_sub]; abel
    rw [hM, this]; simp only [mul_sub, sub_mul]; abel
  have hLF : L * F = 0 := by rw [← hF1, ← mul_assoc, hL1, zero_mul]
  rw [h, mul_sub, mul_add, ← mul_assoc L F, hLF, zero_mul, hc F, ← mul_assoc L F, hLF, zero_mul,
    add_zero, sub_zero, ← mul_assoc]
  conv_rhs => rw [← hF1]
  rw [← mul_assoc, hL, hF1]
end ring

variable {V R : Type*} [Fintype V] [DecidableEq V] [CommRing R]

/-- the projection onto a set of indices -/
def pr (R : Type*) [CommRing R] (Q : Finset V) : Matrix V V R := diagonal fun x => if x ∈ Q then 1 else 0

lemma pr_mul (Q : Finset V) (X : Matrix V V R) (x y : V) :
    (pr R Q * X) x y = if x ∈ Q then X x y else 0 := by
  simp [pr, diagonal_mul]
lemma mul_pr (Q : Finset V) (X : Matrix V V R) (x y : V) :
    (X * pr R Q) x y = if y ∈ Q then X x y else 0 := by
  simp [pr, mul_diagonal]
omit [Fintype V] in
lemma pr_T (Q : Finset V) : (pr R Q)ᵀ = pr R Q := by simp [pr]

/-- **The repair theorem.** -/
theorem repair (A D L : Matrix V V R) (c e : R) (Q : Finset V) (hA : Aᵀ = A) (hD : Dᵀ = D)
    (hAD : A * D = D * A) (hMD : (A * A - c • A - e • 1 - D) * D = 0)
    (hQ : ∀ x ∉ Q, ∀ y ∉ Q, (A * A - c • A - e • 1 - D) x y = 0)
    (hL1 : ∀ x y, x ∉ Q ∨ y ∈ Q → L x y = 0)
    (hL : ∀ x ∈ Q, ∀ y ∈ Q, (L * A) x y = if x = y then 1 else 0) :
    ∃ N : Matrix V V R, Nᵀ = N ∧ N * N = c • N + e • 1 + D ∧
      N = A - L * (A * A - c • A - e • 1 - D) ∧
      (∀ x y, x ∉ Q ∨ y ∉ Q → N x y = A x y) ∧
      ∀ N' : Matrix V V R, (∀ x y, x ∉ Q ∨ y ∉ Q → N' x y = A x y) →
        N' * N' = c • N' + e • 1 + D → N' = N := by
  set M := A * A - c • A - e • 1 - D with hM
  have hMT : Mᵀ = M := by
    simp only [hM, transpose_sub, transpose_mul, transpose_smul, hA, hD, transpose_one]
  have hDM : D * M = 0 := by
    have := congrArg transpose hMD; rwa [transpose_mul, hD, hMT, transpose_zero] at this
  have cs : ∀ (r : R) (X : Matrix V V R), (r • (1 : Matrix V V R)) * X = r • X := fun r X => by
    rw [smul_mul_assoc, one_mul]
  have cc : ∀ (r : R) (X : Matrix V V R),
      (r • (1 : Matrix V V R)) * X = X * (r • (1 : Matrix V V R)) := fun r X => by
    rw [cs, mul_smul_comm, mul_one]
  have hM' : M = A * A - (c • (1 : Matrix V V R)) * A - e • 1 - D := by rw [cs]
  have p2 : (1 - pr R Q) * M * (1 - pr R Q) = 0 := by
    ext x y
    rw [mul_sub, mul_one, Matrix.sub_apply, mul_pr, sub_mul, one_mul, Matrix.sub_apply, pr_mul]
    by_cases hx : x ∈ Q <;> by_cases hy : y ∈ Q <;> simp [hx, hy]
    exact hQ x hx y hy
  have p3 : L * pr R Q = 0 := by
    ext x y; rw [mul_pr]; split_ifs with h
    · exact hL1 x y (Or.inr h)
    · rfl
  have p4 : pr R Q * L = L := by
    ext x y; rw [pr_mul]; split_ifs with h
    · rfl
    · exact (hL1 x y (Or.inl h)).symm
  have p5 : L * A * pr R Q = pr R Q := by
    ext x y
    by_cases hx : x ∈ Q
    · rw [mul_pr]; by_cases hy : y ∈ Q
      · simp only [hy, ite_true, hL x hx y hy, pr, diagonal_apply, hx]
      · simp only [hy, ite_false, pr, diagonal_apply]
        rw [ite_eq_right fun e : x = y => hy (e ▸ hx)]
    · conv_lhs => rw [← p4]
      rw [mul_assoc, mul_assoc, pr_mul, ite_eq_right hx, pr, diagonal_apply, ite_eq_right hx, ite_self]
  have t1 := congrArg transpose p3
  have t3 := congrArg transpose p5
  rw [transpose_mul, pr_T, transpose_zero] at t1
  rw [transpose_mul, pr_T, transpose_mul, hA, ← mul_assoc] at t3
  obtain ⟨r1, r2, r3⟩ := repair_ring (cc c) (cc e) hAD hM' hMD hDM p2 p3 p4 p5 t1 t3
  have r4 : ∀ x y, x ∉ Q ∨ y ∉ Q → (L * M) x y = 0 := by
    intro x y h; rw [← r2, mul_pr]
    split_ifs with hy
    · rw [pr_mul, ite_eq_right (by tauto)]
    · rfl
  refine ⟨A - L * M, ?_, by rw [r3, cs], rfl, fun x y h => by
    rw [Matrix.sub_apply, r4 x y h, sub_zero], fun N' h1 h2 => ?_⟩
  · rw [transpose_sub, hA, transpose_mul, hMT, r1]
  · have hF : pr R Q * (A - N') = A - N' := by
      ext x y; rw [pr_mul]; split_ifs with h
      · rfl
      · rw [Matrix.sub_apply, h1 x y (Or.inl h), sub_self]
    have := unique_ring (F := A - N') hM' p3 p5 (cc c) hF (by rw [sub_sub_cancel, cs]; exact h2)
    rw [← this, sub_sub_cancel]

end General

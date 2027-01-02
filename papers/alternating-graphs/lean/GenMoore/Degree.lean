import Mathlib

/-!
# Which degrees are possible

`Θ(A) = (κ - 1) I + J - A Aᵀ`. We show that for odd `κ` a solution of `Θ²(A) = A` needs
`κ = j² + j + 1`, and a solution of `Θ³(A) = A` needs `κ = j² + j + 1` or `κ = j² + j + 3`.
-/

namespace GenMoore

open Module Matrix

/-! ### A parity argument: rank and nullity -/

section Parity

variable {W : Type*} [AddCommGroup W] [Module ℚ W] [FiniteDimensional ℚ W]

/-- If `T² = c` on a space of odd dimension, then `c` is a square. -/
theorem isSquare_of_odd (T : W →ₗ[ℚ] W) (c : ℚ) (hT : ∀ w, T (T w) = c • w)
    (hodd : Odd (finrank ℚ W)) : IsSquare c := by
  have h1 : T * T = c • (1 : W →ₗ[ℚ] W) := LinearMap.ext fun w => by simpa using hT w
  have h2 := congrArg LinearMap.det h1
  rw [map_mul, LinearMap.det_smul, map_one, mul_one] at h2
  obtain ⟨t, ht⟩ := hodd
  rw [ht] at h2
  by_cases hc : c = 0
  · rw [hc]; exact ⟨0, by simp⟩
  · refine ⟨LinearMap.det T / c ^ t, ?_⟩
    field_simp
    linear_combination -h2

/-- `P` splits an odd dimension into kernel and range, and one of them is odd. -/
theorem isSquare_or (P T₁ T₂ : W →ₗ[ℚ] W) (c₁ c₂ : ℚ) (h₁ : Commute P T₁) (h₂ : Commute P T₂)
    (hk : ∀ w, P w = 0 → T₁ (T₁ w) = c₁ • w) (hr : ∀ w, T₂ (T₂ (P w)) = c₂ • P w)
    (hodd : Odd (finrank ℚ W)) : IsSquare c₁ ∨ IsSquare c₂ := by
  have h := P.finrank_range_add_finrank_ker
  rw [← h, Nat.odd_add] at hodd
  have c1 : ∀ w, P (T₁ w) = T₁ (P w) := fun w => LinearMap.congr_fun h₁ w
  have c2 : ∀ w, P (T₂ w) = T₂ (P w) := fun w => LinearMap.congr_fun h₂ w
  rcases Nat.even_or_odd (finrank ℚ (LinearMap.ker P)) with he | ho
  · right
    refine isSquare_of_odd (T₂.restrict (p := LinearMap.range P) (q := LinearMap.range P) ?_) c₂ ?_
      (hodd.2 he)
    · rintro _ ⟨w, rfl⟩; exact ⟨T₂ w, c2 w⟩
    · rintro ⟨_, w, rfl⟩; exact Subtype.ext (hr w)
  · left
    refine isSquare_of_odd (T₁.restrict (p := LinearMap.ker P) (q := LinearMap.ker P) ?_) c₁ ?_ ho
    · intro w hw
      rw [LinearMap.mem_ker] at hw ⊢
      rw [c1, hw, map_zero]
    · rintro ⟨w, hw⟩; exact Subtype.ext (hk w hw)

open Polynomial in
/-- The same for polynomials in one map `f`. -/
theorem parity_poly (f : W →ₗ[ℚ] W) (r p t₁ t₂ a b : ℚ[X]) (c₁ c₂ : ℚ) (hr : aeval f r = 0)
    (h₁ : t₁ * t₁ - C c₁ = a * p) (h₂ : (t₂ * t₂ - C c₂) * p = b * r)
    (hodd : Odd (finrank ℚ W)) : IsSquare c₁ ∨ IsSquare c₂ := by
  refine isSquare_or (aeval f p) (aeval f t₁) (aeval f t₂) c₁ c₂ ?_ ?_ (fun w hw => ?_)
    (fun w => ?_) hodd
  · exact (Commute.all p t₁).map (aeval f)
  · exact (Commute.all p t₂).map (aeval f)
  · have h := LinearMap.congr_fun (congrArg (aeval f) h₁) w
    simp only [map_sub, map_mul, aeval_C, LinearMap.sub_apply, Module.End.mul_apply, hw, map_zero,
      Module.algebraMap_end_apply] at h
    exact sub_eq_zero.1 h
  · have h := LinearMap.congr_fun (congrArg (aeval f) h₂) w
    simp only [map_sub, map_mul, aeval_C, LinearMap.sub_apply, Module.End.mul_apply, hr, mul_zero,
      LinearMap.zero_apply, Module.algebraMap_end_apply] at h
    exact sub_eq_zero.1 h

open Polynomial in
/-- `x ↦ c - x²` -/
noncomputable def step (c : ℚ) (q : ℚ[X]) : ℚ[X] := C c - q * q

open Polynomial in
theorem parity_two (f : W →ₗ[ℚ] W) (c : ℚ) (h : aeval f ((step c)^[2] X) = f)
    (hodd : Odd (finrank ℚ W)) : IsSquare (4 * c + 1) ∨ IsSquare (4 * c - 3) := by
  refine parity_poly f (X - (step c)^[2] X) (X - step c X) (2 * X + 1) (2 * X - 1) 4 4 _ _
    (by rw [map_sub, h, aeval_X, sub_self]) ?_ ?_ hodd
  · simp only [step, map_add, map_mul, map_ofNat, map_one]; ring
  · simp only [step, Function.iterate_succ_apply', Function.iterate_zero, id, map_sub, map_mul,
      map_ofNat]; ring

open Polynomial in
theorem parity_three (f : W →ₗ[ℚ] W) (c : ℚ) (h : aeval f ((step c)^[3] X) = f)
    (hodd : Odd (finrank ℚ W)) : IsSquare (4 * c + 1) ∨ IsSquare (4 * c - 7) := by
  refine parity_poly f (X - (step c)^[3] X) (X - step c X) (2 * X + 1)
    (2 * (X + step c X + step c (step c X)) - 1) 4 (4 * (X ^ 2 + X + 2 - C c)) _ _
    (by rw [map_sub, h, aeval_X, sub_self]) ?_ ?_ hodd
  · simp only [step, map_add, map_mul, map_ofNat, map_one]; ring
  · simp only [step, Function.iterate_succ_apply', Function.iterate_zero, id, map_sub, map_mul,
      map_ofNat]; ring

end Parity

/-! ### From matrices to one linear map -/

/-- The operator of Abreu, Funk, Labbate and Napolitano: `Θ(A) = (κ - 1) I + J - A Aᵀ`. -/
def Theta {n : ℕ} (κ : ℤ) (A : Matrix (Fin n) (Fin n) ℤ) : Matrix (Fin n) (Fin n) ℤ :=
  (κ - 1) • (1 : Matrix (Fin n) (Fin n) ℤ) + Matrix.of (fun _ _ => 1) - A * Aᵀ

theorem theta_symm {n : ℕ} (κ : ℤ) (A : Matrix (Fin n) (Fin n) ℤ) : (Theta κ A)ᵀ = Theta κ A := by
  have hJ : (Matrix.of fun _ _ => 1 : Matrix (Fin n) (Fin n) ℤ)ᵀ = Matrix.of fun _ _ => 1 := rfl
  simp only [Theta, transpose_sub, transpose_add, transpose_smul, transpose_one, transpose_mul,
    transpose_transpose, hJ]

/-- A periodic matrix is symmetric (Theorem 1.4 (S) of the paper). -/
theorem symm_of_periodic {n : ℕ} {κ : ℤ} {A : Matrix (Fin n) (Fin n) ℤ} {m : ℕ} (hm : 0 < m)
    (h : (Theta κ)^[m] A = A) : Aᵀ = A := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm.ne'
  rw [Function.iterate_succ_apply'] at h
  rw [← h, theta_symm]

/-- sum of the coordinates -/
def total (n : ℕ) : (Fin n → ℚ) →ₗ[ℚ] ℚ := ∑ i, LinearMap.proj i

theorem total_apply {n : ℕ} (v : Fin n → ℚ) : total n v = ∑ i, v i := by simp [total]

theorem finrank_ker_total (n : ℕ) : finrank ℚ (LinearMap.ker (total (n + 1))) = n := by
  have h := (total (n + 1)).finrank_range_add_finrank_ker
  have hs : Function.Surjective (total (n + 1)) := fun c =>
    ⟨Pi.single 0 c, by rw [total_apply]; simp⟩
  rw [LinearMap.range_eq_top.2 hs, finrank_top] at h
  simp at h
  omega

/-- A periodic integer matrix with constant column sums gives a periodic linear map on the vectors
of sum zero. -/
theorem exists_map {n : ℕ} (κ s : ℤ) (A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℤ) {m : ℕ}
    (hm : 0 < m) (hcol : ∀ j, ∑ i, A i j = s) (h : (Theta κ)^[m] A = A) :
    ∃ f : LinearMap.ker (total (n + 1)) →ₗ[ℚ] LinearMap.ker (total (n + 1)),
      Polynomial.aeval f ((step ((κ : ℚ) - 1))^[m] Polynomial.X) = f := by
  let c : ℚ := (κ : ℚ) - 1
  let Q : Matrix (Fin (n + 1)) (Fin (n + 1)) ℤ → Matrix (Fin (n + 1)) (Fin (n + 1)) ℚ :=
    fun B => B.map (Int.castRingHom ℚ)
  have hmap : ∀ w ∈ LinearMap.ker (total (n + 1)), (Q A).mulVecLin w ∈
      LinearMap.ker (total (n + 1)) := by
    intro w hw
    rw [LinearMap.mem_ker, total_apply] at hw ⊢
    simp only [mulVecLin_apply, mulVec, dotProduct]
    rw [Finset.sum_comm]
    have : ∀ j, ∑ i, Q A i j * w j = s * w j := fun j => by
      rw [← Finset.sum_mul, ← hcol j]; simp [Q]
    rw [Finset.sum_congr rfl fun j _ => this j, ← Finset.mul_sum, hw, mul_zero]
  let f := (Q A).mulVecLin.restrict hmap
  have key : ∀ i, ((Theta κ)^[i] A)ᵀ = (Theta κ)^[i] A ∧ ∀ w : LinearMap.ker (total (n + 1)),
      Q ((Theta κ)^[i] A) *ᵥ (w : Fin (n + 1) → ℚ) =
        (Polynomial.aeval f ((step c)^[i] Polynomial.X) w : LinearMap.ker (total (n + 1))) := by
    intro i
    induction i with
    | zero => exact ⟨symm_of_periodic hm h, fun w => by simp [f]⟩
    | succ i ih =>
      obtain ⟨h1, h2⟩ := ih
      simp only [Function.iterate_succ_apply']
      refine ⟨theta_symm _ _, fun w => ?_⟩
      generalize (Theta κ)^[i] A = B at h1 h2
      have hw : ∑ j, (w : Fin (n + 1) → ℚ) j = 0 := by
        have := w.2; rwa [LinearMap.mem_ker, total_apply] at this
      have hQ : Q (Theta κ B) = c • (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) ℚ) +
          Matrix.of (fun _ _ => 1) - Q B * Q B := by
        have h3 : Q B * Q B = (B * B).map (Int.castRingHom ℚ) := (Matrix.map_mul).symm
        rw [h3]
        ext a b
        rw [Theta, h1]
        simp only [Q, c, Matrix.map_apply, Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply,
          Matrix.one_apply, Matrix.of_apply, smul_eq_mul, map_sub, map_add, map_mul, map_one,
          eq_intCast, Int.cast_ite, Int.cast_one, Int.cast_zero]
      have hJ : (Matrix.of (fun _ _ => 1) : Matrix (Fin (n + 1)) (Fin (n + 1)) ℚ) *ᵥ
          (w : Fin (n + 1) → ℚ) = 0 := by
        ext a; simp [mulVec, dotProduct, hw]
      rw [hQ, sub_mulVec, add_mulVec, hJ, smul_mulVec, one_mulVec, ← mulVec_mulVec, h2, h2, step]
      simp [Module.algebraMap_end_apply]
  refine ⟨f, LinearMap.ext fun w => Subtype.ext ?_⟩
  rw [← (key m).2 w, h]
  rfl

/-! ### The theorems -/

/-- The solutions `S_κ` of the generalised Hoffman–Singleton equation `Θ^m(A) = A`: a 0-1 matrix
of order `κ² + 1` with all row and column sums `κ`. -/
structure IsSolution (κ m : ℕ) (A : Matrix (Fin (κ ^ 2 + 1)) (Fin (κ ^ 2 + 1)) ℤ) : Prop where
  zero_one : ∀ i j, A i j = 0 ∨ A i j = 1
  row : ∀ i, ∑ j, A i j = κ
  col : ∀ j, ∑ i, A i j = κ
  periodic : (Theta κ)^[m] A = A

theorem exists_of_sq {κ : ℕ} {a : ℤ} (hκ : 0 < κ) (ha : a % 2 = 1) (h : IsSquare (4 * ((κ : ℚ) - 1) + a)) :
    ∃ j : ℕ, 4 * (κ : ℤ) - 4 + a = (2 * j + 1) ^ 2 := by
  have h1 : IsSquare (((4 * (κ : ℤ) - 4 + a : ℤ)) : ℚ) := by
    convert h using 1; push_cast; ring
  rw [Rat.isSquare_intCast_iff] at h1
  obtain ⟨r, hr⟩ := h1
  have hodd : r.natAbs % 2 = 1 := by
    rcases Nat.mod_two_eq_zero_or_one r.natAbs with h0 | h0
    · exfalso
      obtain ⟨t, ht⟩ : ∃ t, r = 2 * t := ⟨r / 2, by omega⟩
      rw [ht] at hr
      have : 4 * (κ : ℤ) - 4 + a = 4 * (t * t) := by rw [hr]; ring
      omega
    · exact h0
  refine ⟨r.natAbs / 2, ?_⟩
  have h2 : (2 * ((r.natAbs / 2 : ℕ) : ℤ) + 1) = (r.natAbs : ℤ) := by omega
  rw [h2, Int.natAbs_sq, hr]; ring

/-- **Period 2.** A solution of `Θ²(A) = A` of odd degree `κ` needs `κ = j² + j + 1`. -/
theorem degree_of_period_two {κ : ℕ} (hκ : Odd κ) {A} (h : IsSolution κ 2 A) :
    ∃ j : ℕ, κ = j ^ 2 + j + 1 := by
  obtain ⟨f, hf⟩ := exists_map (κ : ℤ) κ A two_pos h.col h.periodic
  have hodd : Odd (finrank ℚ (LinearMap.ker (total (κ ^ 2 + 1)))) := by
    rw [finrank_ker_total]; exact hκ.pow
  rcases parity_two f _ hf hodd with h1 | h1
  · obtain ⟨j, hj⟩ := exists_of_sq (a := 1) hκ.pos (by decide) (by exact_mod_cast h1)
    exact ⟨j, by zify; linarith⟩
  · obtain ⟨j, hj⟩ := exists_of_sq (a := -3) hκ.pos (by decide) (by push_cast at h1 ⊢; rwa [← sub_eq_add_neg])
    exfalso
    obtain ⟨t, rfl⟩ := hκ
    obtain ⟨u, hu⟩ := Int.even_mul_succ_self (j : ℤ)
    push_cast at hj
    have : (2 * (j : ℤ) + 1) ^ 2 = 4 * (j * (j + 1)) + 1 := by ring
    omega

/-- **Period 3.** A solution of `Θ³(A) = A` of odd degree `κ` needs `κ = j² + j + 1` or
`κ = j² + j + 3`. -/
theorem degree_of_period_three {κ : ℕ} (hκ : Odd κ) {A} (h : IsSolution κ 3 A) :
    ∃ j : ℕ, κ = j ^ 2 + j + 1 ∨ κ = j ^ 2 + j + 3 := by
  obtain ⟨f, hf⟩ := exists_map (κ : ℤ) κ A three_pos h.col h.periodic
  have hodd : Odd (finrank ℚ (LinearMap.ker (total (κ ^ 2 + 1)))) := by
    rw [finrank_ker_total]; exact hκ.pow
  rcases parity_three f _ hf hodd with h1 | h1
  · obtain ⟨j, hj⟩ := exists_of_sq (a := 1) hκ.pos (by decide) (by exact_mod_cast h1)
    exact ⟨j, .inl (by zify; linarith)⟩
  · obtain ⟨j, hj⟩ := exists_of_sq (a := -7) hκ.pos (by decide) (by push_cast at h1 ⊢; rwa [← sub_eq_add_neg])
    exact ⟨j, .inr (by zify; linarith)⟩

/-! ### Solutions exist: degree 4 with period 2, degree 3 with period 3 -/

/-- the matrix whose row `i` has the binary digits of `r i` -/
def ofRows {n : ℕ} (r : Fin n → ℕ) : Matrix (Fin n) (Fin n) ℤ :=
  Matrix.of fun i j => if (r i).testBit j then 1 else 0

theorem ofRows_zero_one {n : ℕ} (r : Fin n → ℕ) (i j : Fin n) :
    ofRows r i j = 0 ∨ ofRows r i j = 1 := by
  unfold ofRows; rw [Matrix.of_apply]; split_ifs <;> simp

def A17 : Matrix (Fin 17) (Fin 17) ℤ := ofRows ![30, 101, 387, 3585, 28673, 37378, 74754, 82436,
  43012, 8360, 49224, 69896, 67632, 848, 33936, 17696, 6336]

def A10 : Matrix (Fin 10) (Fin 10) ℤ := ofRows ![14, 21, 35, 193, 322, 644, 280, 552, 592, 416]

theorem A17_sum : (∀ i : Fin 17, ∑ j : Fin 17, A17 i j = 4) ∧
    (∀ j : Fin 17, ∑ i : Fin 17, A17 i j = 4) := by decide +kernel
theorem A17_periodic : (Theta 4)^[2] A17 = A17 ∧ Theta 4 A17 ≠ A17 := by decide +kernel
theorem A10_sum : (∀ i : Fin 10, ∑ j : Fin 10, A10 i j = 3) ∧
    (∀ j : Fin 10, ∑ i : Fin 10, A10 i j = 3) := by decide +kernel
theorem A10_periodic : (Theta 3)^[3] A10 = A10 ∧ Theta 3 A10 ≠ A10 := by decide +kernel

theorem solution_17 : IsSolution 4 2 A17 :=
  ⟨ofRows_zero_one _, A17_sum.1, A17_sum.2, A17_periodic.1⟩

theorem solution_10 : IsSolution 3 3 A10 :=
  ⟨ofRows_zero_one _, A10_sum.1, A10_sum.2, A10_periodic.1⟩

end GenMoore

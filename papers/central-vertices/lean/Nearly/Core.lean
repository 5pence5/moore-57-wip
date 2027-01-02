import Mathlib

/-!
# Symmetric matrices that almost satisfy a quadratic equation

Everything here is about a symmetric rational matrix `A` with constant row sum `k`, and its error
`M = A^2 - c A - e - μ J`. No graph is needed: entries may be negative and the diagonal nonzero.
-/

namespace Nearly
set_option linter.unusedSectionVars false
set_option linter.unusedDecidableInType false
set_option linter.unusedSimpArgs false
open Matrix Finset

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The orthogonal projection onto the range of a symmetric rational matrix. -/
theorem exists_proj (M : Matrix V V ℚ) (hM : Mᵀ = M) : ∃ E Y : Matrix V V ℚ,
    Eᵀ = E ∧ E * E = E ∧ E * M = M ∧ M * E = M ∧ E = M * Y ∧ E.trace = M.rank := by
  have hr : LinearMap.range (M * M).mulVecLin = LinearMap.range M.mulVecLin := by
    apply Submodule.eq_of_le_of_finrank_eq
    · rw [mulVecLin_mul]; exact LinearMap.range_comp_le_range _ _
    · have := rank_transpose_mul_self M
      rw [hM] at this
      rw [Matrix.rank_eq_finrank_range_toLin (M * M) (Pi.basisFun ℚ V) (Pi.basisFun ℚ V),
        Matrix.rank_eq_finrank_range_toLin M (Pi.basisFun ℚ V) (Pi.basisFun ℚ V)] at this
      exact this
  have hY : ∀ j, ∃ y : V → ℚ, (M * M) *ᵥ y = fun i => M i j := by
    intro j
    have : (fun i => M i j) ∈ LinearMap.range M.mulVecLin :=
      ⟨Pi.single j 1, by ext i; simp⟩
    rw [← hr] at this; exact this
  choose y hy using hY
  let Y : Matrix V V ℚ := of fun i j => y j i
  have h1 : M * M * Y = M := by
    ext i j; exact congrFun (hy j) i
  have h2 : M * (M * Y) = M := by rw [← Matrix.mul_assoc, h1]
  have h3 : (M * Y)ᵀ * M = M := by
    have := congrArg transpose h2; rwa [transpose_mul, hM] at this
  have h4 : (M * Y)ᵀ * (M * Y) = M * Y := by rw [← Matrix.mul_assoc, h3]
  have h5 : (M * Y)ᵀ = M * Y := by
    have := congrArg transpose h4; rw [transpose_mul, transpose_transpose] at this
    rw [← this, h4]
  rw [h5] at h3 h4
  refine ⟨M * Y, Y, h5, h4, h3, h2, rfl, ?_⟩
  have hrk : (M * Y).rank = M.rank := by
    apply le_antisymm (rank_mul_le_left _ _)
    conv_lhs => rw [← h3]
    exact rank_mul_le_left _ _
  rw [← hrk]
  exact trace_idem h4
where
  trace_idem {R : Type _} [Field R] {E : Matrix V V R} (h : E * E = E) : E.trace = E.rank := by
    have hp : LinearMap.IsProj (LinearMap.range E.mulVecLin) E.mulVecLin := by
      refine ⟨fun x => ⟨x, rfl⟩, ?_⟩
      rintro _ ⟨x, rfl⟩
      simp [mulVec_mulVec, h]
    have := hp.trace
    rw [Matrix.trace_mulVecLin_eq] at this
    rw [this, Matrix.rank_eq_finrank_range_toLin E (Pi.basisFun R V) (Pi.basisFun R V)]; rfl

/-- A rational matrix whose square is a non-square multiple of a projection has trace zero. -/
theorem trace_zero {X F : Matrix V V ℚ} {D : ℚ} (hD : 0 ≤ D) (hsq : ¬ IsSquare D)
    (h1 : X * X = D • F) (h2 : X * F = X) (h3 : F * X = X) (h4 : F * F = F) : X.trace = 0 := by
  have hirr : Irrational (√(D : ℝ)) := (irrational_sqrt_ratCast_iff_of_nonneg hD).2 hsq
  set s := √(D : ℝ) with hs
  have hs2 : s * s = D := Real.mul_self_sqrt (by exact_mod_cast hD)
  have hs0 : s ≠ 0 := hirr.ne_zero
  let f := (Rat.castHom ℝ).mapMatrix (m := V)
  have g1 : f X * f X = (D : ℝ) • f F := by
    rw [← map_mul, h1]; ext i j; simp [f]
  have g2 : f X * f F = f X := by rw [← map_mul, h2]
  have g3 : f F * f X = f X := by rw [← map_mul, h3]
  have g4 : f F * f F = f F := by rw [← map_mul, h4]
  have hP : ((1 / 2 : ℝ) • (f F + s⁻¹ • f X)) * ((1 / 2 : ℝ) • (f F + s⁻¹ • f X))
      = (1 / 2 : ℝ) • (f F + s⁻¹ • f X) := by
    simp only [smul_mul_assoc, mul_smul_comm, add_mul, mul_add, g1, g2, g3, g4, smul_smul, ← hs2]
    ext i j
    simp only [Matrix.smul_apply, Matrix.add_apply, smul_eq_mul]
    field_simp
    ring
  have ht := exists_proj.trace_idem hP
  have t1 : (f F).trace = (F.trace : ℝ) := by simp [f, trace]
  have t2 : (f X).trace = (X.trace : ℝ) := by simp [f, trace]
  rw [trace_smul, trace_add, trace_smul, t1, t2] at ht
  by_contra hne
  have hne' : (X.trace : ℝ) ≠ 0 := by exact_mod_cast hne
  generalize (((1 / 2 : ℝ) • (f F + s⁻¹ • f X)).rank) = m at ht
  simp only [smul_eq_mul] at ht
  have hk : s * (2 * m - F.trace) = X.trace := by field_simp at ht ⊢; linarith
  have hk0 : (2 * m - F.trace : ℚ) ≠ 0 := by
    intro h0
    have : (2 * (m : ℝ) - F.trace) = 0 := by exact_mod_cast h0
    rw [this, mul_zero] at hk; exact hne' hk.symm
  refine hirr ⟨X.trace / (2 * m - F.trace), ?_⟩
  have : (2 * (m : ℝ) - F.trace) ≠ 0 := by exact_mod_cast hk0
  push_cast; rw [← hk]; field_simp

theorem trace_sq_nonneg {T : Matrix V V ℚ} (h : Tᵀ = T) : 0 ≤ (T * T).trace := by
  have : (T * T).trace = ∑ i, ∑ j, T i j * T i j := by
    simp only [trace, Matrix.diag, Matrix.mul_apply]
    refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
    conv_lhs => rw [← h]
    rw [← h]; simp [transpose_apply, ← congrFun (congrFun h i) j]
  rw [this]; exact sum_nonneg fun i _ => sum_nonneg fun j _ => mul_self_nonneg _

/-- the all-one matrix -/
def J (V : Type*) : Matrix V V ℚ := of fun _ _ => 1

theorem J_T : (J V)ᵀ = J V := by ext; simp [J]
theorem J_mul_J : J V * J V = (Fintype.card V : ℚ) • J V := by ext; simp [J, Matrix.mul_apply]
theorem trace_J : (J V).trace = Fintype.card V := by simp [J, trace]

/-- the error of `A` in the equation `A^2 = c A + e + μ J` -/
def err (A : Matrix V V ℚ) (c e m : ℚ) : Matrix V V ℚ := A * A - c • A - e • 1 - m • J V

variable {A : Matrix V V ℚ} {k c e m : ℚ}

theorem err_T (hA : Aᵀ = A) : (err A c e m)ᵀ = err A c e m := by
  simp [err, transpose_sub, transpose_mul, hA, J_T]

theorem JA (hA : Aᵀ = A) (hk : A * J V = k • J V) : J V * A = k • J V := by
  have := congrArg transpose hk; rwa [transpose_mul, J_T, hA, transpose_smul, J_T] at this

theorem err_comm (hA : Aᵀ = A) (hk : A * J V = k • J V) :
    A * err A c e m = err A c e m * A := by
  simp only [err, Matrix.mul_sub, Matrix.sub_mul, mul_smul_comm, smul_mul_assoc, hk, JA hA hk,
    Matrix.mul_one, Matrix.one_mul, Matrix.mul_assoc]

/-- What the projection `E` onto the range of the error looks like. -/
structure Proj (A : Matrix V V ℚ) (c e m : ℚ) (E : Matrix V V ℚ) : Prop where
  symm : Eᵀ = E
  idem : E * E = E
  left : E * err A c e m = err A c e m
  right : err A c e m * E = err A c e m
  fac : ∃ Y, E = err A c e m * Y
  tr : E.trace = (err A c e m).rank
  comm : A * E = E * A
  J0 : E * J V = 0

theorem proj (hA : Aᵀ = A) (hk : A * J V = k • J V) (h0 : err A c e m * J V = 0) :
    ∃ E, Proj A c e m E := by
  obtain ⟨E, Y, h1, h2, h3, h4, h5, h6⟩ := exists_proj _ (err_T (c := c) (e := e) (m := m) hA)
  have hx : E * (A * E) = A * E := by
    have : A * E = err A c e m * (A * Y) := by
      rw [h5, ← Matrix.mul_assoc, err_comm hA hk, Matrix.mul_assoc]
    rw [this, ← Matrix.mul_assoc, h3]
  have hy : E * A * E = E * A := by
    have := congrArg transpose hx
    simpa only [transpose_mul, hA, h1, Matrix.mul_assoc] using this
  refine ⟨E, h1, h2, h3, h4, ⟨Y, h5⟩, h6, by rw [← hx, ← Matrix.mul_assoc, hy], ?_⟩
  have : E = Yᵀ * err A c e m := by
    conv_lhs => rw [← h1, h5, transpose_mul, err_T hA]
  rw [this, Matrix.mul_assoc, h0, Matrix.mul_zero]

/-- **The trace identity.** If `c^2 + 4e` is not a square, the trace of `2A - c` on the range of
the error is fixed by `n`, `k`, `c` and the trace of `A`. -/
theorem trace_part {E : Matrix V V ℚ} (hE : Proj A c e m E) [Nonempty V] (hA : Aᵀ = A)
    (hk : A * J V = k • J V) (h0 : err A c e m * J V = 0)
    (hD : 0 ≤ c ^ 2 + 4 * e) (hsq : ¬ IsSquare (c ^ 2 + 4 * e)) :
    (((2 : ℚ) • A - c • 1) * E).trace = 2 * A.trace - 2 * k - (Fintype.card V - 1) * c := by
  set n : ℚ := (Fintype.card V : ℚ) with hn
  have hn0 : n ≠ 0 := by simp [hn]
  have hJE : J V * E = 0 := by
    have := congrArg transpose hE.J0; simpa [transpose_mul, J_T, hE.symm] using this
  set S := (2 : ℚ) • A - c • (1 : Matrix V V ℚ) with hS
  set F := 1 - E - n⁻¹ • J V with hF
  have hJJ : (n⁻¹ • J V) * (n⁻¹ • J V) = n⁻¹ • J V := by
    rw [smul_mul_assoc, mul_smul_comm, J_mul_J, smul_smul, smul_smul, ← hn]; congr 1; field_simp
  have hFF : F * F = F := by
    simp only [hF, Matrix.mul_sub, Matrix.sub_mul, hJJ, hE.idem, Matrix.mul_one, Matrix.one_mul,
      hE.J0, hJE, smul_zero, mul_smul_comm (n⁻¹) E, smul_mul_assoc (n⁻¹) _ E]
    abel
  have hSJ : S * J V = (2 * k - c) • J V := by
    simp only [hS, Matrix.sub_mul, smul_mul_assoc, hk, Matrix.one_mul, smul_smul, sub_smul]
  have hJS : J V * S = (2 * k - c) • J V := by
    simp only [hS, Matrix.mul_sub, mul_smul_comm, JA hA hk, Matrix.mul_one, smul_smul, sub_smul]
  have hSE : S * E = E * S := by
    simp only [hS, Matrix.sub_mul, Matrix.mul_sub, smul_mul_assoc, mul_smul_comm, hE.comm,
      Matrix.one_mul, Matrix.mul_one]
  have hSF : S * F = F * S := by
    simp only [hF, Matrix.mul_sub, Matrix.sub_mul, hSE, Matrix.mul_one, Matrix.one_mul,
      mul_smul_comm, smul_mul_assoc, hSJ, hJS]
  have hSS : S * S = (4 : ℚ) • err A c e m + (4 * m) • J V + (c ^ 2 + 4 * e) • 1 := by
    simp only [hS, err, Matrix.sub_mul, Matrix.mul_sub, smul_mul_assoc, mul_smul_comm,
      Matrix.one_mul, Matrix.mul_one]
    module
  have hMF : err A c e m * F = 0 := by
    simp only [hF, Matrix.mul_sub, Matrix.mul_one, hE.right, mul_smul_comm, h0]; simp
  have hJF : J V * F = 0 := by
    simp only [hF, Matrix.mul_sub, Matrix.mul_one, hJE, mul_smul_comm, J_mul_J, smul_smul, ← hn]
    simp [inv_mul_cancel₀ hn0]
  have key := trace_zero (X := S * F) (F := F) hD hsq
    (by
      calc S * F * (S * F) = S * (F * S) * F := by simp only [Matrix.mul_assoc]
        _ = S * S * F := by rw [← hSF]; simp only [Matrix.mul_assoc, hFF]
        _ = _ := by rw [hSS, Matrix.add_mul, Matrix.add_mul, smul_mul_assoc, smul_mul_assoc, hMF,
                      hJF, smul_mul_assoc, Matrix.one_mul]; simp)
    (by rw [Matrix.mul_assoc, hFF]) (by rw [← Matrix.mul_assoc, ← hSF, Matrix.mul_assoc, hFF]) hFF
  have e1 : S * F = S - S * E - n⁻¹ • ((2 * k - c) • J V) := by
    simp only [hF, Matrix.mul_sub, Matrix.mul_one, mul_smul_comm, hSJ]
  rw [e1, trace_sub, trace_sub, trace_smul, trace_smul, trace_J, ← hn] at key
  have e2 : S.trace = 2 * A.trace - c * n := by
    simp [hS, trace_sub, trace_smul, hn]
  rw [e2, smul_eq_mul, smul_eq_mul] at key
  have : n⁻¹ * ((2 * k - c) * n) = 2 * k - c := by field_simp
  rw [this] at key; linarith

theorem sq_part {E : Matrix V V ℚ} (hE : Proj A c e m E) :
    (((2 : ℚ) • A - c • 1) * E * (((2 : ℚ) • A - c • 1) * E)).trace
      = 4 * (err A c e m).trace + (c ^ 2 + 4 * e) * (err A c e m).rank := by
  have hJE : J V * E = 0 := by
    have := congrArg transpose hE.J0; simpa [transpose_mul, J_T, hE.symm] using this
  set S := (2 : ℚ) • A - c • (1 : Matrix V V ℚ) with hS
  have hSE : S * E = E * S := by
    simp only [hS, Matrix.sub_mul, Matrix.mul_sub, smul_mul_assoc, mul_smul_comm, hE.comm,
      Matrix.one_mul, Matrix.mul_one]
  have hSS : S * S = (4 : ℚ) • err A c e m + (4 * m) • J V + (c ^ 2 + 4 * e) • 1 := by
    simp only [hS, err, Matrix.sub_mul, Matrix.mul_sub, smul_mul_assoc, mul_smul_comm,
      Matrix.one_mul, Matrix.mul_one]
    module
  have : S * E * (S * E) = S * S * E := by
    calc _ = S * (E * S) * E := by simp only [Matrix.mul_assoc]
      _ = _ := by rw [← hSE]; simp only [Matrix.mul_assoc, hE.idem]
  rw [this, hSS, Matrix.add_mul, Matrix.add_mul, smul_mul_assoc, smul_mul_assoc, smul_mul_assoc,
    hE.right, hJE, Matrix.one_mul, smul_zero, add_zero, trace_add, trace_smul, trace_smul, hE.tr]
  simp

/-- **Stability of the integrality condition, matrix form.** -/
theorem rank_bound [Nonempty V] (hA : Aᵀ = A) (hk : A * J V = k • J V)
    (h0 : err A c e m * J V = 0) (hD : 0 ≤ c ^ 2 + 4 * e) (hsq : ¬ IsSquare (c ^ 2 + 4 * e)) :
    (2 * A.trace - 2 * k - (Fintype.card V - 1) * c) ^ 2 ≤
      (err A c e m).rank * (4 * (err A c e m).trace + (c ^ 2 + 4 * e) * (err A c e m).rank) := by
  obtain ⟨E, hE⟩ := proj hA hk h0
  have h1 := trace_part hE hA hk h0 hD hsq
  have h2 := sq_part hE
  set T := ((2 : ℚ) • A - c • 1) * E with hT
  set r : ℚ := ((err A c e m).rank : ℚ) with hr
  rw [← h1, ← h2]
  have hTE : T * E = T := by rw [hT, Matrix.mul_assoc, hE.idem]
  have hET : E * T = T := by
    have hSE : T = E * ((2 : ℚ) • A - c • 1) := by
      simp only [hT, Matrix.sub_mul, Matrix.mul_sub, smul_mul_assoc, mul_smul_comm, hE.comm,
        Matrix.one_mul, Matrix.mul_one]
    rw [hSE, ← Matrix.mul_assoc, hE.idem]
  have hTT : Tᵀ = T := by
    simp only [hT, transpose_mul, hE.symm, transpose_sub, transpose_smul, hA, transpose_one,
      Matrix.sub_mul, Matrix.mul_sub, smul_mul_assoc, mul_smul_comm, hE.comm,
      Matrix.one_mul, Matrix.mul_one]
  have h3 := trace_sq_nonneg (T := r • T - T.trace • E) (by simp [hTT, hE.symm])
  have h4 : ((r • T - T.trace • E) * (r • T - T.trace • E)).trace
      = r * (r * (T * T).trace - T.trace ^ 2) := by
    simp only [Matrix.sub_mul, Matrix.mul_sub, smul_mul_assoc, mul_smul_comm, hTE, hET, hE.idem,
      trace_sub, trace_smul, smul_eq_mul, hE.tr, ← hr]
    ring
  rw [h4] at h3
  rcases eq_or_lt_of_le (show 0 ≤ r by rw [hr]; positivity) with h | h
  · have hE0 : E = 0 := by
      have h5 : IsIdempotentElem (Matrix.toLin' E) := by
        rw [IsIdempotentElem, Module.End.mul_eq_comp, Matrix.toLin'_apply', ← Matrix.mulVecLin_mul, hE.idem]
      have h6 := LinearMap.IsIdempotentElem.eq_zero_of_trace_eq_zero h5 (by
        rw [Matrix.toLin'_apply', Matrix.trace_mulVecLin_eq, hE.tr, ← hr, ← h])
      exact (Matrix.toLin'.map_eq_zero_iff).1 h6
    have : T = 0 := by rw [hT, hE0, Matrix.mul_zero]
    simp [this]
  · have := nonneg_of_mul_nonneg_right h3 h; linarith

/-- The error supported on `B` has rank at most `|B| - 1`. -/
theorem rank_lt {E : Matrix V V ℚ} (hE : Proj A c e m E) (B : Finset V)
    (hB : ∀ x y, x ∉ B → err A c e m x y = 0) (hne : B.Nonempty) :
    (err A c e m).rank + 1 ≤ B.card := by
  obtain ⟨Y, hY⟩ := hE.fac
  have hl : ∀ x y, x ∉ B → E x y = 0 := by
    intro x y hx; rw [hY, Matrix.mul_apply]; exact sum_eq_zero fun z _ => by rw [hB x z hx, zero_mul]
  have hr : ∀ x y, y ∉ B → E x y = 0 := by
    intro x y hy; rw [← hE.symm]; exact hl y x hy
  have hrow : ∀ x, ∑ y, E x y = 0 := by
    intro x
    have := congrFun (congrFun hE.J0 x) x
    simpa [J, Matrix.mul_apply] using this
  let b : ℚ := B.card
  have hb : b ≠ 0 := by simp [b, hne.ne_empty]
  let D : Matrix V V ℚ := diagonal fun x => if x ∈ B then 1 else 0
  let K : Matrix V V ℚ := of fun x y => if x ∈ B ∧ y ∈ B then b⁻¹ else 0
  have hDT : Dᵀ = D := by simp [D]
  have hKT : Kᵀ = K := by ext x y; simp [K, and_comm]
  have hDD : D * D = D := by simp [D, diagonal_mul_diagonal]
  have hDE : D * E = E := by
    ext x y; simp only [D, diagonal_mul]; by_cases h : x ∈ B <;> simp [h, hl]
  have hED : E * D = E := by
    ext x y; simp only [D, mul_diagonal]; by_cases h : y ∈ B <;> simp [h, hr]
  have hDK : D * K = K := by
    ext x y; simp only [D, K, diagonal_mul, of_apply]; by_cases h : x ∈ B <;> simp [h]
  have hKD : K * D = K := by
    ext x y; simp only [D, K, mul_diagonal, of_apply]; by_cases h : y ∈ B <;> simp [h]
  have hEK : E * K = 0 := by
    ext x y
    simp only [K, Matrix.mul_apply, of_apply, zero_apply]
    by_cases h : y ∈ B
    · have : ∀ z, E x z * (if z ∈ B ∧ y ∈ B then b⁻¹ else 0) = E x z * b⁻¹ := by
        intro z; by_cases hz : z ∈ B <;> simp [h, hz, hr]
      simp_rw [this, ← sum_mul, hrow, zero_mul]; rfl
    · simp [h]
  have hKE : K * E = 0 := by
    have := congrArg transpose hEK; simpa [transpose_mul, hKT, hE.symm] using this
  have hKK : K * K = K := by
    ext x y
    simp only [K, Matrix.mul_apply, of_apply]
    by_cases hx : x ∈ B <;> by_cases hy : y ∈ B <;> simp [hx, hy, filter_and, b]
    have : (B.card : ℚ) ≠ 0 := hb
    field_simp
  have h3 := trace_sq_nonneg (T := D - E - K) (by simp [hDT, hE.symm, hKT])
  have h4 : (D - E - K) * (D - E - K) = D - E - K := by
    simp only [Matrix.sub_mul, Matrix.mul_sub, hDD, hDE, hED, hDK, hKD, hEK, hKE, hKK, hE.idem]
    abel
  rw [h4, trace_sub, trace_sub, hE.tr] at h3
  have t1 : D.trace = b := by simp [D, b, trace_diagonal]
  have t2 : K.trace = 1 := by
    simp [K, trace, b]; field_simp
  rw [t1, t2] at h3
  have : ((err A c e m).rank : ℚ) + 1 ≤ B.card := by change _ ≤ b; linarith
  exact_mod_cast this

/-- The entries of `A` inside `B` are large, as `A` has large trace of squares on the range. -/
theorem inside {E : Matrix V V ℚ} (hE : Proj A c e m E) (hA : Aᵀ = A) (B : Finset V)
    (hB : ∀ x y, x ∉ B → err A c e m x y = 0) :
    (A * A * E).trace ≤ ∑ x ∈ B, ∑ y ∈ B, A x y ^ 2 := by
  obtain ⟨Y, hY⟩ := hE.fac
  have hl : ∀ x y, x ∉ B → E x y = 0 := by
    intro x y hx; rw [hY, Matrix.mul_apply]; exact sum_eq_zero fun z _ => by rw [hB x z hx, zero_mul]
  let D : Matrix V V ℚ := diagonal fun x => if x ∈ B then 1 else 0
  have hDT : Dᵀ = D := by simp [D]
  have hDE : D * E = E := by
    ext x y; simp only [D, diagonal_mul]; by_cases h : x ∈ B <;> simp [h, hl]
  have hED : E * D = E := by
    have := congrArg transpose hDE; simpa [transpose_mul, hDT, hE.symm] using this
  set F := A * E with hF
  have hFD : F * D = F := by rw [hF, Matrix.mul_assoc, hED]
  have hDF : D * F = F := by rw [hF, hE.comm, ← Matrix.mul_assoc, hDE]
  have hFT : Fᵀ = F := by rw [hF, transpose_mul, hA, hE.symm, hE.comm]
  have hFF : F * F = A * A * E := by
    rw [hF]
    calc _ = A * (E * A) * E := by simp only [Matrix.mul_assoc]
      _ = _ := by rw [← hE.comm]; simp only [Matrix.mul_assoc, hE.idem]
  have hFA : (F * A).trace = (A * A * E).trace := by
    rw [hF, trace_mul_comm, ← Matrix.mul_assoc]
  have h3 := trace_sq_nonneg (T := D * A * D - F)
    (by simp only [transpose_sub, transpose_mul, hDT, hA, hFT, Matrix.mul_assoc])
  have c1 : (F * (D * A * D)).trace = (A * A * E).trace := by
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, hFD, trace_mul_comm, ← Matrix.mul_assoc, hDF, hFA]
  have c2 : ((D * A * D) * F).trace = (A * A * E).trace := by rw [trace_mul_comm, c1]
  have c3 : ((D * A * D) * (D * A * D)).trace = ∑ x ∈ B, ∑ y ∈ B, A x y ^ 2 := by
    have e : ∀ x y, (D * A * D) x y = if x ∈ B then (if y ∈ B then A x y else 0) else 0 := by
      intro x y
      simp only [D, mul_diagonal, diagonal_mul]
      by_cases hx : x ∈ B <;> by_cases hy : y ∈ B <;> simp [hx, hy]
    have hs : ∀ x y, A y x = A x y := fun x y => by
      conv_lhs => rw [← hA]
      rfl
    rw [trace]; simp only [Matrix.diag_apply]; simp_rw [Matrix.mul_apply (M := D * A * D), e]
    rw [← sum_filter_add_sum_filter_not univ (fun x => x ∈ B)]
    rw [sum_eq_zero (s := univ.filter fun x => x ∉ B) (by
      intro x hx; simp at hx; simp [hx]), add_zero]
    simp only [filter_mem_eq_inter, univ_inter]
    refine sum_congr rfl fun x hx => ?_
    rw [← sum_subset (subset_univ B) (by intro y _ hy; simp [hy])]
    exact sum_congr rfl fun y hy => by simp [hx, hy, hs x y, sq]
  rw [Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub, trace_sub, trace_sub, trace_sub, hFF, c1, c2,
    c3] at h3
  linarith

/-- The trace of `A^2` on the range of the error. -/
theorem trace_sq_A {E : Matrix V V ℚ} (hE : Proj A c e m E) [Nonempty V] (hA : Aᵀ = A)
    (hk : A * J V = k • J V) (h0 : err A c e m * J V = 0)
    (hD : 0 ≤ c ^ 2 + 4 * e) (hsq : ¬ IsSquare (c ^ 2 + 4 * e)) :
    4 * (A * A * E).trace = 4 * (err A c e m).trace + (2 * c ^ 2 + 4 * e) * (err A c e m).rank
      + 2 * c * (2 * A.trace - 2 * k - (Fintype.card V - 1) * c) := by
  have hJE : J V * E = 0 := by
    have := congrArg transpose hE.J0; simpa [transpose_mul, J_T, hE.symm] using this
  have h1 := trace_part hE hA hk h0 hD hsq
  have e1 : A * A * E = err A c e m + c • (A * E) + e • E := by
    have : A * A = err A c e m + c • A + e • 1 + m • J V := by simp only [err]; abel
    rw [this, Matrix.add_mul, Matrix.add_mul, Matrix.add_mul, hE.right, smul_mul_assoc,
      smul_mul_assoc, smul_mul_assoc, hJE, Matrix.one_mul, smul_zero, add_zero]
  rw [Matrix.sub_mul, smul_mul_assoc, smul_mul_assoc, Matrix.one_mul, trace_sub, trace_smul,
    trace_smul, hE.tr] at h1
  rw [e1, trace_add, trace_add, trace_smul, trace_smul, hE.tr]
  simp only [smul_eq_mul] at *
  linear_combination 2 * c * h1

end Nearly

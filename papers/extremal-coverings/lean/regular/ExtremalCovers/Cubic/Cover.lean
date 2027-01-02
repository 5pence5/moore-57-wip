import ExtremalCovers.Floor

/-! Coverings of regular graphs: from new eigenvalues to the path counts. -/

open Finset Polynomial SimpleGraph

namespace ExtremalCovers

/-- `P : H → G` is a covering with all fibres of size `r` -/
structure IsCover {V W : Type*} [Fintype W] [DecidableEq V] (G : SimpleGraph V) (H : SimpleGraph W) (P : W → V)
    (r : ℕ) : Prop where
  hom : ∀ x y, H.Adj x y → G.Adj (P x) (P y)
  lift : ∀ x v, G.Adj (P x) v → ∃ y, P y = v ∧ H.Adj x y
  uniq : ∀ x y y', H.Adj x y → H.Adj x y' → P y = P y' → y = y'
  card : ∀ v, (Finset.univ.filter fun x => P x = v).card = r

/-- all new eigenvalues of the covering lie in `[-θ, θ]`; an eigenvalue is new if it has an
eigenvector whose sum over every fibre is zero -/
def NewBound {V W : Type*} [Fintype W] [DecidableEq V] (H : SimpleGraph W) [DecidableRel H.Adj] (P : W → V) (θ : ℝ) :
    Prop :=
  ∀ (l : ℝ) (f : W → ℝ), f ≠ 0 → (∀ v, ∑ x with P x = v, f x = 0) →
    (∀ x, ∑ y with H.Adj x y, f y = l * f x) → |l| ≤ θ

section alg
variable {m n : Type*} [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]

lemma intertwine {B : Matrix m m ℝ} {A : Matrix n n ℝ} {Q : Matrix m n ℝ} (h : B * Q = Q * A) (p : ℝ[X]) :
    aeval B p * Q = Q * aeval A p := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => rw [map_add, map_add, Matrix.add_mul, Matrix.mul_add, hp, hq]
  | monomial k a =>
    have : ∀ k, B ^ k * Q = Q * A ^ k := by
      intro k
      induction k with
      | zero => simp
      | succ k ih => rw [pow_succ', Matrix.mul_assoc, ih, ← Matrix.mul_assoc, h, Matrix.mul_assoc, ← pow_succ']
    rw [aeval_monomial, aeval_monomial, ← Algebra.smul_def, ← Algebra.smul_def, Matrix.smul_mul, Matrix.mul_smul, this]

/-- eigenvectors of a symmetric matrix as an orthogonal matrix -/
lemma diagonalise (A : Matrix n n ℝ) (hA : A.transpose = A) : ∃ (U : Matrix n n ℝ) (d : n → ℝ),
    U.transpose * U = 1 ∧ U * U.transpose = 1 ∧ A * U = U * Matrix.diagonal d := by
  have h : A.IsHermitian := by rwa [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
  have h1 := (Matrix.mem_unitaryGroup_iff).1 h.eigenvectorUnitary.2
  have h2 := (Matrix.mem_unitaryGroup_iff').1 h.eigenvectorUnitary.2
  rw [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] at h1 h2
  refine ⟨h.eigenvectorUnitary, h.eigenvalues, h2, h1, ?_⟩
  ext i j
  rw [Matrix.mul_diagonal]
  have := congrFun (h.mulVec_eigenvectorBasis j) i
  simp only [Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul] at this
  rw [Matrix.mul_apply]
  simp only [Matrix.IsHermitian.eigenvectorUnitary_apply]
  rw [this]; ring

/-- a symmetric idempotent splits as `E Eᵀ` with `Eᵀ E = 1` -/
lemma split_idem (R : Matrix n n ℝ) (h1 : R.transpose = R) (h2 : R * R = R) :
    ∃ (s : Finset n) (E : Matrix n s ℝ), E.transpose * E = 1 ∧ E * E.transpose = R := by
  obtain ⟨U, d, u1, u2, u3⟩ := diagonalise R h1
  have hd : ∀ i, d i * d i = d i := by
    have : Matrix.diagonal d * Matrix.diagonal d = Matrix.diagonal d := by
      have e : Matrix.diagonal d = U.transpose * R * U := by
        rw [Matrix.mul_assoc, u3, ← Matrix.mul_assoc, u1, Matrix.one_mul]
      calc _ = U.transpose * R * (U * U.transpose) * R * U := by rw [e]; simp only [Matrix.mul_assoc]
        _ = _ := by rw [u2, Matrix.mul_one, Matrix.mul_assoc U.transpose R R, h2, e]
    intro i
    have := congrFun (congrFun this i) i
    simpa using this
  have hR : R = U * Matrix.diagonal d * U.transpose := by rw [← u3, Matrix.mul_assoc, u2, Matrix.mul_one]
  refine ⟨Finset.univ.filter fun i => d i = 1, U.submatrix id Subtype.val, ?_, ?_⟩
  · ext i j
    have := congrFun (congrFun u1 i) j
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.submatrix_apply, id] at this ⊢
    rw [this, Matrix.one_apply, Matrix.one_apply]; simp only [Subtype.ext_iff]
  · ext i j
    rw [hR, Matrix.mul_apply, Matrix.mul_apply]
    simp only [Matrix.mul_diagonal, Matrix.transpose_apply, Matrix.submatrix_apply, id]
    rw [Finset.sum_coe_sort (Finset.univ.filter fun i => d i = 1) (fun k => U i k * U j k), Finset.sum_filter]
    refine Finset.sum_congr rfl fun k _ => ?_
    rcases mul_eq_zero.1 (show d k * (d k - 1) = 0 by linear_combination hd k) with h | h
    · simp [h]
    · simp [show d k = 1 by linarith]

end alg

section
variable {V W : Type*} [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]
  {G : SimpleGraph V} [DecidableRel G.Adj] {H : SimpleGraph W} [DecidableRel H.Adj] {P : W → V} {r : ℕ}

lemma IsCover.regular (hC : IsCover G H P r) {k : ℕ} (hG : G.IsRegularOfDegree k) : H.IsRegularOfDegree k := by
  intro x
  rw [← hG (P x), ← card_neighborFinset_eq_degree, ← card_neighborFinset_eq_degree]
  refine Finset.card_bij (fun y _ => P y) ?_ ?_ ?_
  · intro y hy; simpa using hC.hom _ _ (by simpa using hy)
  · intro y hy y' hy' h; exact hC.uniq x y y' (by simpa using hy) (by simpa using hy') h
  · intro v hv
    obtain ⟨y, h1, h2⟩ := hC.lift x v (by simpa using hv)
    exact ⟨y, by simpa using h2, h1⟩

/-- **The spectral step.** -/
theorem spectral_step [Nonempty V] (hC : IsCover G H P r) (hr : 2 ≤ r) {q m : ℕ} (hq : 2 ≤ q)
    (hGr : G.IsRegularOfDegree (q + 1)) (hG : NoShortCycle G (2 * m + 1)) (hH : NoShortCycle H (2 * m + 1))
    {θ : ℝ} (hθ : 0 < θ) (hroot : (treeP (q : ℝ) (m + 1)).eval θ = 0) (hb : NewBound H P θ) :
    m + 1 ≤ 4 ∧ (m + 1 = 4 → ∃ i, q = Nat.fib (2 * i) * Nat.fib (2 * i + 1)) ∧
    ∀ x y y', P y = P y' → aeval (H.adjMatrix ℝ) (treeP (q : ℝ) (m + 1)) x y
      = aeval (H.adjMatrix ℝ) (treeP (q : ℝ) (m + 1)) x y' := by
  classical
  have hHr := hC.regular hGr
  have r0 : (r : ℝ) ≠ 0 := by positivity
  set A := G.adjMatrix ℝ with hA
  set B := H.adjMatrix ℝ with hB
  set Q : Matrix W V ℝ := Matrix.of fun x v => if P x = v then 1 else 0 with hQ
  have BQ : B * Q = Q * A := by
    ext x v
    rw [hB, adjMatrix_mul_apply, hA, mul_adjMatrix_apply]
    simp only [hQ, Matrix.of_apply, Finset.sum_ite_eq, mem_neighborFinset]
    by_cases h : G.Adj (P x) v
    · obtain ⟨y, h1, h2⟩ := hC.lift x v h
      rw [Finset.sum_eq_single y, if_pos h1, if_pos h.symm]
      · intro z hz hne
        rw [if_neg]
        intro h3; exact hne (hC.uniq x z y (by simpa using hz) h2 (by rw [h3, h1]))
      · intro h3; exact absurd (by simpa using h2) h3
    · rw [if_neg (fun h' => h h'.symm)]
      refine Finset.sum_eq_zero fun y hy => if_neg ?_
      rintro rfl; exact h (hC.hom _ _ (by simpa using hy))
  have QQ : Q.transpose * Q = (r : ℝ) • 1 := by
    ext u v
    simp only [hQ, Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply, Matrix.smul_apply, Matrix.one_apply]
    by_cases h : u = v
    · subst h
      have := hC.card u
      rw [Finset.sum_congr rfl (fun x _ => show (if P x = u then (1:ℝ) else 0) * (if P x = u then 1 else 0) = if P x = u then 1 else 0 by split_ifs <;> simp),
        Finset.sum_boole, this]; simp
    · rw [if_neg h, smul_zero]
      refine Finset.sum_eq_zero fun x _ => ?_
      by_cases h1 : P x = u
      · simp [h1, h]
      · simp [h1]
  have Bt : B.transpose = B := by rw [hB, transpose_adjMatrix]
  have At : A.transpose = A := by rw [hA, transpose_adjMatrix]
  set R : Matrix W W ℝ := 1 - (r : ℝ)⁻¹ • (Q * Q.transpose) with hR
  have Rt : R.transpose = R := by
    rw [hR, Matrix.transpose_sub, Matrix.transpose_smul, Matrix.transpose_mul, Matrix.transpose_transpose,
      Matrix.transpose_one]
  have QtR : Q.transpose * R = 0 := by
    rw [hR, Matrix.mul_sub, Matrix.mul_one, Matrix.mul_smul, ← Matrix.mul_assoc, QQ, Matrix.smul_mul,
      Matrix.one_mul, smul_smul, inv_mul_cancel₀ r0, one_smul, sub_self]
  have RR : R * R = R := by
    conv_lhs => rw [hR]
    rw [Matrix.sub_mul, Matrix.one_mul, Matrix.smul_mul, Matrix.mul_assoc, QtR, Matrix.mul_zero, smul_zero, sub_zero]
  have QtB : Q.transpose * B = A * Q.transpose := by
    have := congrArg Matrix.transpose BQ
    rwa [Matrix.transpose_mul, Matrix.transpose_mul, Bt, At] at this
  have BR : B * R = R * B := by
    rw [hR, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, Matrix.one_mul, Matrix.mul_smul, Matrix.smul_mul,
      ← Matrix.mul_assoc, BQ, Matrix.mul_assoc, Matrix.mul_assoc, QtB]
  have trR : ∀ p : ℝ[X], (aeval B p * R).trace = (aeval B p).trace - (aeval A p).trace := by
    intro p
    rw [hR, Matrix.mul_sub, Matrix.mul_one, Matrix.trace_sub, Matrix.mul_smul, Matrix.trace_smul,
      ← Matrix.mul_assoc, intertwine BQ, Matrix.trace_mul_comm, ← Matrix.mul_assoc, QQ, Matrix.smul_mul,
      Matrix.one_mul, Matrix.trace_smul, smul_smul, inv_mul_cancel₀ r0, one_smul]
  obtain ⟨s, E, E1, E2⟩ := split_idem R Rt RR
  have RE : R * E = E := by rw [← E2, Matrix.mul_assoc, E1, Matrix.mul_one]
  set S := E.transpose * B * E with hS
  have BE : B * E = E * S := by
    rw [hS, ← Matrix.mul_assoc, ← Matrix.mul_assoc, E2, ← BR, Matrix.mul_assoc, RE]
  have pS : ∀ p : ℝ[X], aeval S p = E.transpose * aeval B p * E := by
    intro p; rw [Matrix.mul_assoc, intertwine BE, ← Matrix.mul_assoc, E1, Matrix.one_mul]
  have tS : ∀ p : ℝ[X], (aeval S p).trace = (aeval B p).trace - (aeval A p).trace := by
    intro p; rw [pS, Matrix.mul_assoc, Matrix.trace_mul_comm, Matrix.mul_assoc, E2, trR]
  have St : S.transpose = S := by
    rw [hS, Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose, Bt, Matrix.mul_assoc]
  obtain ⟨U, d, u1, u2, u3⟩ := diagonalise S St
  have q0 : (0 : ℝ) < q := by exact_mod_cast (by omega : 0 < q)
  have dg : ∀ p : ℝ[X], aeval (Matrix.diagonal d) p = Matrix.diagonal fun a => p.eval (d a) := by
    intro p
    have := aeval_algHom_apply (Matrix.diagonalAlgHom ℝ (n := s) (α := ℝ)) d p
    simp only [Matrix.diagonalAlgHom_apply] at this
    rw [this]; congr 1; ext i; simp [aeval_def, aeval_pi_apply]
  have tr : ∀ p : ℝ[X], ∑ a, p.eval (d a) = (aeval B p).trace - (aeval A p).trace := by
    intro p
    rw [← tS, ← Matrix.mul_one (aeval S p), ← u2, ← Matrix.mul_assoc, intertwine u3, Matrix.trace_mul_comm,
      ← Matrix.mul_assoc, u1, Matrix.one_mul, dg, Matrix.trace_diagonal]
  have orth : ∀ i j, i ≤ m → j ≤ m → ∑ a, ev q (d a) i * ev q (d a) j
      = if i = j then ((Fintype.card W : ℝ) - Fintype.card V) * hh q j else 0 := by
    intro i j hi hj
    have := tr (treeP (q : ℝ) i * treeP (q : ℝ) j)
    rw [trace_orth G hGr hG hi hj, trace_orth H hHr hH hi hj] at this
    simp only [eval_mul] at this
    rw [show ∑ a, ev q (d a) i * ev q (d a) j
      = ∑ a, (treeP (q : ℝ) i).eval (d a) * (treeP (q : ℝ) j).eval (d a) from rfl, this]
    split_ifs <;> ring
  have EU : (E * U).transpose * (E * U) = 1 := by
    rw [Matrix.transpose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc E.transpose, E1, Matrix.one_mul, u1]
  have hl : ∀ a, |d a| ≤ θ := by
    intro a
    refine hb (d a) (fun x => (E * U) x a) ?_ ?_ ?_
    · intro h0
      have := congrFun (congrFun EU a) a
      rw [Matrix.mul_apply] at this
      simp only [Matrix.transpose_apply, Matrix.one_apply_eq] at this
      rw [Finset.sum_eq_zero] at this
      · exact zero_ne_one this
      · intro x _; rw [show (E * U) x a = 0 from congrFun h0 x, zero_mul]
    · intro v
      have : Q.transpose * (E * U) = 0 := by
        rw [← RE, Matrix.mul_assoc, ← Matrix.mul_assoc, QtR, Matrix.zero_mul]
      have := congrFun (congrFun this v) a
      rw [Matrix.mul_apply] at this
      simpa [hQ, Finset.sum_filter] using this
    · intro x
      have : B * (E * U) = (E * U) * Matrix.diagonal d := by
        rw [← Matrix.mul_assoc, BE, Matrix.mul_assoc, u3, Matrix.mul_assoc]
      have := congrFun (congrFun this x) a
      rw [Matrix.mul_diagonal, hB, adjMatrix_mul_apply, neighborFinset_eq_filter] at this
      rw [this, mul_comm]
  have rt := floor_rigid q0 d orth hθ hroot hl
  have FS : aeval S (treeP (q : ℝ) (m + 1)) = 0 := by
    have h0 : aeval S (treeP (q : ℝ) (m + 1)) * U = 0 := by
      rw [intertwine u3, dg, show (fun a => (treeP (q : ℝ) (m + 1)).eval (d a)) = 0 from funext rt]
      simp
    rw [← Matrix.mul_one (aeval S _), ← u2, ← Matrix.mul_assoc, h0, Matrix.zero_mul]
  haveI : Nonempty s := by
    by_contra hne
    have := tr 1
    have hs : IsEmpty s := not_nonempty_iff.1 hne
    rw [Fintype.sum_empty, map_one, map_one, Matrix.trace_one, Matrix.trace_one] at this
    have h1 : Fintype.card W = r * Fintype.card V := by
      rw [← Finset.card_univ, Finset.card_eq_sum_card_fiberwise (f := P) (t := Finset.univ) (by simp)]
      simp [hC.card, mul_comm]
    have h2 : Fintype.card W = Fintype.card V := by exact_mod_cast (sub_eq_zero.1 this.symm)
    have h3 : 0 < Fintype.card V := Fintype.card_pos
    nlinarith
  have X : ExtremalMatrix (q : ℝ) (m + 1) S := by
    refine ⟨FS, fun j h1 h2 => ?_⟩
    rw [tS]
    have := orth 0 j (by omega) (by omega)
    rw [if_neg (by omega)] at this
    simp only [ev_zero, one_mul] at this
    rw [← tr]; exact this
  refine ⟨level_le_four hq _ X, fun h4 => ?_, ?_⟩
  · rw [h4] at X
    exact (square_iff_fib q).1 (level_four_square hq _ X)
  have FR : aeval B (treeP (q : ℝ) (m + 1)) * R = 0 := by
    rw [← E2, ← Matrix.mul_assoc, intertwine BE, FS, Matrix.mul_zero, Matrix.zero_mul]
  have FF : aeval B (treeP (q : ℝ) (m + 1))
      = (r : ℝ)⁻¹ • (aeval B (treeP (q : ℝ) (m + 1)) * Q * Q.transpose) := by
    rw [hR, Matrix.mul_sub, Matrix.mul_one, sub_eq_zero, Matrix.mul_smul, ← Matrix.mul_assoc] at FR
    exact FR
  intro x y y' hy
  rw [FF, Matrix.smul_apply, Matrix.smul_apply, Matrix.mul_apply, Matrix.mul_apply]
  simp [hQ, hy]

end
end ExtremalCovers

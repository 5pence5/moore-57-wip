import NearPolygons.Diag
import NearPolygons.Trig

/-!
# From matrices to lists of eigenvalues

`NearData` is what a graph close to the bipartite Moore bound gives. `Spec` is what we use
about its eigenvalues.
-/

open Finset Polynomial Matrix

namespace NearPolygons

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- `A` is the adjacency matrix, `J` marks the pairs of the right parity, `E` is the error. -/
structure NearData (k f K z : ℕ) (A J E : Matrix V V ℤ) (s : ℤ) : Prop where
  hs : |s| = 1
  symA : A.IsSymm
  symJ : J.IsSymm
  comm : A * J = J * A
  cube : (4 : ℤ) • (J * J * J) = ((Fintype.card V : ℤ) ^ 2) • J
  tr : 2 * (J * J).trace = (Fintype.card V : ℤ) ^ 2
  hE : E = s • (J - aeval A (W (C (z : ℤ)) X k))
  rowE : ∀ u, ∑ v, |E u v| ≤ f
  rowA : ∀ u, ∑ v, |A u v| ≤ z + 1
  entries : ∀ i < k - 1, ∀ u v, |(aeval A (W (C (z : ℤ)) X (i + 1))) u v| ≤ K
  card_ge : z ^ (k - 1) ≤ Fintype.card V

/-- A bound for the rows of `q(E)`. -/
noncomputable def rc (q : ℝ[X]) (f : ℕ) : ℝ := ∑ i ∈ q.support, |q.coeff i| * f ^ i

lemma rc_nonneg (q : ℝ[X]) (f : ℕ) : 0 ≤ rc q f := by unfold rc; positivity

structure Spec (k f K z : ℕ) (E : Matrix V V ℤ) (s : ℝ) (θ μ : V → ℝ) (T : Finset V) : Prop where
  hs : |s| = 1
  cardT : T.card = 2
  hμ : ∀ v, v ∉ T → μ v = - s * W (z : ℝ) (θ v) k
  hμf : ∀ v, |μ v| ≤ f
  hθ : ∀ v, |θ v| ≤ z + 1
  pA : ∃ R : ℤ[X], R.Monic ∧ R.map (Int.castRingHom ℝ) = ∏ v, (X - C (θ v))
  pE : ∃ R : ℤ[X], R.Monic ∧ R.map (Int.castRingHom ℝ) = ∏ v, (X - C (μ v))
  prodA : ∀ g : ℤ[X], 1 ≤ ∏ v, (if aeval (θ v) g = 0 then 1 else |aeval (θ v) g|)
  prodE : ∀ g : ℤ[X], 1 ≤ ∏ v, (if aeval (μ v) g = 0 then 1 else |aeval (μ v) g|)
  pair : 1 ≤ ∏ p : V × V, (if θ p.1 - θ p.2 = 0 then 1 else |θ p.1 - θ p.2|)
  mom : ∀ q : ℝ[X], ∀ i < k - 1, |∑ v, q.eval (μ v) * W (z : ℝ) (θ v) (i + 1)|
    ≤ rc q f * K * Fintype.card V
  sq : ∀ m : ℤ, ∑ u, ∑ v, ((E u v : ℝ) - if u = v then (m : ℝ) else 0) ^ 2 = ∑ v, (μ v - m) ^ 2
  card_ge : (z : ℝ) ^ (k - 1) ≤ Fintype.card V

section cast
/-- Cast an integer matrix to the reals. -/
abbrev toR (M : Matrix V V ℤ) : Matrix V V ℝ := M.map (Int.castRingHom ℝ)

lemma toR_mul (M N : Matrix V V ℤ) : toR (M * N) = toR M * toR N := Matrix.map_mul
lemma toR_aeval (M : Matrix V V ℤ) (g : ℤ[X]) :
    toR (aeval M g) = aeval (toR M) (g.map (Int.castRingHom ℝ)) := by
  have h : toR (aeval M g) = aeval (toR M) g := by
    have := (aeval_algHom_apply ((Int.castRingHom ℝ).toIntAlgHom.mapMatrix (m := V)) M g)
    exact this.symm
  rw [h, show Int.castRingHom ℝ = algebraMap ℤ ℝ from rfl, aeval_map_algebraMap]

lemma toR_herm {M : Matrix V V ℤ} (h : M.IsSymm) : (toR M).IsHermitian := by
  ext i j
  have := congrFun (congrFun h i) j
  simp only [transpose_apply] at this
  simp [this]
lemma toR_smul (a : ℤ) (M : Matrix V V ℤ) : toR (a • M) = (a : ℝ) • toR M := by
  ext i j
  simp only [toR, map_apply, Matrix.smul_apply, smul_eq_mul, map_mul, eq_intCast]

lemma toR_sub (M N : Matrix V V ℤ) : toR (M - N) = toR M - toR N := by
  ext i j
  simp only [toR, map_apply, Matrix.sub_apply, map_sub, eq_intCast]

lemma eval_map_cast (x : ℝ) (g : ℤ[X]) : (g.map (Int.castRingHom ℝ)).eval x = aeval x g := by
  rw [eval_map, aeval_def]; rfl

lemma aeval_symm {M : Matrix V V ℤ} (h : M.IsSymm) (g : ℤ[X]) : (aeval M g).IsSymm := by
  induction g using Polynomial.induction_on' with
  | add p q hp hq => rw [map_add]; exact hp.add hq
  | monomial n a =>
    rw [aeval_monomial, ← Algebra.smul_def]
    exact (h.pow n).smul a
end cast

/-- Row sums of powers and polynomials. -/
lemma row_pow (M : Matrix V V ℝ) {f : ℝ} (hM : ∀ u, ∑ v, |M u v| ≤ f) (i : ℕ) (u : V) :
    ∑ v, |(M ^ i) u v| ≤ f ^ i := by
  have hf : 0 ≤ f := (sum_nonneg fun _ _ => abs_nonneg _).trans (hM u)
  induction i generalizing u with
  | zero => simp [Matrix.one_apply, apply_ite abs]
  | succ i ih =>
    calc ∑ v, |(M ^ (i + 1)) u v| ≤ ∑ v, ∑ x, |M u x| * |(M ^ i) x v| := by
          refine sum_le_sum fun v _ => ?_
          rw [pow_succ', Matrix.mul_apply]
          exact (abs_sum_le_sum_abs _ _).trans_eq (sum_congr rfl fun _ _ => abs_mul _ _)
      _ = ∑ x, |M u x| * ∑ v, |(M ^ i) x v| := by
          rw [sum_comm]; exact sum_congr rfl fun _ _ => (mul_sum _ _ _).symm
      _ ≤ ∑ x, |M u x| * f ^ i := by gcongr with x; exact ih x
      _ ≤ f * f ^ i := by rw [← sum_mul]; gcongr; exact hM u
      _ = _ := by ring

lemma row_aeval (M : Matrix V V ℝ) {f : ℕ} (hM : ∀ u, ∑ v, |M u v| ≤ f) (q : ℝ[X]) (u : V) :
    ∑ v, |(aeval M q) u v| ≤ rc q f := by
  have e : ∀ v, (aeval M q) u v = ∑ i ∈ q.support, q.coeff i * (M ^ i) u v := by
    intro v
    rw [aeval_eq_sum_range' (n := q.natDegree + 1) (by omega), Matrix.sum_apply]
    rw [← sum_subset (s₁ := q.support) (by intro i hi; simpa [Nat.lt_succ_iff] using le_natDegree_of_mem_supp i hi)]
    · simp
    · intro i _ hi; simp [notMem_support_iff.1 hi]
  simp_rw [e]
  calc ∑ v, |∑ i ∈ q.support, q.coeff i * (M ^ i) u v|
      ≤ ∑ v, ∑ i ∈ q.support, |q.coeff i| * |(M ^ i) u v| := sum_le_sum fun v _ =>
        (abs_sum_le_sum_abs _ _).trans_eq (sum_congr rfl fun _ _ => abs_mul _ _)
    _ = ∑ i ∈ q.support, |q.coeff i| * ∑ v, |(M ^ i) u v| := by
        rw [sum_comm]; exact sum_congr rfl fun _ _ => (mul_sum _ _ _).symm
    _ ≤ _ := by unfold rc; gcongr with i; exact row_pow M hM i u

lemma trace_mul_le (M N : Matrix V V ℝ) {a b : ℝ} (hb : 0 ≤ b) (hM : ∀ u, ∑ v, |M u v| ≤ a)
    (hN : ∀ u v, |N u v| ≤ b) : |(M * N).trace| ≤ a * b * Fintype.card V := by
  calc |(M * N).trace| = |∑ u, ∑ v, M u v * N v u| := by simp [Matrix.trace, Matrix.mul_apply]
    _ ≤ ∑ u, ∑ v, |M u v| * b := (abs_sum_le_sum_abs _ _).trans <| sum_le_sum fun u _ =>
        (abs_sum_le_sum_abs _ _).trans <| sum_le_sum fun v _ => by
          rw [abs_mul]; gcongr; exact hN v u
    _ = ∑ u, (∑ v, |M u v|) * b := by simp_rw [sum_mul]
    _ ≤ ∑ _u : V, a * b := by gcongr with u; exact hM u
    _ = _ := by simp; ring

lemma W_map_poly (z : ℤ) (n : ℕ) :
    (W (C z) (X : ℤ[X]) n).map (Int.castRingHom ℝ) = W (C (z : ℝ)) X n := by
  have := map_W (mapRingHom (Int.castRingHom ℝ)) (C z) X n
  simpa using this

lemma W_eval (z x : ℝ) (n : ℕ) : (W (C z) (X : ℝ[X]) n).eval x = W z x n := by
  have := map_W (evalRingHom x) (C z) X n
  simpa using this

theorem NearData.spec {k f K z : ℕ} {A J E : Matrix V V ℤ} {s : ℤ} (D : NearData k f K z A J E s)
    [Nonempty V] : ∃ (θ μ : V → ℝ) (T : Finset V), Spec k f K z E s θ μ T := by
  have hn : (0 : ℝ) < Fintype.card V := by exact_mod_cast Fintype.card_pos
  obtain ⟨U, U', θ, ν, hU, dA, dJ⟩ := exists_diag (toR A) (toR J) (toR_herm D.symA) (toR_herm D.symJ)
    (by rw [← toR_mul, ← toR_mul, D.comm])
  have hU' : U' * U = 1 := mul_eq_one_comm.1 hU
  set μ : V → ℝ := fun v => s * (ν v - W (z : ℝ) (θ v) k) with hμ
  have dP : ∀ g : ℤ[X], IsDiag U U' (toR (aeval A g)) (fun v => aeval (θ v) g) := by
    intro g
    have := dA.aeval hU (g.map (Int.castRingHom ℝ))
    rw [← toR_aeval] at this
    simpa only [eval_map_cast] using this
  have dE : IsDiag U U' (toR E) μ := by
    have h1 := dA.aeval hU (W (C (z : ℝ)) X k)
    have e : toR E = (s : ℝ) • (toR J - aeval (toR A) (W (C (z : ℝ)) X k)) := by
      have h2 := toR_aeval A (W (C (z : ℤ)) X k)
      rw [W_map_poly, Int.cast_natCast] at h2
      rw [← h2, D.hE, toR_smul, toR_sub]
    unfold IsDiag at *
    rw [e, h1]
    conv_lhs => rw [dJ]
    rw [← Matrix.sub_mul, ← Matrix.mul_sub, diagonal_sub, ← Matrix.smul_mul, ← Matrix.mul_smul,
      ← diagonal_smul]
    congr 3
    ext v; simp only [hμ, W_eval, Pi.smul_apply, smul_eq_mul]
  have dEP : ∀ g : ℤ[X], IsDiag U U' (toR (aeval E g)) (fun v => aeval (μ v) g) := by
    intro g
    have := dE.aeval hU (g.map (Int.castRingHom ℝ))
    rw [← toR_aeval] at this
    simpa only [eval_map_cast] using this
  have rowE : ∀ u, ∑ v, |toR E u v| ≤ (f : ℝ) := by
    intro u
    have := D.rowE u
    have h : ((∑ v, |E u v| : ℤ) : ℝ) ≤ ((f : ℤ) : ℝ) := by exact_mod_cast this
    simpa using h
  have rowA : ∀ u, ∑ v, |toR A u v| ≤ (z : ℝ) + 1 := by
    intro u
    have := D.rowA u
    have h : ((∑ v, |A u v| : ℤ) : ℝ) ≤ ((z + 1 : ℤ) : ℝ) := by exact_mod_cast this
    simpa using h
  have poly : ∀ (M : Matrix V V ℤ) (r : V → ℝ), IsDiag U U' (toR M) r →
      ∃ R : ℤ[X], R.Monic ∧ R.map (Int.castRingHom ℝ) = ∏ v, (X - C (r v)) := by
    intro M r h
    refine ⟨M.charpoly, M.charpoly_monic, ?_⟩
    rw [← Matrix.charpoly_map]
    change (toR M).charpoly = _
    rw [h]
    have := Matrix.charpoly_units_conj (⟨U, U', hU, hU'⟩ : (Matrix V V ℝ)ˣ) (diagonal r)
    rw [← Matrix.coe_units_inv] at this
    change (U * diagonal r * U').charpoly = _ at this
    rw [this, Matrix.charpoly_diagonal]
  -- the eigenvalues of `J`
  have hν : ∀ v, 4 * ν v ^ 3 = (Fintype.card V : ℝ) ^ 2 * ν v := by
    have h1 := (dJ.mul hU dJ).mul hU dJ
    have h2 : toR J * toR J * toR J = ((Fintype.card V : ℝ) ^ 2 / 4) • toR J := by
      have := congrArg toR D.cube
      rw [toR_smul, toR_smul, toR_mul, toR_mul] at this
      push_cast at this
      rw [div_eq_inv_mul, mul_smul, ← this, smul_smul]; norm_num
    have h3 : IsDiag U U' (toR J * toR J * toR J) (fun v => (Fintype.card V : ℝ) ^ 2 / 4 * ν v) := by
      rw [h2]
      unfold IsDiag at *
      conv_lhs => rw [dJ]
      rw [← Matrix.smul_mul, ← Matrix.mul_smul, ← diagonal_smul]
      congr 3
    intro v
    have := congrFun (h1.ext hU h3) v
    skip
    linear_combination 4 * this
  have hνt : 2 * ∑ v, ν v ^ 2 = (Fintype.card V : ℝ) ^ 2 := by
    have h1 := (dJ.mul hU dJ).trace hU
    have h2 : ((2 * (J * J).trace : ℤ) : ℝ) = (Fintype.card V : ℝ) ^ 2 := by rw [D.tr]; push_cast; rfl
    have h3 : (toR J * toR J).trace = (((J * J).trace : ℤ) : ℝ) := by
      rw [← toR_mul]; simp only [Matrix.trace, Matrix.diag, toR, map_apply, eq_intCast]; push_cast; rfl
    rw [h3] at h1
    push_cast at h2
    rw [h1] at h2
    simpa [pow_two] using h2
  set T := univ.filter fun v => ν v ≠ 0 with hT
  have hT2 : T.card = 2 := by
    have h1 : ∑ v, ν v ^ 2 = ∑ v ∈ T, (Fintype.card V : ℝ) ^ 2 / 4 := by
      rw [hT, sum_filter]
      refine sum_congr rfl fun v _ => ?_
      by_cases h : ν v = 0
      · simp [h]
      · rw [ite_eq_left h]
        have := hν v
        have h5 : ν v * (4 * ν v ^ 2 - (Fintype.card V : ℝ) ^ 2) = 0 := by linear_combination this
        have := (mul_eq_zero.1 h5).resolve_left h
        linarith
    rw [h1, sum_const, nsmul_eq_mul] at hνt
    have : ((T.card : ℝ) - 2) * (Fintype.card V : ℝ) ^ 2 = 0 := by linear_combination 2 * hνt
    have := (mul_eq_zero.1 this).resolve_right (by positivity)
    exact_mod_cast (by linarith : (T.card : ℝ) = 2)
  refine ⟨θ, μ, T, ?_⟩
  constructor
  · rw [← Int.cast_abs, D.hs]; simp
  · exact hT2
  · intro v hv
    have : ν v = 0 := by simpa [hT] using hv
    simp [hμ, this]
  · exact dE.abs_le hU rowE
  · exact dA.abs_le hU rowA
  · exact poly A θ dA
  · exact poly E μ dE
  · intro g
    exact one_le_prod _ _ U U' hU (dP g)
  · intro g
    exact one_le_prod _ _ U U' hU (dEP g)
  · refine one_le_prod (kroneckerMap (· * ·) A 1 - kroneckerMap (· * ·) 1 A)
      (fun p : V × V => θ p.1 - θ p.2)
      (kroneckerMap (· * ·) U U) (kroneckerMap (· * ·) U' U') ?_ ?_
    · rw [← mul_kronecker_mul, hU, one_kronecker_one]
    · have e : (kroneckerMap (· * ·) A 1 - kroneckerMap (· * ·) 1 A : Matrix (V × V) (V × V) ℤ).map
          (Int.castRingHom ℝ) = kroneckerMap (· * ·) (toR A) 1 - kroneckerMap (· * ·) 1 (toR A) := by
        ext i j
        simp [Matrix.one_apply, apply_ite (Int.cast : ℤ → ℝ)]
      have d1 : (diagonal (fun p : V × V => θ p.1 - θ p.2) : Matrix (V × V) (V × V) ℝ)
          = kroneckerMap (· * ·) (diagonal θ) 1 - kroneckerMap (· * ·) 1 (diagonal θ) := by
        rw [← diagonal_one, diagonal_kronecker_diagonal, diagonal_kronecker_diagonal, diagonal_sub]
        simp
      have dA' : toR A = U * diagonal θ * U' := dA
      rw [e, d1, Matrix.mul_sub, Matrix.sub_mul, ← mul_kronecker_mul, ← mul_kronecker_mul,
        ← mul_kronecker_mul, ← mul_kronecker_mul, mul_one, hU, ← dA']
  · intro q i hi
    have h1 := ((dE.aeval hU q).mul hU (dA.aeval hU (W (C (z : ℝ)) X (i + 1)))).trace hU
    simp only [W_eval] at h1
    rw [← h1]
    refine trace_mul_le _ _ (by positivity) (row_aeval _ rowE q) fun u v => ?_
    have h2 := toR_aeval A (W (C (z : ℤ)) X (i + 1))
    rw [W_map_poly, Int.cast_natCast] at h2
    rw [← h2]
    have := D.entries i hi u v
    simp only [toR, map_apply, eq_intCast]
    rw [← Int.cast_abs]; exact_mod_cast this
  · intro m
    have hM := dEP (X - C m)
    have h1 := (hM.mul hU hM).trace hU
    have e1 : ∀ v, aeval (μ v) (X - C m : ℤ[X]) = μ v - m := fun v => by simp
    simp only [e1] at h1
    have e2 : ∑ v, (μ v - m) ^ 2 = ∑ v, (μ v - m) * (μ v - m) :=
      sum_congr rfl fun _ _ => pow_two _
    rw [e2, ← h1]
    have hsym : E.IsSymm := by
      rw [D.hE]
      exact (D.symJ.sub (aeval_symm D.symA _)).smul s
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply]
    refine sum_congr rfl fun u _ => sum_congr rfl fun v _ => ?_
    have h3 := congrFun (congrFun hsym u) v
    simp only [transpose_apply] at h3
    have h4 : ∀ u v, toR (aeval E (X - C m)) u v = (E u v : ℝ) - if u = v then (m : ℝ) else 0 := by
      intro u v
      have e : aeval E (X - C m) = E - m • (1 : Matrix V V ℤ) := by
        rw [map_sub, aeval_X, aeval_C, Algebra.algebraMap_eq_smul_one]
      rw [e]
      simp only [toR, map_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply, eq_intCast]
      split_ifs <;> simp
    rw [h4, h4, h3, pow_two]
    simp only [eq_comm]
  · exact_mod_cast D.card_ge

end NearPolygons

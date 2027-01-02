import LargeDiameter.Seq

/-!
# The matrix form: no integer matrix looks like a Moore graph of diameter at least three
-/

open Finset Polynomial Matrix

namespace LargeDiameter

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Conjugate numbers have the same multiplicity in a rational polynomial. -/
lemma rootMultiplicity_conj {f : ℚ[X]} (hf : f ≠ 0) {x y : ℝ} (hx : IsIntegral ℚ x)
    (hy : aeval y (minpoly ℚ x) = 0) :
    (f.map (algebraMap ℚ ℝ)).rootMultiplicity x = (f.map (algebraMap ℚ ℝ)).rootMultiplicity y := by
  set p := minpoly ℚ x with hp
  have hirr : Irreducible p := minpoly.irreducible hx
  have hpy : p = minpoly ℚ y := minpoly.eq_of_irreducible_of_monic hirr hy (minpoly.monic hx)
  obtain ⟨m, g, hg, hfg⟩ := WfDvdMonoid.max_power_factor hf hirr
  have key : ∀ z : ℝ, p = minpoly ℚ z → aeval z p = 0 →
      (f.map (algebraMap ℚ ℝ)).rootMultiplicity z = m := by
    intro z hz hz0
    have hgz : (g.map (algebraMap ℚ ℝ)).rootMultiplicity z = 0 := by
      refine rootMultiplicity_eq_zero fun h => hg ?_
      rw [hz]
      exact minpoly.dvd _ _ (by rwa [IsRoot.def, eval_map_algebraMap] at h)
    have hpz : (p.map (algebraMap ℚ ℝ)).rootMultiplicity z = 1 := by
      refine le_antisymm (rootMultiplicity_le_one_of_separable hirr.separable.map z) ?_
      refine (rootMultiplicity_pos ?_).2 (by rw [IsRoot.def, eval_map_algebraMap]; exact hz0)
      exact (Polynomial.map_ne_zero_iff (algebraMap ℚ ℝ).injective).2 hirr.ne_zero
    have hne : (f.map (algebraMap ℚ ℝ)) ≠ 0 :=
      (Polynomial.map_ne_zero_iff (algebraMap ℚ ℝ).injective).2 hf
    rw [hfg, Polynomial.map_mul, Polynomial.map_pow] at hne ⊢
    rw [rootMultiplicity_mul hne, hgz, add_zero, ← count_roots, roots_pow, Multiset.count_nsmul,
      count_roots, hpz]; simp
  rw [key x hp (minpoly.aeval _ _), key y hpy hy]

lemma trace_aeval {A : Matrix V V ℝ} (hA : A.IsHermitian) (g : ℝ[X]) :
    (aeval A g).trace = ∑ v, g.eval (hA.eigenvalues v) := by
  have h1 : aeval A g = Unitary.conjStarAlgAut ℝ _ hA.eigenvectorUnitary
      (aeval (diagonal (RCLike.ofReal ∘ hA.eigenvalues)) g) := by
    conv_lhs => rw [hA.spectral_theorem]
    exact aeval_algHom_apply (Unitary.conjStarAlgAut ℝ _ hA.eigenvectorUnitary).toAlgEquiv.toAlgHom _ g
  have h2 : aeval (diagonal (RCLike.ofReal ∘ hA.eigenvalues) : Matrix V V ℝ) g
      = diagonal (fun v => g.eval (hA.eigenvalues v)) := by
    have := aeval_algHom_apply (diagonalAlgHom (n := V) (α := ℝ) ℝ) (RCLike.ofReal ∘ hA.eigenvalues) g
    change aeval (diagonalAlgHom (n := V) (α := ℝ) ℝ (RCLike.ofReal ∘ hA.eigenvalues)) g = _
    rw [this]
    change diagonal _ = _
    congr 1; ext v
    simp [aeval_fn_apply]
  rw [h1, h2, Unitary.conjStarAlgAut_apply, trace_mul_comm, ← mul_assoc]
  simp [trace]

lemma eval_eq_zero {A : Matrix V V ℝ} (hA : A.IsHermitian) {g : ℝ[X]} (h : aeval A g = 0) (v : V) :
    g.eval (hA.eigenvalues v) = 0 := by
  have h1 := trace_aeval hA (g * g)
  rw [map_mul, h, mul_zero, trace_zero] at h1
  have := (sum_eq_zero_iff_of_nonneg (fun v _ => by rw [eval_mul]; exact mul_self_nonneg _)).1
    h1.symm v (mem_univ v)
  rw [eval_mul] at this
  exact mul_self_eq_zero.1 this

lemma trace_T {A : Matrix V V ℝ} {q : ℝ} {d : ℕ} {n : ℝ}
    (htr : ∀ j < d, (aeval A (P (C q) X j)).trace = n) (x : ℝ) :
    ∀ j ≤ d, (aeval A (T (C q) (C x) X j)).trace = n * Vs q x j := by
  intro j
  induction j using Nat.twoStepInduction with
  | zero => simp [T, Vs]
  | one => intro h; simpa [T, Vs, P] using htr 0 (by omega)
  | more j h1 h2 =>
    intro h
    have e : aeval A (T (C q) (C x) X (j + 2)) = x • aeval A (T (C q) (C x) X (j + 1))
        - q • aeval A (T (C q) (C x) X j) + aeval A (P (C q) X (j + 1)) := by
      rw [T, map_add, map_sub, map_mul, map_mul, aeval_C, aeval_C, Algebra.smul_def, Algebra.smul_def]
    rw [e, trace_add, trace_sub, trace_smul, trace_smul, h1 (by omega), h2 (by omega),
      htr _ (by omega), Vs]
    simp only [smul_eq_mul]; ring

lemma eval_PC (q y : ℝ) (n : ℕ) : (P (C q) X n).eval y = P q y n := by
  simpa using map_P (evalRingHom y) (C q) X n

lemma eval_TC (q x y : ℝ) (n : ℕ) : (T (C q) (C x) X n).eval y = T q x y n := by
  simpa using map_T (evalRingHom y) (C q) (C x) X n

/-- Everything about the spectrum that the proof needs. -/
theorem multiplicity {A : Matrix V V ℝ} (hA : A.IsHermitian) {q : ℝ} (hq : 1 < q) {d : ℕ}
    [Nonempty V]
    (hJ : aeval A (P (C q) X d) = of fun _ _ => 1)
    (htr : ∀ j < d, (aeval A (P (C q) X j)).trace = (Fintype.card V : ℝ))
    (h1 : A *ᵥ 1 = (q + 1) • (1 : V → ℝ)) {x : ℝ} (hx : P q x d = 0) :
    (#{v | hA.eigenvalues v = x} : ℝ) *
      ((q + 1 - x) * ((2 * d + 1) * x + 2 * (d + 1) * q + 2 * d))
      = (Fintype.card V : ℝ) * (q + 1) * (4 * q - x ^ 2) := by
  set n : ℝ := (Fintype.card V : ℝ) with hn
  have hn0 : 0 < n := by rw [hn]; exact_mod_cast Fintype.card_pos
  set e := hA.eigenvalues
  -- values of `P` on the spectrum
  have hJJ : aeval A (P (C q) X d * P (C q) X d - C n * P (C q) X d) = 0 := by
    rw [map_sub, map_mul, map_mul, hJ, aeval_C, ← Algebra.smul_def]
    ext i j
    simp [Matrix.mul_apply, hn]
  have hval : ∀ v, P q (e v) d = 0 ∨ P q (e v) d = n := by
    intro v
    have := eval_eq_zero hA hJJ v
    rw [eval_sub, eval_mul, eval_mul, eval_C, eval_PC] at this
    have h : P q (e v) d * (P q (e v) d - n) = 0 := by linarith
    rcases mul_eq_zero.1 h with h | h
    · exact Or.inl h
    · exact Or.inr (by linarith)
  -- `q + 1` is an eigenvalue
  obtain ⟨v₀, hv₀⟩ : ∃ v, e v = q + 1 := by
    have hdet : (scalar V (q + 1) - A).det = 0 := by
      refine exists_mulVec_eq_zero_iff.1 ⟨1, one_ne_zero, ?_⟩
      rw [sub_mulVec, h1]; ext v; simp [scalar_apply, mulVec_diagonal]
    have : (q + 1) ∈ A.charpoly.roots := by
      rw [mem_roots (charpoly_monic A).ne_zero, IsRoot.def, eval_charpoly, hdet]
    rw [hA.roots_charpoly_eq_eigenvalues] at this
    obtain ⟨v, -, h⟩ := Multiset.mem_map.1 this
    exact ⟨v, by simpa using h⟩
  have hPk : P q (q + 1) d = n := by
    have hp : ∀ g : ℝ[X], aeval A g *ᵥ 1 = (g.eval (q + 1)) • (1 : V → ℝ) := by
      intro g
      induction g using Polynomial.induction_on' with
      | add f g hf hg => rw [map_add, add_mulVec, hf, hg, eval_add, add_smul]
      | monomial m a =>
        rw [aeval_monomial, eval_monomial]
        have : ∀ m : ℕ, A ^ m *ᵥ 1 = ((q + 1) ^ m) • (1 : V → ℝ) := by
          intro m
          induction m with
          | zero => simp
          | succ m ih => rw [pow_succ', ← mulVec_mulVec, ih, mulVec_smul, h1, smul_smul, pow_succ]
        rw [← mulVec_mulVec, this, mulVec_smul]
        ext v; simp [algebraMap_matrix_apply, mulVec, dotProduct, mul_comm]
    have := congrFun (hp (P (C q) X d)) (Classical.arbitrary V)
    rw [hJ, eval_PC] at this
    simpa [mulVec, dotProduct, hn] using this.symm
  -- and only once
  have huniq : ∀ v, v ≠ v₀ → P q (e v) d = 0 := by
    have ht := trace_aeval hA (P (C q) X d)
    rw [hJ] at ht
    have ht' : ∑ v, P q (e v) d = n := by
      simp only [eval_PC] at ht
      rw [← ht]; simp [trace, hn]
    rw [← add_sum_erase _ _ (mem_univ v₀), hv₀, hPk] at ht'
    have h0 : ∑ v ∈ univ.erase v₀, P q (e v) d = 0 := by linarith
    intro v hv
    refine (sum_eq_zero_iff_of_nonneg (fun v _ => ?_)).1 h0 v (by simp [hv])
    rcases hval v with h | h <;> rw [h]; exact hn0.le
  have hxk : q + 1 - x ≠ 0 := by
    intro h
    have : x = q + 1 := by linarith
    rw [this, hPk] at hx; exact hn0.ne' hx
  -- the trace of `T`
  have ht := trace_T htr x d le_rfl
  rw [trace_aeval hA] at ht
  simp only [eval_TC] at ht
  have hT : ∀ v, v ≠ v₀ → T q x (e v) d = if e v = x then T q x x d else 0 := by
    intro v hv
    split_ifs with h
    · rw [h]
    · have := T_mul q x (e v) d
      rw [huniq v hv, hx, sub_zero] at this
      exact (mul_eq_zero.1 this).resolve_left (sub_ne_zero.2 h)
  have hv0 : ¬ e v₀ = x := by rw [hv₀]; intro h; exact hxk (by linarith)
  have hsum : ∑ v, T q x (e v) d = T q x (q + 1) d + #{v | e v = x} * T q x x d := by
    rw [← add_sum_erase _ _ (mem_univ v₀), hv₀]
    congr 1
    rw [sum_congr rfl (fun v hv => hT v (ne_of_mem_erase hv)), ← sum_filter, sum_const, nsmul_eq_mul]
    congr 3
    ext v; simp only [mem_filter, mem_erase, mem_univ, true_and, and_true]
    exact ⟨fun h => h.2, fun h => ⟨fun h' => hv0 (h' ▸ h), h⟩⟩
  change ∑ v, T q x (e v) d = _ at ht
  rw [hsum] at ht
  have a1 := T_mul q x (q + 1) d
  rw [hPk, hx] at a1
  have a2 := Vs_mul q x d
  have a3 := T_diag q x d
  have a4 : W q x (d + 1) = - W q x d := by rw [P_eq] at hx; linarith
  have hW := W_ne (by linarith : q ≠ 0) d hx
  rw [a4] at a2 a3
  refine mul_left_cancel₀ hW ?_
  set m : ℝ := (#{v | e v = x} : ℝ)
  linear_combination (4 * q - x ^ 2) * (q + 1 - x) * ht - (4 * q - x ^ 2) * a1
    + (4 * q - x ^ 2) * n * a2 - m * (q + 1 - x) * a3

/-- **Matrix form of the Bannai–Ito–Damerell theorem.** -/
theorem matrix_le_two [Nonempty V] (A : Matrix V V ℤ) (hs : A.IsSymm) {q d : ℕ} (hq : 2 ≤ q)
    (hJ : aeval (A.map (Int.cast : ℤ → ℝ)) (P (C (q : ℝ)) X d) = of fun _ _ => 1)
    (htr : ∀ j < d, (aeval (A.map (Int.cast : ℤ → ℝ)) (P (C (q : ℝ)) X j)).trace = Fintype.card V)
    (h1 : A.map (Int.cast : ℤ → ℝ) *ᵥ 1 = ((q : ℝ) + 1) • (1 : V → ℝ)) : d ≤ 2 := by
  by_contra hd
  push Not at hd
  have hq' : (2 : ℝ) ≤ q := by exact_mod_cast hq
  have hd' : (3 : ℝ) ≤ d := by exact_mod_cast hd
  set B := A.map (Int.cast : ℤ → ℝ) with hB
  have hA : B.IsHermitian := by
    ext i j; simp [hB, hs.apply i j]
  obtain ⟨x, hx1, hx2, hx3, hx4⟩ := roots_exist hq (show 1 ≤ d by omega)
  have hlt : ∀ y, P (q : ℝ) y d = 0 → y ^ 2 < 4 * q := by
    intro y hy
    obtain ⟨i, hi, rfl⟩ := hx4 y hy
    exact (hx1 i hi).2
  have hmul := fun y (hy : P (q : ℝ) y d = 0) => multiplicity hA (by linarith : (1 : ℝ) < q) hJ htr h1 hy
  have hn0 : (0 : ℝ) < Fintype.card V := by exact_mod_cast Fintype.card_pos
  have hroot : ∀ y, P (q : ℝ) y d = 0 → (#{v | hA.eigenvalues v = y} : ℝ) ≠ 0 := by
    intro y hy h
    have := hmul y hy
    rw [h, zero_mul] at this
    have h2 := hlt y hy
    have : 0 < (Fintype.card V : ℝ) * (q + 1) * (4 * q - y ^ 2) := by
      apply mul_pos (by positivity); linarith
    linarith
  -- the characteristic polynomial is rational
  have hch : B.charpoly = (A.charpoly.map (Int.castRingHom ℚ)).map (algebraMap ℚ ℝ) := by
    rw [Polynomial.map_map, hB]
    have := charpoly_map A (Int.castRingHom ℝ)
    rw [show A.map (Int.cast : ℤ → ℝ) = A.map (Int.castRingHom ℝ) from rfl, this]
    congr 1
  have hcount : ∀ y, #{v | hA.eigenvalues v = y} = B.charpoly.rootMultiplicity y := by
    intro y
    rw [← count_roots, hA.roots_charpoly_eq_eigenvalues, Multiset.count_map, Finset.card_def,
      Finset.filter_val]
    congr 1
    refine Multiset.filter_congr fun v _ => ?_
    simp [eq_comm]
  refine absurd (le_two x hx2 hx3 fun i hi => ?_) (by omega)
  obtain ⟨hi0, hi1⟩ := hx1 i hi
  set a := x i
  have hint : IsIntegral ℤ a := ⟨P (C (q : ℤ)) X d, (P_monic _ _).1, by
    have := eval_P (q : ℤ) a d
    rw [aeval_def] at this; rw [this]; simpa using hi0⟩
  have hintQ : IsIntegral ℚ a := hint.tower_top
  set p := minpoly ℤ a with hpdef
  have hpQ : minpoly ℚ a = p.map (algebraMap ℤ ℚ) := minpoly.isIntegrallyClosed_eq_field_fractions' ℚ hint
  have hpm : p.Monic := minpoly.monic hint
  set pR := p.map (Int.castRingHom ℝ) with hpR
  have hpRm : pR.Monic := hpm.map _
  have hpRQ : pR = (minpoly ℚ a).map (algebraMap ℚ ℝ) := by
    rw [hpQ, Polynomial.map_map, hpR]; congr 1
  have hrel : ∀ b, b ∈ pR.roots → b ≠ a →
      (2 * (d : ℝ) * (q - 1) + 2 * q) * (a + b) = 4 * q + a * b ∧ b ^ 2 < 4 * q := by
    intro b hb hba
    rw [mem_roots hpRm.ne_zero, IsRoot.def] at hb
    have hb0 : aeval b (minpoly ℚ a) = 0 := by rwa [hpRQ, eval_map_algebraMap] at hb
    have hPb : P (q : ℝ) b d = 0 := by
      have hdvd : p ∣ P (C (q : ℤ)) X d := minpoly.isIntegrallyClosed_dvd hint (by
        rw [eval_P]; simpa using hi0)
      obtain ⟨g, hg⟩ := hdvd
      have := eval_P (q : ℤ) b d
      rw [hg, map_mul] at this
      have h0 : aeval b p = 0 := by
        rw [hpR, eval_map] at hb; rw [aeval_def]; exact hb
      rw [h0, zero_mul] at this; simpa using this.symm
    have hm : #{v | hA.eigenvalues v = a} = #{v | hA.eigenvalues v = b} := by
      rw [hcount, hcount, hch]
      exact rootMultiplicity_conj ((Polynomial.Monic.map _ (charpoly_monic A)).ne_zero) hintQ hb0
    refine ⟨same_mult (by linarith) hba.symm ?_, hlt b hPb⟩
    have e1 := hmul a hi0
    have e2 := hmul b hPb
    rw [← hm] at e2
    refine mul_left_cancel₀ (hroot a hi0) ?_
    linear_combination (4 * (q : ℝ) - b ^ 2) * e1 - (4 * (q : ℝ) - a ^ 2) * e2
  have hsplit : pR.Splits := by
    refine Splits.of_dvd hA.splits_charpoly (charpoly_monic B).ne_zero ?_
    rw [hpRQ, hch]
    refine Polynomial.map_dvd _ (minpoly.dvd _ _ ?_)
    have : a ∈ B.charpoly.roots := by
      rw [← Multiset.count_pos, count_roots, ← hcount]
      exact Nat.pos_of_ne_zero (by exact_mod_cast hroot a hi0)
    rw [mem_roots (charpoly_monic B).ne_zero, IsRoot.def, hch, eval_map_algebraMap] at this
    exact this
  have hnodup : pR.roots.Nodup := by
    rw [hpRQ]; exact nodup_roots (minpoly.irreducible hintQ).separable.map
  have ha : a ∈ pR.roots := by
    rw [mem_roots hpRm.ne_zero, IsRoot.def, hpRQ, eval_map_algebraMap]; exact minpoly.aeval _ _
  have hnext : pR.nextCoeff = ((p.nextCoeff : ℤ) : ℝ) := by
    rw [hpR, nextCoeff_map (RingHom.injective_int _)]; simp
  have hsum := hsplit.nextCoeff_eq_neg_sum_roots_of_monic hpRm
  rw [hnext] at hsum
  obtain ⟨s, hs'⟩ := Multiset.exists_cons_of_mem ha
  rw [hs'] at hnodup hrel hsum
  rcases s.empty_or_exists_mem with rfl | ⟨b, hb⟩
  · exact ⟨-p.nextCoeff, by push_cast; rw [hsum]; simp⟩
  · exfalso
    have hba : b ≠ a := by rintro rfl; exact (Multiset.nodup_cons.1 hnodup).1 hb
    obtain ⟨r1, r2⟩ := hrel b (Multiset.mem_cons_of_mem hb) hba
    have hs1 : s = {b} := by
      obtain ⟨t, rfl⟩ := Multiset.exists_cons_of_mem hb
      rcases t.empty_or_exists_mem with rfl | ⟨c, hc⟩
      · rfl
      · exfalso
        have hn1 := (Multiset.nodup_cons.1 hnodup)
        have hn2 := (Multiset.nodup_cons.1 hn1.2)
        have hca : c ≠ a := by rintro rfl; exact hn1.1 (Multiset.mem_cons_of_mem hc)
        have hcb : c ≠ b := by rintro rfl; exact hn2.1 hc
        obtain ⟨r3, -⟩ := hrel c (Multiset.mem_cons_of_mem (Multiset.mem_cons_of_mem hc)) hca
        have : (2 * (d : ℝ) * (q - 1) + 2 * q - a) * (c - b) = 0 := by linear_combination r3 - r1
        rcases mul_eq_zero.1 this with h | h
        · have : 8 * (q : ℝ) - 6 ≤ a := by nlinarith
          nlinarith
        · exact hcb (by linarith)
    refine no_pair hq' hd' hi1 r2 r1 (-p.nextCoeff) ?_
    push_cast; rw [hsum, hs1]; simp

end LargeDiameter

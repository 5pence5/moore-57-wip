import NearPolygons.Atom

/-!
# Algebraic facts about one eigenvalue
-/

open Finset Polynomial IntermediateField

namespace NearPolygons

/-- If the squares of all conjugates of an algebraic integer `x` are real and within `1/2` of `x²`,
then `x²` is a whole number. -/
theorem sq_int {x : ℝ} (hx : IsIntegral ℤ x)
    (h : ∀ y : ℂ, aeval y (minpoly ℤ x) = 0 → ‖y ^ 2 - (x : ℂ) ^ 2‖ < 1 / 2) : ∃ N : ℤ, x ^ 2 = N := by
  have hxQ : IsIntegral ℚ x := hx.tower_top
  let L := ℚ⟮x⟯
  let g : L := AdjoinSimple.gen ℚ x
  have hg : (g : ℝ) = x := AdjoinSimple.coe_gen ℚ x
  have : FiniteDimensional ℚ L := adjoin.finiteDimensional hxQ
  have hgint : IsIntegral ℤ g := by
    refine (isIntegral_algHom_iff (L.val.restrictScalars ℤ) L.val.injective).1 ?_
    change IsIntegral ℤ ((g : ℝ)); rwa [hg]
  let t : L := g ^ 2
  have htint : IsIntegral ℤ t := hgint.pow 2
  have htQ : IsIntegral ℚ t := htint.tower_top
  let pb := adjoin.powerBasis htQ
  have hgen : (pb.gen : L) = t := by
    rw [show pb.gen = AdjoinSimple.gen ℚ t from adjoin.powerBasis_gen htQ]; exact AdjoinSimple.coe_gen ℚ t
  have hpint : IsIntegral ℤ pb.gen := by
    refine (isIntegral_algHom_iff ((ℚ⟮t⟯).val.restrictScalars ℤ) (ℚ⟮t⟯).val.injective).1 ?_
    change IsIntegral ℤ ((pb.gen : L)); rwa [hgen]
  have hmin : ∀ φ : ℚ⟮t⟯ →ₐ[ℚ] ℂ, ‖φ pb.gen - (x : ℂ) ^ 2‖ < 1 / 2 := by
    intro φ
    obtain ⟨ψ, hψ⟩ := IsAlgClosed.surjective_domRestrict_of_isAlgebraic (K := ℚ) (L := ℚ⟮t⟯) (E := L) (M := ℂ) φ
    have h1 : φ pb.gen = ψ g ^ 2 := by
      rw [← hψ, ← map_pow]
      change ψ (pb.gen : L) = _
      rw [hgen]
    rw [h1]
    refine h _ ?_
    have h2 : aeval g (minpoly ℤ x) = 0 := by
      apply L.val.injective
      have := aeval_algHom_apply (L.val.restrictScalars ℤ) g (minpoly ℤ x)
      rw [map_zero]
      change L.val.restrictScalars ℤ (aeval g (minpoly ℤ x)) = 0
      rw [← this]
      change aeval (g : ℝ) (minpoly ℤ x) = 0
      rw [hg]; exact minpoly.aeval _ _
    have := aeval_algHom_apply (ψ.restrictScalars ℤ) g (minpoly ℤ x)
    rw [h2, map_zero] at this
    exact this
  have hfin : Module.finrank ℚ ℚ⟮t⟯ = pb.dim := pb.finrank
  have hdim : pb.dim ≤ 1 := by
    by_contra hd
    push Not at hd
    have hcard : Fintype.card (ℚ⟮t⟯ →ₐ[ℚ] ℂ) = pb.dim := by rw [AlgHom.card, hfin]
    let e : Fin pb.dim ≃ (ℚ⟮t⟯ →ₐ[ℚ] ℂ) := (Fintype.equivFinOfCardEq hcard).symm
    have hp := Algebra.discr_powerBasis_eq_prod ℚ ℂ pb e
    have hi : IsIntegral ℤ (Algebra.discr ℚ pb.basis) :=
      Algebra.discr_isIntegral ℚ fun i => by rw [pb.basis_eq_pow]; exact hpint.pow _
    obtain ⟨N, hN⟩ := IsIntegrallyClosed.isIntegral_iff.1 hi
    have hN0 : N ≠ 0 := by
      intro h0
      exact Algebra.discr_not_zero_of_basis ℚ pb.basis (by rw [← hN, h0]; simp)
    have h1 : (1 : ℝ) ≤ ‖algebraMap ℚ ℂ (Algebra.discr ℚ pb.basis)‖ := by
      rw [← hN]
      have : (1 : ℝ) ≤ |(N : ℝ)| := by rw [← Int.cast_abs]; exact_mod_cast Int.one_le_abs hN0
      simpa using this
    rw [hp, norm_prod] at h1
    have hle : ∀ i j, ‖(e j pb.gen - e i pb.gen) ^ 2‖ < 1 := by
      intro i j
      rw [norm_pow]
      have a := hmin (e i)
      have b := hmin (e j)
      have : ‖e j pb.gen - e i pb.gen‖ < 1 := by
        have t := norm_sub_le (e j pb.gen - (x : ℂ) ^ 2) (e i pb.gen - (x : ℂ) ^ 2)
        rw [sub_sub_sub_cancel_right] at t
        linarith
      exact pow_lt_one₀ (norm_nonneg _) this two_ne_zero
    let i0 : Fin pb.dim := ⟨0, by omega⟩
    let i1 : Fin pb.dim := ⟨1, by omega⟩
    have h01 : i1 ∈ Ioi i0 := mem_Ioi.2 (by simp [i0, i1, Fin.lt_def])
    have inner : ∀ i, ‖∏ j ∈ Ioi i, (e j pb.gen - e i pb.gen) ^ 2‖ ≤ 1 := by
      intro i
      rw [norm_prod]
      exact prod_le_one₀ (fun _ _ => norm_nonneg _) fun j _ => (hle i j).le
    have inner0 : ‖∏ j ∈ Ioi i0, (e j pb.gen - e i0 pb.gen) ^ 2‖ < 1 := by
      rw [norm_prod, ← mul_prod_erase _ _ h01]
      refine lt_of_le_of_lt (mul_le_of_le_one_right (norm_nonneg _) ?_) (hle i0 i1)
      exact prod_le_one₀ (fun _ _ => norm_nonneg _) fun j _ => (hle i0 j).le
    rw [← mul_prod_erase _ _ (mem_univ i0)] at h1
    have h2 : ∏ i ∈ univ.erase i0, ‖∏ j ∈ Ioi i, (e j pb.gen - e i pb.gen) ^ 2‖ ≤ 1 :=
      prod_le_one₀ (fun _ _ => norm_nonneg _) fun i _ => inner i
    have := mul_le_of_le_one_right (norm_nonneg (∏ j ∈ Ioi i0, (e j pb.gen - e i0 pb.gen) ^ 2)) h2
    linarith
  have h1 : Module.finrank ℚ ℚ⟮t⟯ = 1 := by
    have : 0 < Module.finrank ℚ ℚ⟮t⟯ := Module.finrank_pos
    omega
  rw [finrank_adjoin_simple_eq_one_iff, mem_bot] at h1
  obtain ⟨a, ha⟩ := h1
  have hxa : x ^ 2 = (a : ℝ) := by
    have := congrArg (fun y : L => (y : ℝ)) ha
    simp only [t] at this
    rw [← hg]
    push_cast at this
    rw [← this]; simp
  have hai : IsIntegral ℤ a := by
    have h2 : IsIntegral ℤ ((algebraMap ℚ ℝ) a) := by
      rw [show (algebraMap ℚ ℝ) a = x ^ 2 by rw [hxa]; simp]; exact hx.pow 2
    exact isIntegral_algebraMap_iff.1 h2
  obtain ⟨N, hN⟩ := IsIntegrallyClosed.isIntegral_iff.1 hai
  exact ⟨N, by rw [hxa, ← hN]; simp⟩

/-- At odd places `W z x` is a polynomial in `x²`. -/
lemma W_odd_int {x : ℝ} {N : ℤ} (hN : x ^ 2 = N) (z : ℕ) (m : ℕ) :
    (∃ a : ℤ, W (z : ℝ) x (2 * m + 1) = a) ∧ ∃ b : ℤ, x * W (z : ℝ) x (2 * m) = b := by
  induction m with
  | zero => exact ⟨⟨1, by simp [W]⟩, ⟨0, by simp [W]⟩⟩
  | succ m ih =>
    obtain ⟨⟨a, ha⟩, b, hb⟩ := ih
    have h2 : x * W (z : ℝ) x (2 * (m + 1)) = ((N * a - z * b : ℤ) : ℝ) := by
      rw [show 2 * (m + 1) = 2 * m + 2 by ring, W_succ, ha]
      push_cast; rw [← hN]; linear_combination -(z : ℝ) * hb
    refine ⟨⟨N * a - z * b - z * a, ?_⟩, ⟨_, h2⟩⟩
    rw [show 2 * (m + 1) + 1 = (2 * m + 1) + 2 by ring, W_succ, show 2 * m + 1 + 1 = 2 * (m + 1) by ring,
      h2, ha]
    push_cast; ring

lemma W_even_zero (z : ℝ) (m : ℕ) : W z 0 (2 * m) = 0 := by
  induction m with
  | zero => simp [W]
  | succ m ih => rw [show 2 * (m + 1) = 2 * m + 2 by ring, W_succ, ih]; ring

/-- Near a centre, `W 1 · k` is injective. -/
lemma W_inj (k : ℕ) (hk : 2 ≤ k) : ∃ ε > 0, ∀ j : Fin (k - 1), ∀ x y : ℝ, |x - c k j| ≤ ε → |y - c k j| ≤ ε →
    W 1 x k = W 1 y k → x = y := by
  have hne : Nonempty (Fin (k - 1)) := ⟨⟨0, by omega⟩⟩
  have one : ∀ j : Fin (k - 1), ∃ ε > 0, ∀ x y : ℝ, |x - c k j| ≤ ε → |y - c k j| ≤ ε →
      W 1 x k = W 1 y k → x = y := by
    intro j
    let g : ℝ[X] := ∏ i ∈ univ.erase j, (X - C (c k i))
    have hg : ∀ x, W 1 x k = (x - c k j) * g.eval x := by
      intro x
      rw [W_prod hk, ← mul_prod_erase _ _ (mem_univ j), eval_prod]; simp
    have hgc : g.eval (c k j) ≠ 0 := by
      rw [eval_prod, prod_ne_zero_iff]
      intro i hi
      simp only [eval_sub, eval_X, eval_C]
      exact sub_ne_zero.2 fun h => (ne_of_mem_erase hi) (c_inj h).symm
    let p : ℝ[X] := (X - C (c k j)) * g
    have hp : HasStrictDerivAt (fun x => p.eval x) (g.eval (c k j)) (c k j) := by
      have := p.hasStrictDerivAt (c k j)
      have e : p.derivative.eval (c k j) = g.eval (c k j) := by simp [p, derivative_mul]
      rwa [e] at this
    have hinj := hp.hasStrictFDerivAt_equiv hgc
    have hs := (hinj.toOpenPartialHomeomorph _).open_source.mem_nhds hinj.mem_toOpenPartialHomeomorph_source
    obtain ⟨ε, hε, hball⟩ := Metric.nhds_basis_closedBall.mem_iff.1 hs
    refine ⟨ε, hε, fun x y hx hy hxy => ?_⟩
    refine (hinj.toOpenPartialHomeomorph _).injOn (hball (by simpa [Real.dist_eq] using hx))
      (hball (by simpa [Real.dist_eq] using hy)) ?_
    change p.eval x = p.eval y
    simp only [p, eval_mul, eval_sub, eval_X, eval_C]
    rw [← hg, ← hg, hxy]
  choose ε hε h using one
  obtain ⟨j0, -, hj0⟩ := exists_min_image univ ε univ_nonempty
  exact ⟨ε j0, hε j0, fun j x y hx hy => h j x y (hx.trans (hj0 j (mem_univ _))) (hy.trans (hj0 j (mem_univ _)))⟩

/-- The real algebraic integers of bounded degree all of whose conjugates are real and bounded
form a finite set. -/
lemma finite_conj (d : ℕ) (B : ℝ) : {x : ℝ | IsIntegral ℤ x ∧ (minpoly ℤ x).natDegree ≤ d ∧
    ((minpoly ℤ x).map (Int.castRingHom ℝ)).Splits ∧
    ∀ y ∈ ((minpoly ℤ x).map (Int.castRingHom ℝ)).roots, |y| ≤ B}.Finite := by
  classical
  set B' := max 1 B with hB'
  have hB1 : 1 ≤ B' := le_max_left _ _
  set M : ℤ := ⌈B' ^ d * 2 ^ d⌉ with hM
  refine (bUnion_roots_finite (Int.castRingHom ℝ) d (Set.finite_Icc (-M) M)).subset ?_
  rintro x ⟨hx, hd, hs, hr⟩
  have hmon := minpoly.monic hx
  simp only [Set.mem_iUnion]
  refine ⟨minpoly ℤ x, ⟨hd, fun i => ?_⟩, ?_⟩
  · have h1 := coeff_le_of_roots_le (B := B') i hmon hs
      (fun y hy => (hr y hy).trans (le_max_right _ _))
    have h2 : B' ^ ((minpoly ℤ x).natDegree - i) * ((minpoly ℤ x).natDegree.choose i : ℝ) ≤ B' ^ d * 2 ^ d := by
      have a : B' ^ ((minpoly ℤ x).natDegree - i) ≤ B' ^ d := pow_le_pow_right₀ hB1 (by omega)
      have b : ((minpoly ℤ x).natDegree.choose i : ℝ) ≤ 2 ^ d := by
        have := (Nat.choose_le_two_pow (minpoly ℤ x).natDegree i).trans (Nat.pow_le_pow_right two_pos hd)
        exact_mod_cast this
      gcongr
    have h3 : |(((minpoly ℤ x).coeff i : ℤ) : ℝ)| ≤ (M : ℝ) := by
      have := h1.trans (h2.trans (Int.le_ceil _))
      simpa using this
    rw [Set.mem_Icc, ← abs_le]
    exact_mod_cast h3
  · rw [Finset.mem_coe, Multiset.mem_toFinset, mem_roots (hmon.map _).ne_zero, IsRoot.def, eval_map_cast]
    exact minpoly.aeval _ _

end NearPolygons

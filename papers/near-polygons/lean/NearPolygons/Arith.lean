import Mathlib

/-!
# Products of eigenvalues of integer matrices

The product of the nonzero eigenvalues of an integer matrix is a nonzero whole number.
-/

open Finset Polynomial Matrix

namespace NearPolygons

/-- If a monic integer polynomial is `∏ (X - r i)`, the product of the nonzero `r i` has
absolute value at least one. -/
lemma one_le_prod_of_poly {ι : Type*} [Fintype ι] (R : ℤ[X]) (r : ι → ℝ)
    (h : R.map (Int.castRingHom ℝ) = ∏ i, (X - C (r i))) :
    1 ≤ ∏ i, (if r i = 0 then 1 else |r i|) := by
  classical
  set s := univ.filter fun i => r i = 0
  set t := univ.filter fun i => ¬ r i = 0
  have h1 : R.map (Int.castRingHom ℝ) = (∏ i ∈ t, (X - C (r i))) * X ^ s.card := by
    rw [h, ← prod_filter_mul_prod_filter_not univ (fun i => r i = 0), mul_comm]
    congr 1
    rw [prod_congr rfl (g := fun _ => X) (fun i hi => by rw [(mem_filter.1 hi).2]; simp)]
    simp [s]
  have h2 : ((R.coeff s.card : ℤ) : ℝ) = ∏ i ∈ t, (-(r i)) := by
    have := congrArg (fun p => p.coeff s.card) h1
    simp only [coeff_map] at this
    have e := coeff_mul_X_pow (∏ i ∈ t, (X - C (r i))) s.card 0
    rw [zero_add] at e
    rw [e, coeff_zero_eq_eval_zero, eval_prod] at this
    simpa using this
  have h3 : ∏ i, (if r i = 0 then 1 else |r i|) = |((R.coeff s.card : ℤ) : ℝ)| := by
    rw [h2, abs_prod, prod_ite]
    simp [t]
  have h4 : R.coeff s.card ≠ 0 := by
    intro h0
    rw [h0, Int.cast_zero] at h2
    obtain ⟨i, hi, h5⟩ := prod_eq_zero_iff.1 h2.symm
    exact (mem_filter.1 hi).2 (neg_eq_zero.1 h5)
  rw [h3, ← Int.cast_abs]
  exact_mod_cast Int.one_le_abs h4

/-- The same for an integer matrix that is diagonal in some real basis. -/
lemma one_le_prod {ι : Type*} [Fintype ι] [DecidableEq ι] (M : Matrix ι ι ℤ) (r : ι → ℝ)
    (U V : Matrix ι ι ℝ) (hUV : U * V = 1)
    (h : M.map (Int.castRingHom ℝ) = U * diagonal r * V) :
    1 ≤ ∏ i, (if r i = 0 then 1 else |r i|) := by
  refine one_le_prod_of_poly M.charpoly r ?_
  rw [← Matrix.charpoly_map, h]
  have hVU : V * U = 1 := mul_eq_one_comm.1 hUV
  have := Matrix.charpoly_units_conj (⟨U, V, hUV, hVU⟩ : (Matrix ι ι ℝ)ˣ) (diagonal r)
  rw [← Matrix.coe_units_inv] at this
  change (U * diagonal r * V).charpoly = _ at this
  rw [this, Matrix.charpoly_diagonal]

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

/-- Conjugate numbers occur equally often in a list that is the root list of an integer
polynomial. -/
lemma card_conj {ι : Type*} [Fintype ι] (R : ℤ[X]) (r : ι → ℝ)
    (h : R.map (Int.castRingHom ℝ) = ∏ i, (X - C (r i))) (hR : R.Monic) (i : ι) {y : ℝ}
    (hy : aeval y (minpoly ℤ (r i)) = 0) :
    (univ.filter fun j => r j = r i).card = (univ.filter fun j => r j = y).card := by
  classical
  have hint : IsIntegral ℤ (r i) := by
    refine ⟨R, hR, ?_⟩
    have : (R.map (Int.castRingHom ℝ)).eval (r i) = 0 := by
      rw [h, eval_prod]; exact prod_eq_zero (mem_univ i) (by simp)
    rwa [eval_map] at this
  have hf : R.map (Int.castRingHom ℚ) ≠ 0 := (hR.map _).ne_zero
  have e : (R.map (Int.castRingHom ℚ)).map (algebraMap ℚ ℝ) = ∏ i, (X - C (r i)) := by
    rw [Polynomial.map_map, ← h]; congr 1
  have hm : minpoly ℚ (r i) = (minpoly ℤ (r i)).map (algebraMap ℤ ℚ) :=
    minpoly.isIntegrallyClosed_eq_field_fractions' ℚ hint
  have key := rootMultiplicity_conj hf (x := r i) (y := y) (hint.tower_top)
    (by rw [hm, aeval_map_algebraMap]; exact hy)
  have cnt : ∀ z, (∏ i, (X - C (r i))).rootMultiplicity z
      = (univ.filter fun j => r j = z).card := by
    intro z
    rw [← count_roots, roots_prod _ _ (prod_ne_zero_iff.2 fun i _ => X_sub_C_ne_zero _)]
    simp only [roots_X_sub_C, Multiset.bind_singleton]
    rw [Multiset.count_map, Finset.card_def, Finset.filter_val]
    congr 1
    exact Multiset.filter_congr fun _ _ => eq_comm
  rw [e, cnt, cnt] at key
  exact key

/-- Split a monic integer polynomial by whether its roots are roots of `h`. -/
lemma split_poly (h : ℤ[X]) : ∀ (n : ℕ) (P : ℤ[X]), P.Monic → P.natDegree = n →
    ∃ P₁ P₂ : ℤ[X], P₁.Monic ∧ P₂.Monic ∧ P = P₁ * P₂ ∧
      (∀ x : ℝ, aeval x P₁ = 0 → aeval x h = 0) ∧ (∀ x : ℝ, aeval x P₂ = 0 → aeval x h ≠ 0) := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro P hP hn
    by_cases hx : ∃ x : ℝ, aeval x P = 0 ∧ aeval x h = 0
    · obtain ⟨x, hxP, hxh⟩ := hx
      have hint : IsIntegral ℤ x := ⟨P, hP, hxP⟩
      obtain ⟨P', hP'⟩ := minpoly.isIntegrallyClosed_dvd hint hxP
      have hm := minpoly.monic hint
      have hmP' : P'.Monic := hm.of_mul_monic_left (hP' ▸ hP)
      have hd : P'.natDegree < n := by
        have := hm.natDegree_mul hmP'
        rw [← hP', hn] at this
        have := minpoly.natDegree_pos hint
        omega
      obtain ⟨P₁, P₂, h1, h2, h3, h4, h5⟩ := ih _ hd P' hmP' rfl
      refine ⟨minpoly ℤ x * P₁, P₂, hm.mul h1, h2, by rw [hP', h3, mul_assoc], ?_, h5⟩
      intro y hy
      rw [map_mul, mul_eq_zero] at hy
      rcases hy with hy | hy
      · obtain ⟨g, hg⟩ := minpoly.isIntegrallyClosed_dvd hint hxh
        rw [hg, map_mul, hy, zero_mul]
      · exact h4 y hy
    · push Not at hx
      exact ⟨1, P, monic_one, hP, (one_mul _).symm, by simp, hx⟩

end NearPolygons

import MooreRank.Joint.Pick
import MooreRank.Girth
/-! # A joint limit on `q₃` and `q₅`, by hand -/
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
namespace MooreRank
open Matrix Finset
variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

set_option maxRecDepth 100000 in
theorem phi_table : ∀ d < 57, (∏ e ∈ range (d + 1), (207480 - 3640 * e)) *
    (25 ^ (d + 1) * 500 ^ (d * (d + 1))) ≤
      12148 ^ (d + 1) * 493 ^ (d * (d + 1)) * ∏ e ∈ range (d + 1), (455 + e) := by
  decide +kernel

theorem Lam_le {d : ℕ} (hd : d < 57) :
    Lam d ≤ Real.log (12148 / 25) + d * Real.log (493 / 500) := by
  have h1 : ∀ e ∈ range (d + 1), phi e ≠ 0 := fun e he => by
    have h2 : (e : ℝ) ≤ 56 := by
      exact_mod_cast (by have := mem_range.1 he; omega : e ≤ 56)
    have : 0 < phi e := div_pos (by linarith) (by positivity)
    exact this.ne'
  rw [Lam, div_le_iff₀ (by positivity), ← Real.log_prod h1]
  have h3 : (∏ e ∈ range (d + 1), phi e) ≤ (12148 / 25 : ℝ) ^ (d + 1) * (493 / 500) ^ (d * (d + 1)) := by
    have h4 := phi_table d hd
    have h5 : (∏ e ∈ range (d + 1), phi e) = ((∏ e ∈ range (d + 1), (207480 - 3640 * e) : ℕ) : ℝ) /
        ((∏ e ∈ range (d + 1), (455 + e) : ℕ) : ℝ) := by
      rw [Nat.cast_prod, Nat.cast_prod, ← prod_div_distrib]
      refine prod_congr rfl fun e he => ?_
      rw [Nat.cast_sub (by have := mem_range.1 he; omega)]
      simp [phi]
    have h6 : (0 : ℝ) < ((∏ e ∈ range (d + 1), (455 + e) : ℕ) : ℝ) := by
      exact_mod_cast prod_pos fun e _ => by omega
    rw [h5, div_le_iff₀ h6, div_pow, div_pow, div_mul_div_comm, div_mul_eq_mul_div,
      le_div_iff₀ (by positivity)]
    exact_mod_cast h4
  have h7 : (0 : ℝ) < ∏ e ∈ range (d + 1), phi e := prod_pos fun e he =>
    lt_of_le_of_ne (div_nonneg (by
      have : (e : ℝ) ≤ 56 := by exact_mod_cast (by have := mem_range.1 he; omega : e ≤ 56)
      linarith) (by positivity)) (h1 e he).symm
  refine (Real.log_le_log h7 h3).trans (le_of_eq ?_)
  rw [Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow]
  push_cast; ring

theorem dual_det_le (hG : Moore G 57) [Nonempty V] {m : ℕ} {X : Matrix (Fin m) V ℤ}
    {S : Matrix (Fin m) (Fin m) ℤ} (h2 : TT G = Xᵀ * S * X) (hS : 0 < S.det) {f : Fin m → V}
    (hf : (X.submatrix id f).det ≠ 0) (he : 39723 ≤ ed G f) :
    (S.det : ℝ) ≤ (12148 / 25) ^ m * (493 / 500) ^ 39723 := by
  have hinj : Function.Injective f := fun i j h => by
    by_contra hij
    exact hf (det_zero_of_column_eq hij fun k => by simp [h])
  let s := univ.image f
  have hc : s.card = m := by
    rw [card_image_of_injective _ hinj, card_univ, Fintype.card_fin]
  let e : Fin m ≃ s := Equiv.ofBijective (fun i => ⟨f i, mem_image_of_mem f (mem_univ i)⟩)
    ⟨fun i j h => hinj (congrArg (fun z : s => z.1) h), fun ⟨x, hx⟩ => by
      obtain ⟨i, -, rfl⟩ := mem_image.1 hx; exact ⟨i, rfl⟩⟩
  have e1 : (TS G s).submatrix e e = (re (X.submatrix id f))ᵀ * re S * re (X.submatrix id f) := by
    have h : re (TT G) = (re X)ᵀ * re S * re X := by
      simp only [re]; rw [h2, map_intCast_mul, map_intCast_mul, transpose_map]
    have : (TS G s).submatrix e e = (re (TT G)).submatrix f f := rfl
    rw [this, h]; rfl
  have e2 : (TS G s).det = S.det * ((X.submatrix id f).det : ℝ) ^ 2 := by
    rw [← det_submatrix_equiv_self e, e1, det_mul, det_mul, det_transpose]
    simp only [re]; rw [← Int.cast_det, ← Int.cast_det]; ring
  have hf1 : (1 : ℝ) ≤ ((X.submatrix id f).det : ℝ) ^ 2 := by
    have : 1 ≤ (X.submatrix id f).det ^ 2 := by have := sq_pos_of_ne_zero hf; omega
    exact_mod_cast this
  have hS' : (0 : ℝ) < S.det := by exact_mod_cast hS
  have hpos : 0 < (TS G s).det := by rw [e2]; positivity
  have hpd : (TS G s).PosDef := by
    have hps : (TS G s).PosSemidef := by
      have h4 : re (TT G) = (1 / 975 : ℝ) • ((re (TT G))ᴴ * re (TT G)) := by
        have h5 := congrArg (fun M : Matrix V V ℤ => re M) (TT_sq hG)
        simp only [re] at h5
        rw [map_intCast_mul] at h5
        have h6 : (re (TT G))ᴴ = re (TT G) := by
          rw [conjTranspose_eq_transpose_of_trivial]; simp only [re]; rw [← transpose_map, TT_T]
        rw [h6, h5]; ext i j
        change ((TT G i j : ℤ) : ℝ) = (1 / 975 : ℝ) * (((975 : ℤ) * TT G i j : ℤ) : ℝ)
        push_cast; ring
      have h7 : (re (TT G)).PosSemidef := by
        rw [h4]; exact (posSemidef_conjTranspose_mul_self _).smul (by norm_num)
      exact h7.submatrix (fun x : s => x.1)
    exact hps.posDef_iff_isUnit.2 ((isUnit_iff_isUnit_det _).2 hpos.ne'.isUnit)
  obtain ⟨g1, g2⟩ := log_det_le hG m s hc hpd
  have g3 : ∑ i ∈ s, dg G s i = ed G f := by
    unfold ed dg
    rw [card_filter, Fintype.sum_prod_type]
    have : ∀ p q, (G.Adj p q ∧ (∃ i, f i = p) ∧ ∃ i, f i = q) ↔ p ∈ s ∧ q ∈ s ∧ G.Adj p q :=
      fun p q => by simp only [s, mem_image, mem_univ, true_and]; tauto
    simp only [this]
    rw [← sum_subset (subset_univ s) fun p _ hp => by simp [hp]]
    refine sum_congr rfl fun p hp => ?_
    rw [← card_filter]; congr 1; ext q; simp [hp]
  have g4 : ∑ i ∈ s, Lam (dg G s i) ≤
      m * Real.log (12148 / 25) + 39723 * Real.log (493 / 500) := by
    refine (sum_le_sum fun i hi => Lam_le (g2 i hi)).trans ?_
    rw [sum_add_distrib, sum_const, hc, ← sum_mul, ← Nat.cast_sum, g3, nsmul_eq_mul]
    have : Real.log (493 / 500) ≤ 0 := Real.log_nonpos (by norm_num) (by norm_num)
    have h4 : (39723 : ℝ) ≤ ed G f := by exact_mod_cast he
    nlinarith
  have g5 : (TS G s).det ≤ (12148 / 25) ^ m * (493 / 500) ^ 39723 := by
    rw [← Real.log_le_log_iff hpos (by positivity), Real.log_mul (by positivity) (by positivity),
      Real.log_pow, Real.log_pow]
    exact (g1.trans g4).trans (le_of_eq (by norm_num))
  refine le_trans ?_ g5
  rw [e2]; exact le_mul_of_one_le_right hS'.le hf1

theorem join {m a b : ℕ} {D E : ℤ} {c : ℝ} (h : D * E = 975 ^ m) (hD : D = 3 ^ a * 5 ^ b * 13)
    (hE : (E : ℝ) ≤ c) : (975 : ℝ) ^ m ≤ (3 ^ a * 5 ^ b * 13) * c := by
  have h8 : (D : ℝ) * E = 975 ^ m := by exact_mod_cast h
  rw [← h8, hD]
  push_cast
  exact mul_le_mul_of_nonneg_left hE (by positivity)

/-- **A lower limit for the lattice determinant.** -/
theorem det_large (hG : Moore G 57) [Nonempty V] :
    (975 : ℝ) ^ 1520 ≤ (3 ^ (N G).rank * 5 ^ (Five.B G).rank * 13) *
      ((12148 / 25) ^ 1520 * (493 / 500) ^ 39723) := by
  obtain ⟨X, S, h2, h3, hdet, hval, -⟩ := lattice hG
  have hU : 0 < (X * Xᵀ).det := by rw [hval]; positivity
  have hS : 0 < S.det := by
    have : 0 < (X * Xᵀ).det * S.det := by rw [hdet]; positivity
    exact pos_of_mul_pos_right this hU.le
  obtain ⟨f, hf, he⟩ := pick hG h2 h3 hU
  have g6 := dual_det_le hG h2 hS hf he
  exact join hdet hval g6

/-- the two comparisons of whole numbers that settle the limits -/
theorem big_compare : ¬ ((975 : ℕ) ^ 1520 * (25 ^ 1520 * 500 ^ 39723) ≤
      3 ^ 430 * 5 ^ 709 * 13 * (12148 ^ 1520 * 493 ^ 39723)) ∧
    ¬ ((975 : ℕ) ^ 1520 * (25 ^ 1520 * 500 ^ 39723) ≤
      3 ^ 596 * 5 ^ 597 * 13 * (12148 ^ 1520 * 493 ^ 39723)) := by
  decide +kernel

theorem clear {m n a b a' b' : ℕ} (h : (975 : ℝ) ^ m ≤ (3 ^ a * 5 ^ b * 13) *
      ((12148 / 25) ^ m * (493 / 500) ^ n)) (h2 : (3 : ℕ) ^ a * 5 ^ b ≤ 3 ^ a' * 5 ^ b') :
    (975 : ℕ) ^ m * (25 ^ m * 500 ^ n) ≤ 3 ^ a' * 5 ^ b' * 13 * (12148 ^ m * 493 ^ n) := by
  have h3 : ((3 : ℝ) ^ a * 5 ^ b) ≤ 3 ^ a' * 5 ^ b' := by exact_mod_cast h2
  have h4 := h.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h3
    (by norm_num : (0 : ℝ) ≤ 13)) (by positivity))
  rw [div_pow, div_pow, div_mul_div_comm, ← mul_div_assoc, le_div_iff₀ (by positivity)] at h4
  exact_mod_cast h4

/-- **The joint limit**, in terms of ranks. -/
theorem ranks_sum (hG : Moore G 57) [Nonempty V] (h430 : 430 ≤ (N G).rank) :
    1140 ≤ (N G).rank + (Five.B G).rank := by
  by_contra hcon
  refine big_compare.1 (clear (det_large hG) ?_)
  obtain ⟨a, ha⟩ := Nat.exists_eq_add_of_le h430
  rw [ha, pow_add, mul_assoc]
  refine Nat.mul_le_mul_left _ ?_
  calc 3 ^ a * 5 ^ (Five.B G).rank ≤ 5 ^ a * 5 ^ (Five.B G).rank :=
        Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (by norm_num) a)
    _ = 5 ^ (a + (Five.B G).rank) := (pow_add _ _ _).symm
    _ ≤ 5 ^ 709 := Nat.pow_le_pow_right (by norm_num) (by omega)

/-- **The smaller of the two**, in terms of ranks. -/
theorem ranks_max (hG : Moore G 57) [Nonempty V] :
    597 ≤ (N G).rank ∨ 598 ≤ (Five.B G).rank := by
  by_contra hcon
  refine big_compare.2 (clear (det_large hG) ?_)
  exact Nat.mul_le_mul (Nat.pow_le_pow_right (by norm_num) (by omega))
    (Nat.pow_le_pow_right (by norm_num) (by omega))

end MooreRank

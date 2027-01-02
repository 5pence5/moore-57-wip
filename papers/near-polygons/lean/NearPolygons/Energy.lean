import NearPolygons.Slice

/-!
# Products of differences of eigenvalues, against the clusters
-/

open Finset Polynomial Matrix

namespace NearPolygons

/-- If the product of `|θ u - θ v|` over a set of pairs is at least one, then not too many of these
pairs lie in one cluster. -/
theorem pair_energy {k : ℕ} (hk : 2 ≤ k) (D : ℝ) (hD : 0 < D) {V : Type*} [Fintype V] [DecidableEq V]
    {f K z : ℕ} {E : Matrix V V ℤ} {s : ℝ} {θ μ : V → ℝ} {T : Finset V} {cl : V → Fin (k - 1)}
    (hz : 2 ≤ z) (S : Spec k f K z E s θ μ T) (hcl : Clu k z D θ T cl) (Q : Finset (V × V))
    (hQ : ∀ p ∈ Q, θ p.1 ≠ θ p.2) (h1 : 1 ≤ ∏ p ∈ Q, |θ p.1 - θ p.2|) :
    ((k : ℝ) - 1) * (Q.filter fun p => p.1 ∉ T ∧ p.2 ∉ T ∧ cl p.1 = cl p.2).card
      ≤ Q.card + 4 * Fintype.card V
        + Real.log (4 + 2 * D) * (Fintype.card V : ℝ) ^ 2 / Real.log √z := by
  classical
  have hz' : (1 : ℝ) < z := by exact_mod_cast hz
  set r := √(z : ℝ) with hr
  have hr1 : 1 < r := by rw [hr, Real.lt_sqrt (by norm_num)]; simpa using hz'
  have hr0 : 0 < r := by linarith
  have hr2 : r ^ 2 = z := Real.sq_sqrt (by positivity)
  have hℓ : 0 < Real.log r := Real.log_pos hr1
  set C0 := Real.log (4 + 2 * D) with hC0
  have hC0' : 0 ≤ C0 := Real.log_nonneg (by linarith)
  set X := Q.filter fun p => p.1 ∉ T ∧ p.2 ∉ T ∧ cl p.1 = cl p.2
  set Y := Q.filter fun p => p.1 ∈ T ∨ p.2 ∈ T
  have hlog : ∀ p ∈ Q, Real.log |θ p.1 - θ p.2| ≤ C0 + Real.log r *
      (1 - (k - 1) * (if p.1 ∉ T ∧ p.2 ∉ T ∧ cl p.1 = cl p.2 then 1 else 0)
        + (if p.1 ∈ T ∨ p.2 ∈ T then 1 else 0)) := by
    intro p hp
    have hpos : 0 < |θ p.1 - θ p.2| := abs_pos.2 (sub_ne_zero.2 (hQ p hp))
    by_cases hT : p.1 ∈ T ∨ p.2 ∈ T
    · have hn : ¬ (p.1 ∉ T ∧ p.2 ∉ T ∧ cl p.1 = cl p.2) := by tauto
      rw [ite_eq_right hn, ite_eq_left hT]
      have : |θ p.1 - θ p.2| ≤ (4 + 2 * D) * r ^ 2 := by
        have a := S.hθ p.1
        have b := S.hθ p.2
        refine (abs_sub _ _).trans ?_
        rw [hr2]; nlinarith
      calc _ ≤ Real.log ((4 + 2 * D) * r ^ 2) := Real.log_le_log hpos this
        _ = _ := by rw [Real.log_mul (by positivity) (by positivity), Real.log_pow]; push_cast; ring
    · push Not at hT
      have a := hcl p.1 hT.1
      have b := hcl p.2 hT.2
      by_cases hc : cl p.1 = cl p.2
      · rw [ite_eq_left ⟨hT.1, hT.2, hc⟩, ite_eq_right (by tauto)]
        rw [hc] at a
        have : |θ p.1 - θ p.2| ≤ (4 + 2 * D) / r ^ (k - 2) := by
          have t := abs_sub (θ p.1 - r * c k (cl p.2)) (θ p.2 - r * c k (cl p.2))
          rw [sub_sub_sub_cancel_right] at t
          calc _ ≤ D / r ^ (k - 2) + D / r ^ (k - 2) := by linarith
            _ = (2 * D) / r ^ (k - 2) := by ring
            _ ≤ _ := by gcongr; linarith
        calc _ ≤ Real.log ((4 + 2 * D) / r ^ (k - 2)) := Real.log_le_log hpos this
          _ = _ := by
            rw [Real.log_div (by positivity) (by positivity), Real.log_pow, Nat.cast_sub hk]
            push_cast; ring
      · rw [ite_eq_right (by tauto), ite_eq_right (by tauto)]
        have : |θ p.1 - θ p.2| ≤ (4 + 2 * D) * r := by
          have hDr : D / r ^ (k - 2) ≤ D := div_le_self hD.le (one_le_pow₀ hr1.le)
          have t1 : |θ p.1| ≤ D + r * 2 := by
            have := abs_add_le (θ p.1 - r * c k (cl p.1)) (r * c k (cl p.1))
            rw [sub_add_cancel, abs_mul, abs_of_pos hr0] at this
            have := mul_le_mul_of_nonneg_left (abs_c_le (cl p.1)) hr0.le
            linarith
          have t2 : |θ p.2| ≤ D + r * 2 := by
            have := abs_add_le (θ p.2 - r * c k (cl p.2)) (r * c k (cl p.2))
            rw [sub_add_cancel, abs_mul, abs_of_pos hr0] at this
            have := mul_le_mul_of_nonneg_left (abs_c_le (cl p.2)) hr0.le
            linarith
          refine (abs_sub _ _).trans ?_
          nlinarith
        calc _ ≤ Real.log ((4 + 2 * D) * r) := Real.log_le_log hpos this
          _ = _ := by rw [Real.log_mul (by positivity) (by positivity)]; ring
  have h2 : 0 ≤ ∑ p ∈ Q, Real.log |θ p.1 - θ p.2| := by
    rw [← Real.log_prod (fun p hp => (abs_pos.2 (sub_ne_zero.2 (hQ p hp))).ne')]
    exact Real.log_nonneg h1
  have h3 := h2.trans (sum_le_sum hlog)
  rw [sum_add_distrib, ← mul_sum, sum_add_distrib, sum_sub_distrib, ← mul_sum] at h3
  simp only [sum_boole, sum_const, nsmul_eq_mul, mul_one] at h3
  have hYc : (Y.card : ℝ) ≤ 4 * Fintype.card V := by
    have h5 : Y ⊆ (T ×ˢ univ) ∪ (univ ×ˢ T) := by
      intro p hp
      have := (mem_filter.1 hp).2
      simp only [mem_union, mem_product, mem_univ, and_true, true_and]; exact this
    have h6 := (card_le_card h5).trans (card_union_le _ _)
    rw [card_product, card_product, S.cardT, card_univ] at h6
    have : Y.card ≤ 4 * Fintype.card V := by omega
    exact_mod_cast this
  have hQc : (Q.card : ℝ) ≤ (Fintype.card V : ℝ) ^ 2 := by
    have := card_le_univ Q
    rw [Fintype.card_prod] at this
    rw [pow_two]; exact_mod_cast this
  have h4 : ((k : ℝ) - 1) * X.card ≤ Q.card + Y.card + C0 * (Fintype.card V : ℝ) ^ 2 / Real.log r := by
    have h5 : 0 ≤ C0 * (Fintype.card V : ℝ) ^ 2 + Real.log r * (Q.card - (k - 1) * X.card + Y.card) := by
      have : (Q.card : ℝ) * C0 ≤ C0 * (Fintype.card V : ℝ) ^ 2 := by rw [mul_comm]; gcongr
      linarith
    have h6 : 0 ≤ (C0 * (Fintype.card V : ℝ) ^ 2 + Real.log r * (Q.card - (k - 1) * X.card + Y.card))
        / Real.log r := by positivity
    rw [add_div, mul_div_cancel_left₀ _ hℓ.ne'] at h6
    linarith
  linarith

end NearPolygons

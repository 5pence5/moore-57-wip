import NearPolygons.Conj

/-!
# The matrix theorem

For `k ≥ 4` and bounded error, for large `z` some row of `E` is a multiple of a unit row.
-/

open Finset Polynomial Matrix

namespace NearPolygons

/-- Few eigenvalues of `E` are close to, but not equal to, a root of a given integer polynomial. -/
lemma mass_near (h : ℤ[X]) (f : ℕ) (η : ℝ) (hη : 0 < η) : ∃ δ > 0, ∀ {V : Type*} [Fintype V] [DecidableEq V]
    {k K z : ℕ} {E : Matrix V V ℤ} {s : ℝ} {θ μ : V → ℝ} {T : Finset V}, Spec k f K z E s θ μ T →
    ((univ.filter fun v => aeval (μ v) h ≠ 0 ∧ |aeval (μ v) h| < δ).card : ℝ) ≤ η * Fintype.card V := by
  set B := rc (h.map (Int.castRingHom ℝ)) f + 1 with hB
  have hB1 : 1 ≤ B := by have := rc_nonneg (h.map (Int.castRingHom ℝ)) f; linarith
  have hlB : 0 ≤ Real.log B := Real.log_nonneg hB1
  refine ⟨Real.exp (-((Real.log B + 1) / η)), Real.exp_pos _, ?_⟩
  intro V _ _ k K z E s θ μ T S
  set δ := Real.exp (-((Real.log B + 1) / η))
  set a := univ.filter fun v => aeval (μ v) h ≠ 0 ∧ |aeval (μ v) h| < δ
  have hpos : ∀ v, 0 < (if aeval (μ v) h = 0 then 1 else |aeval (μ v) h|) := by
    intro v; split_ifs with h0
    · exact one_pos
    · exact abs_pos.2 h0
  have h1 : 0 ≤ ∑ v, Real.log (if aeval (μ v) h = 0 then 1 else |aeval (μ v) h|) := by
    rw [← Real.log_prod (fun v _ => (hpos v).ne')]
    exact Real.log_nonneg (S.prodE h)
  have h2 : ∀ v ∈ univ, Real.log (if aeval (μ v) h = 0 then 1 else |aeval (μ v) h|)
      ≤ Real.log B - (Real.log B + 1) / η * (if aeval (μ v) h ≠ 0 ∧ |aeval (μ v) h| < δ then 1 else 0) := by
    intro v _
    have hb : (if aeval (μ v) h = 0 then 1 else |aeval (μ v) h|) ≤ B := by
      split_ifs
      · exact hB1
      · have := eval_le_rc (h.map (Int.castRingHom ℝ)) (S.hμf v)
        rw [eval_map_cast] at this; linarith
    by_cases hv : aeval (μ v) h ≠ 0 ∧ |aeval (μ v) h| < δ
    · rw [ite_eq_left hv, ite_eq_right hv.1]
      have : Real.log |aeval (μ v) h| ≤ Real.log δ := Real.log_le_log (abs_pos.2 hv.1) hv.2.le
      rw [Real.log_exp] at this
      linarith
    · rw [ite_eq_right hv]
      have := Real.log_le_log (hpos v) hb
      linarith
  have h3 := h1.trans (sum_le_sum h2)
  rw [sum_sub_distrib, ← mul_sum, sum_boole, sum_const, nsmul_eq_mul, card_univ] at h3
  have h4 : (Real.log B + 1) / η * a.card ≤ Fintype.card V * (Real.log B + 1) := by
    have : (0 : ℝ) ≤ Fintype.card V := by positivity
    linarith
  rw [div_mul_eq_mul_div, div_le_iff₀ hη] at h4
  have h5 : 0 < Real.log B + 1 := by linarith
  have h6 : (Real.log B + 1) * a.card ≤ (Real.log B + 1) * (η * Fintype.card V) := by linarith
  exact le_of_mul_le_mul_left h6 h5

/-- Each single eigenvalue of `E` sees the common distribution of clusters. -/
theorem slice_at {k : ℕ} (hk : 3 ≤ k) (f K : ℕ) (hf : 1 ≤ f) (D : ℝ) (hD : 0 < D) (h : ℤ[X]) (h0 : h ≠ 0)
    (ρ : ℝ) (hρ : aeval ρ h = 0) (hρf : |ρ| ≤ f) (ε : ℝ) (hε : 0 < ε) :
    ∃ Z ≥ 2, ∀ {V : Type*} [Fintype V] [DecidableEq V]
    {z : ℕ} {E : Matrix V V ℤ} {s : ℝ} {θ μ : V → ℝ} {T : Finset V} {cl : V → Fin (k - 1)}, Z ≤ z →
    Spec k f K z E s θ μ T → Clu k z D θ T cl → ∀ j,
    |(((univ \ T).filter fun v => μ v = ρ ∧ cl v = j).card : ℝ)
      - w k j * ((univ \ T).filter fun v => μ v = ρ).card| ≤ ε * Fintype.card V := by
  obtain ⟨δ, hδ, hnear⟩ := mass_near h f (ε / 5) (by positivity)
  -- a neighbourhood of `ρ` in which `h` is small and has no other root
  obtain ⟨δ', hδ', hloc⟩ : ∃ δ' > 0, ∀ x : ℝ, |x - ρ| < δ' → x ≠ ρ → aeval x h ≠ 0 ∧ |aeval x h| < δ := by
    have hc : Continuous fun x : ℝ => aeval x h := by
      have : (fun x : ℝ => aeval x h) = fun x => (h.map (Int.castRingHom ℝ)).eval x := by
        ext x; rw [eval_map_cast]
      rw [this]; exact Polynomial.continuous _
    obtain ⟨d1, hd1, h1⟩ := Metric.continuous_iff.1 hc ρ δ hδ
    have hne : h.map (Int.castRingHom ℝ) ≠ 0 :=
      (Polynomial.map_ne_zero_iff (RingHom.injective_int _)).2 h0
    have hfin : ({x : ℝ | (h.map (Int.castRingHom ℝ)).IsRoot x} \ {ρ}).Finite :=
      (Polynomial.finite_setOf_isRoot hne).diff
    have hop := hfin.isClosed.isOpen_compl
    obtain ⟨d2, hd2, h2⟩ := Metric.isOpen_iff.1 hop ρ (by simp)
    refine ⟨min d1 d2, lt_min hd1 hd2, fun x hx hxr => ⟨fun hx0 => ?_, ?_⟩⟩
    · have := h2 (show x ∈ Metric.ball ρ d2 from by
        rw [Metric.mem_ball, Real.dist_eq]; exact hx.trans_le (min_le_right _ _))
      exact this ⟨by rw [Set.mem_setOf_eq, IsRoot.def, eval_map_cast]; exact hx0, hxr⟩
    · have := h1 x (by rw [Real.dist_eq]; exact hx.trans_le (min_le_left _ _))
      rw [Real.dist_eq, hρ, sub_zero] at this
      exact this
  have hf0 : (0 : ℝ) < f := by exact_mod_cast hf
  set d := min δ' f with hd
  have hd0 : 0 < d := lt_min hδ' hf0
  set b := 1 - d ^ 2 / (4 * f ^ 2) with hb
  have hdf : d ^ 2 ≤ f ^ 2 := pow_le_pow_left₀ hd0.le (min_le_right _ _) 2
  have hb0 : 0 ≤ b := by
    rw [hb, sub_nonneg, div_le_one (by positivity)]; nlinarith
  have hb1 : b < 1 := by rw [hb]; linarith [show 0 < d ^ 2 / (4 * (f : ℝ) ^ 2) by positivity]
  obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one (show 0 < ε / 5 by positivity) hb1
  let q : ℝ[X] := (1 - C (1 / (4 * (f : ℝ) ^ 2)) * (X - C ρ) ^ 2) ^ N
  have hq : ∀ x, q.eval x = (1 - (x - ρ) ^ 2 / (4 * f ^ 2)) ^ N := by
    intro x; simp only [q, eval_pow, eval_sub, eval_one, eval_mul, eval_C, eval_X]; ring
  have hqb : ∀ x : ℝ, |x| ≤ f → 0 ≤ 1 - (x - ρ) ^ 2 / (4 * f ^ 2) ∧ 1 - (x - ρ) ^ 2 / (4 * f ^ 2) ≤ 1 := by
    intro x hx
    have h1 : |x - ρ| ≤ 2 * f := (abs_sub _ _).trans (by linarith)
    have h2 : (x - ρ) ^ 2 ≤ (2 * f) ^ 2 := by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) h1 2
    constructor
    · rw [sub_nonneg, div_le_one (by positivity)]; linarith
    · have : 0 ≤ (x - ρ) ^ 2 / (4 * (f : ℝ) ^ 2) := by positivity
      linarith
  obtain ⟨C', hC', hsl⟩ := slice (k := k) hk f K D hD q
  obtain ⟨Z, hZ2, hZ⟩ := small C' (ε / 5) (by positivity)
  refine ⟨Z, hZ2, ?_⟩
  intro V _ _ z E s θ μ T cl hz S hcl j
  have h1 := hsl (by omega) S hcl j
  have h2 : C' * Fintype.card V / √z ≤ ε / 5 * Fintype.card V := by
    rw [mul_div_right_comm]
    exact mul_le_mul_of_nonneg_right (hZ z hz).1 (by positivity)
  have herr : ∀ Bs : Finset V, |∑ v ∈ Bs, q.eval (μ v) - ((Bs.filter fun v => μ v = ρ).card : ℝ)|
      ≤ 2 * (ε / 5) * Fintype.card V := by
    intro Bs
    have e1 : ∑ v ∈ Bs, q.eval (μ v) - ((Bs.filter fun v => μ v = ρ).card : ℝ)
        = ∑ v ∈ Bs, (q.eval (μ v) - if μ v = ρ then 1 else 0) := by
      rw [sum_sub_distrib, sum_boole]
    rw [e1]
    have e2 : ∀ v, |q.eval (μ v) - if μ v = ρ then 1 else 0|
        ≤ ε / 5 + if aeval (μ v) h ≠ 0 ∧ |aeval (μ v) h| < δ then 1 else 0 := by
      intro v
      by_cases hv : μ v = ρ
      · rw [ite_eq_left hv, hq, hv]
        simp only [sub_self, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_div, sub_zero,
          one_pow, abs_zero]
        positivity
      · rw [ite_eq_right hv, hq, sub_zero]
        obtain ⟨b1, b2⟩ := hqb (μ v) (S.hμf v)
        rw [abs_of_nonneg (pow_nonneg b1 _)]
        by_cases hn : |μ v - ρ| < δ'
        · rw [ite_eq_left (hloc _ hn hv)]
          have := pow_le_one₀ (n := N) b1 b2
          linarith
        · have h3 : 1 - (μ v - ρ) ^ 2 / (4 * f ^ 2) ≤ b := by
            rw [hb]
            have : d ^ 2 ≤ (μ v - ρ) ^ 2 := by
              rw [← sq_abs (μ v - ρ)]
              exact pow_le_pow_left₀ hd0.le ((min_le_left _ _).trans (not_lt.1 hn)) 2
            gcongr
          have h4 := pow_le_pow_left₀ b1 h3 N
          have h5 : (0 : ℝ) ≤ if aeval (μ v) h ≠ 0 ∧ |aeval (μ v) h| < δ then 1 else 0 := by
            split_ifs <;> norm_num
          linarith
    calc _ ≤ ∑ v ∈ Bs, (ε / 5 + if aeval (μ v) h ≠ 0 ∧ |aeval (μ v) h| < δ then 1 else 0) :=
          (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun v _ => e2 v)
      _ ≤ ∑ v, (ε / 5 + if aeval (μ v) h ≠ 0 ∧ |aeval (μ v) h| < δ then 1 else 0) :=
          sum_le_sum_of_subset_of_nonneg (subset_univ _) fun v _ _ => by positivity
      _ = ε / 5 * Fintype.card V
          + ((univ.filter fun v => aeval (μ v) h ≠ 0 ∧ |aeval (μ v) h| < δ).card : ℝ) := by
          rw [sum_add_distrib, sum_boole, sum_const, nsmul_eq_mul, card_univ]; ring
      _ ≤ _ := by have := hnear S; linarith
  have a1 := herr ((univ \ T).filter fun v => cl v = j)
  have a2 := herr (univ \ T)
  rw [filter_filter] at a1
  have e3 : ((univ \ T).filter fun v => cl v = j ∧ μ v = ρ) = (univ \ T).filter fun v => μ v = ρ ∧ cl v = j := by
    ext v; simp only [mem_filter]; tauto
  rw [e3] at a1
  have w0 := (w_pos j).le
  have w1 := w_le_one (k := k) (by omega) j
  rw [abs_le] at a1 a2 h1 ⊢
  set n : ℝ := (Fintype.card V : ℝ)
  have hn : 0 ≤ n := by positivity
  set x := ∑ v ∈ univ \ T, q.eval (μ v)
  set y : ℝ := (((univ \ T).filter fun v => μ v = ρ).card : ℝ)
  have p1 : w k j * (x - y) ≤ 2 * (ε / 5) * n :=
    (mul_le_mul_of_nonneg_left a2.2 w0).trans (mul_le_of_le_one_left (by positivity) w1)
  have p2 : w k j * (y - x) ≤ 2 * (ε / 5) * n :=
    (mul_le_mul_of_nonneg_left (by linarith [a2.1] : y - x ≤ 2 * (ε / 5) * n) w0).trans
      (mul_le_of_le_one_left (by positivity) w1)
  constructor <;> linarith [a1.1, a1.2, h1.1, h1.2]

end NearPolygons

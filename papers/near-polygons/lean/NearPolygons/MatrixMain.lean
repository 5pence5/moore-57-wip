import NearPolygons.Integral

open Finset Polynomial Matrix

namespace NearPolygons

set_option maxHeartbeats 1000000 in
/-- If a whole number is an eigenvalue of `E` with positive frequency, it is nearly the only one. -/
theorem few_others {k : ℕ} (hk : 4 ≤ k) (f K : ℕ) (hf : 1 ≤ f) (D : ℝ) (hD : 0 < D) (c₁ : ℝ) (hc₁ : 0 < c₁)
    (m : ℤ) (ε : ℝ) (hε : 0 < ε) :
    ∃ Z ≥ 2, ∀ {V : Type*} [Fintype V] [DecidableEq V]
    {z : ℕ} {E : Matrix V V ℤ} {s : ℝ} {θ μ : V → ℝ} {T : Finset V} {cl : V → Fin (k - 1)}, Z ≤ z →
    Spec k f K z E s θ μ T → Clu k z D θ T cl →
    c₁ * Fintype.card V ≤ ((univ.filter fun v => μ v = m).card : ℝ) →
    ((univ.filter fun v => μ v ≠ m).card : ℝ) ≤ ε * Fintype.card V := by
  classical
  by_cases hmf : |(m : ℝ)| ≤ f
  swap
  · refine ⟨2, le_rfl, ?_⟩
    intro V _ _ z E s θ μ T cl hz S hcl hcard
    exfalso
    have hz0 : (0 : ℝ) < z := by exact_mod_cast (by omega : 0 < z)
    have hn := S.card_z (by omega) (by omega)
    have : 0 < ((univ.filter fun v => μ v = m).card : ℝ) :=
      lt_of_lt_of_le (mul_pos hc₁ (by linarith)) hcard
    obtain ⟨v, hv⟩ := card_pos.1 (by exact_mod_cast this)
    have hv := (mem_filter.1 hv).2
    exact hmf (hv ▸ S.hμf v)
  have hen := energy_pos hk
  set δ := ((k : ℝ) - 1) * ∑ j, w k j ^ 2 - 1 with hδ
  have hδ0 : 0 < δ := by linarith
  have hk1 : (0 : ℝ) < k - 1 := by
    have : (4 : ℝ) ≤ k := by exact_mod_cast hk
    linarith
  set Q0 := 3 * ((k : ℝ) - 1) + 2 with hQ0
  have hQ00 : 0 < Q0 := by positivity
  set e := min (ε * δ * c₁ / (4 * Q0)) (min (c₁ / 2) (ε / 2)) with he
  have he0 : 0 < e := by
    refine lt_min (by positivity) (lt_min (by positivity) (by positivity))
  have he1 : Q0 * e ≤ ε * δ * c₁ / 4 := by
    calc Q0 * e ≤ Q0 * (ε * δ * c₁ / (4 * Q0)) := by gcongr; exact min_le_left _ _
      _ = _ := by field_simp
  have he2 : e ≤ c₁ / 2 := (min_le_right _ _).trans (min_le_left _ _)
  have he3 : e ≤ ε / 2 := (min_le_right _ _).trans (min_le_right _ _)
  obtain ⟨C₁, hC₁, hsl⟩ := slice (k := k) (by omega) f K D hD 1
  obtain ⟨Z₁, hZ12, hZ₁⟩ := slice_at (k := k) (by omega) f K hf D hD (X - C m) (X_sub_C_ne_zero m) m
    (by simp) hmf e he0
  obtain ⟨Z₂, -, hZ₂⟩ := small C₁ e he0
  obtain ⟨Z₃, -, hZ₃⟩ := small (Real.log (4 + 2 * D)) e he0
  obtain ⟨Z₄, -, hZ₄⟩ := small 6 e he0
  refine ⟨max Z₁ (max Z₂ (max Z₃ Z₄)), hZ12.trans (le_max_left _ _), ?_⟩
  intro V _ _ z E s θ μ T cl hz S hcl hcard
  have hz1 : Z₁ ≤ z := (le_max_left _ _).trans hz
  have hz2 : Z₂ ≤ z := ((le_max_left _ _).trans (le_max_right _ _)).trans hz
  have hz3 : Z₃ ≤ z := ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))).trans hz
  have hz4 : Z₄ ≤ z := ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))).trans hz
  have hz22 : 2 ≤ z := hZ12.trans hz1
  have hz0 : (0 : ℝ) < z := by exact_mod_cast (by omega : 0 < z)
  have hnz := S.card_z (by omega) (by omega)
  set n : ℝ := (Fintype.card V : ℝ) with hn
  have hn0 : 0 < n := by linarith
  have h6n : 6 ≤ e * n := by
    have b := (hZ₄ z hz4).2.2
    rw [div_le_iff₀ hz0] at b
    exact b.trans (by gcongr)
  obtain ⟨σ, hσ, hσ2⟩ := S.sign
  have hσ2' : (σ : ℝ) * σ = 1 := by exact_mod_cast hσ2
  let H : ℤ[X] := W (C (z : ℤ)) X k + C (σ * m)
  have hH : ∀ v, v ∉ T → (aeval (θ v) H = 0 ↔ μ v = m) := by
    intro v hv
    have h1 : aeval (θ v) H = W (z : ℝ) (θ v) k + σ * m := by
      have := map_W (aeval (θ v) : ℤ[X] →ₐ[ℤ] ℝ).toRingHom (C (z : ℤ)) X k
      simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, aeval_C, aeval_X] at this
      simp only [H]
      rw [map_add, this, aeval_C]; simp
    rw [h1, S.hμ v hv, hσ]
    constructor
    · intro h; linear_combination -(σ : ℝ) * h + m * hσ2'
    · intro h; linear_combination -(σ : ℝ) * h - W (z : ℝ) (θ v) k * hσ2'
  set P := univ.filter fun v => aeval (θ v) H = 0 with hP
  set Q := univ.filter fun v => aeval (θ v) H ≠ 0 with hQ
  have hPT : P \ T = (univ \ T).filter fun v => μ v = m := by
    ext v
    simp only [hP, Finset.mem_sdiff, mem_filter, mem_univ, true_and]
    constructor
    · rintro ⟨a, b⟩; exact ⟨b, (hH v b).1 a⟩
    · rintro ⟨b, a⟩; exact ⟨(hH v b).2 a, b⟩
  have hQT : Q \ T = (univ \ T).filter fun v => μ v ≠ m := by
    ext v
    simp only [hQ, Finset.mem_sdiff, mem_filter, mem_univ, true_and]
    constructor
    · rintro ⟨a, b⟩; exact ⟨b, fun h => a ((hH v b).2 h)⟩
    · rintro ⟨b, a⟩; exact ⟨fun h => a ((hH v b).1 h), b⟩
  set p : ℝ := ((P \ T).card : ℝ) with hp
  set q : ℝ := ((Q \ T).card : ℝ) with hq
  have hpq : p + q = n - 2 := by
    have h1 : ((univ \ T).card : ℝ) = n - 2 := by
      rw [cast_card_sdiff (subset_univ T), S.cardT, card_univ]; push_cast; rfl
    rw [← h1, hp, hq, hPT, hQT]
    exact_mod_cast card_filter_add_card_filter_not (s := univ \ T) (fun v => μ v = m)
  have hp0 : 0 ≤ p := by positivity
  have hq0 : 0 ≤ q := by positivity
  let Pj : Fin (k - 1) → ℝ := fun j => (((P \ T).filter fun v => cl v = j).card : ℝ)
  let Qj : Fin (k - 1) → ℝ := fun j => (((Q \ T).filter fun v => cl v = j).card : ℝ)
  have hPj : ∀ j, w k j * p - e * n ≤ Pj j ∧ Pj j ≤ w k j * p + e * n := by
    intro j
    have := hZ₁ hz1 S hcl j
    rw [abs_le] at this
    have h1 : Pj j = (((univ \ T).filter fun v => μ v = m ∧ cl v = j).card : ℝ) := by
      simp only [Pj]; rw [hPT, filter_filter]
    rw [h1, hp, hPT]
    constructor <;> linarith [this.1, this.2]
  have hQj : ∀ j, w k j * q - 2 * e * n ≤ Qj j := by
    intro j
    have h := hsl (by omega) S hcl j
    simp only [eval_one, sum_const, nsmul_eq_mul, mul_one] at h
    have h2 : C₁ * n / √z ≤ e * n := by
      rw [mul_div_right_comm]; exact mul_le_mul_of_nonneg_right (hZ₂ z hz2).1 hn0.le
    have h3 : (((univ \ T).filter fun v => cl v = j).card : ℝ) = Pj j + Qj j := by
      simp only [Pj, Qj]
      rw [hPT, hQT, filter_filter, filter_filter]
      have := card_filter_add_card_filter_not (s := (univ \ T).filter fun v => cl v = j) (fun v => μ v = m)
      rw [filter_filter, filter_filter] at this
      have a1 : ((univ \ T).filter fun v => cl v = j ∧ μ v = m) = (univ \ T).filter fun v => μ v = m ∧ cl v = j := by
        ext v; simp only [mem_filter]; tauto
      have a2 : ((univ \ T).filter fun v => cl v = j ∧ ¬ μ v = m) = (univ \ T).filter fun v => μ v ≠ m ∧ cl v = j := by
        ext v; simp only [mem_filter]; tauto
      rw [a1, a2] at this
      exact_mod_cast this.symm
    have h4 : ((univ \ T).card : ℝ) = p + q := by
      rw [hpq, cast_card_sdiff (subset_univ T), S.cardT, card_univ]; push_cast; rfl
    rw [h3, h4, abs_le] at h
    have := (hPj j).2
    linarith [h.1]
  have hprod : ∀ j, w k j ^ 2 * (p * q) - 3 * e * w k j * n ^ 2 ≤ Pj j * Qj j := by
    intro j
    have w0 := (w_pos j).le
    have a := (hPj j).1
    have b := hQj j
    have a0 : 0 ≤ Pj j := by positivity
    have b0 : 0 ≤ Qj j := by positivity
    have hpn : p ≤ n := by linarith
    have hqn : q ≤ n := by linarith
    have en : 0 ≤ e * n := by positivity
    have key : (w k j * p) * (w k j * q) - (e * n) * (w k j * q) - (2 * e * n) * (w k j * p) ≤ Pj j * Qj j := by
      have h1 : 0 ≤ w k j * p := by positivity
      have h2 : 0 ≤ w k j * q := by positivity
      rcases le_total (w k j * p) (e * n) with h | h
      · have : (w k j * p - e * n) * (w k j * q) ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (by linarith) h2
        have h5 : 0 ≤ (2 * e * n) * (w k j * p) := by positivity
        have h6 := mul_nonneg a0 b0
        nlinarith
      · rcases le_total (w k j * q) (2 * e * n) with h' | h'
        · have : (w k j * q - 2 * e * n) * (w k j * p) ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (by linarith) h1
          have h5 : 0 ≤ (e * n) * (w k j * q) := by positivity
          have h6 := mul_nonneg a0 b0
          nlinarith
        · have h7 := mul_le_mul a b (by linarith) a0
          have h8 : 0 ≤ (e * n) * (2 * e * n) := by positivity
          nlinarith
    have k1 : (e * n) * (w k j * q) ≤ (e * n) * (w k j * n) := by gcongr
    have k2 : (2 * e * n) * (w k j * p) ≤ (2 * e * n) * (w k j * n) := by gcongr
    have e1 : w k j ^ 2 * (p * q) = (w k j * p) * (w k j * q) := by ring
    have e2 : 3 * e * w k j * n ^ 2 = (e * n) * (w k j * n) + (2 * e * n) * (w k j * n) := by ring
    rw [e1, e2]; linarith
  have hsum : (∑ j, w k j ^ 2) * (p * q) - 3 * e * n ^ 2 ≤ ∑ j, Pj j * Qj j := by
    refine le_trans (le_of_eq ?_) (sum_le_sum fun j _ => hprod j)
    have : ∀ j, 3 * e * w k j * n ^ 2 = 3 * e * n ^ 2 * w k j := fun j => by ring
    simp_rw [this]
    rw [sum_sub_distrib, ← sum_mul, ← mul_sum, sum_w (by omega), mul_one]
  have hE := pair_energy (by omega) D hD hz22 S hcl (P ×ˢ Q) (by
    intro x hx
    obtain ⟨h1, h2⟩ := mem_product.1 hx
    intro h3
    exact (mem_filter.1 h2).2 (h3 ▸ (mem_filter.1 h1).2)) (prod_cross S H)
  rw [card_same, card_product] at hE
  push_cast at hE
  rw [← hn] at hE
  change ((k : ℝ) - 1) * ∑ j, Pj j * Qj j ≤ _ at hE
  have hlog : Real.log (4 + 2 * D) * n ^ 2 / Real.log √z ≤ e * n ^ 2 := by
    rw [mul_div_right_comm]; exact mul_le_mul_of_nonneg_right (hZ₃ z hz3).2.1 (by positivity)
  have hPc : (P.card : ℝ) ≤ p + 2 := by
    have := card_sdiff_le S (fun v => aeval (θ v) H = 0)
    have h1 : ((univ \ T).filter fun v => aeval (θ v) H = 0) = P \ T := by
      ext v; simp only [hP, Finset.mem_sdiff, mem_filter, mem_univ, true_and]; tauto
    rw [h1] at this; linarith
  have hQc : (Q.card : ℝ) ≤ q + 2 := by
    have := card_sdiff_le S (fun v => aeval (θ v) H ≠ 0)
    have h1 : ((univ \ T).filter fun v => aeval (θ v) H ≠ 0) = Q \ T := by
      ext v; simp only [hQ, Finset.mem_sdiff, mem_filter, mem_univ, true_and]; tauto
    rw [h1] at this; linarith
  have hPQ : (P.card : ℝ) * Q.card ≤ p * q + 2 * n := by
    calc _ ≤ (p + 2) * (q + 2) := by gcongr
      _ = p * q + 2 * (p + q) + 4 := by ring
      _ = _ := by rw [hpq]; ring
  have hmain : δ * (p * q) ≤ Q0 * e * n ^ 2 := by
    have h1 := mul_le_mul_of_nonneg_left hsum hk1.le
    have h2 : ((k : ℝ) - 1) * ((∑ j, w k j ^ 2) * (p * q) - 3 * e * n ^ 2)
        = (1 + δ) * (p * q) - 3 * (k - 1) * e * n ^ 2 := by rw [hδ]; ring
    have h3 : 6 * n ≤ e * n ^ 2 := by nlinarith
    rw [hQ0]; nlinarith
  have hp2 : c₁ / 2 * n ≤ p := by
    have := card_sdiff_le S (fun v => μ v = m)
    rw [← hPT] at this
    have : e * n ≤ c₁ / 2 * n := by gcongr
    linarith
  have hq2 : q ≤ ε / 2 * n := by
    have h1 : δ * (c₁ / 2 * n * q) ≤ ε * δ * c₁ / 4 * n ^ 2 := by
      calc _ ≤ δ * (p * q) := by gcongr
        _ ≤ Q0 * e * n ^ 2 := hmain
        _ ≤ _ := by gcongr
    have h2 : (δ * c₁ * n / 2) * q ≤ (δ * c₁ * n / 2) * (ε / 2 * n) := by linarith
    exact le_of_mul_le_mul_left h2 (by positivity)
  have h9 := card_sdiff_le S (fun v => μ v ≠ m)
  rw [← hQT] at h9
  have : e * n ≤ ε / 2 * n := by gcongr
  linarith

set_option maxHeartbeats 1000000 in
/-- **The matrix theorem.** -/
theorem matrix_main {k : ℕ} (hk : 4 ≤ k) (f K : ℕ) (hf : 1 ≤ f) :
    ∃ Z ≥ 2, ∀ {V : Type*} [Fintype V] [DecidableEq V] {z : ℕ} {A J E : Matrix V V ℤ} {s : ℤ}, Z ≤ z →
    NearData k f K z A J E s → ∃ (m : ℤ) (u : V), ∀ v, E u v = if u = v then m else 0 := by
  classical
  obtain ⟨D, hD, hex⟩ := exists_clu (k := k) (by omega) f
  obtain ⟨c₀, hc₀, Z₀, hZ₀2, hZ₀⟩ := atom hk f K D hD
  set c₁ := c₀ / 2 with hc₁
  have hc₁0 : 0 < c₁ := by positivity
  set d := ⌈1 / c₁⌉₊ with hd
  have hF := finite_conj d f
  set F := hF.toFinset with hFdef
  choose ZI hZI2 hZI using fun ρ => integral hk f K hf D hD c₁ hc₁0 ρ
  choose ZF hZF2 hZF using fun m => few_others hk f K hf D hD c₁ hc₁0 m (1 / (8 * (f : ℝ) ^ 2)) (by positivity)
  obtain ⟨Z₁, -, hZ₁⟩ := small 2 (min c₁ (c₀ / 2)) (lt_min hc₁0 (by positivity))
  refine ⟨max Z₀ (max Z₁ (max (F.sup ZI) ((Icc (-(f : ℤ)) f).sup ZF))), hZ₀2.trans (le_max_left _ _), ?_⟩
  intro V _ _ z A J E s hz DD
  have h0 : Z₀ ≤ z := (le_max_left _ _).trans hz
  have h1 : Z₁ ≤ z := ((le_max_left _ _).trans (le_max_right _ _)).trans hz
  have h2 : F.sup ZI ≤ z := ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))).trans hz
  have h3 : (Icc (-(f : ℤ)) f).sup ZF ≤ z :=
    ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))).trans hz
  have hz2 : 2 ≤ z := hZ₀2.trans h0
  have hz0 : (0 : ℝ) < z := by exact_mod_cast (by omega : 0 < z)
  have hne : Nonempty V := by
    refine Fintype.card_pos_iff.1 (lt_of_lt_of_le ?_ DD.card_ge)
    exact pow_pos (by omega) _
  obtain ⟨θ, μ, T, S⟩ := DD.spec
  obtain ⟨cl, hcl, hcc⟩ := hex (by omega) S
  have hnz := S.card_z (by omega) (by omega)
  have hn0 : (0 : ℝ) < Fintype.card V := by linarith
  have h2n : 2 ≤ c₁ * Fintype.card V := by
    have b := ((hZ₁ z h1).2.2).trans (min_le_left _ _)
    rw [div_le_iff₀ hz0] at b
    exact b.trans (by gcongr)
  obtain ⟨v, hv⟩ := hZ₀ h0 S hcl
  have h4 := card_sdiff_le S (fun u => θ u = θ v)
  have hsplit : c₀ * (Fintype.card V : ℝ) = c₁ * Fintype.card V + c₁ * Fintype.card V := by rw [hc₁]; ring
  have h5 : c₁ * Fintype.card V ≤ (((univ \ T).filter fun u => θ u = θ v).card : ℝ) := by linarith
  obtain ⟨v', hv'⟩ := card_pos.1 (by
    have : (0 : ℝ) < ((univ \ T).filter fun u => θ u = θ v).card := by linarith
    exact_mod_cast this)
  obtain ⟨hvT, hvv⟩ := mem_filter.1 hv'
  have hvT := (Finset.mem_sdiff.1 hvT).2
  have h6 : c₁ * Fintype.card V ≤ ((univ.filter fun u => μ u = μ v').card : ℝ) := by
    refine h5.trans ?_
    refine Nat.cast_le.2 (card_le_card fun u hu => ?_)
    obtain ⟨huT, huv⟩ := mem_filter.1 hu
    refine mem_filter.2 ⟨mem_univ _, ?_⟩
    rw [S.hμ u (Finset.mem_sdiff.1 huT).2, S.hμ v' hvT, huv, hvv]
  -- the frequent eigenvalue of `E` has bounded degree
  have hmem : μ v' ∈ F := by
    rw [hFdef, Set.Finite.mem_toFinset]
    obtain ⟨R, hR, hRe⟩ := S.pE
    have hint := S.int_E v'
    have hroot : aeval (μ v') R = 0 := by
      rw [← eval_map_cast, hRe, eval_prod]; exact prod_eq_zero (mem_univ v') (by simp)
    obtain ⟨g, hg⟩ := minpoly.isIntegrallyClosed_dvd hint hroot
    have hmon := minpoly.monic hint
    have hRne : R.map (Int.castRingHom ℝ) ≠ 0 := (hR.map _).ne_zero
    have hdvd : (minpoly ℤ (μ v')).map (Int.castRingHom ℝ) ∣ R.map (Int.castRingHom ℝ) := by
      rw [hg, Polynomial.map_mul]; exact dvd_mul_right _ _
    have hspl : ((minpoly ℤ (μ v')).map (Int.castRingHom ℝ)).Splits := by
      refine Splits.of_dvd ?_ hRne hdvd
      rw [hRe]; exact Splits.prod fun v _ => Splits.X_sub_C _
    have hrt : ∀ y ∈ ((minpoly ℤ (μ v')).map (Int.castRingHom ℝ)).roots, ∃ u, y = μ u := by
      intro y hy
      have h7 : (R.map (Int.castRingHom ℝ)).eval y = 0 := by
        obtain ⟨g', hg'⟩ := hdvd
        rw [hg', eval_mul, (isRoot_of_mem_roots hy).eq_zero, zero_mul]
      rw [hRe, eval_prod] at h7
      obtain ⟨u, -, hu⟩ := prod_eq_zero_iff.1 h7
      simp only [eval_sub, eval_X, eval_C] at hu
      exact ⟨u, sub_eq_zero.1 hu⟩
    refine ⟨hint, ?_, hspl, fun y hy => by obtain ⟨u, hu⟩ := hrt y hy; rw [hu]; exact S.hμf u⟩
    have hsep : ((minpoly ℤ (μ v')).map (Int.castRingHom ℝ)).Separable := by
      have h8 : minpoly ℚ (μ v') = (minpoly ℤ (μ v')).map (algebraMap ℤ ℚ) :=
        minpoly.isIntegrallyClosed_eq_field_fractions' ℚ hint
      have h9 := (minpoly.irreducible (hint.tower_top (A := ℚ))).separable.map (f := algebraMap ℚ ℝ)
      rw [h8, Polynomial.map_map] at h9
      rw [show Int.castRingHom ℝ = (algebraMap ℚ ℝ).comp (algebraMap ℤ ℚ) from RingHom.ext_int _ _]
      exact h9
    have hcard : ((minpoly ℤ (μ v')).map (Int.castRingHom ℝ)).roots.toFinset.card = (minpoly ℤ (μ v')).natDegree := by
      rw [Multiset.toFinset_card_of_nodup (nodup_roots hsep), ← hspl.natDegree_eq_card_roots, hmon.natDegree_map]
    have h10 : ∑ y ∈ ((minpoly ℤ (μ v')).map (Int.castRingHom ℝ)).roots.toFinset,
        (univ.filter fun u => μ u = y).card ≤ Fintype.card V := by
      rw [← card_biUnion]
      · exact card_le_univ _
      · intro a _ b _ hab
        rw [Function.onFun, disjoint_left]
        intro x hx hx'
        exact hab ((mem_filter.1 hx).2.symm.trans (mem_filter.1 hx').2)
    have h10' : ∀ y ∈ ((minpoly ℤ (μ v')).map (Int.castRingHom ℝ)).roots.toFinset,
        (univ.filter fun u => μ u = y).card = (univ.filter fun u => μ u = μ v').card := by
      intro y hy
      have := isRoot_of_mem_roots (Multiset.mem_toFinset.1 hy)
      rw [IsRoot.def, eval_map_cast] at this
      exact (card_conj R μ hRe hR v' this).symm
    rw [sum_congr rfl h10', sum_const, hcard, smul_eq_mul] at h10
    have h11 : ((minpoly ℤ (μ v')).natDegree : ℝ) * (c₁ * Fintype.card V) ≤ Fintype.card V := by
      refine le_trans ?_ (by exact_mod_cast h10 :
        ((minpoly ℤ (μ v')).natDegree : ℝ) * (univ.filter fun u => μ u = μ v').card ≤ Fintype.card V)
      gcongr
    have h12 : ((minpoly ℤ (μ v')).natDegree : ℝ) ≤ 1 / c₁ := by
      rw [le_div_iff₀ hc₁0]
      have : ((minpoly ℤ (μ v')).natDegree * c₁) * (Fintype.card V : ℝ) ≤ 1 * Fintype.card V := by linarith
      exact le_of_mul_le_mul_right this hn0
    exact_mod_cast h12.trans (Nat.le_ceil _)
  obtain ⟨m, hm⟩ := hZI (μ v') ((le_sup hmem).trans h2) S hcl hcc h6
  have hmf : m ∈ Icc (-(f : ℤ)) f := by
    have := S.hμf v'
    rw [hm, ← Int.cast_abs] at this
    have : |m| ≤ f := by exact_mod_cast this
    exact mem_Icc.2 (abs_le.1 this)
  have h7 := hZF m ((le_sup hmf).trans h3) S hcl (by rw [← hm]; exact h6)
  -- the sum of squares of the entries of `E - m`
  have h8 : ∑ u, ∑ v, ((E u v : ℝ) - if u = v then (m : ℝ) else 0) ^ 2 < Fintype.card V := by
    rw [S.sq m]
    have hmf' : |(m : ℝ)| ≤ f := hm ▸ S.hμf v'
    have h9 : ∀ v, (μ v - m) ^ 2 ≤ (4 * (f : ℝ) ^ 2) * (if μ v ≠ m then 1 else 0) := by
      intro v
      by_cases hvm : μ v = m
      · simp [hvm]
      · rw [ite_eq_left hvm, mul_one]
        have : |μ v - m| ≤ 2 * f := (abs_sub _ _).trans (by linarith [S.hμf v])
        rw [← sq_abs]
        calc |μ v - m| ^ 2 ≤ (2 * (f : ℝ)) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) this 2
          _ = _ := by ring
    calc _ ≤ ∑ v, (4 * (f : ℝ) ^ 2) * (if μ v ≠ m then 1 else 0) := sum_le_sum fun v _ => h9 v
      _ = 4 * (f : ℝ) ^ 2 * ((univ.filter fun v => μ v ≠ m).card : ℝ) := by rw [← mul_sum, sum_boole]
      _ ≤ 4 * (f : ℝ) ^ 2 * (1 / (8 * (f : ℝ) ^ 2) * Fintype.card V) := by gcongr
      _ = Fintype.card V / 2 := by
        have : (f : ℝ) ≠ 0 := by exact_mod_cast (by omega : f ≠ 0)
        field_simp; norm_num
      _ < _ := by linarith
  have h9 : ∃ u, ∑ v, ((E u v : ℝ) - if u = v then (m : ℝ) else 0) ^ 2 < 1 := by
    by_contra hcon
    push Not at hcon
    have := sum_le_sum fun u (_ : u ∈ (univ : Finset V)) => hcon u
    rw [sum_const, card_univ, nsmul_eq_mul, mul_one] at this
    linarith
  obtain ⟨u, hu⟩ := h9
  refine ⟨m, u, fun v => ?_⟩
  have h10 : ((E u v : ℝ) - if u = v then (m : ℝ) else 0) ^ 2 < 1 :=
    lt_of_le_of_lt (single_le_sum (f := fun v => ((E u v : ℝ) - if u = v then (m : ℝ) else 0) ^ 2)
      (fun _ _ => sq_nonneg _) (mem_univ v)) hu
  have h11 : ((E u v - if u = v then m else 0 : ℤ) : ℝ) ^ 2 < 1 := by
    refine lt_of_eq_of_lt ?_ h10
    push_cast; rfl
  have h12 : (E u v - if u = v then m else 0) ^ 2 < 1 := by exact_mod_cast h11
  have h13 : E u v - (if u = v then m else 0) = 0 := by
    have : (E u v - if u = v then m else 0) ^ 2 = 0 := le_antisymm (by omega) (sq_nonneg _)
    exact pow_eq_zero_iff two_ne_zero |>.1 this
  omega

end NearPolygons

import MatchingsDRG.Poly

/-!
# No numbers satisfy the three counting inequalities

`R + 1` is the size of a fibre, `n` the number of fibres, `c` the number of parts, `n + e` the size
of the cut, and `T` the number of edges from `c` chosen vertices, one in each part, to the cut.
-/

namespace MatchingsDRG.Numeric

/-- The lower bound for `T` from the sizes and inner degrees. -/
def lowT (R n c e : ℕ) : ℕ :=
  c * (n - 1) - min (R * n - e - c) ((R * n - e + c * e - c) / R)

def smallOK (R n c μ e : ℕ) : Bool :=
  (List.range (c + 1)).any fun j =>
    decide (μ * (c * (c - 1)) + (n + e) * (j * (j + 1)) < 2 * j * lowT R n c e)

/-- The conditions under which the small cases are checked. -/
def smallCond (R n c μ e : ℕ) : Bool :=
  decide (2 ≤ R) && decide (R + 2 ≤ n) && decide (R * μ + 2 ≤ n) &&
  (!decide (R = 2) || decide (2 * μ + 3 ≤ n)) && decide (4 ≤ c) && decide (e + 4 ≤ c) &&
  decide (c + e ≤ R * n) && (!decide (R = 2) || decide (c ≤ 7)) && (decide (R = 2) || decide (c ≤ 2 * R + 2)) &&
  !(decide (R = 3) && decide (n = 5) && decide (c = 6)) &&
  !(decide (R = 4) && decide (n = 6) && decide (c = 8))

lemma small_cases : ∀ R < 7, ∀ n < 18, ∀ c < 15, ∀ μ < 9, ∀ e < 11,
    (!smallCond R n c μ e || smallOK R n c μ e) = true := by
  decide +kernel

/-- The quadratic form of the test, when the first bound on `T` is used. -/
lemma quadA {R n c e μ T : ℤ} (hR : 2 ≤ R) (hn : R + 2 ≤ n) (hμ : R * μ + 2 ≤ n)
    (hc : R + 2 ≤ c) (he0 : 0 ≤ e) (e' : ℤ) (he : e ≤ e')
    (h1 : c * (n - 1) - (R * n - e - c) ≤ T)
    (hq : T * T ≤ (n + e) * (T + μ * (c * (c - 1)))) :
    R * (((c - R) * n + e') * ((c - R - 1) * n)) ≤ (n + e') * ((n - 2) * (c * (c - 1))) := by
  have hcc : 0 ≤ c * (c - 1) := by nlinarith
  set T1 := (c - R) * n + e with hT1
  have hT : T1 ≤ T := by rw [hT1]; linarith
  have hd : T1 - (n + e) = (c - R - 1) * n := by rw [hT1]; ring
  have hd0 : 0 ≤ (c - R - 1) * n := mul_nonneg (by linarith) (by linarith)
  have h2 : T1 * (T1 - (n + e)) ≤ (n + e) * (μ * (c * (c - 1))) := by nlinarith
  have h3 : R * (T1 * (T1 - (n + e))) ≤ (n + e) * ((n - 2) * (c * (c - 1))) := by
    have : R * μ * (c * (c - 1)) ≤ (n - 2) * (c * (c - 1)) :=
      mul_le_mul_of_nonneg_right (by linarith) hcc
    have h4 := mul_le_mul_of_nonneg_left this (by linarith : 0 ≤ n + e)
    nlinarith
  rw [hd, hT1] at h3
  have h5 : R * ((c - R - 1) * n) ≤ (n - 2) * (c * (c - 1)) := by
    have a1 : 4 * (R * (c - R - 1)) ≤ (c - 1) * (c - 1) := by nlinarith [sq_nonneg (c - 1 - 2 * R)]
    have a2 : n ≤ 2 * (n - 2) := by linarith
    have a3 : 0 ≤ R * (c - R - 1) := mul_nonneg (by linarith) (by linarith)
    have a4 : 4 * (R * (c - R - 1)) * n ≤ (c - 1) * (c - 1) * n :=
      mul_le_mul_of_nonneg_right a1 (by linarith)
    have a5 : (c - 1) * (c - 1) * n ≤ (c - 1) * (c - 1) * (2 * (n - 2)) :=
      mul_le_mul_of_nonneg_left a2 (by nlinarith)
    have a6 : (c - 1) * (c - 1) * (n - 2) ≤ c * (c - 1) * (n - 2) :=
      mul_le_mul_of_nonneg_right (by nlinarith) (by linarith)
    have a7 : 0 ≤ c * (c - 1) * (n - 2) := mul_nonneg hcc (by linarith)
    nlinarith
  have h6 := mul_nonneg (by linarith : 0 ≤ e' - e) (sub_nonneg.2 h5)
  nlinarith

/-- The quadratic form of the test, when the second bound on `T` is used. -/
lemma quadB {R n c e μ T : ℤ} (hR : 2 ≤ R) (hn : R + 2 ≤ n) (hμ : R * μ + 2 ≤ n)
    (hc : 4 ≤ c) (hc2 : c ≤ 2 * R + 3) (he0 : 0 ≤ e) (he : e + 4 ≤ c)
    (h1 : R * (c * (n - 1)) - (R * n - e + c * e - c) ≤ R * T)
    (hq : T * T ≤ (n + e) * (T + μ * (c * (c - 1)))) : polyB R n c ≤ 0 := by
  have hcc : 0 ≤ c * (c - 1) := by nlinarith
  have hU : polyU R n c ≤ R * T := by unfold polyU; nlinarith
  have hU0 : R * (n + c - 4) ≤ polyU R n c := by
    unfold polyU
    have : 0 ≤ R * (c - 2) * (n - R - 2) :=
      mul_nonneg (mul_nonneg (by linarith) (by linarith)) (by linarith)
    have h3 : 0 ≤ (c - 2) * (R * R - c + 4) :=
      mul_nonneg (by linarith) (by nlinarith [sq_nonneg (R - 1)])
    nlinarith
  have hs : 0 ≤ R * (n + c - 4) := mul_nonneg (by linarith) (by linarith)
  have h2 : polyU R n c * (polyU R n c - R * (n + c - 4)) ≤ R * T * (R * T - R * (n + c - 4)) := by
    nlinarith
  have hT0 : 0 ≤ T := by
    by_contra hneg; push Not at hneg
    have : R * T < 0 := mul_neg_of_pos_of_neg (by linarith) hneg
    linarith
  have hM : R * μ * (c * (c - 1)) ≤ (n - 2) * (c * (c - 1)) :=
    mul_le_mul_of_nonneg_right (by linarith) hcc
  have hM0 : 0 ≤ (n - 2) * (c * (c - 1)) := mul_nonneg (by linarith) hcc
  have h3 : R * (T * T) ≤ (n + e) * (R * T + (n - 2) * (c * (c - 1))) := by
    have := mul_le_mul_of_nonneg_left hq (by linarith : 0 ≤ R)
    have h4 := mul_le_mul_of_nonneg_left hM (by linarith : 0 ≤ n + e)
    nlinarith
  have h4 : R * (T * T) ≤ (n + c - 4) * (R * T + (n - 2) * (c * (c - 1))) := by
    have h5 : 0 ≤ R * T := mul_nonneg (by linarith) hT0
    have := mul_le_mul_of_nonneg_right (by linarith : n + e ≤ n + c - 4)
      (by linarith : 0 ≤ R * T + (n - 2) * (c * (c - 1)))
    linarith
  have h5 := mul_le_mul_of_nonneg_left h4 (by linarith : 0 ≤ R)
  unfold polyB
  nlinarith

lemma polyB_pos {R n c : ℕ} (hR : 2 ≤ R) (hn : R + 2 ≤ n) (hc : 4 ≤ c) (hc2 : R = 2 ∨ c ≤ 2 * R + 2)
    (h27 : R = 2 → c ≤ 7)
    (hbig : R < 7 → 18 ≤ n) : 0 < polyB R n c := by
  by_cases h16 : 16 ≤ c
  · obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le h16
    obtain ⟨q, hq⟩ := Nat.exists_eq_add_of_le (by omega : 16 + r ≤ 2 * R + 2)
    obtain ⟨p, rfl⟩ := Nat.exists_eq_add_of_le hn
    exact polyB_pos_big p q r _ _ _ (by push_cast; ring) (by push_cast; omega) (by push_cast; ring)
  push Not at h16
  by_cases h7 : 7 ≤ R
  · obtain ⟨p, rfl⟩ := Nat.exists_eq_add_of_le hn
    obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le h7
    push_cast
    interval_cases c
    exacts [polyB_pos_4 p r, polyB_pos_5 p r, polyB_pos_6 p r, polyB_pos_7 p r, polyB_pos_8 p r,
      polyB_pos_9 p r, polyB_pos_10 p r, polyB_pos_11 p r, polyB_pos_12 p r, polyB_pos_13 p r,
      polyB_pos_14 p r, polyB_pos_15 p r]
  push Not at h7
  have hbig := hbig h7
  have key : ∀ (N : ℕ), N ≤ n → ∀ {R' c' : ℤ}, (∀ p : ℕ, 0 < polyB R' (N + p) c') →
      0 < polyB R' n c' := by
    intro N hN R' c' H
    obtain ⟨p, hp⟩ := Nat.exists_eq_add_of_le hN
    have := H p
    rw [hp]; push_cast; exact this
  interval_cases R
  · have h3 : c ≤ 7 := by omega
    interval_cases c
    · exact_mod_cast key 2 (by omega) polyB_pos_2_4
    · exact_mod_cast key 11 (by omega) polyB_pos_2_5
    · exact_mod_cast key 15 (by omega) polyB_pos_2_6
    · exact_mod_cast key 18 (by omega) polyB_pos_2_7
  · have h3 : c ≤ 8 := by omega
    interval_cases c
    · exact_mod_cast key 2 (by omega) polyB_pos_3_4
    · exact_mod_cast key 4 (by omega) polyB_pos_3_5
    · exact_mod_cast key 6 (by omega) polyB_pos_3_6
    · exact_mod_cast key 8 (by omega) polyB_pos_3_7
    · exact_mod_cast key 9 (by omega) polyB_pos_3_8
  · have h3 : c ≤ 10 := by omega
    interval_cases c
    · exact_mod_cast key 2 (by omega) polyB_pos_4_4
    · exact_mod_cast key 3 (by omega) polyB_pos_4_5
    · exact_mod_cast key 4 (by omega) polyB_pos_4_6
    · exact_mod_cast key 6 (by omega) polyB_pos_4_7
    · exact_mod_cast key 7 (by omega) polyB_pos_4_8
    · exact_mod_cast key 8 (by omega) polyB_pos_4_9
    · exact_mod_cast key 9 (by omega) polyB_pos_4_10
  · have h3 : c ≤ 12 := by omega
    interval_cases c
    · exact_mod_cast key 2 (by omega) polyB_pos_5_4
    · exact_mod_cast key 3 (by omega) polyB_pos_5_5
    · exact_mod_cast key 4 (by omega) polyB_pos_5_6
    · exact_mod_cast key 5 (by omega) polyB_pos_5_7
    · exact_mod_cast key 5 (by omega) polyB_pos_5_8
    · exact_mod_cast key 6 (by omega) polyB_pos_5_9
    · exact_mod_cast key 7 (by omega) polyB_pos_5_10
    · exact_mod_cast key 7 (by omega) polyB_pos_5_11
    · exact_mod_cast key 8 (by omega) polyB_pos_5_12
  · have h3 : c ≤ 14 := by omega
    interval_cases c
    · exact_mod_cast key 2 (by omega) polyB_pos_6_4
    · exact_mod_cast key 2 (by omega) polyB_pos_6_5
    · exact_mod_cast key 3 (by omega) polyB_pos_6_6
    · exact_mod_cast key 4 (by omega) polyB_pos_6_7
    · exact_mod_cast key 5 (by omega) polyB_pos_6_8
    · exact_mod_cast key 5 (by omega) polyB_pos_6_9
    · exact_mod_cast key 6 (by omega) polyB_pos_6_10
    · exact_mod_cast key 6 (by omega) polyB_pos_6_11
    · exact_mod_cast key 7 (by omega) polyB_pos_6_12
    · exact_mod_cast key 7 (by omega) polyB_pos_6_13
    · exact_mod_cast key 8 (by omega) polyB_pos_6_14

lemma polyA_pos {R n c : ℕ} (hR : 2 ≤ R) (hc : 2 * R + 3 ≤ c) (h8 : 8 ≤ c)
    (hw : 2 * c ≤ R * n + 4) : 0 < polyA R n c := by
  by_cases h3 : 3 ≤ R
  · obtain ⟨r, hr⟩ := Nat.exists_eq_add_of_le h3
    obtain ⟨q, hq⟩ := Nat.exists_eq_add_of_le hc
    obtain ⟨p, hp⟩ := Nat.exists_eq_add_of_le hw
    refine polyA_pos_aux p q r R n c (by rw [hr]; push_cast; ring) (by rw [hq]; push_cast; ring) ?_
    zify at hp; linarith
  · obtain rfl : R = 2 := by omega
    obtain ⟨q, rfl⟩ := Nat.exists_eq_add_of_le h8
    obtain ⟨p, rfl⟩ := Nat.exists_eq_add_of_le (by omega : 6 + q ≤ n)
    have : polyA (2 : ℕ) (6 + q + p : ℕ) (8 + q : ℕ) =
        p ^ 2 * q ^ 2 + 7 * p ^ 2 * q + p * q ^ 3 + 11 * p * q ^ 2 + 24 * p * q + 4 * q ^ 2
          + 52 * q + (4 * (p - 3) ^ 2 + 124 : ℤ) := by
      unfold polyA; push_cast; ring
    rw [this]; positivity

lemma polyA2_pos {R n c : ℕ} (hR : 2 ≤ R) (hn : R + 2 ≤ n) (hc : R * n + 4 ≤ 2 * c) :
    0 < (R * (n - 1) * n * (c - R - 1) - ((R + 1) * n - c) * (n - 2) * (c - 1) : ℤ) := by
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le hR
  obtain ⟨p, rfl⟩ := Nat.exists_eq_add_of_le hn
  obtain ⟨t, ht⟩ := Nat.exists_eq_add_of_le hc
  have ht' : (t : ℤ) = 2 * c - ((2 + r) * (2 + r + 2 + p) + 4) := by zify at ht; linarith
  have : 4 * (((2 + r : ℕ) : ℤ) * ((2 + r + 2 + p : ℕ) - 1) * (2 + r + 2 + p : ℕ) * (c - (2 + r : ℕ) - 1)
      - (((2 + r : ℕ) + 1) * (2 + r + 2 + p : ℕ) - c) * ((2 + r + 2 + p : ℕ) - 2) * (c - 1)) = p^3*r^2 + 2*p^3*r + 3*p^2*r^3 + 14*p^2*r^2 + 2*p^2*r*t + 18*p^2*r + 2*p^2*t + 3*p*r^4 + 22*p*r^3 + 4*p*r^2*t + 56*p*r^2 + 18*p*r*t + 56*p*r + p*t^2 + 22*p*t + 16*p + r^5 + 10*r^4 + 2*r^3*t + 38*r^3 + 16*r^2*t + 72*r^2 + r*t^2 + 46*r*t + 80*r + 2*t^2 + 44*t + 48 := by
    rw [ht']; push_cast; ring
  have h2 : (0 : ℤ) < p^3*r^2 + 2*p^3*r + 3*p^2*r^3 + 14*p^2*r^2 + 2*p^2*r*t + 18*p^2*r + 2*p^2*t + 3*p*r^4 + 22*p*r^3 + 4*p*r^2*t + 56*p*r^2 + 18*p*r*t + 56*p*r + p*t^2 + 22*p*t + 16*p + r^5 + 10*r^4 + 2*r^3*t + 38*r^3 + 16*r^2*t + 72*r^2 + r*t^2 + 46*r*t + 80*r + 2*t^2 + 44*t + 48 := by positivity
  linarith

/-- **The counting test.** No numbers satisfy all the inequalities, apart from two small cases. -/
theorem counting {R n c e μ T : ℕ} (hR : 2 ≤ R) (hn : R + 2 ≤ n) (hμ : R * μ + 2 ≤ n)
    (hμ2 : R = 2 → 2 * μ + 3 ≤ n) (hc : 4 ≤ c) (he : e + 4 ≤ c) (hw : c + e ≤ R * n)
    (h1 : c * (n - 1) + e + c ≤ T + R * n)
    (h2 : R * (c * (n - 1)) + e + c ≤ R * T + R * n + c * e)
    (hq : T * T ≤ (n + e) * (T + μ * (c * (c - 1))))
    (hj : ∀ j : ℕ, 2 * j * T ≤ μ * (c * (c - 1)) + (n + e) * (j * (j + 1)))
    (hx : ¬ (R = 3 ∧ n = 5 ∧ c = 6)) (hy : ¬ (R = 4 ∧ n = 6 ∧ c = 8)) : False := by
  have hn1 : ((n - 1 : ℕ) : ℤ) = n - 1 := by push_cast [Nat.cast_sub (by omega : 1 ≤ n)]; ring
  have hc1 : ((c - 1 : ℕ) : ℤ) = c - 1 := by push_cast [Nat.cast_sub (by omega : 1 ≤ c)]; ring
  have hq' : (T * T : ℤ) ≤ (n + e) * (T + μ * (c * (c - 1))) := by rw [← hc1]; exact_mod_cast hq
  by_cases hA : 2 * R + 3 ≤ c ∧ 8 ≤ c
  · have h1' : (c * (n - 1) + e + c : ℤ) ≤ T + R * n := by rw [← hn1]; exact_mod_cast h1
    have key := fun e' he' => quadA (R := R) (n := n) (c := c) (e := e) (μ := μ) (T := T) (by omega)
      (by omega) (by exact_mod_cast hμ) (by omega) (by omega) e' he' (by linarith) hq'
    by_cases h2c : 2 * c ≤ R * n + 4
    · have h3 := polyA_pos (n := n) hR hA.1 hA.2 h2c
      have h4 := key (c - 4) (by omega)
      unfold polyA at h3
      nlinarith
    · have h3 := polyA2_pos (n := n) (c := c) hR hn (by omega)
      have h4 := key (R * n - c) (by zify at hw; linarith)
      have h5 : (0 : ℤ) < c := by omega
      have h6 := mul_pos h5 h3
      nlinarith
  have hc2 : R = 2 ∨ c ≤ 2 * R + 2 := by omega
  by_cases hs : R < 7 ∧ n < 18
  · have hμ9 : μ < 9 := by nlinarith
    have := small_cases R hs.1 n hs.2 c (by omega) μ hμ9 e (by omega)
    have hcond : smallCond R n c μ e = true := by
      simp only [smallCond, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', decide_eq_true_eq,
        decide_eq_false_iff_not, Bool.and_eq_false_iff]
      refine ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hR, hn⟩, hμ⟩, ?_⟩, hc⟩, he⟩, hw⟩, ?_⟩, hc2⟩, ?_⟩, ?_⟩ <;> omega
    rw [hcond] at this
    simp only [Bool.not_true, Bool.false_or, smallOK, List.any_eq_true, decide_eq_true_eq] at this
    obtain ⟨j, -, hj'⟩ := this
    have hlow : lowT R n c e ≤ T := by
      unfold lowT
      rcases min_choice (R * n - e - c) ((R * n - e + c * e - c) / R) with h | h <;> rw [h]
      · omega
      · rw [Nat.sub_le_iff_le_add, ← Nat.sub_le_iff_le_add', Nat.le_div_iff_mul_le (by omega)]
        have : (c * (n - 1) - T) * R = R * (c * (n - 1)) - R * T := by
          rw [Nat.sub_mul]; ring_nf
        rw [this]
        omega
    have := Nat.mul_le_mul_left (2 * j) hlow
    have := hj j
    omega
  · have := polyB_pos (R := R) (n := n) (c := c) hR hn hc hc2 (by omega) (by omega)
    have h2' : (R * (c * (n - 1)) + e + c : ℤ) ≤ R * T + R * n + c * e := by
      rw [← hn1]; exact_mod_cast h2
    have := quadB (R := R) (n := n) (c := c) (e := e) (μ := μ) (T := T) (by omega) (by omega)
      (by exact_mod_cast hμ) (by omega) (by omega) (by omega) (by omega) (by linarith) hq'
    omega

end MatchingsDRG.Numeric

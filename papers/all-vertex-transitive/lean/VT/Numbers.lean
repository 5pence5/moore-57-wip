import Mathlib

/-! # The choice of the numbers -/

namespace VT

set_option exponentiation.threshold 600
set_option maxRecDepth 20000

variable {y k : ℝ}

lemma big (hy : 1 ≤ y) (hk : 2 ^ 470 * y ^ 33 ≤ k) {a b : ℕ} (ha : a ≤ 470) (hb : b ≤ 33) : 2 ^ a * y ^ b ≤ k :=
  le_trans (mul_le_mul (pow_le_pow_right₀ (by norm_num) ha) (pow_le_pow_right₀ hy hb) (by positivity)
    (by positivity)) hk

/-- `n1` -/
lemma num_n1 (hy : 1 ≤ y) (hk : 2 ^ 470 * y ^ 33 ≤ k) {p : ℝ} (hp0 : 0 ≤ p) (hp : p ≤ 6 * y) :
    400 * y * √(8 * p) + 1 ≤ 1 / (2 ^ 24 * y ^ 2) / 2 ^ 16 * √(1 / (2 ^ 42 * y ^ 3) * (k / (2 ^ 24 * y))) := by
  have y0 : 0 < y := by linarith
  have h1 := big hy hk (a := 200) (b := 11) (by norm_num) (by norm_num)
  have h2 : √(8 * p) ≤ 7 * y := by
    rw [Real.sqrt_le_left (by positivity)]; nlinarith
  have h3 : 2 ^ 54 * y ^ 4 ≤ √(1 / (2 ^ 42 * y ^ 3) * (k / (2 ^ 24 * y))) := by
    refine Real.le_sqrt_of_sq_le ?_
    rw [one_div_mul_eq_div, div_div, le_div_iff₀ (by positivity)]
    have := big hy hk (a := 174) (b := 12) (by norm_num) (by norm_num)
    calc _ = 2 ^ 174 * y ^ 12 := by ring
      _ ≤ _ := this
  calc _ ≤ 400 * y * (7 * y) + 1 := by gcongr
    _ ≤ 2 ^ 14 * y ^ 2 := by nlinarith
    _ = 1 / (2 ^ 24 * y ^ 2) / 2 ^ 16 * (2 ^ 54 * y ^ 4) := by field_simp
    _ ≤ _ := by gcongr

/-- `n2` -/
lemma num_n2 (hy : 1 ≤ y) (hk : 2 ^ 470 * y ^ 33 ≤ k) {p : ℝ} (hp0 : 0 ≤ p) (hp : p ≤ 6 * y) :
    √(8 * p * (2 * (1 / (4 * y)) ^ 2 / (1 / (96 * (4 * y) * k)))) + 1 ≤
      1 / (2 ^ 24 * y ^ 2) / 2 ^ 16 * (1 / (2 ^ 42 * y ^ 3) * (k / (2 ^ 24 * y))) := by
  have y0 : 0 < y := by linarith
  have k0 : 0 < k := lt_of_lt_of_le (by positivity) hk
  have h1 : 2 * (1 / (4 * y)) ^ 2 / (1 / (96 * (4 * y) * k)) = 48 * k / y := by field_simp; norm_num
  have h2 : √(8 * p * (2 * (1 / (4 * y)) ^ 2 / (1 / (96 * (4 * y) * k)))) ≤ 48 * √k := by
    rw [h1, Real.sqrt_le_left (by positivity), mul_pow, Real.sq_sqrt k0.le]
    calc _ ≤ 8 * (6 * y) * (48 * k / y) := by gcongr
      _ = _ := by field_simp; norm_num
  have h3 : 2 ^ 112 * y ^ 6 ≤ √k := by
    refine Real.le_sqrt_of_sq_le ?_
    have := big hy hk (a := 224) (b := 12) (by norm_num) (by norm_num)
    calc _ = 2 ^ 224 * y ^ 12 := by ring
      _ ≤ _ := this
  have h4 : 1 ≤ √k := by
    refine le_trans ?_ h3
    have : 1 ≤ y ^ 6 := one_le_pow₀ hy
    nlinarith
  have h5 : 1 / (2 ^ 24 * y ^ 2) / 2 ^ 16 * (1 / (2 ^ 42 * y ^ 3) * (k / (2 ^ 24 * y))) = k / (2 ^ 106 * y ^ 6) := by
    field_simp
  rw [h5, le_div_iff₀ (by positivity)]
  have h6 := Real.mul_self_sqrt k0.le
  calc _ ≤ (49 * √k) * (2 ^ 106 * y ^ 6) := by gcongr; linarith
    _ ≤ √k * (2 ^ 112 * y ^ 6) := by have : 0 ≤ √k * y ^ 6 := by positivity
                                     nlinarith
    _ ≤ √k * √k := by gcongr
    _ = k := h6

lemma exp_big {q : ℕ} : (1000 * 2 ^ 3 * 4) * (4:ℝ) ^ q ≤ Real.exp (12 * q) ∨ q = 0 := by
  rcases Nat.eq_zero_or_pos q with h | h
  · exact Or.inr h
  left
  have e1 : (2.7:ℝ) ≤ Real.exp 1 := by linarith [Real.exp_one_gt_d9]
  have e2 : (2:ℝ) ^ 17 ≤ Real.exp 12 := by
    rw [show (12:ℝ) = (12:ℕ) * 1 by norm_num, Real.exp_nat_mul]
    exact le_trans (by norm_num) (pow_le_pow_left₀ (by norm_num) e1 12)
  rw [mul_comm (12:ℝ), Real.exp_nat_mul]
  calc _ ≤ ((1000 * 2 ^ 3 * 4) ^ q) * (4:ℝ) ^ q := by
        gcongr; exact le_self_pow₀ (by norm_num) h.ne'
    _ = (128000:ℝ) ^ q := by rw [← mul_pow]; norm_num
    _ ≤ _ := pow_le_pow_left₀ (by norm_num) (le_trans (by norm_num) e2) q

/-- `a2` -/
lemma num_a2 {q n κ : ℕ} (hq : 1 ≤ q) (hn : n ≤ 2 ^ q) (hk : 2 ^ 470 * (q:ℝ) ^ 33 ≤ k) (hκ : k / 2 ^ 23 ≤ κ) :
    2048 * (n:ℝ) ^ 2 * Real.exp (-((1 / (2 ^ 200 * (q:ℝ) ^ 13)) ^ 2 / 2 * (κ / ((6144 * q : ℕ) : ℝ) ^ 2 / 4))) ≤ 1 := by
  have hy : (1:ℝ) ≤ q := by exact_mod_cast hq
  have y0 : (0:ℝ) < q := by linarith
  have h1 : (12:ℝ) * q ≤ (1 / (2 ^ 200 * (q:ℝ) ^ 13)) ^ 2 / 2 * (κ / ((6144 * q : ℕ) : ℝ) ^ 2 / 4) := by
    have h2 := big hy hk (a := 456) (b := 29) (by norm_num) (by norm_num)
    have h3 : 2 ^ 433 * (q:ℝ) ^ 29 ≤ κ := by
      refine le_trans ?_ hκ; rw [le_div_iff₀ (by positivity)]
      calc _ = 2 ^ 456 * (q:ℝ) ^ 29 := by rw [mul_right_comm]; congr 1; rw [← pow_add]
        _ ≤ _ := h2
    have h4 : (1 / (2 ^ 200 * (q:ℝ) ^ 13)) ^ 2 / 2 * (κ / ((6144 * q : ℕ) : ℝ) ^ 2 / 4) =
        κ / (2 ^ 403 * 6144 ^ 2 * (q:ℝ) ^ 28) := by
      push_cast; field_simp; ring
    rw [h4, le_div_iff₀ (by positivity)]
    refine le_trans ?_ h3
    have : (0:ℝ) ≤ (q:ℝ) ^ 29 := by positivity
    calc _ = (12 * 2 ^ 403 * 6144 ^ 2) * (q:ℝ) ^ 29 := by ring
      _ ≤ _ := by gcongr; norm_num
  have h5 : (n:ℝ) ^ 2 ≤ 4 ^ q := by
    have : (n:ℝ) ≤ 2 ^ q := by exact_mod_cast hn
    calc _ ≤ ((2:ℝ) ^ q) ^ 2 := pow_le_pow_left₀ (Nat.cast_nonneg _) this 2
      _ = _ := by rw [← pow_mul, mul_comm, pow_mul]; norm_num
  have h6 := (exp_big (q := q)).resolve_right (by omega)
  have h7 := Real.exp_pos (12 * (q:ℝ))
  calc _ ≤ 2048 * (4:ℝ) ^ q * Real.exp (-(12 * q)) := by gcongr
    _ ≤ Real.exp (12 * q) * Real.exp (-(12 * q)) := by
        gcongr; refine le_trans ?_ h6; gcongr; norm_num
    _ = 1 := by rw [← Real.exp_add]; simp

lemma exp4 (p : ℕ) : Real.exp (-(4 * p)) ≤ 1 / 4 ^ p := by
  rw [Real.exp_neg, ← one_div]
  refine one_div_le_one_div_of_le (by positivity) ?_
  rw [mul_comm (4:ℝ), Real.exp_nat_mul]
  exact pow_le_pow_left₀ (by norm_num) (by linarith [Real.add_one_le_exp (4:ℝ)]) p

lemma qpow (q : ℕ) : (q:ℝ) + 2 ≤ 2 * 2 ^ q := by
  have : q + 1 ≤ 2 ^ q := Nat.lt_two_pow_self
  have h : (q:ℝ) + 1 ≤ 2 ^ q := by exact_mod_cast this
  have : (1:ℝ) ≤ 2 ^ q := one_le_pow₀ (by norm_num)
  linarith

lemma p16 (q : ℕ) : (4:ℝ) ^ (2 * q + 4) = 256 * ((2:ℝ) ^ q) ^ 4 := by
  rw [pow_add, pow_mul, show (4:ℝ) ^ 2 = 2 ^ 4 by norm_num, ← pow_mul, ← pow_mul, mul_comm q 4]; norm_num; ring

/-- `a1` -/
lemma num_a1 {q n N : ℕ} (hq : 1 ≤ q) (hn : n ≤ 2 ^ q) (hn1 : 1 ≤ n) (hN : N ≤ n) :
    2 * ((N * (q + 1 + 1) : ℕ) : ℝ) * n / 4 ^ (2 * q + 4) +
      (2 * ((N * (q + 1 + 1) : ℕ) : ℝ) * n + ((N * (q + 1 + 1) * (n + 2) : ℕ) : ℝ)) *
        (2 * Real.exp (-(4 * ((2 * q + 4 : ℕ) : ℝ)))) ≤ 1 / 2 := by
  have z1 : (1:ℝ) ≤ 2 ^ q := one_le_pow₀ (by norm_num)
  have hn' : (n:ℝ) ≤ 2 ^ q := by exact_mod_cast hn
  have hn1' : (1:ℝ) ≤ n := by exact_mod_cast hn1
  have hN' : (N:ℝ) ≤ 2 ^ q := by exact_mod_cast hN.trans hn
  have e := exp4 (2 * q + 4)
  have hq' := qpow q
  rw [p16] at *
  set z := (2:ℝ) ^ q
  have z0 : 0 < z := by linarith
  have u1 : ((N * (q + 1 + 1) : ℕ) : ℝ) ≤ z * (2 * z) := by
    push_cast; exact mul_le_mul hN' (by linarith) (by positivity) z0.le
  have u2 : ((N * (q + 1 + 1) * (n + 2) : ℕ) : ℝ) ≤ z * (2 * z) * (3 * z) := by
    have : ((N * (q + 1 + 1) * (n + 2) : ℕ) : ℝ) = ((N * (q + 1 + 1) : ℕ) : ℝ) * (n + 2) := by push_cast; ring
    rw [this]; exact mul_le_mul u1 (by linarith) (by positivity) (by positivity)
  have u3 : 2 * ((N * (q + 1 + 1) : ℕ) : ℝ) * n ≤ 2 * (z * (2 * z)) * z := by gcongr
  calc _ ≤ 2 * (z * (2 * z)) * z / (256 * z ^ 4) + (2 * (z * (2 * z)) * z + z * (2 * z) * (3 * z)) *
        (2 * (1 / (256 * z ^ 4))) := by gcongr
    _ = (24 / 256) / z := by field_simp; norm_num
    _ ≤ 1 / 2 := by rw [div_le_iff₀ z0]; linarith

/-- `a3` -/
lemma num_a3 {q n : ℕ} (hn : n ≤ 2 ^ q) :
    2 * (((q + 1 + 1) * (q + 1 + 1) : ℕ) : ℝ) * ((n : ℝ) / 4 ^ (2 * q + 4)) +
      2 * (((q + 1 + 1) * (q + 1 + 1) : ℕ) : ℝ) * n * (2 * Real.exp (-(4 * ((2 * q + 4 : ℕ) : ℝ)))) < 1 := by
  have z1 : (1:ℝ) ≤ 2 ^ q := one_le_pow₀ (by norm_num)
  have hn' : (n:ℝ) ≤ 2 ^ q := by exact_mod_cast hn
  have e := exp4 (2 * q + 4)
  have hq' := qpow q
  rw [p16] at *
  set z := (2:ℝ) ^ q
  have z0 : 0 < z := by linarith
  have u1 : (((q + 1 + 1) * (q + 1 + 1) : ℕ) : ℝ) ≤ (2 * z) * (2 * z) := by
    push_cast; exact mul_le_mul (by linarith) (by linarith) (by positivity) (by positivity)
  calc _ ≤ 2 * ((2 * z) * (2 * z)) * (z / (256 * z ^ 4)) + 2 * ((2 * z) * (2 * z)) * z * (2 * (1 / (256 * z ^ 4))) := by
        gcongr
    _ = (24 / 256) / z := by field_simp; norm_num
    _ < 1 := by rw [div_lt_iff₀ z0]; linarith

lemma num_q6 {q n : ℕ} (hn : n ≤ 2 ^ q) : 8 * (n + 1) ^ 2 < 4 ^ (2 * q + 4) := by
  have z1 : 1 ≤ 2 ^ q := Nat.one_le_two_pow
  have h : 4 ^ (2 * q + 4) = 256 * (2 ^ q) ^ 4 := by exact_mod_cast p16 q
  rw [h]
  calc 8 * (n + 1) ^ 2 ≤ 8 * (2 ^ q + 2 ^ q) ^ 2 := by gcongr
    _ = 32 * (2 ^ q) ^ 2 := by ring
    _ < 256 * (2 ^ q) ^ 2 := Nat.mul_lt_mul_of_pos_right (by norm_num) (by positivity)
    _ ≤ 256 * (2 ^ q) ^ 4 := by gcongr <;> omega

/-- Rounding errors. -/
lemma num_er {q n N : ℕ} (hn : n ≤ 2 ^ q) (hN : N ≤ n) :
    2 * ((N * (q + 1 + 1) : ℕ) : ℝ) / 2 ^ (400 * q) ≤ 4 / ((2:ℝ) ^ q) ^ 398 := by
  have hN' : (N:ℝ) ≤ 2 ^ q := by exact_mod_cast hN.trans hn
  have hq' := qpow q
  rw [show (2:ℝ) ^ (400 * q) = ((2:ℝ) ^ q) ^ 400 by rw [← pow_mul, mul_comm]]
  set z := (2:ℝ) ^ q
  have z0 : 0 < z := by positivity
  have u1 : ((N * (q + 1 + 1) : ℕ) : ℝ) ≤ z * (2 * z) := by
    push_cast; exact mul_le_mul hN' (by linarith) (by positivity) z0.le
  calc _ ≤ 2 * (z * (2 * z)) / z ^ 400 := by gcongr
    _ = _ := by field_simp; norm_num

lemma z_big {q : ℕ} (hq : 1 ≤ q) {a b : ℕ} (h : a + b ≤ 390) : (2:ℝ) ^ a * (q:ℝ) ^ b ≤ ((2:ℝ) ^ q) ^ 390 := by
  have h1 : (2:ℝ) ≤ 2 ^ q := le_self_pow₀ (by norm_num) (by omega)
  have h2 : (q:ℝ) ≤ 2 ^ q := by exact_mod_cast (Nat.lt_two_pow_self (n := q)).le
  calc _ ≤ ((2:ℝ) ^ q) ^ a * ((2:ℝ) ^ q) ^ b := by gcongr
    _ = ((2:ℝ) ^ q) ^ (a + b) := (pow_add _ _ _).symm
    _ ≤ _ := pow_le_pow_right₀ (by linarith) h

lemma num_er2 {q n N : ℕ} (hq : 1 ≤ q) (hn : n ≤ 2 ^ q) (hN : N ≤ n) :
    2 * ((N * (q + 1 + 1) : ℕ) : ℝ) / 2 ^ (400 * q) ≤
      1 / (2 ^ 24 * (q:ℝ) ^ 2) * (1 / (2 ^ 42 * (q:ℝ) ^ 3) * (1 / (1536 * (4 * q)))) := by
  refine (num_er hn hN).trans ?_
  have y0 : (0:ℝ) < q := by exact_mod_cast hq
  have h := z_big hq (a := 90) (b := 6) (by norm_num)
  have z1 : (1:ℝ) ≤ 2 ^ q := one_le_pow₀ (by norm_num)
  have e : 1 / (2 ^ 24 * (q:ℝ) ^ 2) * (1 / (2 ^ 42 * (q:ℝ) ^ 3) * (1 / (1536 * (4 * q)))) =
    1 / (2 ^ 66 * 6144 * (q:ℝ) ^ 6) := by field_simp; norm_num
  rw [e, div_le_div_iff₀ (by positivity) (by positivity)]
  calc _ = (4 * (2 ^ 66 * 6144)) * (q:ℝ) ^ 6 := by ring
    _ ≤ 2 ^ 90 * (q:ℝ) ^ 6 := by gcongr; norm_num
    _ ≤ _ := h
    _ ≤ _ := by rw [one_mul]; exact pow_le_pow_right₀ z1 (by norm_num)

lemma num_er1 {q n N : ℕ} (hq : 1 ≤ q) (hn : n ≤ 2 ^ q) (hN : N ≤ n) :
    n * (2 * ((N * (q + 1 + 1) : ℕ) : ℝ) / 2 ^ (400 * q)) ≤ 1 / (2 ^ 200 * (q:ℝ) ^ 12) := by
  have hn' : (n:ℝ) ≤ 2 ^ q := by exact_mod_cast hn
  have y0 : (0:ℝ) < q := by exact_mod_cast hq
  have h := z_big hq (a := 202) (b := 12) (by norm_num)
  have z1 : (1:ℝ) ≤ 2 ^ q := one_le_pow₀ (by norm_num)
  calc _ ≤ (2:ℝ) ^ q * (4 / ((2:ℝ) ^ q) ^ 398) :=
        mul_le_mul hn' (num_er hn hN) (by positivity) (by positivity)
    _ = 4 / ((2:ℝ) ^ q) ^ 397 := by field_simp
    _ ≤ _ := by
        rw [div_le_div_iff₀ (by positivity) (by positivity)]
        calc _ = 2 ^ 202 * (q:ℝ) ^ 12 := by ring
          _ ≤ _ := h
          _ ≤ _ := by rw [one_mul]; exact pow_le_pow_right₀ z1 (by norm_num)

lemma num_q3 {q n : ℕ} (hq : 1 ≤ q) (hn : n ≤ 2 ^ q) :
    (n:ℝ) < 2 * (1 + 1 / (2 ^ 24 * (q:ℝ) ^ 2) / 64) ^ (2 ^ 30 * q ^ 3) := by
  have hn' : (n:ℝ) ≤ 2 ^ q := by exact_mod_cast hn
  have y0 : (0:ℝ) < q := by exact_mod_cast hq
  have h1 : (2:ℝ) ≤ (1 + 1 / (2 ^ 24 * (q:ℝ) ^ 2) / 64) ^ (2 ^ 30 * q ^ 2) := by
    refine le_trans (le_of_eq ?_) (one_add_mul_le_pow (by have : (0:ℝ) ≤ 1 / (2 ^ 24 * (q:ℝ) ^ 2) / 64 := by positivity
                                                          linarith) _)
    push_cast; field_simp; norm_num
  rw [show 2 ^ 30 * q ^ 3 = 2 ^ 30 * q ^ 2 * q by ring, pow_mul]
  have h2 := pow_le_pow_left₀ (by norm_num) h1 q
  have : (0:ℝ) < 2 ^ q := by positivity
  linarith

end VT

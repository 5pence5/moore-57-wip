import VT.Numbers

/-! # The choice of the numbers, second part -/

namespace VT

set_option exponentiation.threshold 600
set_option maxRecDepth 20000

variable {y k : ℝ}

lemma num_q1 (hy : 1 ≤ y) (hk : 2 ^ 470 * y ^ 33 ≤ k) : 2 ^ 17 ≤ 1 / (2 ^ 24 * y ^ 2) * (k / (2 ^ 24 * y)) := by
  have y0 : 0 < y := by linarith
  have h := big hy hk (a := 65) (b := 3) (by norm_num) (by norm_num)
  have e : 1 / (2 ^ 24 * y ^ 2) * (k / (2 ^ 24 * y)) = k / (2 ^ 48 * y ^ 3) := by field_simp <;> norm_num
  rw [e, le_div_iff₀ (by positivity)]
  refine le_trans (le_of_eq ?_) h
  rw [← mul_assoc, ← pow_add]

lemma num_q2 {q : ℕ} (hq : 1 ≤ q) :
    ((q + 1 : ℕ) : ℝ) * (1 / (2 ^ 42 * (q:ℝ) ^ 3)) ≤ 1 / (2 ^ 24 * (q:ℝ) ^ 2) / 2 ^ 17 := by
  have hy : (1:ℝ) ≤ q := by exact_mod_cast hq
  have y0 : (0:ℝ) < q := by linarith
  push_cast
  calc _ ≤ (2 * (q:ℝ)) * (1 / (2 ^ 42 * (q:ℝ) ^ 3)) := by gcongr; linarith
    _ = _ := by field_simp <;> norm_num

lemma num_q5 (hy : 1 ≤ y) {K : ℝ} (hK0 : 0 ≤ K) (hK : K ≤ k / (2 ^ 135 * y ^ 9)) :
    4000 * (2 * (2 ^ 30 * y ^ 3) + 3) * (2 * K) ≤
      1 / (2 ^ 24 * y ^ 2) * (1 / (2 ^ 42 * y ^ 3) * (k / (2 ^ 24 * y))) := by
  have y0 : 0 < y := by linarith
  have e : 1 / (2 ^ 24 * y ^ 2) * (1 / (2 ^ 42 * y ^ 3) * (k / (2 ^ 24 * y))) =
      2 ^ 45 * y ^ 3 * (k / (2 ^ 135 * y ^ 9)) := by field_simp <;> norm_num
  have y3 : 1 ≤ y ^ 3 := one_le_pow₀ hy
  rw [e]
  calc _ = 8000 * (2 ^ 31 * y ^ 3 + 3) * K := by ring
    _ ≤ 2 ^ 45 * y ^ 3 * K := mul_le_mul_of_nonneg_right (by linarith) hK0
    _ ≤ _ := by gcongr

lemma num_q8 (hy : 1 ≤ y) (hk : 2 ^ 470 * y ^ 33 ≤ k) {p : ℝ} (hp0 : 0 ≤ p) (hp : p ≤ 6 * y) :
    4 * 10 ^ 34 * p ^ 8 * (2 ^ 25 * y ^ 2) ^ 12 ≤ k / (2 ^ 24 * y) := by
  have y0 : 0 < y := by linarith
  rw [le_div_iff₀ (by positivity)]
  calc _ ≤ 4 * 10 ^ 34 * (6 * y) ^ 8 * (2 ^ 25 * y ^ 2) ^ 12 * (2 ^ 24 * y) := by gcongr
    _ = (4 * 10 ^ 34 * 6 ^ 8 * 2 ^ 324) * y ^ 33 := by ring
    _ ≤ 2 ^ 470 * y ^ 33 := by gcongr; norm_num
    _ ≤ k := hk

/-- Rounding down loses at most a factor 2. -/
lemma floor_half {t : ℝ} (ht : 1 ≤ t) : t / 2 ≤ (⌊t⌋₊ : ℝ) := by
  have h1 := Nat.lt_floor_add_one t
  have h2 : (1:ℝ) ≤ (⌊t⌋₊ : ℝ) := by exact_mod_cast (Nat.one_le_floor_iff t).2 ht
  linarith

lemma num_b1 (hy : 1 ≤ y) (hk : 2 ^ 470 * y ^ 33 ≤ k) {r ε1 : ℝ} (hr : k / (2 ^ 26 * y) ≤ r)
    (h1 : ε1 ≤ 1 / (2 ^ 200 * y ^ 12)) :
    6 * (400 * y * (1 / (2 ^ 200 * y ^ 13)) + ε1) ≤ 1 / (2 ^ 160 * y ^ 11) * (1 / k) * r := by
  have y0 : 0 < y := by linarith
  have k0 : 0 < k := lt_of_lt_of_le (by positivity) hk
  calc _ ≤ 6 * (400 * y * (1 / (2 ^ 200 * y ^ 13)) + 1 / (2 ^ 200 * y ^ 12)) := by gcongr
    _ = (6 * 401 / 2 ^ 200) * (1 / y ^ 12) := by field_simp <;> norm_num
    _ ≤ (1 / 2 ^ 186) * (1 / y ^ 12) := mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
    _ = 1 / (2 ^ 160 * y ^ 11) * (1 / k) * (k / (2 ^ 26 * y)) := by field_simp <;> norm_num
    _ ≤ _ := by gcongr

lemma num_b2 (hy : 1 ≤ y) (hk : 2 ^ 470 * y ^ 33 ≤ k) {r : ℝ} (hr : k / (2 ^ 26 * y) ≤ r) :
    98304 * (12 * y) ≤ 1 / (2 ^ 160 * y ^ 11) * (1 / k * r * r / 2) := by
  have y0 : 0 < y := by linarith
  have k0 : 0 < k := lt_of_lt_of_le (by positivity) hk
  have h := big hy hk (a := 240) (b := 14) (by norm_num) (by norm_num)
  have r0 : 0 ≤ r := le_trans (by positivity) hr
  calc _ ≤ 1 / (2 ^ 160 * y ^ 11) * (1 / k * (k / (2 ^ 26 * y)) * (k / (2 ^ 26 * y)) / 2) := by
        have e : 1 / (2 ^ 160 * y ^ 11) * (1 / k * (k / (2 ^ 26 * y)) * (k / (2 ^ 26 * y)) / 2) =
          k / (2 ^ 213 * y ^ 13) := by field_simp <;> norm_num
        rw [e, le_div_iff₀ (by positivity)]
        calc _ = (98304 * 12 * 2 ^ 213) * y ^ 14 := by ring
          _ ≤ 2 ^ 240 * y ^ 14 := by gcongr; norm_num
          _ ≤ k := h
    _ ≤ _ := by gcongr

lemma num_b3 (hy : 1 ≤ y) : 8192 * (12 * y) * (1 / (2 ^ 160 * y ^ 11)) * (2 * y + 3) ≤ 1 / 8 := by
  have y0 : 0 < y := by linarith
  have h : 1 ≤ y ^ 9 := one_le_pow₀ hy
  calc _ ≤ 8192 * (12 * y) * (1 / (2 ^ 160 * y ^ 11)) * (5 * y) := by gcongr; linarith
    _ = (8192 * 12 * 5 / 2 ^ 160) / y ^ 9 := by field_simp
    _ ≤ (8192 * 12 * 5 / 2 ^ 160) / 1 := by gcongr
    _ ≤ _ := by norm_num

lemma num_b6 (hy : 1 ≤ y) (hk : 2 ^ 470 * y ^ 33 ≤ k) {K : ℝ} (hK : k / (2 ^ 136 * y ^ 9) ≤ K) :
    65536 * (12 * y) * (1 / (2 ^ 160 * y ^ 11)) * (2 * y + 3) * k + 12 * y ≤ K := by
  have y0 : 0 < y := by linarith
  have k0 : 0 < k := lt_of_lt_of_le (by positivity) hk
  have h := big hy hk (a := 150) (b := 10) (by norm_num) (by norm_num)
  have h2 : 12 * y ≤ 1 / 2 * (k / (2 ^ 136 * y ^ 9)) := by
    rw [one_div_mul_eq_div, div_div, le_div_iff₀ (by positivity)]
    calc _ = (12 * 2 ^ 136 * 2) * y ^ 10 := by ring
      _ ≤ 2 ^ 150 * y ^ 10 := by gcongr; norm_num
      _ ≤ k := h
  have h3 : 65536 * (12 * y) * (1 / (2 ^ 160 * y ^ 11)) * (2 * y + 3) * k ≤ 1 / 2 * (k / (2 ^ 136 * y ^ 9)) := by
    calc _ ≤ 65536 * (12 * y) * (1 / (2 ^ 160 * y ^ 11)) * (5 * y) * k := by gcongr; linarith
      _ = (65536 * 12 * 5 / 2 ^ 160) * (k / y ^ 9) := by field_simp
      _ ≤ (1 / 2 ^ 137) * (k / y ^ 9) := mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
      _ = _ := by field_simp <;> norm_num
  linarith

lemma num_b4 {q n : ℕ} (hq : 1 ≤ q) (hn : n ≤ 2 ^ q) : 1000 * ((n:ℝ) * Real.exp (1 - ((12 * q : ℕ) : ℝ))) ≤ 1 := by
  have hn' : (n:ℝ) ≤ 2 ^ q := by exact_mod_cast hn
  have h6 := (exp_big (q := q)).resolve_right (by omega)
  have h8 : (2:ℝ) ^ q ≤ 4 ^ q := pow_le_pow_left₀ (by norm_num) (by norm_num) q
  have e1 : Real.exp 1 ≤ 3 := by linarith [Real.exp_one_lt_d9]
  push_cast
  rw [Real.exp_sub, ← mul_div_assoc, ← mul_div_assoc, div_le_one (Real.exp_pos _)]
  refine le_trans ?_ h6
  calc _ ≤ 1000 * ((4:ℝ) ^ q * 3) := by gcongr; exact hn'.trans h8
    _ ≤ _ := by have : (0:ℝ) < 4 ^ q := by positivity
                linarith

lemma num_b5 {q n N : ℕ} (hq : 1 ≤ q) (hn : n ≤ 2 ^ q) (hn1 : 1 ≤ n) (hN : N ≤ n) :
    (N:ℝ) * (n + 1) * Real.exp (-((12 * q : ℕ) : ℝ)) ≤ 1 / 8 := by
  have hn' : (n:ℝ) ≤ 2 ^ q := by exact_mod_cast hn
  have hn1' : (1:ℝ) ≤ n := by exact_mod_cast hn1
  have hN' : (N:ℝ) ≤ 2 ^ q := by exact_mod_cast hN.trans hn
  have h6 := (exp_big (q := q)).resolve_right (by omega)
  have e : (2:ℝ) ^ q * 2 ^ q = 4 ^ q := by rw [← mul_pow]; norm_num
  push_cast
  rw [Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos _)]
  have : (N:ℝ) * (n + 1) ≤ 2 ^ q * (2 * 2 ^ q) := by gcongr; linarith
  have h0 : (0:ℝ) < 4 ^ q := by positivity
  nlinarith

/-- For the copies. -/
lemma num_pick {q n : ℕ} (hq : 1 ≤ q) (hn : n ≤ 2 ^ q) : 2 * (n:ℝ) ^ 2 * Real.exp (-(4 * q)) < 1 := by
  have hn' : (n:ℝ) ≤ 2 ^ q := by exact_mod_cast hn
  have h2 : (n:ℝ) ^ 2 ≤ 4 ^ q := by
    calc _ ≤ ((2:ℝ) ^ q) ^ 2 := pow_le_pow_left₀ (Nat.cast_nonneg _) hn' 2
      _ = _ := by rw [← pow_mul, mul_comm, pow_mul]; norm_num
  have h3 : (12:ℝ) ^ q ≤ Real.exp (4 * q) := by
    rw [mul_comm (4:ℝ), Real.exp_nat_mul]
    refine pow_le_pow_left₀ (by norm_num) ?_ q
    have e1 : (2.7:ℝ) ≤ Real.exp 1 := by linarith [Real.exp_one_gt_d9]
    rw [show (4:ℝ) = (4:ℕ) * 1 by norm_num, Real.exp_nat_mul]
    exact le_trans (by norm_num) (pow_le_pow_left₀ (by norm_num) e1 4)
  have h4 : 3 * (4:ℝ) ^ q ≤ 12 ^ q := by
    rw [show (12:ℝ) = 3 * 4 by norm_num, mul_pow]
    gcongr; exact le_self_pow₀ (by norm_num) (by omega)
  rw [Real.exp_neg, ← div_eq_mul_inv, div_lt_one (Real.exp_pos _)]
  have h0 : (0:ℝ) < 4 ^ q := by positivity
  linarith

end VT

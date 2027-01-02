import Mathlib

/-! # Diameter three beats the square root: the arithmetic (part 1) -/

namespace Half

/-- `|a| ≤ 2 ^ m * X ^ n`. -/
def Bd (X a : ℤ) (m n : ℕ) : Prop := |a| ≤ 2 ^ m * X ^ n

/-- the bound that every case has to reach -/
def Q (X : ℤ) : ℤ := 2 ^ 60 * X ^ 25

section bd
variable {X a b : ℤ} {i j m n : ℕ}

lemma Bd.mono (hX : 2 ≤ X) (h : Bd X a m i) (hm : m ≤ n) (hij : i ≤ j) : Bd X a n j := by
  refine h.trans ?_
  have h1 : (2:ℤ) ^ m ≤ 2 ^ n := pow_le_pow_right₀ (by norm_num) hm
  have h2 : X ^ i ≤ X ^ j := pow_le_pow_right₀ (by omega) hij
  have h3 : 0 ≤ X ^ i := pow_nonneg (by omega) _
  exact mul_le_mul h1 h2 h3 (by positivity)

lemma Bd.add (hX : 2 ≤ X) (ha : Bd X a m i) (hb : Bd X b n j) : Bd X (a + b) (max m n + 1) (max i j) := by
  have h1 := ha.mono hX (le_max_left m n) (le_max_left i j)
  have h2 := hb.mono hX (le_max_right m n) (le_max_right i j)
  unfold Bd at *
  calc |a + b| ≤ |a| + |b| := abs_add_le a b
    _ ≤ 2 * (2 ^ max m n * X ^ max i j) := by linarith
    _ = _ := by ring

lemma Bd.neg (ha : Bd X a m i) : Bd X (-a) m i := by unfold Bd at *; rwa [abs_neg]

lemma Bd.sub (hX : 2 ≤ X) (ha : Bd X a m i) (hb : Bd X b n j) : Bd X (a - b) (max m n + 1) (max i j) := by
  rw [sub_eq_add_neg]; exact ha.add hX hb.neg

lemma Bd.mul (hX : 2 ≤ X) (ha : Bd X a m i) (hb : Bd X b n j) : Bd X (a * b) (m + n) (i + j) := by
  unfold Bd at *
  have : (2:ℤ) ^ (m + n) * X ^ (i + j) = (2 ^ m * X ^ i) * (2 ^ n * X ^ j) := by ring
  rw [abs_mul, this]; gcongr

lemma Bd.pow (ha : Bd X a m i) (n : ℕ) : Bd X (a ^ n) (m * n) (i * n) := by
  unfold Bd at *
  have : (2:ℤ) ^ (m * n) * X ^ (i * n) = (2 ^ m * X ^ i) ^ n := by rw [mul_pow, pow_mul, pow_mul]
  rw [abs_pow, this]; gcongr

lemma Bd.one : Bd X 1 0 0 := by simp [Bd]
lemma Bd.num {n : ℤ} (h0 : 0 ≤ n) (h : n ≤ 2 ^ i) : Bd X n i 0 := by
  unfold Bd; rw [abs_of_nonneg h0]; simpa using h

lemma Bd.self (hX : 2 ≤ X) : Bd X X 0 1 := by unfold Bd; rw [abs_of_nonneg (by omega)]; simp

lemma Bd.abs (h : Bd X a m i) : Bd X |a| m i := by unfold Bd; rwa [abs_abs]

lemma Bd.le (h : Bd X a m i) : a ≤ 2 ^ m * X ^ i := (le_abs_self a).trans h

lemma Bd.of_le (h0 : 0 ≤ a) (h : a ≤ b) (hb : Bd X b m i) : Bd X a m i := by
  unfold Bd at *; rw [abs_of_nonneg h0]; exact h.trans ((le_abs_self b).trans hb)

lemma Bd.of_dvd (h : a ∣ b) (h0 : b ≠ 0) (hb : Bd X b m i) : Bd X a m i := by
  unfold Bd at *
  exact (Int.le_of_dvd (abs_pos.mpr h0) ((abs_dvd_abs a b).mpr h)).trans hb

lemma Bd.of_abs (h : |a| ≤ |b|) (hb : Bd X b m i) : Bd X a m i := le_trans h hb

lemma Bd.of_abs' (h : |a| ≤ b) (hb : Bd X b m i) : Bd X a m i := (h.trans (le_abs_self b)).trans hb

/-- a number bounded by a small enough expression is at most `Q` -/
lemma Bd.leQ (hX : 2 ≤ X) (h : Bd X a m i) (hm : m ≤ 60) (hi : i ≤ 25) : a ≤ Q X :=
  (h.mono hX hm hi).le

end bd

/-- finds the two exponents for a polynomial expression -/
macro "bd" h:ident : tactic => `(tactic| (
  apply Bd.mono $h
  · repeat (first
    | with_reducible assumption
    | with_reducible exact Bd.self $h
    | with_reducible apply Bd.add $h
    | with_reducible apply Bd.sub $h
    | with_reducible apply Bd.mul $h
    | with_reducible apply Bd.neg
    | with_reducible apply Bd.pow
    | with_reducible apply Bd.abs
    | with_reducible exact Bd.one
    | (with_reducible refine Bd.num (i := 1) ?_ ?_ <;> norm_num <;> done)
    | (with_reducible refine Bd.num (i := 2) ?_ ?_ <;> norm_num <;> done)
    | (with_reducible refine Bd.num (i := 3) ?_ ?_ <;> norm_num <;> done)
    | (with_reducible refine Bd.num (i := 5) ?_ ?_ <;> norm_num <;> done)
    | (with_reducible refine Bd.num (i := 8) ?_ ?_ <;> norm_num <;> done)
    | (with_reducible refine Bd.num (i := 14) ?_ ?_ <;> norm_num <;> done))
  · norm_num
  · norm_num))

example {X t x : ℤ} (hX : 2 ≤ X) (ht : Bd X t 3 9) (hx : Bd X x 2 11) : Bd X (t ^ 2 * x - 3 * x + 7) 10 29 := by
  bd hX

/-- a polynomial with bounded coefficients, the first two not both zero, has bounded roots -/
lemma cubic_root {A B C D k N : ℤ} (hN : 1 ≤ N) (hB : |B| ≤ N) (hC : |C| ≤ N) (hD : |D| ≤ N ^ 2)
    (hk : 0 < k) (h0 : A ≠ 0 ∨ B ≠ 0) (h : A * k ^ 3 + B * k ^ 2 + C * k + D = 0) :
    k ≤ 3 * N := by
  by_contra hlt
  push Not at hlt
  have hk2 : 0 < k ^ 2 := by positivity
  have hNk : N ^ 2 ≤ N * k := by nlinarith
  by_cases hA : A = 0
  · subst hA
    have hB0 : B ≠ 0 := by simpa using h0
    have h1 : 1 ≤ |B| := Int.one_le_abs hB0
    have h2 : |B| * k ^ 2 = |C * k + D| := by
      rw [← abs_of_pos hk2, ← abs_mul, ← abs_neg]; congr 1; linarith
    have h3 : |C * k + D| ≤ N * k + N ^ 2 := by
      refine (abs_add_le _ _).trans ?_
      rw [abs_mul, abs_of_pos hk]; gcongr
    have h4 : 1 * k ^ 2 ≤ |B| * k ^ 2 := by gcongr
    have h5 : 3 * N * k < k * k := by gcongr
    nlinarith
  · have h1 : 1 ≤ |A| := Int.one_le_abs hA
    have hk3 : 0 < k ^ 3 := by positivity
    have h2 : |A| * k ^ 3 = |B * k ^ 2 + C * k + D| := by
      rw [← abs_of_pos hk3, ← abs_mul, ← abs_neg]; congr 1; linarith
    have h3 : |B * k ^ 2 + C * k + D| ≤ N * k ^ 2 + N * k + N ^ 2 := by
      refine (abs_add_le _ _).trans ?_
      refine add_le_add ((abs_add_le _ _).trans ?_) hD
      rw [abs_mul, abs_mul, abs_of_pos hk, abs_of_pos hk2]; gcongr
    have h4 : 1 * k ^ 3 ≤ |A| * k ^ 3 := by gcongr
    have h5 : N * k ≤ N * k ^ 2 := by
      have : k ≤ k ^ 2 := by nlinarith
      gcongr
    have h7 : 3 * N * k ^ 2 < k * k ^ 2 := by gcongr
    nlinarith

/-- the first two coefficients in the case of one small whole eigenvalue `-t` -/
lemma lead {c s t x : ℤ} (hc : 1 ≤ c) (ht : 2 ≤ t) (hx : x ≠ 0) (ha : 0 ≤ x - t + s)
    (h1 : c * s * (t - 1) = t * x ^ 2)
    (h2 : c^2*s^2*t^2 - 3*c^2*s^2*t + 2*c^2*s^2 - c^2*s*t*x + 2*c^2*s*x - c*s*t^3*x + 2*c*s*t^2*x^2
      + 3*c*s*t^2*x - 2*c*s*t*x + c*t*x^3 - t^3*x^3 + t^2*x^4 - 2*t^2*x^3 + t*x^4 = 0) : False := by
  have key : x * (4 * t ^ 2 - 2 * t - 1) + c - 2 * t ^ 2 * (t - 1) = 0 := by
    have : t * x ^ 3 * (x * (4 * t ^ 2 - 2 * t - 1) + c - 2 * t ^ 2 * (t - 1)) = 0 := by
      linear_combination (t - 1) * h2 + (-c*s*t^2 + 3*c*s*t - 2*c*s + c*t*x - 2*c*x + t^3*x - 3*t^2*x^2
        - 3*t^2*x + 2*t*x^2 + 2*t*x) * h1
    have hh : t * x ^ 3 ≠ 0 := mul_ne_zero (by omega) (pow_ne_zero 3 hx)
    exact (mul_eq_zero.mp this).resolve_left hh
  have hsx : t - x ≤ s := by linarith
  have h3 : c * (t - 1) * (t - x) ≤ t * x ^ 2 := by
    rw [← h1]
    have : 0 ≤ c * (t - 1) := by nlinarith
    nlinarith
  have hc' : c = 2 * t ^ 2 * (t - 1) - x * (4 * t ^ 2 - 2 * t - 1) := by linarith
  rcases lt_or_gt_of_ne hx with hneg | hpos
  · obtain ⟨y, rfl⟩ : ∃ y, x = -y := ⟨-x, by ring⟩
    have hy : 1 ≤ y := by linarith
    have h4 : y * (4 * t ^ 2 - 2 * t - 1) ≤ c := by nlinarith [mul_nonneg (sq_nonneg t) (show 0 ≤ t - 1 by linarith)]
    have h5 : 3 * t ≤ 4 * t ^ 2 - 2 * t - 1 := by nlinarith
    have h6 : 3 * t * y ≤ c := by nlinarith
    have h7 : 3 * t * y * y ≤ c * (t - 1) * (t - -y) := by
      have : c * (1 * y) ≤ c * ((t - 1) * (t - -y)) := by
        have : 1 * y ≤ (t - 1) * (t - -y) := by nlinarith
        nlinarith
      nlinarith
    nlinarith [mul_pos (show 0 < t by linarith) (show 0 < y ^ 2 by positivity)]
  · have h4 : 2 * x ≤ t - 1 := by
      by_contra hh
      have : t ≤ 2 * x := by omega
      nlinarith [mul_le_mul_of_nonneg_right this (show 0 ≤ 4 * t ^ 2 - 2 * t - 1 by nlinarith)]
    have h5 : (t - 1) * (2 * t + 1) ≤ 2 * c := by
      have := mul_le_mul_of_nonneg_right h4 (show 0 ≤ 4 * t ^ 2 - 2 * t - 1 by nlinarith)
      nlinarith
    have h6 : t + 1 ≤ 2 * (t - x) := by linarith
    have h7 : 4 * x ^ 2 ≤ (t - 1) ^ 2 := by nlinarith
    have h8 : (t - 1) * (2 * t + 1) * ((t - 1) * (t + 1)) ≤ 2 * c * ((t - 1) * (2 * (t - x))) := by
      have a1 : 0 ≤ (t - 1) * (t + 1) := by nlinarith
      have a2 : (t - 1) * (t + 1) ≤ (t - 1) * (2 * (t - x)) := by nlinarith
      have a3 : 0 ≤ 2 * c := by linarith
      exact mul_le_mul h5 a2 a1 a3
    have h9 : (t - 1) ^ 2 * ((2 * t + 1) * (t + 1)) ≤ (t - 1) ^ 2 * t := by nlinarith
    have h10 : 0 < (t - 1) ^ 2 := by have : 0 < t - 1 := by linarith
                                     positivity
    have := le_of_mul_le_mul_left h9 h10
    nlinarith

end Half

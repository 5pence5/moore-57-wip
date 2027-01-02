import Mathlib

/-!
# The numerical part of the distance theorem for quadrangles
-/

namespace Close

/-- no vertex loses many neighbours -/
theorem far_light {q T F1 F2 r : ℝ} (hq : 300 ≤ q) (hr : 1 ≤ r) (p1 : 0 ≤ F1) (p2 : 0 ≤ F2) (hT : 100 * T < q ^ 3)
    (h0 : 299 * q ^ 2 * r ≤ 500 * (q * F1 + F2))
    (h1 : 299 * q ^ 2 * F1 ≤ 500 * (T + q * F2 + q * (q + 1) * r + (q - 1) * F1))
    (h2 : 299 * q ^ 2 * F2 ≤ 500 * ((2 * q + 1) * T + q * (q - 1) * F1 - 2 * F2 + (q + 1) * (q - 1) * r)) : False := by
  have q0 : 0 < q := by linarith
  have T1 : 100 * T ≤ q ^ 3 * r := by nlinarith [pow_pos q0 3]
  have e1 := mul_le_mul_of_nonneg_left h1 q0.le
  have e0 := mul_le_mul_of_nonneg_left h0 (sq_nonneg q)
  have T2 := mul_le_mul_of_nonneg_left T1 (show 0 ≤ 5 * q + 2 by linarith)
  have g1 : 0 ≤ (q - 300) * (q ^ 2 * F1) := mul_nonneg (by linarith) (by positivity)
  have g2 : 0 ≤ (q - 300) * (q ^ 3 * r) := mul_nonneg (by linarith) (by positivity)
  have g3 : 0 ≤ (q - 300) * (q ^ 2 * r) := mul_nonneg (by linarith) (by positivity)
  have g4 : 0 < q ^ 2 * r := by positivity
  have g5 : 0 ≤ q * F1 := by positivity
  have g6 : 0 ≤ q ^ 2 * F2 := by positivity
  have g7 : 0 ≤ q ^ 2 * F1 := by positivity
  nlinarith

theorem far_deg {q T n a b : ℝ} (hq : 300 ≤ q) (a0 : 0 ≤ a) (b0 : 0 ≤ b) (hT : 100 * T < q ^ 3) (hn : n * q ≤ 5 * T)
    (h : (q + 1) * (a ^ 2 + 2 * (b + (q + 1))) ≤ 6 * q * (q + 1) + 3 * n) : a ^ 2 + 2 * b ≤ 415 / 100 * q ∧ a ≤ 118 / 1000 * q := by
  have q0 : 0 < q := by linarith
  have n1 : 20 * n ≤ q ^ 2 := by
    refine le_of_mul_le_mul_right ?_ q0; nlinarith
  have h1 : a ^ 2 + 2 * b ≤ 415 / 100 * q := by
    refine le_of_mul_le_mul_left ?_ (show 0 < q + 1 by linarith); nlinarith
  refine ⟨h1, ?_⟩
  by_contra h2
  nlinarith

set_option maxHeartbeats 1000000 in
/-- the same numbers divided by powers of `q`; `e = 1/q` -/
theorem far_norm {e t w v x c ρ m u f1 f2 vs s : ℝ} (e0 : 0 < e) (he : e ≤ 1 / 300) (t0 : 0 ≤ t) (ht : t ≤ 1 / 100) (w0 : 0 ≤ w) (v0 : 0 ≤ v)
    (x0 : 0 ≤ x) (hx : x ≤ 118 / 1000) (c0 : 0 ≤ c) (hc : c ≤ 2075 / 1000) (hxc : x ^ 2 + 2 * c * e ≤ 415 / 100 * e)
    (r1 : 2 / 5 ≤ ρ) (r2 : ρ ≤ 1 + e) (m0 : 0 ≤ m)
    (hm : 2 * m ≤ 2 + 3 * e - ρ) (hs : s = 1 + e - x) (f10 : 0 ≤ f1) (vs0 : 0 ≤ vs) (hf1 : f1 ≤ w * e + x * (1 + e)) (hvs : vs ≤ v + c * (1 + e)) (hf2 : vs ≤ f2)
    (h1 : 299 / 500 * v ≤ t + w * e - f1 * e + s * (1 - e) * ρ * e + (1 - e) * vs * e + s * (t - f2 * e))
    (h2 : 299 / 500 * w ≤ vs + s * ρ + t + (s - e) * f1 - w * e ^ 2)
    (u1 : s ^ 2 - s * e - (1 + e - ρ) ^ 2 - m * w ≤ u) (u2 : 2 * (m * (s - m) - w * e - (1 + e) * e) ≤ u)
    (u3 : u * (1 - e) ≤ 2 * (1 + e) * (w + c) * e + (1 + 2 * e) * v) : False := by
  have ce : c * (1 + e) ≤ c + 7 / 1000 := by nlinarith
  have we : w * e ≤ w / 300 := by nlinarith
  have s1 : s ≤ 301 / 300 := by linarith
  have s0 : 88 / 100 ≤ s := by linarith
  have xc : 300 * x ^ 2 + 2 * c ≤ 415 / 100 := by
    have : x ^ 2 ≤ (415 / 100 - 2 * c) * (1 / 300) := by
      have := mul_le_mul_of_nonneg_left he (by linarith : 0 ≤ 415 / 100 - 2 * c); linarith
    linarith
  have V1 : 299 / 500 * v ≤ 2 / 100 + w / 300 + 345 / 100000 + 90 / 100000 + v / 2000 := by
    have a1 : s * (1 - e) * ρ * e ≤ 337 / 100000 := by
      have b1 : s * (1 - e) ≤ 1 := by nlinarith
      have b2 : s * (1 - e) * ρ ≤ 1 * (301 / 300) := mul_le_mul b1 (by linarith) (by linarith) zero_le_one
      have := mul_le_mul b2 he e0.le (by norm_num)
      linarith
    have a2 : (1 - e) * vs * e - s * (f2 * e) ≤ x * vs * e := by
      have := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hf2 e0.le) (by linarith : 0 ≤ s)
      have : 0 ≤ e * (vs * e) := by positivity
      rw [hs] at *; nlinarith
    have a3 : x * vs * e ≤ 118 / 1000 * (v + 2082 / 1000) * (1 / 300) := by
      have := mul_le_mul hx (by linarith : vs ≤ v + 2082 / 1000) vs0 (by norm_num)
      exact mul_le_mul this he e0.le (by positivity)
    have a4 : s * t ≤ 301 / 300 * (1 / 100) := mul_le_mul s1 ht t0 (by norm_num)
    have a5 : 0 ≤ f1 * e := by positivity
    nlinarith
  have W1 : 299 / 500 * w ≤ v + c + 7 / 1000 + (ρ + 6 / 10 * x + 7 / 1000) + 1 / 100 + w / 290 := by
    have a1 : s * ρ + (s - e) * (x * (1 + e)) ≤ ρ + 6 / 10 * x + 7 / 1000 := by
      have b1 : x * (2 / 5) ≤ x * ρ := mul_le_mul_of_nonneg_left r1 x0
      have b2 : e * ρ ≤ 1 / 300 * (301 / 300) := mul_le_mul he (by linarith) (by linarith) (by norm_num)
      have b3 : x * e ≤ 118 / 1000 * (1 / 300) := mul_le_mul hx he e0.le (by norm_num)
      have b4 : 0 ≤ x ^ 2 * (1 + e) := by positivity
      rw [hs]; nlinarith
    have a2 := mul_le_mul_of_nonneg_left hf1 (by linarith : 0 ≤ s - e)
    have a3 : (s - e) * (w * e) ≤ 301 / 300 * (w / 300) := mul_le_mul (by linarith) we (by positivity) (by norm_num)
    have a4 : 0 ≤ w * e ^ 2 := by positivity
    linarith
  have vb : v ≤ 41 / 1000 + 56 / 10000 * w := by linarith
  have wb : w ≤ 17 / 10 * (ρ + 6 / 10 * x + c + 66 / 1000) := by linarith
  have U1 : u ≤ 415 / 10000 + 125 / 10000 * w + 68 / 10000 * c := by
    have b1 : (w + c) * e ≤ (w + c) * (1 / 300) := mul_le_mul_of_nonneg_left he (by positivity)
    have b2 : 2 * (1 + e) * ((w + c) * e) ≤ 2 * (301 / 300) * ((w + c) * (1 / 300)) := mul_le_mul (by linarith) b1 (by positivity) (by norm_num)
    have b3 : (1 + 2 * e) * v ≤ 302 / 300 * v := mul_le_mul_of_nonneg_right (by linarith) v0
    by_contra h
    push Not at h
    have : (415 / 10000 + 125 / 10000 * w + 68 / 10000 * c) * (299 / 300) ≤ u * (1 - e) :=
      mul_le_mul h.le (by linarith) (by norm_num) (le_trans (by positivity) h.le)
    linarith
  by_cases h : m ≤ 110 / 1000
  · have b1 : m * w ≤ 110 / 1000 * w := mul_le_mul_of_nonneg_right h w0
    have b2 : (1 + e - ρ) ^ 2 ≤ (301 / 300 - ρ) ^ 2 := pow_le_pow_left₀ (by linarith) (by linarith) 2
    have b3 : (1 - x) ^ 2 ≤ s ^ 2 := pow_le_pow_left₀ (by linarith) (by linarith) 2
    have b4 : s * e ≤ 301 / 300 * (1 / 300) := mul_le_mul s1 he e0.le (by norm_num)
    have b5 : 0 ≤ (ρ - 2 / 5) * (301 / 300 - ρ) := mul_nonneg (by linarith) (by linarith)
    linarith [sq_nonneg (x - 314 / 10000)]
  · push Not at h
    have b1 : m ≤ 805 / 1000 := by linarith
    have b2 : 0 ≤ (m - 110 / 1000) * (805 / 1000 - m) := mul_nonneg (by linarith) (by linarith)
    have b4 : (1 + e) * e ≤ 301 / 300 * (1 / 300) := mul_le_mul (by linarith) he e0.le (by norm_num)
    have b5 : m * (1 - x) ≤ m * s := mul_le_mul_of_nonneg_left (by linarith) m0
    have b6 : -(805 / 1000) * max 0 (x - 85 / 1000) ≤ m * (85 / 1000 - x) := by
      have h1 := le_max_left 0 (x - 85 / 1000)
      have h2 := le_max_right 0 (x - 85 / 1000)
      have := mul_le_mul_of_nonneg_right b1 h1
      have := mul_le_mul_of_nonneg_left h2 m0
      linarith
    rcases le_total x (85 / 1000) with h' | h'
    · rw [max_eq_left (by linarith)] at b6; linarith [sq_nonneg x]
    · rw [max_eq_right (by linarith)] at b6; linarith [sq_nonneg (x - 138 / 1000)]

theorem far_final {q T W V a b r M U F1 F2 VS S cx : ℝ} (hq : 300 ≤ q) (T0 : 0 ≤ T) (hT : 100 * T < q ^ 3) (W0 : 0 ≤ W) (V0 : 0 ≤ V)
    (a0 : 0 ≤ a) (b0 : 0 ≤ b) (hab : a ^ 2 + 2 * b ≤ 415 / 100 * q) (ha : a ≤ 118 / 1000 * q) (r1 : 2 * q ≤ 5 * r) (r2 : r ≤ q + 1)
    (M0 : 0 ≤ M) (hM : 2 * M ≤ 2 * (q + 1) + 1 - r) (hS : S = q + 1 - a) (F10 : 0 ≤ F1) (VS0 : 0 ≤ VS) (hF1 : F1 ≤ W + a * (q + 1)) (hVS : VS ≤ V + b * (q + 1))
    (hF2 : VS ≤ F2)
    (h1 : 299 * q ^ 2 * V ≤ 500 * (q * (T + q * W - F1) + S * (q - 1) * r + (q - 1) * VS + S * (T - F2)))
    (h2 : 299 * q ^ 2 * W ≤ 500 * (q * (VS + S * r) + T + (S - 1) * F1 - W)) (cx0 : 0 ≤ cx) (hcx : cx ≤ q + 1 - r)
    (u1 : S ^ 2 - S - cx ^ 2 - M * W ≤ U) (u2 : 2 * (M * (S - M) - W - (q + 1)) ≤ U)
    (u3 : U * (q - 1) ≤ 2 * (q + 1) * (W + b) + (q + 2) * V) : False := by
  have q0 : 0 < q := by linarith
  have qn := q0.ne'
  have cx2 : cx ^ 2 ≤ (q + 1 - r) ^ 2 := pow_le_pow_left₀ cx0 hcx 2
  have D : ∀ {l r : ℝ} (n : ℕ), l ≤ r → l / q ^ n ≤ r / q ^ n := fun n h => div_le_div_of_nonneg_right h (by positivity)
  have hb : b ≤ 2075 / 1000 * q := by nlinarith
  refine far_norm (e := 1 / q) (t := T / q ^ 3) (w := W / q) (v := V / q ^ 2) (x := a / q) (c := b / q) (ρ := r / q) (m := M / q) (u := U / q ^ 2)
    (f1 := F1 / q ^ 2) (f2 := F2 / q ^ 2) (vs := VS / q ^ 2) (s := S / q)
    (by positivity) (one_div_le_one_div_of_le (by norm_num) hq) (by positivity) ?_ (by positivity) (by positivity) (by positivity) ?_ (by positivity) ?_ ?_ ?_ ?_
    (by positivity) ?_ ?_ (by positivity) (by positivity) ?_ ?_ (D 2 hF2) ?_ ?_ ?_ ?_ ?_
  · rw [div_le_iff₀ (by positivity)]; linarith
  · rw [div_le_iff₀ q0]; linarith
  · rw [div_le_iff₀ q0]; linarith
  · refine le_trans (le_of_eq ?_) ((D 2 hab).trans (le_of_eq ?_)) <;> field_simp
  · rw [le_div_iff₀ q0]; linarith
  · rw [div_le_iff₀ q0]; field_simp; linarith
  · have := D 1 hM
    refine le_trans (le_of_eq (by field_simp)) (this.trans (le_of_eq (by field_simp; ring)))
  · rw [hS]; field_simp
  · refine (D 2 hF1).trans (le_of_eq ?_); field_simp
  · refine (D 2 hVS).trans (le_of_eq ?_); field_simp
  · have := D 4 h1
    refine le_trans (le_of_eq ?_) ((div_le_div_of_nonneg_right this (by norm_num : (0 : ℝ) ≤ 500)).trans (le_of_eq ?_)) <;> field_simp
  · have := D 3 h2
    refine le_trans (le_of_eq ?_) ((div_le_div_of_nonneg_right this (by norm_num : (0 : ℝ) ≤ 500)).trans (le_of_eq ?_)) <;> field_simp
  · refine le_trans (le_of_eq ?_) (D 2 (show S ^ 2 - S - (q + 1 - r) ^ 2 - M * W ≤ U by linarith)); field_simp
  · refine le_trans (le_of_eq ?_) (D 2 u2); field_simp
  · refine le_trans (le_of_eq ?_) ((D 3 u3).trans (le_of_eq ?_)) <;> field_simp

end Close

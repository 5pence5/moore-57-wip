import Mathlib

/-! # The numerical part for few common neighbours -/

namespace Close

theorem num2_deg {k m h N U : ℤ} (hm : 1 ≤ m) (hk : 80000 * m ^ 3 ≤ k) (h0 : 0 ≤ h)
    (hN : k * N ≤ 8 * m * U) (hU : U ≤ k ^ 2) (hh : h ^ 2 ≤ k + m * h + N) : 64 * m * h ≤ k := by
  have m3 : m ≤ m ^ 3 := by nlinarith [sq_nonneg (m - 1)]
  have m2 : m ^ 2 ≤ m ^ 3 := by nlinarith [sq_nonneg m]
  have k0 : 0 < k := by linarith
  have N1 : N ≤ 8 * m * k := by
    refine le_of_mul_le_mul_left ?_ k0
    nlinarith [mul_le_mul_of_nonneg_left hU (show 0 ≤ 8 * m by linarith)]
  by_contra hlt
  rw [not_le] at hlt
  have a1 : h * k ≤ h * (64 * m * h) := mul_le_mul_of_nonneg_left hlt.le h0
  have a2 : 64 * m * h ^ 2 ≤ 64 * m * (9 * m * k + m * h) := mul_le_mul_of_nonneg_left (by nlinarith) (by linarith)
  have a3 : 128 * m ^ 2 * h ≤ k * h := mul_le_mul_of_nonneg_right (by linarith) h0
  -- k h ≤ 1152 m² k
  have a4 : h ≤ 1152 * m ^ 2 := by
    refine le_of_mul_le_mul_left ?_ k0; nlinarith
  nlinarith [mul_le_mul_of_nonneg_left a4 (show 0 ≤ 64 * m by linarith)]

theorem num2_W {k m h r U W F1 d e : ℤ} (hm : 1 ≤ m) (hk : 80000 * m ^ 3 ≤ k) (F0 : 0 ≤ F1)
    (hh : 64 * m * h ≤ k) (r0 : 0 ≤ r) (r1 : r ≤ k) (hU : U ≤ k ^ 2) (hd : d ≤ k) (he : e ≤ m)
    (f1 : F1 ≤ W + h * k) (hW : 3 * k * W ≤ 4 * (d * r + e * F1 + U)) : W ≤ 4 * k := by
  have m3 : m ≤ m ^ 3 := by nlinarith [sq_nonneg (m - 1)]
  have k0 : 0 < k := by linarith
  have a1 : d * r ≤ k * k := (mul_le_mul_of_nonneg_right hd r0).trans (mul_le_mul_of_nonneg_left r1 k0.le)
  have a2 : e * F1 ≤ m * (W + h * k) := (mul_le_mul_of_nonneg_right he F0).trans (mul_le_mul_of_nonneg_left f1 (by linarith))
  have a3 := mul_le_mul_of_nonneg_right hh k0.le
  by_contra hlt
  rw [not_le] at hlt
  have a4 : 4 * k * (2 * k) < W * (3 * k - 4 * m) := by
    have := mul_lt_mul_of_pos_right hlt (show 0 < 3 * k - 4 * m by linarith)
    nlinarith
  have a5 : 4 * k * (3 * k - 4 * m) < W * (3 * k - 4 * m) := mul_lt_mul_of_pos_right hlt (by linarith)
  nlinarith

theorem num2_final {k m h r c M W n : ℤ} (hm : 1 ≤ m) (hk : 80000 * m ^ 3 ≤ k) (h0 : 0 ≤ h) (M0 : 0 ≤ M)
    (c0 : 0 ≤ c) (hh : 64 * m * h ≤ k) (hW : W ≤ 4 * k) (hr : k ≤ 8 * m * r) (hc : c ≤ k - r)
    (hM : 2 * M ≤ 2 * k - r + m) (hn : n = k - h) (u1 : n ^ 2 ≤ c ^ 2 + (M + 3 * m) * W)
    (u2 : M * (n - M) ≤ m * k + 3 * m * W) : False := by
  have m3 : m ≤ m ^ 3 := by nlinarith [sq_nonneg (m - 1)]
  have m2 : m ^ 2 ≤ m ^ 3 := by nlinarith [sq_nonneg m]
  have k0 : 0 < k := by linarith
  have b1 : k * (64 * m - 1) ≤ 64 * m * n := by rw [hn]; nlinarith
  have b2 : 64 * m * c ≤ k * (64 * m - 8) := by nlinarith [mul_le_mul_of_nonneg_left hc (show 0 ≤ 64 * m by linarith)]
  have b3 : (k * (64 * m - 1)) ^ 2 ≤ (64 * m * n) ^ 2 := pow_le_pow_left₀ (mul_nonneg k0.le (by linarith)) b1 2
  have b4 : (64 * m * c) ^ 2 ≤ (k * (64 * m - 8)) ^ 2 := pow_le_pow_left₀ (by positivity) b2 2
  have b5 : (M + 3 * m) * W ≤ (M + 3 * m) * (4 * k) := mul_le_mul_of_nonneg_left hW (by linarith)
  have b6 : 4096 * m ^ 2 * n ^ 2 ≤ 4096 * m ^ 2 * (c ^ 2 + (M + 3 * m) * (4 * k)) :=
    mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  have b7 : 7 * k * (128 * m - 9) ≤ 16384 * m ^ 2 * (M + 3 * m) := by
    refine le_of_mul_le_mul_left ?_ k0; nlinarith
  have b8 : 833 * k ≤ 16384 * (m * (M + 3 * m)) := by
    refine le_of_mul_le_mul_left ?_ (show 0 < m by linarith); nlinarith
  have b9 : k ≤ 20 * (m * M) := by nlinarith
  have b10 : 5 * k ≤ 128 * (m * (n - M)) := by
    have := mul_le_mul_of_nonneg_left hM (show 0 ≤ 64 * m by linarith)
    rw [hn]; nlinarith
  have b11 : k * (5 * k) ≤ 20 * (m * M) * (128 * (m * (n - M))) := mul_le_mul b9 b10 (by positivity) (by positivity)
  have b12 : 2560 * m ^ 2 * (M * (n - M)) ≤ 2560 * m ^ 2 * (13 * m * k) :=
    mul_le_mul_of_nonneg_left (by nlinarith) (by positivity)
  have b13 : k * (5 * k) ≤ k * (33280 * m ^ 3) := by linarith
  have := le_of_mul_le_mul_left b13 k0
  nlinarith

/-- all losses are small: then `U` is almost `k²` -/
theorem num2_light {k m r U P F1 d e : ℤ} (hm : 1 ≤ m) (hk : 80000 * m ^ 3 ≤ k) (hr : 1 ≤ r) (hl : 8 * m * r < k)
    (hd : d ≤ k) (he : e ≤ m) (h1 : r * (k - 1 - 2 * m - m * r) ≤ F1) (h2 : F1 * (k - 1 - 2 * m - m * r) ≤ P)
    (h3 : P = d * r + e * F1 + U) : k ^ 2 < U + (7 * m + 3) * k := by
  have m3 : m ≤ m ^ 3 := by nlinarith [sq_nonneg (m - 1)]
  have k0 : 0 < k := by linarith
  have q0 : 0 < k - 1 - 2 * m - m * r - m := by nlinarith
  have F0 : 0 ≤ F1 := le_trans (mul_nonneg (by linarith) (by linarith)) h1
  have a1 : d * r ≤ k * r := mul_le_mul_of_nonneg_right hd (by linarith)
  have a2 : e * F1 ≤ m * F1 := mul_le_mul_of_nonneg_right he F0
  have a3 := mul_le_mul_of_nonneg_right h1 q0.le
  have a4 : r * (k - 1 - 2 * m - m * r) * (k - 1 - 2 * m - m * r - m) ≤ k * r + U := by nlinarith
  rcases (show r = 1 ∨ 2 ≤ r by omega) with e1 | e1
  · subst e1; nlinarith
  · have g : 3 * k ≤ 4 * (k - 1 - 2 * m - m * r - m) := by linarith
    have g1 : 3 * k * (3 * k) ≤ 4 * (k - 1 - 2 * m - m * r - m) * (4 * (k - 1 - 2 * m - m * r - m)) :=
      mul_le_mul g g (by positivity) (by linarith)
    have g2 : (k - 1 - 2 * m - m * r - m) * (k - 1 - 2 * m - m * r - m) ≤
        (k - 1 - 2 * m - m * r) * (k - 1 - 2 * m - m * r - m) := mul_le_mul_of_nonneg_right (by linarith) q0.le
    have g3 : 9 * k ^ 2 - 16 * k ≤ 16 * ((k - 1 - 2 * m - m * r) * (k - 1 - 2 * m - m * r - m) - k) := by linarith
    have g4 := mul_le_mul_of_nonneg_left g3 (show 0 ≤ r by linarith)
    have g5 : 2 * (9 * k ^ 2 - 16 * k) ≤ r * (9 * k ^ 2 - 16 * k) := mul_le_mul_of_nonneg_right e1 (by nlinarith)
    nlinarith

end Close

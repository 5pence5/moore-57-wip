import Mathlib

/-!
# The numerical part
-/

namespace Close

/-- no vertex loses many neighbours -/
theorem num_light {q T F1 F2 r : ℤ} (hq : 100000 ≤ q) (hr : 1 ≤ r) (p1 : 0 ≤ F1) (p2 : 0 ≤ F2) (hT : 150 * T < q ^ 3)
    (h0 : 79 * q ^ 2 * r ≤ 100 * (q * F1 + F2))
    (h1 : 79 * q ^ 2 * F1 ≤ 100 * (T + q * F2 + q * (q + 1) * r + (q - 1) * F1))
    (h2 : 79 * q ^ 2 * F2 ≤ 100 * ((2 * q + 1) * T + q * (q - 1) * F1 - 2 * F2 + (q + 1) * (q - 1) * r)) : False := by
  have q0 : 0 < q := by linarith
  have T1 : 150 * T ≤ q ^ 3 * r := by nlinarith [pow_pos q0 3]
  have e1 := mul_le_mul_of_nonneg_left h1 q0.le
  have e0 := mul_le_mul_of_nonneg_left h0 (sq_nonneg q)
  have T2 := mul_le_mul_of_nonneg_left T1 (show 0 ≤ 5 * q + 2 by linarith)
  have g1 : 0 ≤ (q - 100000) * (q ^ 2 * F1) := mul_nonneg (by linarith) (by positivity)
  have g2 : 0 ≤ (q - 100000) * (q ^ 3 * r) := mul_nonneg (by linarith) (by positivity)
  have g3 : 0 ≤ (q - 100000) * (q ^ 2 * r) := mul_nonneg (by linarith) (by positivity)
  have g4 : 0 < q ^ 2 * r := by positivity
  have g5 : 0 ≤ q * F1 := by positivity
  have g6 : 0 ≤ q ^ 2 * F2 := by positivity
  have g7 : 0 ≤ q ^ 2 * F1 := by positivity
  nlinarith

theorem num_deg {q T n a b : ℤ} (hq : 100000 ≤ q) (a0 : 0 ≤ a) (b0 : 0 ≤ b) (hT : 150 * T < q ^ 3) (hn : n * q ≤ 10 * T)
    (h : (q + 1) * (a ^ 2 + b + (q + 1)) ≤ 4 * q * (q + 1) + 2 * n) : 100 * (a ^ 2 + b) ≤ 314 * q ∧ 178 * a ≤ q := by
  have q0 : 0 < q := by linarith
  have n1 : 15 * n ≤ q ^ 2 := by
    refine le_of_mul_le_mul_right ?_ q0; nlinarith
  have h1 : 100 * (a ^ 2 + b) ≤ 314 * q := by
    refine le_of_mul_le_mul_left ?_ (show 0 < q + 1 by linarith); nlinarith
  refine ⟨h1, ?_⟩
  by_contra h2
  nlinarith

theorem num_sums {q T a b W V F1 F2 r : ℤ} (hq : 100000 ≤ q) (a0 : 0 ≤ a) (b0 : 0 ≤ b) (hT : 150 * T < q ^ 3)
    (ha : 178 * a ≤ q) (hb : 100 * b ≤ 314 * q) (r1 : r ≤ q + 1) (p1 : 0 ≤ F1) (p2 : 0 ≤ F2)
    (f1 : F1 ≤ W + a * (q + 1)) (f2 : F2 ≤ V + b * (q + 1)) (f1' : F1 ≤ (q + 1) ^ 2)
    (h1 : 79 * q ^ 2 * W ≤ 100 * (T + q * F2 + q * (q + 1) * r + (q - 1) * F1))
    (h2 : 79 * q ^ 2 * V ≤ 100 * ((2 * q + 1) * T + q * (q - 1) * F1 - 2 * F2 + (q + 1) * (q - 1) * r)) :
    10 * W ≤ 54 * q ∧ 10000 * V ≤ 245 * q ^ 2 := by
  have q0 : 0 < q := by linarith
  have q2 : 0 < 79 * q ^ 2 := by positivity
  have t1 := mul_le_mul_of_nonneg_left hT.le (show 0 ≤ 2 * q + 1 by linarith)
  have t2 := mul_le_mul_of_nonneg_left r1 (show 0 ≤ (q + 1) * (q - 1) from mul_nonneg (by linarith) (by linarith))
  have t3 := mul_le_mul_of_nonneg_left r1 (show 0 ≤ q * (q + 1) by positivity)
  have hb' := mul_le_mul_of_nonneg_left hb (show 0 ≤ q * (q + 1) by positivity)
  have ha' := mul_le_mul_of_nonneg_left ha (show 0 ≤ q + 1 by linarith)
  have f2' := mul_le_mul_of_nonneg_left f2 q0.le
  have c1 : 0 ≤ q - 100000 := by linarith
  have c2 : 0 ≤ (q - 100000) * q := by positivity
  have c3 : 0 ≤ (q - 100000) * q ^ 2 := by positivity
  have c4 : 0 ≤ (q - 100000) * q ^ 3 := by positivity
  -- first rough bounds
  have v1 : V ≤ 2 * q ^ 2 := by
    refine le_of_mul_le_mul_left ?_ q2
    have := mul_le_mul_of_nonneg_left f1' (show 0 ≤ q * (q - 1) from mul_nonneg q0.le (by linarith))
    nlinarith
  have w1 : W ≤ 10 * q := by
    refine le_of_mul_le_mul_left ?_ q2
    have := mul_le_mul_of_nonneg_left f1' (show 0 ≤ q - 1 by linarith)
    have := mul_le_mul_of_nonneg_left v1 q0.le
    nlinarith
  have f3 : 178 * F1 ≤ q ^ 2 + 2000 * q := by nlinarith
  have v2 : 10000 * V ≤ 245 * q ^ 2 := by
    refine le_of_mul_le_mul_left ?_ q2
    have := mul_le_mul_of_nonneg_left f3 (show 0 ≤ q * (q - 1) from mul_nonneg q0.le (by linarith))
    nlinarith
  refine ⟨?_, v2⟩
  refine le_of_mul_le_mul_left ?_ q2
  have := mul_le_mul_of_nonneg_left f3 (show 0 ≤ q - 1 by linarith)
  have := mul_le_mul_of_nonneg_left v2 q0.le
  nlinarith

theorem num_final {q a b W V r c M U : ℤ} (hq : 100000 ≤ q) (a0 : 0 ≤ a) (M0 : 0 ≤ M) (W0 : 0 ≤ W) (c0 : 0 ≤ c)
    (ha : 178 * a ≤ q) (hb : 100 * b ≤ 314 * q) (hW : 10 * W ≤ 54 * q) (hV : 10000 * V ≤ 245 * q ^ 2)
    (hr : q ≤ 5 * r) (hc : c ≤ q + 1 - r) (hM : 2 * M ≤ 2 * (q + 1) + 1 - r)
    (u1 : (q + 1 - a) ^ 2 - (q + 1 - a) - c ^ 2 - M * W ≤ U)
    (u2 : 2 * (M * (q + 1 - a - M) - W - (q + 1)) ≤ U)
    (u3 : U * (5 * q - 5 - 2 * q) ≤ 10 * (q + 1) * (b + V)) : False := by
  have q0 : 0 < q := by linarith
  have U1 : 1000 * U ≤ 83 * q ^ 2 := by
    by_contra h
    nlinarith
  have c' : 5 * c ≤ 4 * q + 5 := by linarith
  have c2 : 25 * c ^ 2 ≤ (4 * q + 5) ^ 2 := by nlinarith
  by_cases h : 10000 * M ≤ 475 * q
  · have : 100000 * (M * W) ≤ 475 * 54 * q ^ 2 := by
      have := mul_le_mul h hW (by positivity) (by positivity); nlinarith
    have s2 : (177 * q) ^ 2 ≤ (178 * (q + 1 - a)) ^ 2 := pow_le_pow_left₀ (by positivity) (by linarith) 2
    nlinarith
  · have h1 : 0 ≤ (10000 * M - 475 * q) * (91 * q - 100 * M) := mul_nonneg (by linarith) (by linarith)
    have h2 : M * (177 * q) ≤ M * (178 * (q + 1 - a)) := mul_le_mul_of_nonneg_left (by linarith) M0
    nlinarith

end Close

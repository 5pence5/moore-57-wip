import Mathlib

/-!
# Numbers for the case with few heavy vertices
-/

namespace Close

open Finset

set_option maxHeartbeats 1600000 in
theorem num_reg {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) {q T F2 n1 g SD Ex N z M KK FN : ℝ}
    (hq : 300000 / ε ^ 2 ≤ q) (hT0 : 0 ≤ T) (hT : T ≤ (2 - ε) * q ^ 3) (hF0 : 0 ≤ F2) (hF : F2 ≤ q ^ 4)
    (hz : z ≤ ε / 8 * q ^ 3) (hM : M ≤ ε / 8 * q ^ 5) (hn0 : 0 ≤ n1) (hnN : n1 ≤ N) (hN1 : 2 * q ^ 3 ≤ N) (hN2 : N ≤ 5 * q ^ 3)
    (h0 : 2 * (N - z) - n1 ≤ 2 * T)
    (ha : q * (q + 1) * n1 ≤ g + q * (q + 1) * z + M) (hb : g ^ 2 ≤ n1 * SD) (hc : SD ≤ n1 * (q * (q + 1)) ^ 2)
    (hd : Ex ≤ (q * (q + 1) + q * (q + 1) * (q + 1)) * n1 + (q + 1) * F2)
    (he : (SD - Ex) ^ 2 ≤ N ^ 2 * (SD + 2 * N ^ 2 + (q + 1) ^ 2 * KK)) (hf : KK ≤ F2 + FN)
    (hg : (q ^ 2 + 1) * FN ≤ q * (2 * T * T) + (q ^ 2 + 1) * √(8 * q ^ 2 * F2 * F2)) : False := by
  have hq' : 300000 ≤ ε ^ 2 * q := by rw [div_le_iff₀ (by positivity)] at hq; linarith
  have q0 : 0 < q := lt_of_lt_of_le (by positivity) hq
  have hq1 : 300000 ≤ ε * q := by nlinarith [mul_le_mul_of_nonneg_right hε1 (mul_pos hε q0).le]
  have hq2 : 300000 ≤ q := by nlinarith
  have q1 : 1 ≤ q := by linarith
  have p2 : 0 < q ^ 2 := by positivity
  have p3 : 0 < q ^ 3 := by positivity
  have p4 : 0 < q ^ 4 := by positivity
  have p5 : 0 < q ^ 5 := by positivity
  have p6 : 0 < q ^ 6 := by positivity
  have p7 : 0 < q ^ 7 := by positivity
  have n1l : ε * q ^ 3 ≤ n1 := by nlinarith
  have n1p : 0 < n1 := lt_of_lt_of_le (by positivity) n1l
  have qq : q * (q + 1) ≤ 2 * q ^ 2 := by nlinarith
  have gl : q ^ 2 * n1 / 2 ≤ g := by
    have a1 : q * (q + 1) * z ≤ 2 * q ^ 2 * (ε / 8 * q ^ 3) :=
      (mul_le_mul_of_nonneg_left hz (by positivity)).trans (mul_le_mul_of_nonneg_right qq (by positivity))
    have a2 : q ^ 2 * n1 ≤ q * (q + 1) * n1 := mul_le_mul_of_nonneg_right (by nlinarith) hn0
    have a3 := mul_le_mul_of_nonneg_left n1l p2.le
    have a4 : 0 < ε * q ^ 5 := by positivity
    nlinarith
  have SDl : ε * q ^ 7 / 4 ≤ SD := by
    have a1 : (q ^ 2 * n1 / 2) ^ 2 ≤ g ^ 2 := pow_le_pow_left₀ (by positivity) gl 2
    have a2 : q ^ 4 * n1 / 4 ≤ SD := by
      refine le_of_mul_le_mul_left ?_ n1p; nlinarith
    have a3 := mul_le_mul_of_nonneg_left n1l p4.le
    nlinarith
  have n15 : n1 ≤ 5 * q ^ 3 := hnN.trans hN2
  have q56 : q ^ 5 ≤ q ^ 6 := pow_le_pow_right₀ q1 (by norm_num)
  have q67 : q ^ 6 ≤ q ^ 7 := pow_le_pow_right₀ q1 (by norm_num)
  have Exu : Ex ≤ 32 * q ^ 6 := by
    have a1 : q * (q + 1) + q * (q + 1) * (q + 1) ≤ 2 * q ^ 2 + 4 * q ^ 3 := by nlinarith
    have a2 : (q * (q + 1) + q * (q + 1) * (q + 1)) * n1 ≤ (2 * q ^ 2 + 4 * q ^ 3) * (5 * q ^ 3) :=
      mul_le_mul a1 n15 hn0 (by positivity)
    have a3 : (q + 1) * F2 ≤ 2 * q * q ^ 4 := mul_le_mul (by linarith) hF hF0 (by positivity)
    nlinarith
  have FNu : FN ≤ 21 * q ^ 5 := by
    have r : √(8 * q ^ 2 * F2 * F2) ≤ 3 * q * F2 := by
      apply Real.sqrt_le_iff.2; constructor; positivity
      nlinarith [mul_nonneg p2.le (sq_nonneg F2)]
    have p : 0 < q ^ 2 + 1 := by positivity
    refine le_of_mul_le_mul_left ?_ p
    have T2 : T ≤ 2 * q ^ 3 := by nlinarith
    have a1 : 2 * T * T ≤ 2 * (2 * q ^ 3) * (2 * q ^ 3) := by gcongr
    have a2 := mul_le_mul_of_nonneg_left a1 q0.le
    have a3 := mul_le_mul_of_nonneg_left (r.trans (mul_le_mul_of_nonneg_left hF (by positivity : 0 ≤ 3 * q))) p.le
    nlinarith
  have KKu : KK ≤ 22 * q ^ 5 := by
    have : q ^ 4 ≤ q ^ 5 := pow_le_pow_right₀ q1 (by norm_num)
    linarith
  have SDu : SD ≤ 20 * q ^ 7 := by
    have a1 : (q * (q + 1)) ^ 2 ≤ (2 * q ^ 2) ^ 2 := pow_le_pow_left₀ (by positivity) qq 2
    have a2 := mul_le_mul n15 a1 (by positivity) (by positivity : 0 ≤ 5 * q ^ 3)
    nlinarith
  have N0 : 0 ≤ N := by linarith
  have N2 : N ^ 2 ≤ 25 * q ^ 6 := by
    have := pow_le_pow_left₀ N0 hN2 2; nlinarith
  have R : N ^ 2 * (SD + 2 * N ^ 2 + (q + 1) ^ 2 * KK) ≤ 25 * q ^ 6 * (158 * q ^ 7) := by
    have a1 : (q + 1) ^ 2 * KK ≤ 88 * q ^ 7 := by
      have : (q + 1) ^ 2 ≤ 4 * q ^ 2 := by nlinarith
      have b1 := mul_le_mul_of_nonneg_left KKu (sq_nonneg (q + 1))
      have b2 := mul_le_mul_of_nonneg_right this (by positivity : 0 ≤ 22 * q ^ 5)
      nlinarith
    have a2 : SD + 2 * N ^ 2 + (q + 1) ^ 2 * KK ≤ 158 * q ^ 7 := by linarith
    exact (mul_le_mul_of_nonneg_left a2 (sq_nonneg N)).trans (mul_le_mul_of_nonneg_right N2 (by positivity))
  have L : ε * q ^ 7 / 8 ≤ SD - Ex := by
    have := mul_le_mul_of_nonneg_right hq1 p6.le
    nlinarith
  have L2 : (ε * q ^ 7 / 8) ^ 2 ≤ (SD - Ex) ^ 2 := pow_le_pow_left₀ (by positivity) L 2
  have L3 : ε ^ 2 * q * q ^ 13 ≤ 252800 * q ^ 13 := by nlinarith
  have : 0 < q ^ 13 := by positivity
  nlinarith [mul_le_mul_of_nonneg_right hq' this.le]

end Close

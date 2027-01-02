/-
Numerical facts for the sieve.
-/
import Mathlib

open Finset

namespace MolsParity.Sv

/-- Terms of the omitted layers decay geometrically. -/
theorem geo (t : ℕ) :
    (8 : ℝ) ^ (43 + 2 * t) / (43 + 2 * t).factorial ≤ (8 ^ 43 / (43 : ℕ).factorial) / 2 ^ t := by
  induction t with
  | zero => simp
  | succ t ih =>
    have e : 43 + 2 * (t + 1) = (43 + 2 * t + 1) + 1 := by ring
    rw [e, Nat.factorial_succ, Nat.factorial_succ, pow_succ, pow_succ]
    have hf : (0 : ℝ) < (43 + 2 * t).factorial := by positivity
    have h1 : (64 : ℝ) ≤ (43 + 2 * t + 1 + 1 : ℕ) * (43 + 2 * t + 1 : ℕ) / 2 := by
      push_cast; nlinarith [(Nat.cast_nonneg t : (0 : ℝ) ≤ t)]
    push_cast at ih h1 ⊢
    have hA : (0 : ℝ) < (43 + 2 * t + 1 + 1) * (43 + 2 * t + 1) := by positivity
    calc (8 : ℝ) ^ (43 + 2 * t) * 8 * 8 / ((43 + 2 * t + 1 + 1) * ((43 + 2 * t + 1) * (43 + 2 * t).factorial))
        = ((8 : ℝ) ^ (43 + 2 * t) / (43 + 2 * t).factorial) * (64 / ((43 + 2 * t + 1 + 1) * (43 + 2 * t + 1))) := by
          field_simp; ring
      _ ≤ ((8 ^ 43 / (43 : ℕ).factorial) / 2 ^ t) * (1 / 2) := by
          apply mul_le_mul ih _ (by positivity) (by positivity)
          rw [div_le_div_iff₀ hA (by norm_num)]; linarith
      _ = _ := by rw [pow_succ]; ring

theorem geo_sum (J : ℕ) :
    ∑ j ∈ range (J + 1), (8 : ℝ) ^ (2 * (21 + (J - j)) + 1) / (2 * (21 + (J - j)) + 1).factorial ≤
      2 * ((8 : ℝ) ^ 43 / ((43 : ℕ).factorial : ℝ)) := by
  have e : ∀ j ∈ range (J + 1), (8 : ℝ) ^ (2 * (21 + (J - j)) + 1) / (2 * (21 + (J - j)) + 1).factorial =
      (fun t : ℕ => (8 : ℝ) ^ (43 + 2 * t) / (43 + 2 * t).factorial) (J - j) := by
    intro j _; simp only; rw [show 2 * (21 + (J - j)) + 1 = 43 + 2 * (J - j) by ring]
  rw [sum_congr rfl e]
  have r := sum_range_reflect (fun t : ℕ => (8 : ℝ) ^ (43 + 2 * t) / (43 + 2 * t).factorial) (J + 1)
  simp only [Nat.add_sub_cancel] at r
  rw [r]
  calc ∑ t ∈ range (J + 1), (8 : ℝ) ^ (43 + 2 * t) / (43 + 2 * t).factorial
      ≤ ∑ t ∈ range (J + 1), ((8 : ℝ) ^ 43 / ((43 : ℕ).factorial : ℝ)) * (1 / 2) ^ t := by
        refine sum_le_sum fun t _ => (geo t).trans (le_of_eq ?_)
        rw [one_div_pow, div_eq_mul_one_div]
    _ = ((8 : ℝ) ^ 43 / ((43 : ℕ).factorial : ℝ)) * ∑ t ∈ range (J + 1), (1 / 2 : ℝ) ^ t := by rw [mul_sum]
    _ ≤ ((8 : ℝ) ^ 43 / ((43 : ℕ).factorial : ℝ)) * 2 := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        rw [geom_sum_eq (by norm_num)]
        have : 0 < (1 / 2 : ℝ) ^ (J + 1) := by positivity
        rw [div_le_iff_of_neg (by norm_num)]; linarith
    _ = _ := by ring

theorem small_const : 4 * (3 : ℝ) ^ 24 * 8 ^ 43 ≤ (43 : ℕ).factorial := by
  rw [Nat.factorial]; norm_num [Nat.factorial]

theorem wt_sum (c J : ℕ) : ∑ j ∈ range (J + 1), 2 ^ j * (c + 2 * (J - j)) + (c + 2 * J + 4) = 2 ^ (J + 1) * (c + 2) := by
  induction J with
  | zero => simp; ring
  | succ J ih =>
    rw [sum_range_succ]
    have : ∑ j ∈ range (J + 1), 2 ^ j * (c + 2 * (J + 1 - j)) =
        ∑ j ∈ range (J + 1), 2 ^ j * (c + 2 * (J - j)) + 2 * ∑ j ∈ range (J + 1), 2 ^ j := by
      rw [mul_sum, ← sum_add_distrib]
      refine sum_congr rfl fun j hj => ?_
      rw [mem_range] at hj
      rw [show J + 1 - j = (J - j) + 1 by omega]; ring
    rw [this, Nat.geomSum_eq (le_refl 2)]
    have h2 : 1 ≤ 2 ^ (J + 1) := Nat.one_le_two_pow
    have h3 : (2 : ℕ) ^ (J + 1 + 1) = 2 * 2 ^ (J + 1) := by ring
    simp only [Nat.sub_self, mul_zero, add_zero, show (2 : ℕ) - 1 = 1 from rfl, Nat.div_one] at *
    rw [h3]
    have : 2 ^ (J + 1) * (c + 2) = ∑ j ∈ range (J + 1), 2 ^ j * (c + 2 * (J - j)) + (c + 2 * J + 4) := ih.symm
    zify [h2] at this ⊢
    nlinarith

theorem big (J : ℕ) (hJ : 9 ≤ J) : 2 * (J + 2) * 3 ^ (24 * (J + 1)) < 2 ^ (2 ^ J) := by
  have h1 : 40 * J + 41 < 2 ^ J := by
    induction J, hJ using Nat.le_induction with
    | base => norm_num
    | succ J _ ih => rw [pow_succ]; omega
  have h2 : 2 * (J + 2) ≤ 2 ^ (J + 2) := by
    have := Nat.lt_two_pow_self (n := J + 1)
    rw [pow_succ]; omega
  have h3 : (3 : ℕ) ^ 24 < 2 ^ 39 := by norm_num
  have h4 : (3 : ℕ) ^ (24 * (J + 1)) ≤ 2 ^ (39 * (J + 1)) := by
    rw [pow_mul, pow_mul]; exact Nat.pow_le_pow_left h3.le _
  calc 2 * (J + 2) * 3 ^ (24 * (J + 1)) ≤ 2 ^ (J + 2) * 2 ^ (39 * (J + 1)) := Nat.mul_le_mul h2 h4
    _ = 2 ^ (40 * J + 41) := by rw [← pow_add]; ring_nf
    _ < 2 ^ (2 ^ J) := Nat.pow_lt_pow_right (by norm_num) h1

end MolsParity.Sv

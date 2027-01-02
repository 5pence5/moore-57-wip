import HamiltonSRG.TwoWeight

/-! # The total weight of all positions -/

namespace HamSRG
open Finset

/-- Every position sees each distance round the circle once. -/
theorem S_range {R : Type*} [CommRing R] (k : ℕ) (f : ℕ → R) :
    S k f (range k) = k * ∑ j ∈ range (k - 1), f (min (j + 1) (k - (j + 1))) := by
  unfold S
  have row : ∀ x ∈ range k, (∑ y ∈ range k, if x = y then (0 : R) else f (cd k x y)) =
      ∑ j ∈ range (k - 1), f (min (j + 1) (k - (j + 1))) := by
    intro x hx
    obtain ⟨m, hm⟩ : ∃ m, k = x + 1 + m := ⟨k - (x + 1), by have := mem_range.1 hx; omega⟩
    have h1 : (∑ y ∈ range k, if x = y then (0 : R) else f (cd k x y)) =
        ∑ y ∈ range x, f (cd k x y) + ∑ j ∈ range m, f (cd k x (x + 1 + j)) := by
      conv_lhs => rw [hm]
      rw [sum_range_add, sum_range_succ, ite_eq_left rfl, add_zero, ← hm]
      congr 1
      · exact sum_congr rfl fun y hy => ite_eq_right (by have := mem_range.1 hy; omega)
      · exact sum_congr rfl fun y hy => ite_eq_right (by omega)
    have h2 : ∑ y ∈ range x, f (cd k x y) =
        ∑ j ∈ range x, f (min (j + 1) (k - (j + 1))) := by
      rw [← sum_range_reflect]
      refine sum_congr rfl fun j hj => ?_
      have := mem_range.1 hj
      congr 1; unfold cd; omega
    have h3 : ∑ j ∈ range m, f (cd k x (x + 1 + j)) =
        ∑ j ∈ range m, f (min (x + j + 1) (k - (x + j + 1))) := by
      rw [← sum_range_reflect]
      refine sum_congr rfl fun j hj => ?_
      have := mem_range.1 hj
      congr 1; unfold cd; omega
    rw [h1, h2, h3, show k - 1 = x + m by omega, sum_range_add]
  rw [sum_congr rfl row, sum_const, card_range, nsmul_eq_mul]

theorem sum_third {k : ℕ} (hk : 1 ≤ k) : 2 * (k : ℝ) ^ 2 / 9 - 2 / 9 ≤
    ∑ j ∈ range (k - 1), min ((min (j + 1) (k - (j + 1)) : ℕ) : ℝ) (k / 3) := by
  obtain ⟨a, b, hb, rfl⟩ : ∃ a b, b < 3 ∧ k = 3 * a + b :=
    ⟨k / 3, k % 3, Nat.mod_lt _ (by norm_num), (Nat.div_add_mod k 3).symm⟩
  have tri : ∑ j ∈ range a, ((j : ℝ) + 1) = a * (a + 1) / 2 := by
    clear hk
    induction a with
    | zero => simp
    | succ a ih => rw [sum_range_succ, ih]; push_cast; ring
  rcases Nat.eq_zero_or_pos (a + b - 1) with z | _
  · have : (a = 0 ∧ b = 1) ∨ (a = 1 ∧ b = 0) := by omega
    rcases this with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · norm_num
    · norm_num [sum_range_succ]
  obtain ⟨c, hc⟩ : ∃ c, a + b = c + 1 := ⟨a + b - 1, by omega⟩
  have cR : (a : ℝ) + b = c + 1 := by exact_mod_cast hc
  have b0 : (0 : ℝ) ≤ b := by positivity
  rw [show 3 * a + b - 1 = a + c + a by omega, sum_range_add, sum_range_add]
  have s1 : ∑ j ∈ range a, min ((min (j + 1) (3 * a + b - (j + 1)) : ℕ) : ℝ)
      (((3 * a + b : ℕ) : ℝ) / 3) = a * (a + 1) / 2 := by
    rw [← tri]
    refine sum_congr rfl fun j hj => ?_
    have := mem_range.1 hj
    have jR : (j : ℝ) + 1 ≤ a := by exact_mod_cast this
    rw [show min (j + 1) (3 * a + b - (j + 1)) = j + 1 by omega]
    push_cast
    exact min_eq_left (by linarith)
  have s2 : ∑ j ∈ range c, min ((min (a + j + 1) (3 * a + b - (a + j + 1)) : ℕ) : ℝ)
      (((3 * a + b : ℕ) : ℝ) / 3) = c * (((3 * a + b : ℕ) : ℝ) / 3) := by
    rw [← nsmul_eq_mul]
    nth_rewrite 2 [← card_range c]
    rw [← sum_const]
    refine sum_congr rfl fun j hj => min_eq_right ?_
    have := mem_range.1 hj
    have h : a + 1 ≤ min (a + j + 1) (3 * a + b - (a + j + 1)) := by omega
    have hR : (a : ℝ) + 1 ≤ ((min (a + j + 1) (3 * a + b - (a + j + 1)) : ℕ) : ℝ) := by
      exact_mod_cast h
    have bR : (b : ℝ) ≤ 2 := by exact_mod_cast (by omega : b ≤ 2)
    refine le_trans ?_ hR
    push_cast; linarith
  have s3 : ∑ j ∈ range a, min ((min (a + c + j + 1) (3 * a + b - (a + c + j + 1)) : ℕ) : ℝ)
      (((3 * a + b : ℕ) : ℝ) / 3) = a * (a + 1) / 2 := by
    rw [← tri, ← sum_range_reflect]
    refine sum_congr rfl fun j hj => ?_
    have := mem_range.1 hj
    have jR : (j : ℝ) + 1 ≤ a := by exact_mod_cast this
    rw [show min (a + c + (a - 1 - j) + 1) (3 * a + b - (a + c + (a - 1 - j) + 1)) = j + 1 by omega]
    push_cast
    exact min_eq_left (by linarith)
  rw [s1, s2, s3]
  have hcR : (c : ℝ) = a + b - 1 := by linarith
  rw [hcR]; push_cast
  interval_cases b <;> push_cast <;> nlinarith

/-- **(e)** -/
theorem S_third_range {k : ℕ} (hk : 2 ≤ k) : -(k : ℝ) ^ 2 / 3 + 7 * k / 9 - 4 / 9 ≤
    S k (fun g => 2 * min ((g : ℝ) / k) (1 / 3) - 2 / 3 - 1 / 9) (range k) := by
  have k0 : (0 : ℝ) < k := by exact_mod_cast (by omega : 0 < k)
  rw [S_range, mul_sum]
  have e : ∀ j ∈ range (k - 1), (k : ℝ) * (2 * min (((min (j + 1) (k - (j + 1)) : ℕ) : ℝ) / k)
      (1 / 3) - 2 / 3 - 1 / 9) =
      2 * min ((min (j + 1) (k - (j + 1)) : ℕ) : ℝ) (k / 3) - 7 / 9 * k := by
    intro j _
    have : min (((min (j + 1) (k - (j + 1)) : ℕ) : ℝ) / k) (1 / 3) =
        min ((min (j + 1) (k - (j + 1)) : ℕ) : ℝ) (k / 3) / k := by
      rw [← min_div_div_right k0.le]; congr 1; field_simp
    rw [this]; field_simp; ring
  rw [sum_congr rfl e, sum_sub_distrib, ← mul_sum, sum_const, card_range, nsmul_eq_mul,
    Nat.cast_sub (by omega)]
  have := sum_third (k := k) (by omega)
  push_cast at this ⊢
  nlinarith

/-- **(f)** -/
theorem S_W26 : S 26 W26 (range 26) = -91962 := by rw [S_range]; decide
theorem S_nine : S 26 (fun g => min ((g : ℤ) - 9) 0) (range 26) = -1872 := by rw [S_range]; decide
theorem S_W10 : S 10 W10 (range 10) = -740 := by rw [S_range]; decide

end HamSRG

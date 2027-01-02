import Mathlib

/-! # Parameters with `μ = 2` that the general count does not settle -/

namespace HamSRG
open Finset

theorem two_params {v k l r n f X : ℕ} (hr : 1 ≤ r) (hn : 1 ≤ n) (ek : k = 2 + r * n)
    (el : l + n = 2 + r) (mult : (r + n) * f + k = n * (v - 1))
    (p : (k : ℝ) * (k - l - 1) = (v - k - 1) * 2) (hv : 2 * k + 2 ≤ v)
    (hX : (k + n) * X ≤ n * v) (h5 : k ^ 2 + 5 * k + 9 * l * k + 45 ≤ 18 * X)
    (h6 : l = 0 → 12 ≤ k → k ^ 2 + 17 * k + 21 ≤ 18 * X) :
    (v = 16 ∧ k = 5 ∧ l = 0) ∨ (v = 56 ∧ k = 10 ∧ l = 0) ∨ (v = 352 ∧ k = 26 ∧ l = 0) := by
  have pz : (k : ℤ) * (k - l - 1) = (v - k - 1) * 2 := by exact_mod_cast p
  have ekz : (k : ℤ) = 2 + r * n := by exact_mod_cast ek
  have elz : (l : ℤ) = 2 + r - n := by have : (l : ℤ) + n = 2 + r := by exact_mod_cast el
                                       linarith
  have v2 : 2 * (v : ℤ) = (k + n) * (k - r) := by
    rw [elz] at pz; rw [ekz] at pz ⊢; linear_combination (-1) * pz
  have X2 : 2 * (X : ℤ) ≤ n * (k - r) := by
    have h : ((k : ℤ) + n) * X ≤ n * v := by exact_mod_cast hX
    have pos : (0 : ℤ) < k + n := by positivity
    refine le_of_mul_le_mul_left ?_ pos
    nlinarith
  have r0 : (1 : ℤ) ≤ r := by exact_mod_cast hr
  have n0 : (1 : ℤ) ≤ n := by exact_mod_cast hn
  have h5z : (k : ℤ) ^ 2 + 5 * k + 9 * l * k + 45 ≤ 18 * X := by exact_mod_cast h5
  rcases Nat.eq_zero_or_pos l with rfl | hl
  · obtain rfl : n = r + 2 := by omega
    have hvv : v - 1 = k + k * (k - 1) / 2 := by
      have k1 : ((k - 1 : ℕ) : ℤ) = k - 1 := by omega
      have : ((k * (k - 1) : ℕ) : ℤ) = (v - k - 1) * 2 := by
        push_cast [k1]; push_cast at pz; linarith
      omega
    by_cases r5 : 6 ≤ r
    · exfalso
      have h := h6 rfl (by nlinarith)
      have hz : (k : ℤ) ^ 2 + 17 * k + 21 ≤ 18 * X := by exact_mod_cast h
      have r6 : (6 : ℤ) ≤ r := by exact_mod_cast r5
      rw [ekz] at hz X2
      push_cast at hz X2
      have q : (r : ℤ) * (r + 2) * ((r - 6) * (r - 1)) ≥ 0 := by
        have : (0 : ℤ) ≤ r - 6 := by linarith
        have : (0 : ℤ) ≤ r - 1 := by linarith
        positivity
      nlinarith [mul_nonneg (sub_nonneg.2 r6) (sub_nonneg.2 r6),
        mul_nonneg (mul_nonneg (sub_nonneg.2 r6) (sub_nonneg.2 r6)) (sub_nonneg.2 r6)]
    · have : r ≤ 5 := by omega
      subst ek
      interval_cases r <;> simp_all <;> omega
  · exfalso
    have nr : n ≤ r + 1 := by omega
    have key : (k : ℤ) * (k + 23 + 9 * r - 18 * n) + 9 * r * n + 45 ≤ 0 := by
      rw [elz] at h5z; nlinarith
    by_cases r8 : 8 ≤ r
    · have r8 : (8 : ℤ) ≤ r := by exact_mod_cast r8
      have nr : (n : ℤ) ≤ r + 1 := by exact_mod_cast nr
      have E : (0 : ℤ) ≤ k + 23 + 9 * r - 18 * n := by
        rw [ekz]
        by_cases h18 : (18 : ℤ) ≤ r
        · nlinarith
        · nlinarith [mul_nonneg (by linarith : (0 : ℤ) ≤ 18 - r) (sub_nonneg.2 nr)]
      have k0 : (0 : ℤ) ≤ k := by positivity
      have := mul_nonneg k0 E
      nlinarith
    · rw [ekz] at key
      have : r ≤ 7 := by omega
      have : n ≤ 8 := by omega
      interval_cases r <;> interval_cases n <;> omega

/-- `c` sets of six points, two of them sharing at most two, need `18c/(c+2)` points. -/
theorem cs_arc {ι : Type*} (T : Finset ι) (e : ι → ℕ) (c : ℕ) (h1 : ∑ j ∈ T, e j = 6 * c)
    (h2 : ∑ j ∈ T, e j * (e j - 1) ≤ 2 * c * (c - 1)) : 18 * c ≤ #T * (c + 2) := by
  rcases c with _ | c
  · simp
  have sq : ∑ j ∈ T, e j ^ 2 = ∑ j ∈ T, e j * (e j - 1) + ∑ j ∈ T, e j := by
    rw [← sum_add_distrib]
    refine sum_congr rfl fun j _ => ?_
    rcases e j with _ | m
    · simp
    · simp; ring
  have cs := sq_sum_le_card_mul_sum_sq (s := T) (f := e)
  rw [sq, h1] at cs
  rw [Nat.add_sub_cancel] at h2
  have := Nat.mul_le_mul_left #T (Nat.add_le_add_right h2 (6 * (c + 1)))
  have pos : 0 < 2 * (c + 1) := by omega
  refine Nat.le_of_mul_le_mul_left ?_ pos
  nlinarith

/-- At least 24 pairs in 26 arcs need more than 39 zeros. -/
theorem count_352 (cc n : Fin 26 → ℕ) (h1 : ∀ i, n i + cc i ≤ 25)
    (h2 : ∀ i, 18 * cc i ≤ n i * (cc i + 2)) (h3 : 24 ≤ ∑ i, cc i) (h4 : ∑ i, n i ≤ 39) :
    False := by
  have fin : ∀ c ≤ 25, ∀ m ≤ 25, m + c ≤ 25 → 18 * c ≤ m * (c + 2) → c ≠ 0 →
      c ≤ 10 ∧ c + 5 ≤ m ∧ (4 ≤ c → c + 20 ≤ 2 * m) := by
    intro c hc m hm h1 h2 h3
    interval_cases c <;> omega
  have key : ∀ i, cc i ≠ 0 → cc i ≤ 10 ∧ cc i + 5 ≤ n i ∧ (4 ≤ cc i → cc i + 20 ≤ 2 * n i) :=
    fun i h => fin _ (by have := h1 i; omega) _ (by have := h1 i; omega) (h1 i) (h2 i) h
  let A : Finset (Fin 26) := univ.filter fun i => cc i ≠ 0
  have hA : ∀ i ∈ A, cc i ≠ 0 := fun i hi => (mem_filter.1 hi).2
  have sA : ∑ i ∈ A, cc i = ∑ i, cc i := sum_filter_ne_zero _
  have nA : ∑ i ∈ A, n i ≤ ∑ i, n i := sum_le_sum_of_subset (subset_univ _)
  have ten : ∑ i ∈ A, cc i ≤ #A * 10 := by
    rw [← smul_eq_mul]; exact sum_le_card_nsmul _ _ _ fun i hi => (key i (hA i hi)).1
  by_cases h : 4 ≤ #A
  · have : ∑ i ∈ A, (cc i + 5) ≤ ∑ i ∈ A, n i := sum_le_sum fun i hi => (key i (hA i hi)).2.1
    rw [sum_add_distrib, sum_const, smul_eq_mul] at this
    omega
  · have four : ∀ i ∈ A, 4 ≤ cc i := by
      intro i hi
      have a := add_sum_erase A cc hi
      have b : ∑ j ∈ A.erase i, cc j ≤ #(A.erase i) * 10 := by
        rw [← smul_eq_mul]
        exact sum_le_card_nsmul _ _ _ fun j hj => (key j (hA j (mem_of_mem_erase hj))).1
      rw [card_erase_of_mem hi] at b
      omega
    have : ∑ i ∈ A, (cc i + 20) ≤ ∑ i ∈ A, 2 * n i :=
      sum_le_sum fun i hi => (key i (hA i hi)).2.2 (four i hi)
    rw [sum_add_distrib, sum_const, smul_eq_mul, ← mul_sum] at this
    omega

end HamSRG

import ExtremalCovers.Tree

/-! Where the roots of `F_m` are. -/

open Real

namespace ExtremalCovers

lemma ev_trig {q : ℝ} (hq : 0 < q) (φ : ℝ) (j : ℕ) :
    q * ev q (2 * √q * cos φ) (j + 1) * sin φ
      = √q ^ (j + 1) * (q * sin ((j + 2) * φ) - sin (j * φ)) := by
  have hs : √q ^ 2 = q := sq_sqrt hq.le
  have h2 : sin (2 * φ) = 2 * sin φ * cos φ := sin_two_mul φ
  have h3 : ∀ a : ℝ, sin ((a + 1) * φ) + sin ((a - 1) * φ) = 2 * cos φ * sin (a * φ) := by
    intro a
    rw [show (a + 1) * φ = a * φ + φ by ring, show (a - 1) * φ = a * φ - φ by ring,
      sin_add, sin_sub]; ring
  induction j using Nat.strong_induction_on with
  | _ j ih =>
    match j with
    | 0 =>
      simp only [zero_add, ev_one, pow_one, Nat.cast_zero, zero_mul, sin_zero, h2]; ring
    | 1 =>
      have := h3 2
      norm_num at this
      have e : sin (3 * φ) = 2 * cos φ * (2 * sin φ * cos φ) - sin φ := by rw [← h2]; linarith
      simp only [show 1 + 1 = 0 + 2 from rfl, ev_succ, zero_add, ev_one, ev_zero, bb, Nat.cast_one]
      norm_num
      rw [e]
      have c := sin_sq_add_cos_sq φ
      linear_combination (4 * q * cos φ ^ 2 * sin φ - 2 * cos φ * (2 * sin φ * cos φ) * q
         + q * sin φ + sin φ) * hs
    | j + 2 =>
      have a := ih (j + 1) (by omega)
      have b := ih j (by omega)
      have c := h3 (j + 3)
      have d := h3 (j + 1)
      rw [ev_succ q _ (j + 1)]
      simp only [bb]
      push_cast at *
      rw [show (j : ℝ) + 3 + 1 = j + 2 + 2 by ring, show (j : ℝ) + 3 - 1 = j + 2 by ring] at c
      rw [show (j : ℝ) + 1 + 1 = j + 2 by ring, show (j : ℝ) + 1 - 1 = j by ring] at d
      rw [show (j : ℝ) + 1 + 2 = j + 3 by ring] at a
      have e1 : √q ^ (j + 2 + 1) = √q ^ (j + 1) * q := by
        linear_combination √q ^ (j + 1) * hs
      have e2 : √q * √q ^ (j + 1 + 1) = √q ^ (j + 1) * q := by
        linear_combination √q ^ (j + 1) * hs
      rw [e1]
      linear_combination 2 * √q * cos φ * a - q * b - √q ^ (j + 1) * q * (q * c - d)
        + (q * sin ((j + 3) * φ) - sin ((j + 1) * φ)) * 2 * cos φ * e2

/-- the root with index `i` lies just below the angle `iπ/n` -/
lemma locate {q : ℝ} (hq : 2 ≤ q) {n i : ℕ} (hi : 1 ≤ i) (hn : 2 * i < n) :
    ∃ φ : ℝ, i * π / n - π / (2 * n * q) < φ ∧ φ < i * π / n ∧
      q * sin (n * φ) - sin ((n - 2) * φ) = 0 := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hq0 : 0 < q := by linarith
  have hpi := pi_pos
  have hi' : (1 : ℝ) ≤ i := by exact_mod_cast hi
  have hin : 2 * (i : ℝ) < n := by exact_mod_cast hn
  set g : ℝ → ℝ := fun φ => cos (i * π) * (q * sin (n * φ) - sin ((n - 2) * φ)) with hg
  have hc2 : cos (i * π) * cos (i * π) = 1 := by
    rw [cos_nat_mul_pi, ← mul_pow]; norm_num
  have hs0 : sin (i * π) = 0 := sin_nat_mul_pi i
  have key : ∀ y, cos (i * π) * sin (i * π - y) = - sin y := by
    intro y; rw [sin_sub, hs0]; linear_combination (-sin y) * hc2
  have hcont : Continuous g := by fun_prop
  have hlt : i * π / n - π / (2 * n * q) < i * π / n := by
    have : 0 < π / (2 * n * q) := by positivity
    linarith
  have hb : 0 < g (i * π / n) := by
    have e1 : (n : ℝ) * (i * π / n) = i * π - 0 := by field_simp; ring
    have e2 : ((n : ℝ) - 2) * (i * π / n) = i * π - 2 * i * π / n := by field_simp
    have : g (i * π / n) = sin (2 * i * π / n) := by
      simp only [hg]
      rw [mul_sub, mul_left_comm, e1, e2, key, key, sin_zero]; ring
    rw [this]
    apply sin_pos_of_pos_of_lt_pi (by positivity)
    rw [div_lt_iff₀ hn0]; nlinarith
  have ha : g (i * π / n - π / (2 * n * q)) < 0 := by
    have e1 : (n : ℝ) * (i * π / n - π / (2 * n * q)) = i * π - π / (2 * q) := by field_simp
    simp only [hg]
    rw [mul_sub, mul_left_comm, e1, key]
    have h1 : 2 / π * (π / (2 * q)) < sin (π / (2 * q)) := by
      apply mul_lt_sin (by positivity)
      apply div_lt_div_of_pos_left hpi (by norm_num) (by linarith)
    have h2 : 2 / π * (π / (2 * q)) = 1 / q := by field_simp
    rw [h2, div_lt_iff₀ hq0] at h1
    have h3 : |cos (i * π) * sin ((n - 2) * (i * π / n - π / (2 * n * q)))| ≤ 1 := by
      rw [abs_mul]; exact mul_le_one₀ (abs_cos_le_one _) (abs_nonneg _) (abs_sin_le_one _)
    have := (abs_le.1 h3).1
    linarith
  obtain ⟨φ, hφ, h0⟩ := intermediate_value_Ioo hlt.le hcont.continuousOn ⟨ha, hb⟩
  refine ⟨φ, hφ.1, hφ.2, ?_⟩
  have h1 : cos (i * π) ≠ 0 := fun h => by rw [h] at hc2; simp at hc2
  exact (mul_eq_zero.1 h0).resolve_left h1

/-- the located angles give roots of `F_{n-1}` -/
lemma root_of_angle {q : ℝ} (hq : 0 < q) {m : ℕ} {φ : ℝ} (h0 : 0 < φ) (h1 : φ < π / 2)
    (h : q * sin ((m + 1 + 1 : ℕ) * φ) - sin (((m + 1 + 1 : ℕ) - 2) * φ) = 0) :
    ev q (2 * √q * cos φ) (m + 1) = 0 := by
  have := ev_trig hq φ m
  push_cast at h
  rw [show (m : ℝ) + 1 + 1 = m + 2 by ring, show (m : ℝ) + 2 - 2 = m by ring] at h
  rw [h, mul_zero] at this
  have hs : sin φ ≠ 0 := (sin_pos_of_pos_of_lt_pi h0 (by linarith)).ne'
  simpa [hq.ne', hs] using this

end ExtremalCovers

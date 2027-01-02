import Mathlib
/-! The random choice, done by counting. -/
open Finset Real
namespace Copies

/-- If every line of `L` meets every class in at most two points and meets all classes together in at
most `|A|` points, then `m` classes (repetition allowed) can be chosen so that every line gets
fewer than `m + t` points. -/
theorem exists_choice {A L : Type*} [Fintype A] [DecidableEq A] [Nonempty A] [Fintype L] (X : L → A → ℕ)
    (h2 : ∀ l a, X l a ≤ 2) (hs : ∀ l, ∑ a, X l a ≤ Fintype.card A) (m : ℕ) (hm : 0 < m)
    (t : ℝ) (ht : 0 ≤ t) (hL : (Fintype.card L : ℝ) * exp (-(t ^ 2 / (2 * m))) < 1) :
    ∃ f : Fin m → A, ∀ l, ((∑ i, X l (f i) : ℕ) : ℝ) < m + t := by
  by_contra hc
  push Not at hc
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  set lam : ℝ := t / m with hlam
  have hl0 : 0 ≤ lam := by positivity
  have hA : (0 : ℝ) < Fintype.card A := by exact_mod_cast Fintype.card_pos
  -- one line
  have one : ∀ l, ∑ a, exp (lam * ((X l a : ℝ) - 1)) ≤ Fintype.card A * exp (lam ^ 2 / 2) := by
    intro l
    have p : ∀ a, exp (lam * ((X l a : ℝ) - 1)) ≤ cosh lam + ((X l a : ℝ) - 1) * sinh lam := by
      intro a
      have := h2 l a
      interval_cases h : X l a
      · have : exp (lam * (((0 : ℕ) : ℝ) - 1)) = cosh lam - sinh lam := by
          rw [cosh_sub_sinh]; congr 1; push_cast; ring
        rw [this]; push_cast; linarith
      · simp [one_le_cosh]
      · have : exp (lam * (((2 : ℕ) : ℝ) - 1)) = cosh lam + sinh lam := by
          rw [cosh_add_sinh]; congr 1; push_cast; ring
        rw [this]; push_cast; linarith
    have s : ∑ a, ((X l a : ℝ) - 1) ≤ 0 := by
      have : (∑ a, (X l a : ℝ)) ≤ Fintype.card A := by exact_mod_cast hs l
      simp only [sum_sub_distrib, sum_const, card_univ, nsmul_eq_mul, mul_one]
      linarith
    calc _ ≤ ∑ a, (cosh lam + ((X l a : ℝ) - 1) * sinh lam) := sum_le_sum fun a _ => p a
      _ = Fintype.card A * cosh lam + (∑ a, ((X l a : ℝ) - 1)) * sinh lam := by
        rw [sum_add_distrib, sum_mul]; simp
      _ ≤ Fintype.card A * cosh lam := by
        have := mul_nonpos_of_nonpos_of_nonneg s (sinh_nonneg_iff.2 hl0)
        linarith
      _ ≤ _ := mul_le_mul_of_nonneg_left (cosh_le_exp_half_sq lam) hA.le
  -- all choices
  have tot : ∀ l, ∑ f : Fin m → A, exp (lam * ((∑ i, X l (f i) : ℕ) - (m : ℝ)))
      ≤ (Fintype.card A : ℝ) ^ m * exp (m * (lam ^ 2 / 2)) := by
    intro l
    have e : ∀ f : Fin m → A, exp (lam * ((∑ i, X l (f i) : ℕ) - (m : ℝ)))
        = ∏ i, exp (lam * ((X l (f i) : ℝ) - 1)) := by
      intro f
      rw [← exp_sum, ← mul_sum]
      congr 2
      push_cast
      simp
    simp_rw [e]
    have := Finset.prod_univ_sum (fun _ : Fin m => (univ : Finset A))
      (fun _ a => exp (lam * ((X l a : ℝ) - 1)))
    rw [Fintype.piFinset_univ] at this
    rw [← this, prod_const, card_univ, Fintype.card_fin, exp_natCast_mul, ← mul_pow]
    exact pow_le_pow_left₀ (sum_nonneg fun _ _ => (exp_pos _).le) (one l) m
  have low : (Fintype.card A : ℝ) ^ m * exp (lam * t) ≤
      ∑ f : Fin m → A, ∑ l, exp (lam * ((∑ i, X l (f i) : ℕ) - (m : ℝ))) := by
    have : ∀ f : Fin m → A, exp (lam * t) ≤ ∑ l, exp (lam * ((∑ i, X l (f i) : ℕ) - (m : ℝ))) := by
      intro f
      obtain ⟨l, hl⟩ := hc f
      refine le_trans ?_ (single_le_sum (f := fun l => exp (lam * ((∑ i, X l (f i) : ℕ) - (m : ℝ))))
        (fun _ _ => (exp_pos _).le) (mem_univ l))
      apply exp_le_exp.2
      apply mul_le_mul_of_nonneg_left _ hl0
      linarith
    calc _ = ∑ _f : Fin m → A, exp (lam * t) := by simp
      _ ≤ _ := sum_le_sum fun f _ => this f
  rw [sum_comm] at low
  have up := low.trans (sum_le_sum fun l _ => tot l)
  rw [sum_const, card_univ, nsmul_eq_mul] at up
  have hp : (0 : ℝ) < (Fintype.card A : ℝ) ^ m := by positivity
  have k : exp (lam * t) ≤ Fintype.card L * exp (m * (lam ^ 2 / 2)) := by
    have : (Fintype.card A : ℝ) ^ m * exp (lam * t) ≤
        (Fintype.card A : ℝ) ^ m * (Fintype.card L * exp (m * (lam ^ 2 / 2))) := by
      linarith [up]
    exact le_of_mul_le_mul_left this hp
  have e1 : exp (m * (lam ^ 2 / 2)) = exp (lam * t) * exp (-(t ^ 2 / (2 * m))) := by
    rw [← exp_add]; congr 1; rw [hlam]; field_simp; ring
  rw [e1] at k
  have := exp_pos (lam * t)
  nlinarith
end Copies

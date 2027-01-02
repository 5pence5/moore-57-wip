import Mathlib

/-!
# The trace argument

`A` and `B` are symmetric 0-1 matrices with zero diagonal, equal constant row sums, and
`A² = c A + e I + μ J`, `B² = c B + e I + μ J`. Put `D = A - B`.
-/

namespace CloseGraphs

open Matrix Finset

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The adjacency matrix of a strongly regular graph, with `c = λ - μ` and `e = k - μ`. -/
structure IsSRG (k c e μ : ℤ) (A : Matrix V V ℤ) : Prop where
  zo : ∀ x y, A x y = 0 ∨ A x y = 1
  symm : ∀ x y, A x y = A y x
  diag : ∀ x, A x x = 0
  row : ∀ x, ∑ y, A x y = k
  sq : ∀ x y, ∑ z, A x z * A z y = c * A x y + (if x = y then e else 0) + μ

variable {k c e μ : ℤ} {A B : Matrix V V ℤ}

/-- number of neighbours of `x` in `A` that are not neighbours in `B` -/
def p (A B : Matrix V V ℤ) (x : V) : ℤ := ∑ y, A x y * (1 - B x y)

/-- entries of `A (A - B)` -/
def w (A B : Matrix V V ℤ) (y x : V) : ℤ := ∑ z, A y z * (A z x - B z x)

theorem p_swap (hA : IsSRG k c e μ A) (hB : IsSRG k c e μ B) (x : V) : p B A x = p A B x := by
  have h1 : p A B x = k - ∑ y, A x y * B x y := by
    rw [p, ← hA.row x, ← sum_sub_distrib]; exact sum_congr rfl fun y _ => by ring
  have h2 : p B A x = k - ∑ y, A x y * B x y := by
    rw [p, ← hB.row x, ← sum_sub_distrib]; exact sum_congr rfl fun y _ => by ring
  rw [h1, h2]

theorem p_nonneg (hA : IsSRG k c e μ A) (hB : IsSRG k c e μ B) (x : V) : 0 ≤ p A B x :=
  sum_nonneg fun y _ => by
    rcases hA.zo x y with h | h <;> rcases hB.zo x y with h' | h' <;> simp [h, h']

theorem p_pos (hA : IsSRG k c e μ A) (hB : IsSRG k c e μ B) {x y : V} (h : A x y ≠ B x y) :
    1 ≤ p A B x := by
  have key : ∀ {A B : Matrix V V ℤ}, IsSRG k c e μ A → IsSRG k c e μ B → A x y = 1 → B x y = 0 →
      1 ≤ p A B x := fun {A B} hA hB h1 h2 => by
    have := single_le_sum (f := fun y => A x y * (1 - B x y)) (fun y _ => by
      rcases hA.zo x y with h | h <;> rcases hB.zo x y with h' | h' <;> simp [h, h']) (mem_univ y)
    simp only [h1, h2, sub_zero, mul_one] at this
    exact this
  rcases hA.zo x y with h1 | h1 <;> rcases hB.zo x y with h2 | h2
  · exact absurd (h1.trans h2.symm) h
  · rw [← p_swap hA hB]; exact key hB hA h2 h1
  · exact key hA hB h1 h2
  · exact absurd (h1.trans h2.symm) h

/-- `Σ_y D_xy² = 2 p_x` -/
theorem sum_sq (hA : IsSRG k c e μ A) (hB : IsSRG k c e μ B) (x : V) :
    ∑ y, (A x y - B x y) ^ 2 = 2 * p A B x := by
  have h := p_swap hA hB x
  have : ∑ y, (A x y - B x y) ^ 2 = p A B x + p B A x := by
    rw [p, p, ← sum_add_distrib]
    refine sum_congr rfl fun y _ => ?_
    rcases hA.zo x y with h | h <;> rcases hB.zo x y with h' | h' <;> simp [h, h']
  rw [this, h]; ring

/-- The entries of `A D` are bounded by the number of changes in one row. -/
theorem w_le (hA : IsSRG k c e μ A) (hB : IsSRG k c e μ B) (y x : V) :
    w A B y x ≤ p A B x - A y x * 0 - (A y x * (1 - B y x)) := by
  have : w A B y x + A y x * (1 - B y x) ≤ p A B x := by
    have h1 : A y x * (1 - B y x) = ∑ z, if z = y then A y x * (1 - B y x) else 0 := by simp
    rw [h1, w, p, ← sum_add_distrib]
    refine sum_le_sum fun z _ => ?_
    rw [hA.symm x z, hB.symm x z]
    split_ifs with hz
    · subst hz; rw [hA.diag]; simp
    · rcases hA.zo z x with h | h <;> rcases hB.zo z x with h' | h' <;>
        rcases hA.zo y z with h'' | h'' <;> simp [h, h', h'']
  linarith

theorem le_w (hA : IsSRG k c e μ A) (hB : IsSRG k c e μ B) (y x : V) :
    -p A B x + B y x * (1 - A y x) ≤ w A B y x := by
  rw [← p_swap hA hB]
  have : B y x * (1 - A y x) - w A B y x ≤ p B A x := by
    have h1 : B y x * (1 - A y x) = ∑ z, if z = y then B y x * (1 - A y x) else 0 := by simp
    rw [h1, w, p, ← sum_sub_distrib]
    refine sum_le_sum fun z _ => ?_
    rw [hA.symm x z, hB.symm x z]
    split_ifs with hz
    · subst hz; rw [hA.diag]; simp
    · rcases hA.zo z x with h | h <;> rcases hB.zo z x with h' | h' <;>
        rcases hA.zo y z with h'' | h'' <;> simp [h, h', h'']
  linarith

/-- `A D + D B = c D` -/
theorem w_add (hA : IsSRG k c e μ A) (hB : IsSRG k c e μ B) (x y : V) :
    w A B y x - w B A x y = c * (A y x - B y x) := by
  have h1 := hA.sq y x
  have h2 := hB.sq y x
  have : w A B y x - w B A x y = ∑ z, A y z * A z x - ∑ z, B y z * B z x := by
    rw [w, w, ← sum_sub_distrib, ← sum_sub_distrib]
    refine sum_congr rfl fun z _ => ?_
    rw [hA.symm z y, hB.symm z y, hB.symm x z]; ring
  rw [this, h1, h2]; ring

/-- the total number of changes, `4 L` in the paper's notation being `2 * tot` -/
def tot (A B : Matrix V V ℤ) : ℤ := ∑ x, p A B x

/-- **The trace identity** `tr(A D B D) = -e tr(D²)`. -/
theorem trace_identity (hA : IsSRG k c e μ A) (hB : IsSRG k c e μ B) :
    ∑ y, ∑ x, w A B y x * w B A x y = 2 * e * tot A B := by
  let D : Matrix V V ℤ := A - B
  have hAs : Aᵀ = A := Matrix.ext fun x y => hA.symm y x
  have hDr : D * Matrix.of (fun _ _ => (1 : ℤ)) = 0 := by
    ext x y
    simp [D, Matrix.mul_apply, sum_sub_distrib, hA.row, hB.row]
  have h1 : A * A = c • A + e • (1 : Matrix V V ℤ) + μ • Matrix.of (fun _ _ => (1 : ℤ)) := by
    ext x y
    rw [Matrix.mul_apply, hA.sq]
    simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply, Matrix.of_apply, smul_eq_mul]
    split_ifs <;> ring
  have h2 : B * D = c • D - D * A := by
    have hsub : A * A - B * B = c • D := by
      ext x y
      rw [Matrix.sub_apply, Matrix.mul_apply, Matrix.mul_apply, hA.sq, hB.sq]
      simp only [D, Matrix.smul_apply, Matrix.sub_apply, smul_eq_mul]; ring
    rw [← hsub]; simp only [D]; noncomm_ring
  have h3 : ∑ y, ∑ x, w A B y x * w B A x y = -(trace (A * D * (B * D))) := by
    rw [trace, ← sum_neg_distrib]
    refine sum_congr rfl fun y _ => ?_
    rw [diag_apply, Matrix.mul_apply, ← sum_neg_distrib]
    refine sum_congr rfl fun x _ => ?_
    have e1 : w A B y x = (A * D) y x := by rw [Matrix.mul_apply]; rfl
    have e2 : w B A x y = -(B * D) x y := by
      rw [Matrix.mul_apply, ← sum_neg_distrib]
      exact sum_congr rfl fun z _ => by simp only [D, Matrix.sub_apply]; ring
    rw [e1, e2]; ring
  have h4 : trace (A * D * (B * D)) = -(e * trace (D * D)) := by
    have : trace (A * D * (D * A)) = trace (D * D * (A * A)) := by
      rw [show A * D * (D * A) = A * (D * D * A) by noncomm_ring, trace_mul_comm,
        show D * D * A * A = D * D * (A * A) by noncomm_ring]
    rw [h2, mul_sub, trace_sub, this, h1, mul_add, mul_add, Matrix.mul_smul, Matrix.mul_smul,
      Matrix.mul_smul, Matrix.mul_smul, mul_one, mul_assoc D D (Matrix.of _), hDr, mul_zero,
      smul_zero, add_zero, trace_add, trace_smul, trace_smul, trace_smul, mul_assoc A D D,
      trace_mul_comm A (D * D)]
    simp only [smul_eq_mul]; ring
  have h5 : trace (D * D) = 2 * tot A B := by
    rw [trace, tot, mul_sum]
    refine sum_congr rfl fun x _ => ?_
    rw [← sum_sq hA hB, diag_apply, Matrix.mul_apply]
    refine sum_congr rfl fun y _ => ?_
    simp only [D, Matrix.sub_apply]
    rw [hA.symm y x, hB.symm y x]; ring
  rw [h3, h4, h5]; ring

/-- each pair contributes at least `D²` -/
theorem term_le (hA : IsSRG k c e μ A) (hB : IsSRG k c e μ B) (x y : V) :
    w A B y x * w B A x y + (A x y - B x y) ^ 2 ≤ p A B x * p A B y := by
  have a1 := w_le hA hB y x
  have a2 := le_w hA hB y x
  have b1 := w_le hB hA x y
  have b2 := le_w hB hA x y
  rw [p_swap hA hB] at b1 b2
  rw [hA.symm y x, hB.symm y x] at a1 a2
  have px := p_nonneg hA hB x
  have py := p_nonneg hA hB y
  by_cases hD : A x y = B x y
  · rw [hD, sub_self, zero_pow two_ne_zero, add_zero]
    have hz : B x y * (1 - B x y) = 0 := by rcases hB.zo x y with h | h <;> simp [h]
    rw [hD, hz] at a1 a2
    rw [hD, hz] at b1 b2
    have h1 : |w A B y x| ≤ |p A B x| := by rw [abs_of_nonneg px]; exact abs_le.2 ⟨by linarith, by linarith⟩
    have h2 : |w B A x y| ≤ |p A B y| := by rw [abs_of_nonneg py]; exact abs_le.2 ⟨by linarith, by linarith⟩
    calc w A B y x * w B A x y ≤ |w A B y x * w B A x y| := le_abs_self _
      _ = |w A B y x| * |w B A x y| := abs_mul _ _
      _ ≤ |p A B x| * |p A B y| := mul_le_mul h1 h2 (abs_nonneg _) (abs_nonneg _)
      _ = _ := by rw [abs_of_nonneg px, abs_of_nonneg py]
  · have hx := p_pos hA hB hD
    have hy := p_pos hA hB (x := y) (y := x) (by rw [hA.symm, hB.symm y x]; exact hD)
    rcases hA.zo x y with h1 | h1 <;> rcases hB.zo x y with h2 | h2
    · exact absurd (h1.trans h2.symm) hD
    on_goal 3 => exact absurd (h1.trans h2.symm) hD
    all_goals
      rw [h1, h2] at a1 a2 b1 b2 ⊢
      norm_num at a1 a2 b1 b2 ⊢
      generalize w A B y x = a at *
      generalize w B A x y = b at *
      generalize p A B x = P at *
      generalize p A B y = Q at *
      rcases le_total 0 a with ha | ha <;> rcases le_total 0 b with hb | hb <;> nlinarith

/-- **The bound.** `4 L = 2 tot ≥ 4 e + 4`. -/
theorem tot_ge (hA : IsSRG k c e μ A) (hB : IsSRG k c e μ B) (hne : A ≠ B) :
    2 * e + 2 ≤ tot A B := by
  have h1 := trace_identity hA hB
  have h2 : ∑ y, ∑ x, (w A B y x * w B A x y + (A x y - B x y) ^ 2) ≤
      ∑ y, ∑ x, p A B x * p A B y :=
    sum_le_sum fun y _ => sum_le_sum fun x _ => term_le hA hB x y
  have h3 : ∑ y, ∑ x, p A B x * p A B y = tot A B * tot A B := by
    rw [sum_comm, tot, sum_mul_sum]
  have h4 : ∑ y, ∑ x, (A x y - B x y) ^ 2 = 2 * tot A B := by
    rw [sum_comm, tot, mul_sum]; exact sum_congr rfl fun x _ => sum_sq hA hB x
  simp only [sum_add_distrib] at h2
  rw [h1, h3, h4] at h2
  have hpos : 0 < tot A B := by
    obtain ⟨x, y, hxy⟩ : ∃ x y, A x y ≠ B x y := by
      by_contra h; push Not at h; exact hne (Matrix.ext h)
    have := single_le_sum (f := p A B) (fun x _ => p_nonneg hA hB x) (mem_univ x)
    have := p_pos hA hB hxy
    unfold tot; linarith
  nlinarith

end CloseGraphs

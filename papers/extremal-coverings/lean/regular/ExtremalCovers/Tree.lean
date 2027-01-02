import Mathlib

/-! Tree polynomials, Christoffel–Darboux, and the multiplicity formula. -/

open Polynomial Finset

namespace ExtremalCovers

/-- recurrence coefficient of the (q+1)-regular tree -/
def bb (q : ℝ) : ℕ → ℝ
  | 0 => q + 1
  | _ + 1 => q

/-- tree polynomials: `F_0 = 1`, `F_1 = X`, `F_2 = X^2-(q+1)`, `F_{j+1} = X F_j - q F_{j-1}` -/
noncomputable def treeP (q : ℝ) : ℕ → ℝ[X]
  | 0 => 1
  | 1 => X
  | j + 2 => X * treeP q (j + 1) - C (bb q j) * treeP q j

/-- number of walks of length `j` without turning back from a vertex -/
noncomputable def hh (q : ℝ) : ℕ → ℝ
  | 0 => 1
  | j + 1 => hh q j * bb q j

noncomputable def ev (q x : ℝ) (j : ℕ) : ℝ := (treeP q j).eval x

lemma ev_zero (q x : ℝ) : ev q x 0 = 1 := by simp [ev, treeP]
lemma ev_one (q x : ℝ) : ev q x 1 = x := by simp [ev, treeP]
lemma ev_succ (q x : ℝ) (j : ℕ) : ev q x (j + 2) = x * ev q x (j + 1) - bb q j * ev q x j := by
  simp [ev, treeP]

lemma bb_pos {q : ℝ} (hq : 0 < q) (j : ℕ) : 0 < bb q j := by
  cases j <;> simp [bb] <;> linarith

lemma hh_pos {q : ℝ} (hq : 0 < q) (j : ℕ) : 0 < hh q j := by
  induction j with
  | zero => simp [hh]
  | succ j ih => exact mul_pos ih (bb_pos hq j)

lemma hh_succ (q : ℝ) (j : ℕ) : hh q (j + 1) = (q + 1) * q ^ j := by
  induction j with
  | zero => simp [hh, bb]
  | succ j ih => rw [hh, ih]; simp [bb]; ring

/-- the kernel polynomial -/
noncomputable def ker (q l : ℝ) (m : ℕ) : ℝ[X] :=
  ∑ j ∈ range m, C (ev q l j / hh q j) * treeP q j

lemma darboux {q : ℝ} (hq : 0 < q) (l : ℝ) (m : ℕ) :
    (X - C l) * ker q l (m + 1) =
      C (1 / hh q m) * (C (ev q l m) * treeP q (m + 1) - C (ev q l (m + 1)) * treeP q m) := by
  induction m with
  | zero => simp [ker, treeP, ev, hh]
  | succ m ih =>
    have h1 := (hh_pos hq m).ne'
    have h2 := (bb_pos hq m).ne'
    rw [ker, sum_range_succ, ← ker, mul_add, ih]
    have e1 : C (1 / hh q m) = C (bb q m) * C (1 / hh q (m + 1)) := by
      rw [← C_mul]; congr 1; rw [hh]; field_simp
    have e2 : C (ev q l (m + 1) / hh q (m + 1)) = C (ev q l (m + 1)) * C (1 / hh q (m + 1)) := by
      rw [← C_mul]; congr 1; ring
    rw [e1, e2, ev_succ q l m]
    simp only [treeP, C_sub, C_mul]
    ring

lemma quad (q x : ℝ) (m : ℕ) :
    ev q x (m + 2) ^ 2 - x * ev q x (m + 2) * ev q x (m + 1) + q * ev q x (m + 1) ^ 2
      = q ^ m * ((q + 1) ^ 2 - x ^ 2) := by
  induction m with
  | zero => simp only [ev_succ, ev_zero, zero_add, ev_one, bb]; ring
  | succ m ih =>
    rw [ev_succ q x (m + 1)]
    simp only [bb]
    linear_combination q * ih

lemma ker_eval (q l : ℝ) (m : ℕ) :
    (ker q l m).eval l = ∑ j ∈ range m, ev q l j ^ 2 / hh q j := by
  rw [ker, ← coe_evalRingHom, map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [coe_evalRingHom, eval_mul, eval_C, ← ev]; ring

/-- closed form of the kernel on the diagonal -/
lemma ker_closed {q : ℝ} (hq : 0 < q) (x : ℝ) (m : ℕ) :
    (4 * q - x ^ 2) * ((q + 1) * q ^ (m + 1)) * (ker q x (m + 2)).eval x
      = 2 * q ^ (m + 1) * ((m + 2) * ((q + 1) ^ 2 - x ^ 2) + (q + 1) * (q - 1))
        - 2 * q * ev q x (m + 2) ^ 2 + q * x * ev q x (m + 2) * ev q x (m + 1) := by
  induction m with
  | zero =>
    have : q + 1 ≠ 0 := by positivity
    simp only [ker_eval, sum_range_succ, sum_range_zero, ev_succ, ev_zero, zero_add, ev_one, bb, hh]
    field_simp
    push_cast
    ring
  | succ m ih =>
    have h1 : (ker q x (m + 1 + 2)).eval x
        = (ker q x (m + 2)).eval x + ev q x (m + 2) ^ 2 / ((q + 1) * q ^ (m + 1)) := by
      rw [ker_eval, ker_eval, show m + 1 + 2 = m + 2 + 1 from rfl, sum_range_succ, hh_succ]
    have h2 : (q + 1) * q ^ (m + 1) ≠ 0 := by positivity
    have h4 : (4 * q - x ^ 2) * ((q + 1) * q ^ (m + 1 + 1)) *
        ((ker q x (m + 2)).eval x + ev q x (m + 2) ^ 2 / ((q + 1) * q ^ (m + 1)))
        = q * ((4 * q - x ^ 2) * ((q + 1) * q ^ (m + 1)) * (ker q x (m + 2)).eval x)
          + (4 * q - x ^ 2) * q * ev q x (m + 2) ^ 2 := by
      rw [pow_succ q (m + 1)]
      field_simp
    have h5 : ev q x (m + 1 + 2) = x * ev q x (m + 2) - q * ev q x (m + 1) := by
      rw [ev_succ]; rfl
    have h6 := quad q x m
    rw [h1, h4, ih, h5]
    push_cast
    linear_combination (2 * q ^ 2) * h6

/-- at a root, `x^2` is a rational function of the kernel value -/
lemma root_sq {q : ℝ} (hq : 0 < q) {x : ℝ} {m : ℕ} (hx : ev q x (m + 2) = 0) :
    (4 * q - x ^ 2) * (q + 1) * (ker q x (m + 2)).eval x
      = 2 * ((m + 2) * ((q + 1) ^ 2 - x ^ 2) + (q + 1) * (q - 1)) := by
  have h := ker_closed hq x m
  rw [hx] at h
  have : q ^ (m + 1) ≠ 0 := by positivity
  apply mul_left_cancel₀ this
  linear_combination h

lemma ker_pos {q : ℝ} (hq : 0 < q) (x : ℝ) (m : ℕ) : 0 < (ker q x (m + 1)).eval x := by
  rw [ker_eval, sum_range_succ']
  have : ∀ j ∈ range m, 0 ≤ ev q x (j + 1) ^ 2 / hh q (j + 1) := fun j _ =>
    div_nonneg (sq_nonneg _) (hh_pos hq _).le
  have h := sum_nonneg this
  have h0 : ev q x 0 ^ 2 / hh q 0 = 1 := by simp [ev_zero, hh]
  rw [h0]
  linarith

/-- trace of an idempotent matrix is a natural number -/
lemma idem_trace {K : Type*} [Field K] {n : Type*} [Fintype n] [DecidableEq n]
    (E : Matrix n n K) (h : E * E = E) : ∃ r : ℕ, E.trace = r := by
  have h' : IsIdempotentElem (Matrix.toLin' E) := by
    rw [IsIdempotentElem, Module.End.mul_eq_comp, ← Matrix.toLin'_mul, h]
  have := (LinearMap.IsIdempotentElem.isProj_range _ h').trace
  rw [Matrix.trace_toLin'_eq] at this
  exact ⟨_, this⟩

/-- **Multiplicity formula.** If `F_m(S) = 0` and the matrices `F_j(S)`, `1 ≤ j < m`, have trace zero,
then for each real root `x` of `F_m` the number `N / K(x)` is a natural number. -/
theorem multiplicity {K : Type*} [Field K] [Algebra ℝ K] {n : Type*} [Fintype n] [DecidableEq n]
    {q : ℝ} (hq : 0 < q) {m : ℕ} (S : Matrix n n K)
    (hS : aeval S (treeP q (m + 1)) = 0)
    (ht : ∀ j, 1 ≤ j → j ≤ m → (aeval S (treeP q j)).trace = 0)
    {x : ℝ} (hx : ev q x (m + 1) = 0) :
    ∃ r : ℕ, (r : ℝ) * (ker q x (m + 1)).eval x = Fintype.card n := by
  set P := ker q x (m + 1) with hP
  set κ := P.eval x with hκ
  have hκ0 : κ ≠ 0 := (ker_pos hq x m).ne'
  have h1 : (X - C x) * P = C (ev q x m / hh q m) * treeP q (m + 1) := by
    rw [hP, darboux hq, hx, C_0, zero_mul, sub_zero, ← mul_assoc, ← C_mul]
    congr 2; ring
  obtain ⟨Q, hQ⟩ : (X - C x) ∣ P - C κ := by
    rw [dvd_iff_isRoot]; simp [hκ]
  have h2 : P * P = C κ * P + Q * (C (ev q x m / hh q m) * treeP q (m + 1)) := by
    rw [← h1]; linear_combination P * hQ
  have h3 : aeval S P * aeval S P = κ • aeval S P := by
    rw [← map_mul, h2, map_add, map_mul, map_mul, map_mul, hS, mul_zero, mul_zero, add_zero, aeval_C,
      Algebra.smul_def]
  obtain ⟨r, hr⟩ := idem_trace (κ⁻¹ • aeval S P) (by
    rw [smul_mul_smul_comm, h3, smul_smul]; congr 1; field_simp)
  have h4 : (aeval S P).trace = Fintype.card n := by
    rw [hP, ker, map_sum, Matrix.trace_sum, sum_range_succ', sum_eq_zero, zero_add]
    · simp [treeP, ev_zero, hh]
    · intro j hj
      rw [map_mul, aeval_C, ← Algebra.smul_def, Matrix.trace_smul, ht _ (by omega)
        (by have := mem_range.1 hj; omega), smul_zero]
  refine ⟨r, ?_⟩
  rw [Matrix.trace_smul, h4, Algebra.smul_def, map_inv₀] at hr
  have h5 : algebraMap ℝ K κ ≠ 0 := by simpa using hκ0
  apply (algebraMap ℝ K).injective
  rw [map_mul, map_natCast, map_natCast, ← hr]
  field_simp

end ExtremalCovers

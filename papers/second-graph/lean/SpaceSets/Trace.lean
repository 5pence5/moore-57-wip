/- A polarity of a projective plane of order 7 has eight absolute points (Baer), by the trace. -/
import Mathlib

open Finset Matrix

namespace SpaceSets

theorem trace_idem {n : Type*} [Fintype n] [DecidableEq n] {E : Matrix n n ℝ} (h : E * E = E) :
    ∃ k : ℕ, E.trace = k := by
  have h1 : (toLin' E) ∘ₗ (toLin' E) = toLin' E := by rw [← toLin'_mul, h]
  have h2 : LinearMap.IsProj (LinearMap.range (toLin' E)) (toLin' E) :=
    ⟨fun x => LinearMap.mem_range_self _ x, fun x hx => by
      obtain ⟨y, rfl⟩ := hx; exact LinearMap.congr_fun h1 y⟩
  have h3 := h2.trace
  rw [trace_toLin'_eq] at h3
  exact ⟨_, h3⟩

theorem idem_alg {A : Type*} [Ring A] [Algebra ℝ A] {m j : A} {r : ℝ} (hr : r * r * 7 = 1)
    (h1 : m * m = (7 : ℝ) • 1 + j) (h2 : m * j = (8 : ℝ) • j) (h3 : j * m = (8 : ℝ) • j)
    (h4 : j * j = (57 : ℝ) • j) :
    let e := (1 / 2 : ℝ) • (1 - (1 / 57 : ℝ) • j + r • (m - (8 / 57 : ℝ) • j))
    e * e = e := by
  intro e
  have q1 : (1 - (1 / 57 : ℝ) • j) * (1 - (1 / 57 : ℝ) • j) = 1 - (1 / 57 : ℝ) • j := by
    simp only [sub_mul, mul_sub, one_mul, mul_one, smul_mul_assoc, mul_smul_comm, h4]; module
  have q2 : (1 - (1 / 57 : ℝ) • j) * (m - (8 / 57 : ℝ) • j) = m - (8 / 57 : ℝ) • j := by
    simp only [sub_mul, mul_sub, one_mul, smul_mul_assoc, mul_smul_comm, h3, h4]; module
  have q3 : (m - (8 / 57 : ℝ) • j) * (1 - (1 / 57 : ℝ) • j) = m - (8 / 57 : ℝ) • j := by
    simp only [sub_mul, mul_sub, mul_one, smul_mul_assoc, mul_smul_comm, h2, h4]; module
  have q4 : (m - (8 / 57 : ℝ) • j) * (m - (8 / 57 : ℝ) • j) = (7 : ℝ) • (1 - (1 / 57 : ℝ) • j) := by
    simp only [sub_mul, mul_sub, smul_mul_assoc, mul_smul_comm, h1, h2, h3, h4]; module
  simp only [e]
  generalize (1 - (1 / 57 : ℝ) • j) = q at *
  generalize (m - (8 / 57 : ℝ) • j) = t at *
  simp only [add_mul, mul_add, smul_mul_assoc, mul_smul_comm, q1, q2, q3, q4, smul_add, smul_smul]
  have : (1 / 2 : ℝ) * (r * (r * 7)) = 1 / 2 := by linear_combination hr / 2
  have e2 : (1 / 2 * (1 / 2 * (r * (r * 7))) : ℝ) = 1 / 4 := by linear_combination hr / 4
  match_scalars <;> first | ring1 | linear_combination hr / 4

theorem absolute_eight {n : Type*} [Fintype n] [DecidableEq n] (K : n → n → Prop)
    [∀ x y, Decidable (K x y)] (hn : Fintype.card n = 57) (hs : ∀ x y, K x y → K y x)
    (h8 : ∀ x, #{y | K x y} = 8) (h1 : ∀ x y, x ≠ y → #{z | K x z ∧ K y z} = 1) :
    #{x | K x x} = 8 := by
  have hs' : ∀ x y, K x y ↔ K y x := fun x y => ⟨hs x y, hs y x⟩
  let m : Matrix n n ℝ := of fun x y => if K x y then 1 else 0
  let j : Matrix n n ℝ := of fun _ _ => 1
  have a1 : m * m = (7 : ℝ) • 1 + j := by
    ext x y
    have e : (m * m) x y = #{z | K x z ∧ K y z} := by
      rw [Matrix.mul_apply]
      simp only [m, of_apply, ← ite_and, mul_ite, mul_one, mul_zero]
      rw [sum_boole]; congr 2; ext z
      simp only [mem_filter, mem_univ, true_and]; rw [hs' z y]; tauto
    rw [e]
    by_cases hxy : x = y
    · subst hxy; simp only [and_self, h8]; simp [j]; norm_num
    · rw [h1 x y hxy]; simp [j, hxy]
  have a2 : m * j = (8 : ℝ) • j := by
    ext x y
    rw [Matrix.mul_apply]
    simp only [m, j, of_apply, mul_one, Matrix.smul_apply, smul_eq_mul, sum_boole, h8]; norm_num
  have a3 : j * m = (8 : ℝ) • j := by
    ext x y
    rw [Matrix.mul_apply]
    simp only [m, j, of_apply, one_mul, mul_one, Matrix.smul_apply, smul_eq_mul, sum_boole]
    simp only [fun z => hs' z y, h8]; norm_num
  have a4 : j * j = (57 : ℝ) • j := by
    ext x y; rw [Matrix.mul_apply]; simp [j, hn]
  set r : ℝ := (Real.sqrt 7)⁻¹ with hr
  have s7 : Real.sqrt 7 * Real.sqrt 7 = 7 := Real.mul_self_sqrt (by norm_num)
  have s0 : Real.sqrt 7 ≠ 0 := by intro h; rw [h] at s7; norm_num at s7
  have hrr : r * r * 7 = 1 := by rw [hr]; nth_rw 3 [← s7]; field_simp
  obtain ⟨k, hk⟩ := trace_idem (idem_alg hrr a1 a2 a3 a4)
  have t1 : m.trace = #{x | K x x} := by simp [m, Matrix.trace, sum_boole]
  have t2 : j.trace = 57 := by simp [j, Matrix.trace, hn]
  rw [trace_smul, trace_add, trace_sub, trace_smul, trace_smul, trace_sub, trace_smul, t1, t2,
    trace_one, hn] at hk
  simp only [smul_eq_mul] at hk
  have hk2 : ((#{x | K x x} : ℝ) - 8) = (2 * k - 56) * Real.sqrt 7 := by
    have : r * Real.sqrt 7 = 1 := inv_mul_cancel₀ s0
    push_cast at hk
    linear_combination (2 * Real.sqrt 7) * hk - ((#{x | K x x} : ℝ) - 8) * this
  by_cases h0 : (2 * (k : ℤ) - 56) = 0
  · have h0' : (2 * (k : ℝ) - 56) = 0 := by exact_mod_cast h0
    rw [h0', zero_mul] at hk2
    have : (#{x | K x x} : ℝ) = 8 := by linarith
    exact_mod_cast this
  · exfalso
    have hi : Irrational (Real.sqrt 7) := by
      simpa using Nat.Prime.irrational_sqrt (p := 7) (by norm_num)
    apply (hi.intCast_mul h0).ne_int ((#{x | K x x} : ℤ) - 8)
    push_cast; linarith

end SpaceSets

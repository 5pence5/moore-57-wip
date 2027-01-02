import Mathlib

open Matrix Finset

namespace ExtremalCovers

variable {F : Type*} [Field F]

abbrev M2 (F : Type*) := Matrix (Fin 2) (Fin 2) F

/-- Trace zero and determinant `c`: the vectors over the interior points. -/
def Unit2 (c : F) (I : M2 F) : Prop := I.trace = 0 ∧ I.det = c

theorem ent {c : F} {I : M2 F} (h : Unit2 c I) :
    I 1 1 = -I 0 0 ∧ -(I 0 0 * I 0 0) - I 0 1 * I 1 0 = c := by
  obtain ⟨h1, h2⟩ := h
  rw [Matrix.trace_fin_two] at h1
  rw [Matrix.det_fin_two] at h2
  have : I 1 1 = -I 0 0 := by linear_combination h1
  refine ⟨this, ?_⟩
  rw [this] at h2; linear_combination h2

theorem sq_eq {c : F} {I : M2 F} (h : Unit2 c I) : I * I = (-c) • (1 : M2 F) := by
  obtain ⟨h1, h2⟩ := ent h
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two, h1] <;>
      first | linear_combination h2 | linear_combination -h2 | ring

theorem conj_unit {c : F} {I : M2 F} (h : Unit2 c I) (g : (M2 F)ˣ) :
    Unit2 c (g * I * (↑g⁻¹ : M2 F)) := by
  refine ⟨?_, ?_⟩
  · rw [Matrix.trace_mul_comm, ← mul_assoc, Units.inv_mul, one_mul]; exact h.1
  · rw [Matrix.det_mul, Matrix.det_mul, mul_right_comm, ← Matrix.det_mul, Units.mul_inv,
      Matrix.det_one, one_mul]; exact h.2

theorem det_ne (g : (M2 F)ˣ) : (g : M2 F).det ≠ 0 := by
  intro h
  have : ((g : M2 F) * (↑g⁻¹ : M2 F)).det = 1 := by rw [Units.mul_inv, Matrix.det_one]
  rw [Matrix.det_mul, h, zero_mul] at this
  exact zero_ne_one this

theorem exists_unit {z : M2 F} (h : z.det ≠ 0) : ∃ g : (M2 F)ˣ, (g : M2 F) = z :=
  ⟨Matrix.nonsingInvUnit z (isUnit_iff_ne_zero.2 h), rfl⟩

/-- `s + tP`. -/
def zz (P : M2 F) (s t : F) : M2 F := s • 1 + t • P

theorem zz_det {c : F} {P : M2 F} (h : Unit2 c P) (s t : F) :
    (zz P s t).det = s * s + c * (t * t) := by
  obtain ⟨h1, h2⟩ := ent h
  rw [Matrix.det_fin_two]; simp [zz, h1]; linear_combination (t * t) * h2

/-- A matrix commuting with `P` in `X` is `s + tP`. -/
theorem comm_form {c : F} (hc : ∀ x : F, x * x ≠ -c) {P z : M2 F} (h : Unit2 c P)
    (hz : z * P = P * z) : ∃ s t, z = zz P s t := by
  obtain ⟨h1, h2⟩ := ent h
  have hd : P 1 0 ≠ 0 := by
    intro h0; apply hc (P 0 0); rw [h0] at h2; linear_combination -h2
  have e00 := congrFun (congrFun hz 0) 0
  have e10 := congrFun (congrFun hz 1) 0
  have e01 := congrFun (congrFun hz 0) 1
  simp only [Matrix.mul_apply, Fin.sum_univ_two, h1] at e00 e10 e01
  refine ⟨z 0 0 - z 1 0 / P 1 0 * P 0 0, z 1 0 / P 1 0, ?_⟩
  ext i j
  fin_cases i <;> fin_cases j
  · simp [zz]
  · simp [zz]; field_simp; linear_combination e00
  · simp [zz]; field_simp
  · simp [zz, h1]; field_simp; linear_combination e10

theorem zz_comm (P : M2 F) (s t : F) : zz P s t * P = P * zz P s t := by
  simp [zz, add_mul, mul_add]

theorem zz_ne {c : F} (hc : ∀ x : F, x * x ≠ -c) {s t : F} (h : s ≠ 0 ∨ t ≠ 0) :
    s * s + c * (t * t) ≠ 0 := by
  intro h0
  by_cases ht : t = 0
  · subst ht; simp at h0; simp [h0] at h
  · apply hc (s / t); field_simp; linear_combination h0

/-- If `A, A'` in `X` are both perpendicular to `P`, then some `s+tP` conjugates `A` to `A'`. -/
theorem exists_zz {c : F} (hc : ∀ x : F, x * x ≠ -c) {P A A' : M2 F}
    (hP : Unit2 c P) (hA : Unit2 c A) (hA' : Unit2 c A')
    (h : P * A = -(A * P)) (h' : P * A' = -(A' * P)) :
    ∃ s t : F, (s ≠ 0 ∨ t ≠ 0) ∧ zz P s t * A = A' * zz P s t := by
  have c0 : c ≠ 0 := by rintro rfl; exact hc 0 (by simp)
  by_cases hn : A' = -A
  · refine ⟨0, 1, Or.inr one_ne_zero, ?_⟩
    subst hn; simp [zz, h]
  · set z : M2 F := c • 1 - A' * A with hz
    have hcomm : z * P = P * z := by
      rw [hz, sub_mul, mul_sub, ← mul_assoc, h', neg_mul, mul_assoc A' P A, h]
      simp [mul_assoc]
    obtain ⟨s, t, hst⟩ := comm_form hc hP hcomm
    have hconj : z * A = A' * z := by
      rw [hz, sub_mul, mul_sub, mul_assoc, sq_eq hA, ← mul_assoc, sq_eq hA']
      simp; abel
    refine ⟨s, t, ?_, by rw [← hst]; exact hconj⟩
    by_contra hcon
    push Not at hcon
    have z0 : z = 0 := by rw [hst, hcon.1, hcon.2]; simp [zz]
    apply hn
    have : z * A = c • (A + A') := by
      rw [hz, sub_mul, mul_assoc, sq_eq hA]; simp
    rw [z0, zero_mul] at this
    have := (smul_eq_zero.1 this.symm).resolve_left c0
    exact eq_neg_of_add_eq_zero_right this

/-- Commuting with both members of a perpendicular pair means scalar. -/
theorem scalar_of_comm {c : F} (hc : ∀ x : F, x * x ≠ -c) (h2 : (2 : F) ≠ 0) {P A z : M2 F}
    (hP : Unit2 c P) (hA : Unit2 c A) (h : P * A = -(A * P))
    (h1 : z * P = P * z) (h3 : z * A = A * z) : ∃ s : F, z = s • 1 := by
  have c0 : c ≠ 0 := by rintro rfl; exact hc 0 (by simp)
  obtain ⟨s, t, rfl⟩ := comm_form hc hP h1
  refine ⟨s, ?_⟩
  have h4 : (2 * t) • (P * A) = 0 := by
    have : t • (P * A) = t • (A * P) := by
      simpa [zz, add_mul, mul_add] using h3
    have h5 : A * P = -(P * A) := by rw [h, neg_neg]
    rw [h5] at this
    rw [mul_smul, two_smul]; nth_rw 2 [this]; simp
  rcases smul_eq_zero.1 h4 with h5 | h5
  · have : t = 0 := (mul_eq_zero.1 h5).resolve_left h2
    simp [zz, this]
  · exfalso
    have : (P * A).det = 0 := by rw [h5]; simp
    rw [Matrix.det_mul, hP.2, hA.2] at this
    exact c0 (by simpa using this)

end ExtremalCovers

import Mathlib

open Finset

namespace ExtremalCovers

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]

local notation "χ" => quadraticChar F

theorem chi_sq_mul {l : F} (hl : l ≠ 0) (a : F) : χ (l * l * a) = χ a := by
  rw [map_mul, ← pow_two, quadraticChar_sq_one' hl, one_mul]

theorem chi_mul_self {l : F} (hl : l ≠ 0) : χ l * χ l = 1 := by
  rw [← map_mul, ← pow_two, quadraticChar_sq_one' hl]

omit [DecidableEq F] in
/-- Every element is a value of `x² - D y²`. -/
theorem exists_norm (hF : ringChar F ≠ 2) {D : F} (hD : D ≠ 0) (n : F) :
    ∃ x y : F, x * x - D * (y * y) = n := by
  classical
  open Polynomial in
  obtain ⟨a, b, h⟩ := FiniteField.exists_root_sum_quadratic (R := F)
    (f := X ^ 2 - C n) (g := C (-D) * X ^ 2)
    (by compute_degree!) (by
      rw [degree_C_mul (neg_ne_zero.2 hD), degree_X_pow]; rfl)
    (FiniteField.odd_card_of_char_ne_two hF)
  refine ⟨a, b, ?_⟩
  simp at h
  linear_combination h

/-- The quadratic character sums to zero over the norm form of a nonsquare. -/
theorem sum_norm (hF : ringChar F ≠ 2) {D : F} (hD : D ≠ 0) :
    ∑ v : F × F, χ (v.1 * v.1 - D * (v.2 * v.2)) = 0 := by
  obtain ⟨n, hn⟩ := FiniteField.exists_nonsquare hF
  obtain ⟨x, y, hxy⟩ := exists_norm hF hD n
  have hn0 : n ≠ 0 := by rintro rfl; exact hn (IsSquare.zero)
  have hχ : χ n = -1 := quadraticChar_neg_one_iff_not_isSquare.2 hn
  let e : F × F ≃ F × F :=
    { toFun := fun v => (x * v.1 + D * y * v.2, y * v.1 + x * v.2)
      invFun := fun v => ((x * v.1 - D * y * v.2) / n, (-y * v.1 + x * v.2) / n)
      left_inv := by
        rintro ⟨a, b⟩; ext
        · simp; field_simp; linear_combination a * hxy
        · simp; field_simp; linear_combination b * hxy
      right_inv := by
        rintro ⟨a, b⟩; ext
        · simp; field_simp; linear_combination a * hxy
        · simp; field_simp; linear_combination b * hxy }
  have h1 := Equiv.sum_comp e (fun v => χ (v.1 * v.1 - D * (v.2 * v.2)))
  have h2 : ∀ v : F × F, χ ((e v).1 * (e v).1 - D * ((e v).2 * (e v).2))
      = - χ (v.1 * v.1 - D * (v.2 * v.2)) := by
    intro v
    have : (e v).1 * (e v).1 - D * ((e v).2 * (e v).2)
        = n * (v.1 * v.1 - D * (v.2 * v.2)) := by
      simp only [e, Equiv.coe_fn_mk]; linear_combination (v.1 * v.1 - D * (v.2 * v.2)) * hxy
    rw [this, map_mul, hχ]; ring
  simp only [h2, Finset.sum_neg_distrib] at h1
  linarith

/-- The quadratic character sums to zero over a nondegenerate binary form with `a ≠ 0`. -/
theorem sum_form (hF : ringChar F ≠ 2) {a b g : F} (ha : a ≠ 0) (hD : b * b - 4 * a * g ≠ 0) :
    ∑ v : F × F, χ (a * (v.1 * v.1) + b * (v.1 * v.2) + g * (v.2 * v.2)) = 0 := by
  have h2 : (2 : F) ≠ 0 := Ring.two_ne_zero hF
  let e : F × F ≃ F × F :=
    { toFun := fun v => (2 * a * v.1 + b * v.2, v.2)
      invFun := fun v => ((v.1 - b * v.2) / (2 * a), v.2)
      left_inv := by rintro ⟨x, y⟩; ext <;> simp; field_simp
      right_inv := by rintro ⟨x, y⟩; ext <;> simp; field_simp; ring }
  have h1 := Equiv.sum_comp e (fun v => χ (v.1 * v.1 - (b * b - 4 * a * g) * (v.2 * v.2)))
  rw [sum_norm hF hD] at h1
  have h3 : ∀ v : F × F, χ ((e v).1 * (e v).1 - (b * b - 4 * a * g) * ((e v).2 * (e v).2))
      = χ a * χ (a * (v.1 * v.1) + b * (v.1 * v.2) + g * (v.2 * v.2)) := by
    intro v
    rw [← map_mul, ← chi_sq_mul h2 (a * (a * (v.1 * v.1) + b * (v.1 * v.2) + g * (v.2 * v.2)))]
    congr 1; simp only [e, Equiv.coe_fn_mk]; ring
  simp only [h3, ← Finset.mul_sum] at h1
  exact (mul_eq_zero.1 h1).resolve_left (fun h => ha (quadraticChar_eq_zero_iff.1 h))

theorem sum_sq : ∑ v : F × F, χ (v.1 * v.1) = (Fintype.card F : ℤ) * ((Fintype.card F : ℤ) - 1) := by
  rw [Fintype.sum_prod_type]
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← Finset.mul_sum]
  congr 1
  rw [← Finset.sum_erase_add _ _ (Finset.mem_univ (0 : F))]
  rw [Finset.sum_congr rfl (fun x hx => by
    rw [← pow_two, quadraticChar_sq_one' (Finset.ne_of_mem_erase hx)] : ∀ x ∈ univ.erase (0 : F), χ (x * x) = 1)]
  rw [Finset.sum_const, Finset.card_erase_of_mem (mem_univ _), Finset.card_univ]
  have : 1 ≤ Fintype.card F := Fintype.card_pos
  simp [Nat.cast_sub this]

end ExtremalCovers

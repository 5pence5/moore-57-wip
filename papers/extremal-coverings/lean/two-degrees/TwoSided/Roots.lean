import Mathlib
/-!
# Level 3 with lines of three points: the points are roots

`M` is a signed incidence matrix (rows = points, columns = lines), entries `0, ±1`, each column has
exactly three nonzero entries, two points are on at most one common line, each point is on `k`
lines, and `M Mᵀ M = (k+2) M`.  With `R = (k+2) - M Mᵀ` we get `R² = (k+2) R`, diagonal `2`,
off-diagonal entries `0, ±1`, and the rows of `R` are closed, up to sign, under the reflections
`v ↦ v - (v, y) y`.  So they are the roots, up to sign, of a simply laced root system.
-/
open Matrix
namespace TwoSided
variable {P L : Type*} [Fintype P] [Fintype L] [DecidableEq P] [DecidableEq L]

def gram (M : Matrix P L ℤ) (N : ℤ) : Matrix P P ℤ := N • (1 : Matrix P P ℤ) - M * Mᵀ

lemma gram_mul (M : Matrix P L ℤ) (N : ℤ) (h : M * Mᵀ * M = N • M) : gram M N * M = 0 := by
  rw [gram, Matrix.sub_mul, h, Matrix.smul_mul, Matrix.one_mul, sub_self]

lemma gram_sq (M : Matrix P L ℤ) (N : ℤ) (h : M * Mᵀ * M = N • M) :
    gram M N * gram M N = N • gram M N := by
  conv_lhs => enter [2]; rw [gram]
  rw [Matrix.mul_sub, ← Matrix.mul_assoc, gram_mul M N h, Matrix.zero_mul, sub_zero,
    Matrix.mul_smul, Matrix.mul_one]

omit [DecidableEq L] in
lemma gram_symm (M : Matrix P L ℤ) (N : ℤ) (x y : P) : gram M N x y = gram M N y x := by
  have : (gram M N)ᵀ = gram M N := by simp [gram]
  calc gram M N x y = (gram M N)ᵀ x y := by rw [this]
    _ = _ := rfl

/-- Closure under reflections, up to sign. -/
theorem reflection_closed (M : Matrix P L ℤ) (N : ℤ) (h : M * Mᵀ * M = N • M)
    (hM : ∀ x l, M x l = 0 ∨ M x l = 1 ∨ M x l = -1)
    (h3 : ∀ l, (Finset.univ.filter fun x => M x l ≠ 0).card = 3)
    (hlin : ∀ x y l l', x ≠ y → M x l ≠ 0 → M y l ≠ 0 → M x l' ≠ 0 → M y l' ≠ 0 → l = l')
    (x y : P) (hxy : x ≠ y) (hR : gram M N x y ≠ 0) :
    (gram M N x y = 1 ∨ gram M N x y = -1) ∧
    ∃ z, ∃ e : ℤ, (e = 1 ∨ e = -1) ∧
      ∀ w, gram M N x w - gram M N x y * gram M N y w = e * gram M N z w := by
  have e1 : gram M N x y = -∑ l, M x l * M y l := by
    rw [gram, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply_ne hxy, Matrix.mul_apply]; simp
  obtain ⟨l, -, hl⟩ : ∃ l ∈ Finset.univ, M x l * M y l ≠ 0 := by
    by_contra hno; push Not at hno
    exact hR (by rw [e1, Finset.sum_eq_zero hno, neg_zero])
  have hxl : M x l ≠ 0 := left_ne_zero_of_mul hl
  have hyl : M y l ≠ 0 := right_ne_zero_of_mul hl
  have e2 : gram M N x y = -(M x l * M y l) := by
    rw [e1, Finset.sum_eq_single l]
    · intro l' _ hne
      by_contra h0
      exact hne (hlin x y l' l hxy (left_ne_zero_of_mul h0) (right_ne_zero_of_mul h0) hxl hyl)
    · simp
  have hx1 := (hM x l).resolve_left hxl
  have hy1 := (hM y l).resolve_left hyl
  refine ⟨by rcases hx1 with a | a <;> rcases hy1 with b | b <;> simp [e2, a, b], ?_⟩
  set S := Finset.univ.filter fun x => M x l ≠ 0
  have hxS : x ∈ S := by simp [S, hxl]
  have hyS : y ∈ S.erase x := by simp [S, hyl, hxy.symm]
  obtain ⟨z, hz⟩ : ∃ z, (S.erase x).erase y = {z} := by
    rw [← Finset.card_eq_one, Finset.card_erase_of_mem hyS, Finset.card_erase_of_mem hxS, h3 l]
  have hzS : z ∈ S := by
    have : z ∈ (S.erase x).erase y := by rw [hz]; simp
    exact Finset.mem_of_mem_erase (Finset.mem_of_mem_erase this)
  have hz1 := (hM z l).resolve_left (by simpa [S] using hzS)
  have rel : ∀ w, gram M N x w * M x l + gram M N y w * M y l + gram M N z w * M z l = 0 := by
    intro w
    have h0 : (gram M N * M) w l = 0 := by rw [gram_mul M N h]; rfl
    rw [Matrix.mul_apply, ← Finset.sum_subset (Finset.subset_univ S) (by
      intro u _ hu
      have : M u l = 0 := by simpa [S] using hu
      rw [this, mul_zero]), ← Finset.add_sum_erase S _ hxS, ← Finset.add_sum_erase _ _ hyS, hz,
      Finset.sum_singleton] at h0
    rw [gram_symm M N x w, gram_symm M N y w, gram_symm M N z w]; linarith
  refine ⟨z, -(M x l * M z l), ?_, ?_⟩
  · rcases hx1 with a | a <;> rcases hz1 with b | b <;> simp [a, b]
  · intro w
    have := rel w
    rw [e2]
    rcases hx1 with a | a <;> rcases hy1 with b | b <;> rcases hz1 with d | d <;>
      simp only [a, b, d] at this ⊢ <;> linarith
end TwoSided

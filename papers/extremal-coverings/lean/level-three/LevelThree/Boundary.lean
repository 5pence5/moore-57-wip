import Mathlib

/-!
# Level 3 coverings of every pair of degrees

`bd A B` is the signed boundary matrix on all subsets of a linearly ordered finite set:
nonzero exactly when `A` is `B` with one point removed.
Between `l`-subsets and `(l-1)`-subsets of a set of `k+l-1` points it is a signed
biregular graph of girth at least six with `M Mᵀ M = (k+l-1) M`.
-/

open Finset Matrix

namespace LevelThree

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

variable {V : Type*} [Fintype V] [LinearOrder V]

/-- Sign of `x` relative to `A`: the parity of the number of points of `A` below `x`. -/
def sgn (x : V) (A : Finset V) : ℤ := (-1) ^ (#{y ∈ A | y < x})

/-- Add the single point `x`. -/
def ext (x : V) : Matrix (Finset V) (Finset V) ℤ := fun A B =>
  if x ∉ A ∧ insert x A = B then sgn x A else 0

/-- The signed boundary matrix on all subsets. -/
def bd : Matrix (Finset V) (Finset V) ℤ := ∑ x, ext x

lemma sgn_sq (x : V) (A : Finset V) : sgn x A * sgn x A = 1 := by
  unfold sgn; rw [← mul_pow]; simp

lemma sgn_insert {x y : V} {A : Finset V} (hy : y ∉ A) :
    sgn x (insert y A) = if y < x then - sgn x A else sgn x A := by
  unfold sgn
  rw [filter_insert]
  split_ifs with h
  · rw [card_insert_of_notMem (by simp [hy]), pow_succ]; ring
  · rfl

/-- The two orders of adding two points have opposite signs. -/
lemma sgn_swap {x y : V} (hxy : x ≠ y) {A : Finset V} (hx : x ∉ A) (hy : y ∉ A) :
    sgn x A * sgn y (insert x A) = - (sgn y A * sgn x (insert y A)) := by
  rw [sgn_insert hx, sgn_insert hy]
  rcases lt_or_gt_of_ne hxy with h | h
  · simp [h, h.not_gt]; ring
  · simp [h, h.not_gt]; ring

lemma ext_mul_ext (x y : V) (A C : Finset V) :
    (ext x * ext y) A C =
      if x ∉ A ∧ y ∉ insert x A ∧ insert y (insert x A) = C
        then sgn x A * sgn y (insert x A) else 0 := by
  rw [Matrix.mul_apply, Finset.sum_eq_single (insert x A)]
  · simp only [ext]; split_ifs <;> simp_all
  · intro B _ hB; simp only [ext]; rw [ite_eq_right (fun h => hB h.2.symm), zero_mul]
  · simp

lemma ext_anticomm (x y : V) : ext x * ext y + ext y * ext x = (0 : Matrix _ _ ℤ) := by
  ext A C
  rw [Matrix.add_apply, ext_mul_ext, ext_mul_ext, Matrix.zero_apply]
  by_cases hxy : x = y
  · subst hxy; simp
  by_cases hx : x ∈ A
  · simp [hx]
  by_cases hy : y ∈ A
  · simp [hy]
  have h := sgn_swap hxy hx hy
  have hc : insert y (insert x A) = insert x (insert y A) := Finset.insert_comm _ _ _
  by_cases hC : insert x (insert y A) = C
  · simp [hx, hy, hxy, Ne.symm hxy, hc, hC, h]
  · simp [hc, hC]

lemma ext_mul_extT (x y : V) (A C : Finset V) :
    (ext x * (ext y)ᵀ) A C =
      if x ∉ A ∧ y ∉ C ∧ insert y C = insert x A then sgn x A * sgn y C else 0 := by
  rw [Matrix.mul_apply, Finset.sum_eq_single (insert x A)]
  · simp only [ext, Matrix.transpose_apply]; split_ifs <;> simp_all
  · intro B _ hB; simp only [ext]; rw [ite_eq_right (fun h => hB h.2.symm), zero_mul]
  · simp

lemma extT_mul_ext (x y : V) (A C : Finset V) :
    ((ext y)ᵀ * ext x) A C =
      if y ∈ A ∧ x ∉ A.erase y ∧ insert x (A.erase y) = C
        then sgn y (A.erase y) * sgn x (A.erase y) else 0 := by
  rw [Matrix.mul_apply, Finset.sum_eq_single (A.erase y)]
  · simp only [ext, Matrix.transpose_apply]
    by_cases hy : y ∈ A
    · simp [hy, insert_erase hy]
    · have : insert y (A.erase y) ≠ A := fun h => hy (h ▸ mem_insert_self _ _)
      simp [hy]
  · intro B _ hB
    simp only [ext, Matrix.transpose_apply]
    rw [ite_eq_right, zero_mul]
    rintro ⟨h1, h2⟩; exact hB (by rw [← h2, erase_insert h1])
  · simp

lemma ext_mixed (x y : V) :
    ext x * (ext y)ᵀ + (ext y)ᵀ * ext x = if x = y then (1 : Matrix (Finset V) _ ℤ) else 0 := by
  ext A C
  rw [Matrix.add_apply, ext_mul_extT, extT_mul_ext]
  by_cases hxy : x = y
  · subst hxy
    rw [ite_eq_left rfl, Matrix.one_apply]
    by_cases hx : x ∈ A
    · simp [hx, insert_erase hx, sgn_sq]
    · by_cases hAC : A = C
      · subst hAC; simp [hx, sgn_sq]
      · have : ¬ (x ∉ C ∧ insert x C = insert x A) := by
          rintro ⟨h1, h2⟩
          apply hAC
          rw [← erase_insert hx, ← h2, erase_insert h1]
        simp [hx, hAC, this]
  · rw [ite_eq_right hxy, Matrix.zero_apply]
    by_cases hx : x ∈ A
    · simp [hx, hxy]
    by_cases hy : y ∈ A
    · obtain ⟨B, hyB, rfl⟩ : ∃ B, y ∉ B ∧ insert y B = A :=
        ⟨A.erase y, by simp, insert_erase hy⟩
      have hxB : x ∉ B := fun h => hx (mem_insert_of_mem h)
      rw [erase_insert hyB]
      by_cases hC : insert x B = C
      · subst hC
        have h := sgn_swap hxy hxB hyB
        have h1 := sgn_sq x B
        have h2 := sgn_sq y B
        have hc : insert y (insert x B) = insert x (insert y B) := Finset.insert_comm _ _ _
        rw [ite_eq_left ⟨hx, by simp [hyB, Ne.symm hxy], hc⟩, ite_eq_left ⟨hy, hxB, rfl⟩]
        have h3 := sgn_sq x (insert y B)
        linear_combination (sgn x B * sgn x (insert y B)) * h
          - (sgn x (insert y B) * sgn y (insert x B)) * h1 - (sgn x B * sgn y B) * h3
      · rw [ite_eq_right, ite_eq_right (fun h => hC h.2.2), add_zero]
        rintro ⟨_, h2, h3⟩
        apply hC
        rw [← erase_insert h2, h3, Finset.insert_comm, erase_insert]
        simp [hyB, Ne.symm hxy]
    · have : ¬ (x ∉ A ∧ y ∉ C ∧ insert y C = insert x A) := by
        rintro ⟨_, _, h3⟩
        have : y ∈ insert x A := h3 ▸ mem_insert_self y C
        simp [hy, Ne.symm hxy] at this
      simp [hy, this]

lemma bd_sq : bd * bd = (0 : Matrix (Finset V) (Finset V) ℤ) := by
  have h : bd * bd + bd * bd = (0 : Matrix (Finset V) (Finset V) ℤ) := by
    have e1 : (bd : Matrix (Finset V) (Finset V) ℤ) * bd = ∑ x, ∑ y, ext x * ext y := by
      simp only [bd, Finset.sum_mul, Finset.mul_sum]
      exact Finset.sum_comm
    have e2 : (bd : Matrix (Finset V) (Finset V) ℤ) * bd = ∑ x, ∑ y, ext y * ext x := by
      rw [e1, Finset.sum_comm]
    nth_rewrite 1 [e1]
    rw [e2]
    simp only [← Finset.sum_add_distrib, ext_anticomm, Finset.sum_const_zero]
  ext A B
  have := congrFun (congrFun h A) B
  simp only [Matrix.add_apply, Matrix.zero_apply] at this ⊢
  omega

lemma bd_laplace :
    bd * bdᵀ + bdᵀ * bd = (Fintype.card V : ℤ) • (1 : Matrix (Finset V) (Finset V) ℤ) := by
  have e1 : (bd : Matrix (Finset V) (Finset V) ℤ) * bdᵀ = ∑ x, ∑ y, ext x * (ext y)ᵀ := by
    simp only [bd, transpose_sum, Finset.sum_mul, Finset.mul_sum]
    exact Finset.sum_comm
  have e2 : (bd : Matrix (Finset V) (Finset V) ℤ)ᵀ * bd = ∑ x, ∑ y, (ext y)ᵀ * ext x := by
    simp only [bd, transpose_sum, Finset.sum_mul, Finset.mul_sum]
  rw [e1, e2]
  simp only [← Finset.sum_add_distrib, ext_mixed, Finset.sum_ite_eq, Finset.mem_univ, ite_true,
    Finset.sum_const, Finset.card_univ]
  simp

/-- The cubic identity on all subsets at once. -/
theorem bd_cubic :
    bd * bdᵀ * bd = (Fintype.card V : ℤ) • (bd : Matrix (Finset V) (Finset V) ℤ) := by
  have h : bd * bdᵀ = (Fintype.card V : ℤ) • (1 : Matrix (Finset V) (Finset V) ℤ) - bdᵀ * bd :=
    eq_sub_of_add_eq bd_laplace
  rw [h, sub_mul, Matrix.mul_assoc, bd_sq, Matrix.mul_zero, sub_zero, smul_mul, Matrix.one_mul]

lemma bd_apply (A B : Finset V) :
    bd A B = ∑ x, if x ∉ A ∧ insert x A = B then sgn x A else 0 := by
  simp [bd, ext, Matrix.sum_apply]

lemma sgn_ne_zero (x : V) (A : Finset V) : sgn x A ≠ 0 := by
  intro h; have := sgn_sq x A; simp [h] at this

lemma bd_of_insert {x : V} {A : Finset V} (hx : x ∉ A) : bd A (insert x A) = sgn x A := by
  rw [bd_apply, Finset.sum_eq_single x]
  · simp [hx]
  · intro y _ hy
    rw [ite_eq_right]
    rintro ⟨h1, h2⟩
    have : y ∈ insert x A := h2 ▸ mem_insert_self y A
    simp [hy, h1] at this
  · simp

lemma bd_ne_zero_iff {A B : Finset V} : bd A B ≠ 0 ↔ ∃ x, x ∉ A ∧ insert x A = B := by
  constructor
  · intro h
    by_contra hc
    push Not at hc
    apply h
    rw [bd_apply]
    exact Finset.sum_eq_zero fun x _ => ite_eq_right fun hx => hc x hx.1 hx.2
  · rintro ⟨x, hx, rfl⟩
    rw [bd_of_insert hx]; exact sgn_ne_zero x A

end LevelThree

import HamiltonSRG.Srg

/-! # μ = 2, part 12: the Hoffman bound with equality -/

namespace HamSRG
open SimpleGraph Finset

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {v k l μ : ℕ}

/-- The squared deviations of the numbers of neighbours in an independent set. -/
theorem hoffman_sq (hs : G.IsSRGWith v k l μ) (X : Finset V) (n : ∀ x ∈ X, ∀ y ∈ X, ¬ G.Adj x y)
    (a : ℝ) : ∑ y ∈ univ \ X, (nb G (ind X) y - a) ^ 2 =
      ((k : ℝ) - μ) * #X + μ * #X * #X - 2 * a * k * #X + a ^ 2 * (v - #X) := by
  have z : ∀ y ∈ X, nb G (ind X) y = 0 := fun y hy => by
    rw [nb_ind, Nat.cast_eq_zero, card_eq_zero, filter_eq_empty_iff]
    exact fun x hx => n x hx y hy
  have q := quad hs (ind X) (ind X)
  have e0 : ∑ y, nb G (ind X) y * ind X y = 0 := sum_eq_zero fun y _ => by
    by_cases hy : y ∈ X
    · rw [z y hy]; ring
    · simp [ind, hy]
  have i2 : ∀ x, ind X x * ind X x = ind X x := fun x => by simp [ind]
  rw [e0] at q
  simp only [i2, sum_ind] at q
  have s := sum_nb hs (ind X)
  rw [sum_ind] at s
  have s' : ∑ y ∈ univ \ X, nb G (ind X) y = k * #X := by
    rw [← s, ← sum_sdiff (subset_univ X), sum_eq_zero (s := X) z, add_zero]
  have s2 : ∑ y ∈ univ \ X, nb G (ind X) y * nb G (ind X) y = ∑ y, nb G (ind X) y * nb G (ind X) y := by
    rw [← sum_sdiff (subset_univ X), sum_eq_zero (s := X) (fun y hy => by rw [z y hy]; ring),
      add_zero]
  have c : (#(univ \ X) : ℝ) = v - #X := by
    rw [card_sdiff_of_subset (subset_univ _), card_univ, hs.card, Nat.cast_sub]
    rw [← hs.card]; exact card_le_univ _
  have ex : ∀ y, (nb G (ind X) y - a) ^ 2 = nb G (ind X) y * nb G (ind X) y -
      2 * a * nb G (ind X) y + a ^ 2 := fun y => by ring
  simp only [ex, sum_add_distrib, sum_sub_distrib, ← mul_sum, sum_const, nsmul_eq_mul]
  rw [s2, q, s', c]; ring

/-- Equality in the Hoffman bound: every vertex outside has the same number of neighbours. -/
theorem hoffman_eq (hs : G.IsSRGWith v k l μ) (X : Finset V) (n : ∀ x ∈ X, ∀ y ∈ X, ¬ G.Adj x y)
    (a : ℕ) (h : ((k : ℝ) - μ) * #X + μ * #X * #X - 2 * a * k * #X + a ^ 2 * (v - #X) = 0)
    {y : V} (hy : y ∉ X) : #{x ∈ X | G.Adj x y} = a := by
  have e := hoffman_sq hs X n a
  rw [h] at e
  have := (sum_eq_zero_iff_of_nonneg (fun y _ => sq_nonneg (nb G (ind X) y - a))).1 e y
    (mem_sdiff.2 ⟨mem_univ _, hy⟩)
  rw [nb_ind] at this
  have : ((#{x ∈ X | G.Adj x y} : ℕ) : ℝ) = a := by nlinarith [sq_nonneg ((#{x ∈ X | G.Adj x y} : ℝ) - a)]
  exact_mod_cast this

end HamSRG

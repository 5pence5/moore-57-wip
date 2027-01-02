import Rigidity.Local

/-!
# Degree 57: the eigenvalue bound, and the light case
-/

namespace Rigidity

open Finset

variable {V : Type*} [Fintype V] [DecidableEq V]
variable {A B : SimpleGraph V} [DecidableRel A.Adj] [DecidableRel B.Adj]

theorem card_eq {k : ℕ} (hA : Moore A k) (x : V) : (Fintype.card V : ℤ) = k ^ 2 + 1 := by
  have h := spread hA (fun _ => 1) x
  have h1 : ∀ y, nb A (fun _ => 1) y = k := fun y => by simp [nb, hA.row]
  simp only [h1, sum_const, card_univ, nsmul_eq_mul, mul_one, ← sum_mul, hA.row] at h
  rw [h]; ring

theorem f_le (hA : Moore A 57) (x : V) : f A B x ≤ 57 := by
  rw [f_eq hA]; push_cast; linarith [c_nonneg (A := A) (B := B) x x]

/-- the part of the total found through a neighbour that loses `t` -/
def phi (t : ℤ) : ℤ := t + max 0 (t * (57 - t) - 57)

theorem phi_ge (t : ℤ) : t ≤ phi t := by unfold phi; linarith [le_max_left 0 (t * (57 - t) - 57)]

/-! ### Eigenvalues -/

/-- The bound from the eigenvalues 57, 7, -8, without using eigenvectors. -/
theorem spectral (hA : Moore A 57) (g : V → ℤ) :
    65 * ∑ x, g x * nb A g x ≤ 455 * ∑ x, g x ^ 2 + (∑ x, g x) ^ 2 := by
  rcases isEmpty_or_nonempty V with hV | ⟨⟨x₀⟩⟩
  · simp
  have hn : (Fintype.card V : ℤ) = 3250 := by rw [card_eq hA x₀]; norm_num
  have sym : ∀ u v : V → ℤ, ∑ x, u x * nb A v x = ∑ x, nb A u x * v x := fun u v => by
    simp only [nb, mul_sum, sum_mul]; rw [sum_comm]
    exact sum_congr rfl fun x _ => sum_congr rfl fun y _ => by rw [a_symm]; ring
  have one : ∑ x, nb A g x = 57 * ∑ x, g x := by
    have h := sym (fun _ => 1) g
    simp only [one_mul] at h
    rw [h, mul_sum]; exact sum_congr rfl fun x _ => by simp [nb, hA.row]
  have sq : ∀ x, nb A (nb A g) x = ∑ y, g y - nb A g x + 56 * g x := fun x => by
    have : nb A (nb A g) x = ∑ y, (∑ t, a A x t * a A t y) * g y := by
      simp only [nb, mul_sum, sum_mul]; rw [sum_comm]
      exact sum_congr rfl fun x _ => sum_congr rfl fun y _ => by ring
    rw [this, nb, ← sum_sub_distrib]
    have e : 56 * g x = ∑ y, ind (x = y) * (56 * g y) := by simp [ind, ite_mul]
    rw [e, ← sum_add_distrib]
    exact sum_congr rfl fun y _ => by
      rw [hA.sq]; by_cases e : x = y <;> simp [ind, e] <;> ring
  have sq2 : ∑ x, nb A g x ^ 2 = (∑ x, g x) ^ 2 - ∑ x, g x * nb A g x + 56 * ∑ x, g x ^ 2 := by
    have : ∑ x, nb A g x ^ 2 = ∑ x, g x * nb A (nb A g) x := by
      rw [sym g]; exact sum_congr rfl fun x _ => by ring
    rw [this, pow_two (∑ x, g x), sum_mul, mul_sum, ← sum_sub_distrib, ← sum_add_distrib]
    exact sum_congr rfl fun x _ => by rw [sq]; ring
  have cs := sq_sum_le_card_mul_sum_sq (s := (univ : Finset V)) (f := fun x => 7 * g x - nb A g x)
  have h1 : ∑ x, (7 * g x - nb A g x) = -50 * ∑ x, g x := by
    rw [sum_sub_distrib, one, ← mul_sum]; ring
  have h2 : ∑ x, (7 * g x - nb A g x) ^ 2 =
      49 * ∑ x, g x ^ 2 - 14 * ∑ x, g x * nb A g x + ∑ x, nb A g x ^ 2 := by
    rw [mul_sum, mul_sum, ← sum_sub_distrib, ← sum_add_distrib]
    exact sum_congr rfl fun x _ => by ring
  rw [h1, h2, sq2, card_univ, hn] at cs
  linarith

/-- **Light case** (Proposition 2.4 of the paper). -/
theorem light (hA : Moore A 57) (hB : Moore B 57) (h49 : ∀ x, f A B x ≤ 49) (hpos : 0 < ∑ x, f A B x) :
    3185 ≤ ∑ w, f A B w := by
  have h1 := spectral hA (f A B)
  have h2 : ∑ x, f A B x * (f A B x * (57 - f A B x)) ≤ ∑ x, f A B x * nb A (f A B) x :=
    sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (by have := flow hA hB x; push_cast at this; exact this) (f_nonneg x)
  have h3 : 49 * ∑ x, f A B x ≤ ∑ x, f A B x * (f A B x * (57 - f A B x)) - 7 * ∑ x, f A B x ^ 2 := by
    rw [mul_sum, mul_sum, ← sum_sub_distrib]
    refine sum_le_sum fun x _ => ?_
    have h0 := f_nonneg (A := A) (B := B) x
    obtain h | h : f A B x = 0 ∨ 1 ≤ f A B x := by omega
    · rw [h]; norm_num
    · have := h49 x
      nlinarith [mul_nonneg h0 (mul_nonneg (by linarith : 0 ≤ f A B x - 1) (by linarith : 0 ≤ 49 - f A B x))]
  nlinarith

end Rigidity

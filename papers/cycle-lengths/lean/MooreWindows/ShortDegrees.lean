import MooreWindows.Base

/-!
# Local counts in the possible degree-57 Moore graph

Start with the degree, order and exclusion of triangles and four-cycles.
Counting common neighbours recovers the exact Moore identity. The average
degree estimate in paper 9 follows by completing an integer square.
-/

namespace MooreWindows.Short
open Finset

/-- The neighbourhoods of a simple undirected graph. The last two
conditions exclude triangles and four-cycles respectively. -/
structure Moore (V : Type) [Fintype V] [DecidableEq V] where
  order : Fintype.card V = 3250
  N : V → Finset V
  reg : ∀ x, (N x).card = 57
  loopless : ∀ x, x ∉ N x
  symm : ∀ {x y}, y ∈ N x → x ∈ N y
  triangle : ∀ {x y}, y ∈ N x → N x ∩ N y = ∅
  square : ∀ {x y}, x ≠ y → (N x ∩ N y).card ≤ 1

namespace Moore
variable {V : Type} [Fintype V] [DecidableEq V] (G : Moore V)

def d (S : Finset V) (v : V) : ℤ := #(G.N v ∩ S)

def a (x y : V) : ℤ := if y ∈ G.N x then 1 else 0

theorem edge_ne {x y : V} (h : y ∈ G.N x) : x ≠ y := by
  rintro rfl
  exact G.loopless x h

theorem a_symm (x y : V) : G.a x y = G.a y x := by
  have h : y ∈ G.N x ↔ x ∈ G.N y := ⟨G.symm,G.symm⟩
  simp only [a,h]

theorem row (S : Finset V) (v : V) : ∑ x ∈ S, G.a v x = G.d S v := by
  unfold a d
  rw [sum_boole, filter_mem_eq_inter, inter_comm]

theorem col (v : V) : ∑ x, G.a x v = 57 := by
  simp_rw [fun x => G.a_symm x v]
  rw [G.row, d, inter_univ, G.reg]
  rfl

theorem common (x y : V) :
    ∑ z, G.a x z * G.a y z = ((G.N x ∩ G.N y).card : ℤ) := by
  have hi (z : V) : G.a x z * G.a y z = if z ∈ G.N x ∩ G.N y then 1 else 0 := by
    by_cases hx : z ∈ G.N x <;> by_cases hy : z ∈ G.N y <;> simp [a, hx, hy]
  simp_rw [hi]
  rw [sum_boole, filter_mem_eq_inter, univ_inter]

theorem common_le (x y : V) :
    ((G.N x ∩ G.N y).card : ℤ) ≤ 1 + (if x = y then 56 else 0) - G.a x y := by
  by_cases heq : x = y
  · subst y
    simp [G.reg, a, G.loopless]
  by_cases hy : y ∈ G.N x
  · simp [G.triangle hy, a, hy, heq]
  simp [a, hy, heq]
  exact G.square heq

theorem sat (x y : V) :
    ((G.N x ∩ G.N y).card : ℤ) = 1 + (if x = y then 56 else 0) - G.a x y := by
  have h : ∑ v : V, ((G.N x ∩ G.N v).card : ℤ) = 57 * 57 := by
    simp_rw [← G.common x, G.a_symm x]
    rw [sum_comm]
    simp_rw [← mul_sum, G.col, ← sum_mul, G.col]
  have h' : ∑ v : V, ((1:ℤ) + (if x = v then 56 else 0) - G.a x v) = 57 * 57 := by
    rw [sum_sub_distrib, sum_add_distrib, sum_const, nsmul_eq_mul, card_univ,
      G.order, sum_ite_eq, G.row, d, inter_univ, G.reg]
    norm_num
  apply le_antisymm (G.common_le x y)
  by_contra! hn
  have hl := sum_lt_sum (s := univ) (f := fun v => ((G.N x ∩ G.N v).card : ℤ))
    (g := fun v => (1:ℤ) + (if x = v then 56 else 0) - G.a x v)
    (fun v _ => G.common_le x v) ⟨y,mem_univ _,hn⟩
  omega

theorem one {x y : V} (hne : x ≠ y) (ha : y ∉ G.N x) : #(G.N x ∩ G.N y) = 1 := by
  have := G.sat x y
  simpa [a, hne, ha] using this

theorem first (S : Finset V) : ∑ x, G.d S x = 57 * (S.card : ℤ) := by
  simp_rw [← G.row]
  rw [sum_comm]
  simp_rw [G.col, sum_const, nsmul_eq_mul]
  ring

theorem second (S : Finset V) :
    ∑ x, G.d S x ^ 2 = 56*(S.card : ℤ) + S.card^2 - ∑ x ∈ S, G.d S x := by
  have piece (x : V) (hx : x ∈ S) :
      ∑ y ∈ S, ∑ z, G.a x z * G.a y z = S.card + (56:ℤ) - G.d S x := by
    simp_rw [G.common, G.sat]
    rw [sum_sub_distrib, sum_add_distrib, sum_const, nsmul_eq_mul, sum_ite_eq, G.row]
    simp [hx]
  have expand (z : V) : G.d S z ^ 2 = ∑ x ∈ S, ∑ y ∈ S, G.a x z * G.a y z := by
    rw [← G.row, sq, sum_mul_sum]
    simp_rw [G.a_symm z]
  simp_rw [expand]
  rw [sum_comm]
  have h : ∀ x ∈ S, (∑ z, ∑ y ∈ S, G.a x z * G.a y z) = S.card + (56:ℤ) - G.d S x := by
    intro x hx
    rw [sum_comm, piece x hx]
  rw [sum_congr rfl h, sum_sub_distrib, sum_const, nsmul_eq_mul]
  ring

/-- The average internal degree is at most 7 + |S|/65.
No eigenvalue or real-analysis library is needed. -/
theorem average (S : Finset V) :
    65 * (∑ x ∈ S, G.d S x) ≤ (S.card : ℤ) * (455 + S.card) := by
  have localSq (x : V) : (0:ℤ) ≤
      4225 * (G.d S x)^2 - 130 * S.card * G.d S x + (S.card:ℤ)^2 +
      (if x ∈ S then 455^2 + 910*S.card - 59150*G.d S x else 0) := by
    split
    · nlinarith only [sq_nonneg (65 * G.d S x - 455 - S.card)]
    · nlinarith only [sq_nonneg (65 * G.d S x - S.card)]
  have h := sum_nonneg (s := univ) (fun x _ => localSq x)
  rw [sum_add_distrib, sum_add_distrib, sum_sub_distrib, ← mul_sum, ← mul_sum,
    G.second, G.first, sum_const, nsmul_eq_mul, card_univ, G.order, sum_ite_mem,
    univ_inter, sum_sub_distrib, sum_const, nsmul_eq_mul, ← mul_sum] at h
  push_cast at h
  linarith only [h]

end Moore
end MooreWindows.Short

import Mathlib

/-!
# Moore graphs of diameter two

`Short G`: no triangles and no 4-cycles. `Moore G k`: also `k`-regular, and distinct nonadjacent
vertices have a common neighbour. `a G` is the adjacency matrix with integer entries.
-/

namespace PlanarSwap

open Finset

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- No triangles, and two distinct vertices have at most one common neighbour. -/
structure Short (G : SimpleGraph V) : Prop where
  tri : ∀ u v w, G.Adj u v → G.Adj v w → ¬ G.Adj u w
  quad : ∀ u v p q, G.Adj u p → G.Adj p v → G.Adj u q → G.Adj q v → u = v ∨ p = q

/-- A Moore graph of diameter two and degree `k`. -/
structure Moore (G : SimpleGraph V) [DecidableRel G.Adj] (k : ℕ) : Prop extends Short G where
  deg : ∀ v, G.degree v = k
  diam : ∀ u v, u ≠ v → ¬ G.Adj u v → ∃ w, G.Adj u w ∧ G.Adj w v

/-- The adjacency matrix. -/
def a (G : SimpleGraph V) [DecidableRel G.Adj] (u v : V) : ℤ := if G.Adj u v then 1 else 0

variable {G : SimpleGraph V} [DecidableRel G.Adj] {k : ℕ}

theorem a_zo (u v : V) : a G u v = 0 ∨ a G u v = 1 := by unfold a; split_ifs <;> simp

theorem a_symm (u v : V) : a G u v = a G v u := by simp only [a, G.adj_comm]

@[simp] theorem a_self (u : V) : a G u u = 0 := by simp [a]

theorem a_of {u v : V} (h : G.Adj u v) : a G u v = 1 := if_pos h

theorem a_not {u v : V} (h : ¬ G.Adj u v) : a G u v = 0 := if_neg h

theorem a_sum (v : V) : ∑ u, a G v u = G.degree v := by
  rw [← SimpleGraph.card_neighborFinset_eq_degree, SimpleGraph.neighborFinset_eq_filter, card_filter]
  push_cast; rfl

theorem Moore.row (h : Moore G k) (v : V) : ∑ u, a G v u = k := by rw [a_sum, h.deg]

/-- `A² = J - A + (k-1) I` -/
theorem Moore.sq (h : Moore G k) (u v : V) :
    ∑ t, a G u t * a G t v = 1 - a G u v + if u = v then (k : ℤ) - 1 else 0 := by
  by_cases huv : u = v
  · subst huv
    have : ∀ t, a G u t * a G t u = a G u t := fun t => by
      rw [a_symm t u]; rcases a_zo (G := G) u t with h | h <;> simp [h]
    simp [this, h.row]
  · by_cases hA : G.Adj u v
    · rw [if_neg huv, a_of hA]
      simpa using sum_eq_zero fun t _ => by
        by_cases h1 : G.Adj u t
        · rw [a_not (G := G) (u := t) (v := v) fun h2 => h.tri u t v h1 h2 hA, mul_zero]
        · rw [a_not h1, zero_mul]
    · obtain ⟨w, h1, h2⟩ := h.diam u v huv hA
      rw [if_neg huv, a_not hA, sum_eq_single w, a_of h1, a_of h2]
      · norm_num
      · intro t _ ht
        by_cases h3 : G.Adj u t
        · by_cases h4 : G.Adj t v
          · exact absurd ((h.quad u v t w h3 h4 h1 h2).resolve_left huv) ht
          · rw [a_not h4, mul_zero]
        · rw [a_not h3, zero_mul]
      · simp

end PlanarSwap

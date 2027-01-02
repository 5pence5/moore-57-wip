import Covers.Main
import Covers.Large
import Covers.Taylor

/-!
# Cutting an antipodal distance-regular graph of diameter 3 into pieces that all have an edge
-/

open Finset

namespace Covers

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

/-- **Problem 41 of van Dam, Koolen and Tanaka for antipodal graphs of diameter 3.**  Let `G` be
distance-regular, antipodal and of diameter 3.  Every set `S` whose removal
leaves a disconnected graph without isolated vertices has at least as many vertices as an edge has
neighbours. -/
theorem edge_cut_antipodal (hd : IsDistanceRegular G) (ha : IsAntipodalThree G)
    {S : Finset V} (hS : IsEdgeCut G S) {x y : V} (e : G.Adj x y) :
    ((nb G x ∪ nb G y) \ {x, y}).card ≤ S.card := by
  obtain ⟨k, a, μ, h⟩ := exists_cover hd ha
  have hk : 0 < k := by rw [← h.reg x, card_pos]; exact ⟨y, by simpa using e⟩
  have hc := h.count e
  have hsz : ((nb G x ∪ nb G y) \ {x, y}).card = 2 * k - 2 - a := by
    have h1 := card_union_add_card_inter (nb G x) (nb G y)
    rw [h.adj x y e, h.reg, h.reg] at h1
    rw [card_sdiff_of_subset (by
      intro t ht; simp only [mem_insert, mem_singleton] at ht
      rcases ht with rfl | rfl <;> simp [e, e.symm]), card_pair e.ne]
    omega
  rw [hsz]
  obtain ⟨u, u', hu⟩ := ha.2.1
  have hne : u ≠ u' := by rintro rfl; simp at hu
  have hr : 2 ≤ (fib (far G) u).card := by
    rw [← card_pair hne]
    apply card_le_card
    intro t ht
    simp only [mem_insert, mem_singleton] at ht
    rcases ht with rfl | rfl
    · simpa using h.refl _
    · exact mem_fib.mpr (Or.inr hu)
  rcases Nat.lt_or_ge (fib (far G) u).card 3 with c | c
  · have hr2 : ∀ z, (fib (far G) z).card = 2 := fun z => by rw [h.fib_card_eq z u]; omega
    rw [hr2] at hc
    exact Cover.cut_two h (by omega) hr2 hS
  · exact h.cut_large u c hk hS

end Covers

import MooreWindows.SurgeryExtra

/-!
# One long cycle suffices for all the middle lengths

Suppose a cycle misses a vertex a and its whole neighbourhood.
Cut it down to an arbitrary arc on n−3 vertices. Each endpoint
has an unused common neighbour with a. If the neighbours differ,
the link through a adds three vertices. If they coincide, use their
one-vertex link first and then add two with the same spare centre.

Here a neighbour of a may be the root. No preferred orientation,
particular starting position or reserve of matching edges is needed.
-/

namespace MooreWindows.Short
open Finset
variable {V : Type} [Fintype V] [DecidableEq V] {G : Moore V}

namespace Arc
variable (A : Arc G)

/-- The short-link exception costs exactly two, recovered immediately. -/
theorem complete (a : V) (ha : a ∉ A.S) (hN : Disjoint A.S (G.N a)) (hl : 684 ≤ #A.S) :
    HasCycle G (#A.S+3) := by
  have far : ∀ t ∈ A.S, ∃ y ∈ G.N a, y ∈ G.N t :=
    fun t ht => G.between (fun e => ha (e ▸ ht)) (disjoint_left.mp hN ht)
  obtain ⟨y,hy,ey⟩ := far A.stop A.last
  obtain ⟨z,hz,ez⟩ := far A.start A.first
  have hyo := disjoint_right.mp hN hy
  have hzo := disjoint_right.mp hN hz
  by_cases h : y = z
  · subst z
    obtain ⟨C,hC,_⟩ := A.single (by omega) hyo ey ez
    have hsize : #C.S = #A.S + 1 := by rw [hC,card_insert_of_notMem hyo]
    have spare : C.Spare y a := by
      constructor
      · rw [hC]; simp [ha,G.edge_ne hy]
      · have hsub : (G.N a).erase y ∩ C.S ⊆ ∅ := by
          intro x hx
          obtain ⟨h₁,h₂⟩ := mem_inter.mp hx
          rw [hC] at h₂
          exact (disjoint_left.mp hN ((mem_insert.mp h₂).resolve_left (mem_erase.mp h₁).1)
            (mem_of_mem_erase h₁)).elim
        exact le_trans (card_le_card hsub) (by simp)
    obtain ⟨D,_,hd⟩ := C.extra y a spare (by omega) (.inl rfl)
    exact ⟨D,by omega⟩
  · obtain ⟨C,_,hC,_⟩ := A.triple ha hyo hzo h ey hy hz ez
    exact ⟨C,hC⟩

end Arc

namespace Cycle
variable (C : Cycle G)

/-- Stronger interval form. Avoiding one closed neighbourhood suffices
for every length from 687 to three beyond the length of the given cycle. -/
theorem interval (a : V) (ha : a ∉ C.S) (hN : Disjoint C.S (G.N a)) (n : ℕ)
    (lo : 687 ≤ n) (hi : n ≤ #C.S + 3) : HasCycle G n := by
  obtain ⟨x,hx⟩ := card_pos.mp (show 0 < #C.S by omega)
  let A := C.cut x hx
  have hA : A.S = C.S := rfl
  obtain ⟨B,hsub,hsize,_,_⟩ := A.trim (#C.S+3-n) (by rw [hA]; omega)
  rw [hA] at hsub hsize
  have hB := B.complete a (fun h => ha (hsub h)) (Disjoint.mono_left hsub hN) (by omega)
  rwa [show #B.S+3 = n by omega] at hB

theorem middle (a : V) (ha : a ∉ C.S) (hN : Disjoint C.S (G.N a)) (hc : #C.S = 3192)
    (n : ℕ) (lo : 1431 ≤ n) (hi : n ≤ 3195) : HasCycle G n :=
  C.interval a ha hN n (by omega) (by omega)

end Cycle
end MooreWindows.Short

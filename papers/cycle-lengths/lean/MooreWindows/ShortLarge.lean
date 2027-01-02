import MooreWindows.ShortSlots

/-!
# A cycle through 56 complete branches

Any one branch may be reserved. The cycle misses its centre and all
57 neighbours of that centre, so every one of these vertices is free.
-/
namespace MooreWindows.Short
open Finset
variable {V : Type} [Fintype V] [DecidableEq V] (G : Moore V)

theorem Moore.largeCycle (r : V) (i : Branch) :
    ∃ D : Cycle G, #D.S = 3192 ∧ r ∉ D.S ∧ G.centre r i ∉ D.S ∧
      Disjoint D.S (G.N (G.centre r i)) := by
  let S := (univ : Finset Branch).erase i
  have sz : #S = 56 := by
    unfold S
    rw [card_erase_of_mem (mem_univ _),card_univ,Fintype.card_fin]
  obtain ⟨R⟩ := Route.exists_route G r (S := S) (by omega)
  obtain ⟨L,sys⟩ := R.system
  obtain ⟨hc,hl⟩ := R.limit sys
  obtain ⟨D,hD,hd⟩ := R.paired R.start (q := 28) (by omega) sys.sep hc hl
    (fun _ _ => R.all_offered sys (R.offset R.start _))
    (fun _ _ => by rw [sys.support]; exact free _)
  rw [sys.support,chosen_size,sz] at hD
  have outside : ∀ x ∈ D.S, x ≠ G.centre r i ∧ x ∉ G.N (G.centre r i) := by
    intro x hx
    rcases hd x hx with h|⟨j,hj,rfl⟩
    · rw [sys.support] at h
      obtain ⟨a,ha,rfl⟩ := chosen_mem.mp h
      exact ⟨fun he => G.leaf_not_centre r a (he.symm ▸ G.centre_mem r i),
        fun hm => (mem_erase.mp ha).1 (G.leaf_position r hm)⟩
    · exact ⟨(G.centre_injective r).ne (mem_erase.mp hj).1,
        G.apart (G.symm (G.centre_mem r i)) (G.symm (G.centre_mem r j))⟩
  exact ⟨D,hD,fun h => (outside r h).2 (G.symm (G.centre_mem r i)),
    fun h => (outside _ h).1 rfl,disjoint_left.mpr fun _ h => (outside _ h).2⟩

theorem Moore.nearCycle (r : V) : HasCycle G 3248 := by
  have sz : #(univ : Finset Branch) = 57 := by rw [card_univ,Fintype.card_fin]
  obtain ⟨R⟩ := Route.exists_route G r (S := univ) (by omega)
  obtain ⟨L,sys⟩ := R.system
  obtain ⟨hc,hl⟩ := R.limit sys
  obtain ⟨D,hD,_⟩ := R.paired R.start (q := 28) (by omega) sys.sep hc hl
    (fun _ _ => R.all_offered sys (R.offset R.start _))
    (fun _ _ => by rw [sys.support]; exact free _)
  rw [sys.support,chosen_size,sz] at hD
  exact ⟨D,hD⟩

end MooreWindows.Short

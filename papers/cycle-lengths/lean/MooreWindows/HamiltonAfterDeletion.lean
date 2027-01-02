import MooreWindows.Cycles
import MooreWindows.ShortLarge
namespace MooreWindows.Short
open Finset
variable {V : Type} [Fintype V] [DecidableEq V] (G : Moore V)

/-- Delete a vertex and all its neighbours: what is left has a Hamilton cycle. -/
theorem Moore.ballDeleted (a : V) :
    ∃ D : Cycle G, D.S = (univ : Finset V) \ insert a (G.N a) := by
  obtain ⟨r,hr⟩ := card_pos.mp (show 0 < #(G.N a) by rw [G.reg a]; decide)
  obtain ⟨i,hi⟩ := G.centre_image r (G.symm hr)
  obtain ⟨D,hd,_,h1,h2⟩ := G.largeCycle r i
  rw [hi] at h1 h2
  refine ⟨D,eq_of_subset_of_card_le ?_ ?_⟩
  · intro x hx
    refine mem_sdiff.mpr ⟨mem_univ _,fun h => ?_⟩
    rcases mem_insert.mp h with rfl|h
    · exact h1 hx
    · exact disjoint_left.mp h2 hx h
  · rw [hd,card_sdiff_of_subset (subset_univ _),card_insert_of_notMem (G.loopless a),G.reg,card_univ,G.order]

set_option maxRecDepth 10000 in
/-- Delete both ends of any edge: what is left has a Hamilton cycle. -/
theorem Moore.edgeDeleted (r s : V) (h : s ∈ G.N r) :
    ∃ D : Cycle G, D.S = ((univ : Finset V).erase r).erase s := by
  obtain ⟨i,rfl⟩ := G.centre_image r h
  have sz : #(univ : Finset Branch) = 57 := by rw [card_univ,Fintype.card_fin]
  obtain ⟨R⟩ := Route.exists_route G r (S := univ) (by omega)
  obtain ⟨L,sys⟩ := R.system
  obtain ⟨hc,hl⟩ := R.limit sys
  have hb : R.σ i ∈ (univ : Finset Branch) := mem_univ _
  obtain ⟨P,n,sep,ready,hp⟩ := R.slots hb (q := 28) (by omega)
    (fun _ _ => R.all_offered sys (R.offset hb _))
    (fun _ _ => by rw [sys.support]; exact free _)
  obtain ⟨D,hD,k⟩ := pairCentres P L hc sys.sep sep ready (by omega)
  rw [sys.support,chosen_size,sz,n] at k
  have ne : ∀ j < 56, G.centre r i ≠ G.centre r (R.σ^[j] (R.σ i)) := by
    intro j hj
    have := R.different (mem_univ i) (j := 0) (k := j+1) (by omega) (by omega) (by omega)
    rw [Function.iterate_succ_apply] at this
    exact (G.centre_injective r).ne this
  have bound (P : List (Slot G)) (z : V) (ht : ∀ p ∈ P, z ≠ p.a ∧ z ≠ p.b)
      (T : Finset V) (hz : z ∉ T) : z ∉ adjoin P T := by
    induction P generalizing T with
    | nil => exact hz
    | cons p P ih =>
      have h := ht p (by simp)
      exact ih (fun z hz => ht z (List.mem_cons_of_mem _ hz)) _ (by simp [h.1,h.2,hz])
  have h1 : G.centre r i ∉ D.S := by
    rw [hD]
    refine bound P _ ?_ _ (by rw [sys.support]; exact free _)
    intro p hh
    obtain ⟨j,hj,rfl⟩ := hp p hh
    refine ⟨ne _ (by omega),?_⟩
    have := ne (2*j+1) (by omega)
    rwa [Function.iterate_succ_apply'] at this
  have h2 : r ∉ D.S := by
    rw [hD]
    refine bound P _ ?_ _ ?_
    · intro p hh
      obtain ⟨j,hj,rfl⟩ := hp p hh
      exact ⟨fun e => G.loopless r (by have := G.centre_mem r (R.σ^[2*j] (R.σ i)); rwa [show G.centre r _ = r from e.symm] at this),
        fun e => G.loopless r (by have := G.centre_mem r (R.σ (R.σ^[2*j] (R.σ i))); rwa [show G.centre r _ = r from e.symm] at this)⟩
    · rw [sys.support]
      intro h
      obtain ⟨a,_,he⟩ := chosen_mem.mp h
      exact (G.leaf_mem r a).1 he
  refine ⟨D,eq_of_subset_of_card_le ?_ ?_⟩
  · intro x hx
    exact mem_erase.mpr ⟨fun e => h1 (e ▸ hx),mem_erase.mpr ⟨fun e => h2 (e ▸ hx),mem_univ _⟩⟩
  · rw [k,card_erase_of_mem (mem_erase.mpr ⟨fun e => G.loopless r (by rwa [e] at h),mem_univ _⟩),
      card_erase_of_mem (mem_univ _),card_univ,G.order]
end MooreWindows.Short

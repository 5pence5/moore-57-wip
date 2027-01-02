import MooreWindows.ShortSlots
import MooreWindows.TopJoin
import MooreWindows.PairIndices

/-! # Completing a modified system with nonconsecutive pairs of slots -/
namespace MooreWindows.Short
open Finset
noncomputable section
variable {V : Type} [Fintype V] [DecidableEq V] {G : Moore V} {r : V}

namespace Route
variable (R : Route G r univ) {L : List (Cycle G)}

theorem finishPairs (P : Finset Branch) (hP : #P = 27)
    (hind : ∀ i ∈ P, R.σ i ∉ P) (hs : Separate L) (hlo : 0 < L.length)
    (hhi : L.length ≤ 28) (off : ∀ i ∈ P, R.offers L i)
    (hf : ∀ i ∈ P, G.centre r i ∉ cover L ∧ G.centre r (R.σ i) ∉ cover L) :
    HasCycle G (#(cover L) + 54) := by
  let s := fun i : ↥P => R.slot i.val (mem_univ _) (off _ i.property)
  let Q := P.attach.toList.map s
  have hn : Q.length = 27 := by simp [Q,hP]
  have hp : Q.Pairwise Slot.apart := by
    rw [show Q = _ from rfl,List.pairwise_map]
    refine (nodup_toList _).pairwise_of_forall_ne ?_
    intro a _ b _ hab
    have hne : b.val ≠ a.val := fun h => hab (Subtype.ext h.symm)
    apply R.independent
    · exact hne
    · exact fun h => hind _ a.property (h ▸ b.property)
    · exact fun h => hind _ b.property (h.symm ▸ a.property)
    · exact fun h => hne (R.inj (mem_univ _) (mem_univ _) h)
  have hr : ∀ p ∈ Q, p.Ready L := by
    intro p hm
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp hm
    exact R.isReady (mem_univ _) _ (hf _ i.property).1 (hf _ i.property).2
  obtain ⟨D,_,k⟩ := pairCentres Q L hlo hs hp hr (by omega)
  exact ⟨D,by omega⟩

theorem edgeFrom {C : Cycle G} {i : Branch} {a : Fin 56}
    (sys : System G (chosen G r univ) R.f L) (hc : C ∈ L)
    (ha : a ∈ level G r i C.S) :
    C.uses (G.leaf r (i,a)) (G.leaf r (R.advance (i,a))) :=
  .inl ⟨at_level.mp ha,(sys.edges C hc _ (at_level.mp ha)).trans (R.f_leaf _)⟩

theorem arcEdge {C F : Cycle G} {A : Arc G} {i : Branch} {a : Fin 56}
    (sys : System G (chosen G r univ) R.f L) (hc : C ∈ L)
    (sub : A.S ⊆ C.S) (hf : A.f = C.next) (keep : A.keeps F)
    (ho : G.leaf r (i,a) ≠ A.stop) (ha : a ∈ level G r i A.S) :
    F.uses (G.leaf r (i,a)) (G.leaf r (R.advance (i,a))) := by
  have h := keep _ (mem_erase.mpr ⟨ho,at_level.mp ha⟩)
  rwa [hf,sys.edges C hc _ (sub (at_level.mp ha)), R.f_leaf] at h

/-- An intact cycle can be cut at the matching from z to y or from y
to z. For every other position all its edges remain usable. -/
theorem second {D : Cycle G} (sys : System G (chosen G r univ) R.f L) (hd : D ∈ L)
    {y z : Branch} (hz : R.σ z = y ∨ R.σ y = z) :
    ∃ B : Arc G, B.S = D.S ∧
      ((G.centre r z ∈ G.N B.stop ∧ G.centre r y ∈ G.N B.start) ∨
       (G.centre r z ∈ G.N B.start ∧ G.centre r y ∈ G.N B.stop)) ∧
      ∀ F : Cycle G, B.keeps F → ∀ i, i ≠ y → i ≠ z → ∀ a ∈ level G r i D.S,
        F.uses (G.leaf r (i,a)) (G.leaf r (R.advance (i,a))) := by
  have aux (j : Branch) : ∃ B : Arc G, B.S = D.S ∧
      G.centre r j ∈ G.N B.stop ∧ G.centre r (R.σ j) ∈ G.N B.start ∧
      ∀ F : Cycle G, B.keeps F → ∀ i, i ≠ j → ∀ a ∈ level G r i D.S,
        F.uses (G.leaf r (i,a)) (G.leaf r (R.advance (i,a))) := by
    obtain ⟨u,hu⟩ := R.every sys hd j (mem_univ _)
    let B := D.cut _ (at_level.mp hu)
    refine ⟨B,rfl,G.symm (G.leaf_mem r (j,u)).2,?_,?_⟩
    · change G.centre r (R.σ j) ∈ G.N (D.next (G.leaf r (j,u)))
      rw [sys.edges D hd _ (at_level.mp hu),R.f_leaf]
      have h := G.symm (G.leaf_mem r (R.advance (j,u))).2
      rw [R.fst] at h
      exact h
    · intro F keep i hn a ha
      exact R.arcEdge sys hd (A := B) Subset.rfl rfl keep
        (fun h => hn (congrArg Prod.fst (G.leaf_injective r h))) ha
  rcases hz with h|h
  · obtain ⟨B,s,a,b,k⟩ := aux z
    rw [h] at b
    exact ⟨B,s,.inl ⟨a,b⟩,fun F hk i _ hn => k F hk i hn⟩
  · obtain ⟨B,s,a,b,k⟩ := aux y
    rw [h] at b
    exact ⟨B,s,.inr ⟨b,a⟩,fun F hk i hn _ => k F hk i hn⟩

end Route
end
end MooreWindows.Short

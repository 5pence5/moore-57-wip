import MooreWindows.ShortOperate
import MooreWindows.TurnFinish

/-!
# Matching edges surviving the first Hamilton switch

Only two matching edges are cut. Their initial vertices lie in different
branches. Every branch therefore retains at least 55 of its 56 outgoing
matching edges, even at the two positions affected by the switch.
-/
namespace MooreWindows.Short.Route
open Finset
variable {V : Type} [Fintype V] [DecidableEq V] {G : Moore V} {r : V}
  (R : Route G r univ)

theorem added_eq (x : Branch) (ham : Bool) (U : Finset V) :
    R.added x ham ∪ U = R.extras x ham U := by
  cases ham <;> simp [added,extras]

set_option maxRecDepth 10000 in
private theorem keptEdges {a : Label} {A B : Arc G} {T : List (Cycle G)}
    (cuts : R.Cuts a A B T) (M : List (Cycle G))
    (ma : ∃ C ∈ M, A.keeps C) (mb : ∃ C ∈ M, B.keeps C)
    (mt : ∀ C ∈ T, C ∈ M) (i : Branch) : 55 ≤ #(R.present M i) := by
  let bad := if i = a.1 then (R.turn a).2 else (R.advance a).2
  suffices sub : univ.erase bad ⊆ R.present M i by
    have h := card_le_card sub
    rw [card_erase_of_mem (mem_univ _),card_univ,Fintype.card_fin] at h
    exact h
  intro b hb
  have ne := (mem_erase.mp hb).1
  have mem : G.leaf r (i,b) ∈ chosen G r univ := chosen_leaf.mpr (mem_univ _)
  rw [← cuts.support,mem_union,mem_union] at mem
  apply R.mem_present.mpr
  rcases mem with (ha|hb)|ht
  · obtain ⟨C,hC,hk⟩ := ma
    have hn : G.leaf r (i,b) ≠ A.stop := by
      rw [cuts.stopA]
      intro h
      have eq := G.leaf_injective r h
      have hi : i = a.1 := (congrArg Prod.fst eq).trans (R.turn_pos _)
      apply ne
      rw [show bad = (R.turn a).2 by simp [bad,hi]]
      exact congrArg Prod.snd eq
    have h := hk _ (mem_erase.mpr ⟨hn,ha⟩)
    rw [cuts.pathA _ ha,R.f_leaf] at h
    exact ⟨C,hC,h⟩
  · obtain ⟨C,hC,hk⟩ := mb
    have hn : G.leaf r (i,b) ≠ B.stop := by
      rw [cuts.stopB]
      intro h
      have eq := G.leaf_injective r h
      have hi : i = R.σ a.1 := (congrArg Prod.fst eq).trans (R.fst _)
      have hne : i ≠ a.1 := hi ▸ (R.diff (mem_univ _)).symm
      apply ne
      rw [show bad = (R.advance a).2 by simp [bad,hne]]
      exact congrArg Prod.snd eq
    have h := hk _ (mem_erase.mpr ⟨hn,hb⟩)
    rw [cuts.pathB _ hb,R.f_leaf] at h
    exact ⟨C,hC,h⟩
  · obtain ⟨C,hC,hm⟩ := in_cover.mp ht
    exact ⟨C,mt C hC,.inl ⟨hm,(cuts.original C hC _ hm).trans (R.f_leaf _)⟩⟩

set_option maxRecDepth 10000 in
theorem startRich (ham : Bool) :
    ∃ (x : Branch) (M : List (Cycle G)), Separate M ∧ 0 < M.length ∧ M.length ≤ 28 ∧
      cover M = R.extras x ham (chosen G r univ) ∧
      (∀ C ∈ M, R.carries x C.S C) ∧ (∀ i, 55 ≤ #(R.present M i)) := by
  obtain ⟨a,A,B,T,cuts⟩ := R.makeCuts
  have other : ∀ C ∈ T, R.carries a.1 C.S C := by
    intro C hC
    apply R.fromOriginal _ _ _ (cuts.original C hC)
    intro t ht
    rw [← cuts.support]
    exact mem_union_right _ (in_cover.mpr ⟨_,hC,ht⟩)
  have fresh : Disjoint (R.added a.1 ham ∪ (A.S ∪ B.S)) (cover T) := by
    apply disjoint_union_left.mpr
    refine ⟨?_,cuts.apartT⟩
    have hs := R.freshSet a.1 ham
    rw [← cuts.support,disjoint_union_right] at hs
    exact hs.2
  rcases cuts.cases with ⟨hl,ha,hb⟩|⟨hl,ha,hb⟩
  · obtain ⟨D,hD,d,ka,kb⟩ := R.externalKeep cuts ha hb ham
    rw [← hD] at fresh
    refine ⟨a.1,D::T,separated_cons cuts.rest fresh,(by simp),
      (by rw [List.length_cons]; omega),?_,?_,R.keptEdges cuts _
      ⟨D,by simp,ka⟩ ⟨D,by simp,kb⟩ (fun _ h => List.mem_cons_of_mem _ h)⟩
    · rw [cover,hD,union_assoc,cuts.support,R.added_eq]
    intro F hf
    rcases List.mem_cons.mp hf with rfl|h
    · exact d
    exact other _ h
  · obtain ⟨D,E,hD,dis,d,e,ka,kb⟩ := R.internalKeep cuts ha hb ham
    rw [← hD,disjoint_union_left] at fresh
    have hsep := separated_cons (separated_cons cuts.rest fresh.2)
      (show Disjoint D.S (cover (E::T)) from disjoint_union_right.mpr ⟨dis,fresh.1⟩)
    refine ⟨a.1,D::E::T,hsep,(by simp),(by rw [List.length_cons,List.length_cons]; omega),
      ?_,?_,R.keptEdges cuts _ ⟨D,by simp,ka⟩ ⟨E,by simp,kb⟩ (fun _ h => by simp [h])⟩
    · rw [cover,cover,← union_assoc,hD,union_assoc,cuts.support,R.added_eq]
    intro F hf
    rcases List.mem_cons.mp hf with rfl|h
    · exact d
    rcases List.mem_cons.mp h with rfl|h
    · exact e
    exact other _ h

end MooreWindows.Short.Route

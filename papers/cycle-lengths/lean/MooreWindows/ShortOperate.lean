import MooreWindows.ShortTurn
import MooreWindows.TurnClose

/-!
# Realising the final one-centre switch and the root detour

In the two-cycle case the new paths are joined into a cycle. In the
one-cycle case they are closed separately. The core leaves are unchanged.
-/
namespace MooreWindows.Short
set_option maxRecDepth 10000
open Finset
noncomputable section
variable {V : Type} [Fintype V] [DecidableEq V] {G : Moore V} {r : V}
  {A B : Arc G} {T : List (Cycle G)}

theorem root_free (G : Moore V) (r : V) : r ∉ chosen G r univ := by
  intro h
  obtain ⟨a,_,he⟩ := chosen_mem.mp h
  exact (G.leaf_mem r a).1 he

theorem separated_cons {C : Cycle G} (sep : Separate T) (hd : Disjoint C.S (cover T)) :
    Separate (C::T) := List.pairwise_cons.mpr
  ⟨fun D hD => disjoint_left.mpr (fun _ hx hy =>
    disjoint_left.mp hd hx (in_cover.mpr ⟨D,hD,hy⟩)),sep⟩

namespace Route
variable (R : Route G r univ) {a : Label}

/-- Centre y is always consumed. The longer choice also uses the
root and the two neighbouring centres x and z. -/
def added (x : Branch) (ham : Bool) : Finset V :=
  if ham then {G.centre r x,G.centre r (R.σ x),G.centre r (R.σ (R.σ x)),r}
  else {G.centre r (R.σ x)}

theorem freshSet (x : Branch) (ham : Bool) :
    Disjoint (R.added x ham) (chosen G r univ) := by
  cases ham <;> simp [added,disjoint_insert_left,free,root_free]

theorem extendCarry (x : Branch) (U : Finset V) (D : Cycle G) (hd : R.carries x U D)
    (W : Finset V) (hf : Disjoint W (chosen G r univ)) (hw : D.S = W ∪ U) :
    R.carries x D.S D := by
  intro i hi hn
  have e : level G r i D.S = level G r i U := by
    ext b
    have h : G.leaf r (i,b) ∉ W := disjoint_right.mp hf (chosen_leaf.mpr (mem_univ _))
    simp [hw,h]
  rw [e]; exact hd i hi hn

theorem externalKeep (cuts : R.Cuts a A B T)
    (hA : A.start = G.leaf r (R.advance (R.turn a)))
    (hB : B.start = G.leaf r (R.advance (R.advance a))) (ham : Bool) :
    ∃ D : Cycle G, D.S = R.added a.1 ham ∪ (A.S ∪ B.S) ∧ R.carries a.1 D.S D ∧
      A.keeps D ∧ B.keeps D := by
  let x := a.1
  let y := R.σ x
  let z := R.σ y
  have one : (R.advance a).1 = y := R.fst a
  have two : (R.advance (R.turn a)).1 = y := by rw [R.fst,R.turn_pos]
  have three : (R.advance (R.advance a)).1 = z := by rw [R.fst,one]
  have xy : x ≠ y := R.diff (mem_univ _)
  have yz : y ≠ z := R.diff (mem_univ _)
  have xz : x ≠ z := R.apart (mem_univ _)
  have ea : G.centre r x ∈ G.N A.stop := by
    rw [cuts.stopA,← show (R.turn a).1 = x from R.turn_pos a]
    exact G.symm (G.leaf_mem _ _).2
  have eb : G.centre r y ∈ G.N B.stop := by
    rw [cuts.stopB,← one]; exact G.symm (G.leaf_mem _ _).2
  have ec : G.centre r y ∈ G.N A.start := by
    rw [hA,← two]; exact G.symm (G.leaf_mem _ _).2
  have ed : G.centre r z ∈ G.N B.start := by
    rw [hB,← three]; exact G.symm (G.leaf_mem _ _).2
  have freshAB {v : V} (h : v ∉ chosen G r univ) : v ∉ A.S ∪ B.S := by
    rw [← cuts.support] at h
    exact fun m => h (mem_union_left _ m)
  have hz : B.start ∈ G.N A.stop := by rw [hB,cuts.stopA]; exact G.symm (R.turn_edge a)
  obtain ⟨D,hD,ka,kb⟩ : ∃ D : Cycle G, D.S = R.added x ham ∪ (A.S ∪ B.S) ∧
      A.keeps D ∧ B.keeps D := by
    cases ham
    · obtain ⟨D,hD,ka,kb⟩ := A.joinDirect B cuts.dis (freshAB (free y)) hz ec eb
      exact ⟨D,by simpa [added,y] using hD,ka,kb⟩
    · obtain ⟨D,hD,ka,kb⟩ := A.viaRoot B cuts.dis (freshAB (free x)) (freshAB (free y))
        (freshAB (free z)) (freshAB (root_free G r)) ((G.centre_injective r).ne xy)
        ((G.centre_injective r).ne xz) ((G.centre_injective r).ne yz)
        (G.centre_mem r _) (G.centre_mem r _) (G.centre_mem r _) ea ec (.inr ⟨ed,eb⟩)
      exact ⟨D,by simpa [added,y,z] using hD,ka,kb⟩
  have ane : A.start ≠ A.stop := by
    rw [hA,cuts.stopA]
    exact (G.leaf_injective r).ne fun h => xy (by
      rw [← show (R.turn a).1 = x from R.turn_pos a,← two,h])
  have bne : B.start ≠ B.stop := by
    rw [hB,cuts.stopB]
    exact (G.leaf_injective r).ne fun h => yz (by rw [← one,← three,h])
  have p := R.arcCarries x A cuts.pathA ⟨_,hA,.inl two⟩
    ⟨_,cuts.stopA,.inl (R.turn_pos a)⟩ ane D ka
  have q := R.arcCarries x B cuts.pathB ⟨_,hB,.inr three⟩
    ⟨_,cuts.stopB,.inr one⟩ bne D kb
  exact ⟨D,hD,R.extendCarry _ _ _ (R.both p q) _ (R.freshSet x ham) hD,ka,kb⟩

set_option maxHeartbeats 700000 in
theorem internalKeep (cuts : R.Cuts a A B T)
    (hA : A.start = G.leaf r (R.advance (R.advance a)))
    (hB : B.start = G.leaf r (R.advance (R.turn a))) (ham : Bool) :
    ∃ D E : Cycle G, D.S ∪ E.S = R.added a.1 ham ∪ (A.S ∪ B.S) ∧
      Disjoint D.S E.S ∧ R.carries a.1 D.S D ∧ R.carries a.1 E.S E ∧
      A.keeps D ∧ B.keeps E := by
  let x := a.1
  let y := R.σ x
  let z := R.σ y
  let X := G.centre r x
  let Y := G.centre r y
  let Z := G.centre r z
  have one : (R.advance a).1 = y := R.fst a
  have two : (R.advance (R.turn a)).1 = y := by rw [R.fst,R.turn_pos]
  have three : (R.advance (R.advance a)).1 = z := by rw [R.fst,one]
  have xy : x ≠ y := R.diff (mem_univ _)
  have yz : y ≠ z := R.diff (mem_univ _)
  have xz : x ≠ z := R.apart (mem_univ _)
  have ane : A.start ≠ A.stop := by
    rw [hA,cuts.stopA]
    exact (G.leaf_injective r).ne fun h => xz (by
      rw [← show (R.turn a).1 = x from R.turn_pos a,← three,h])
  have bne : B.start ≠ B.stop := by
    rw [hB,cuts.stopB]
    exact (G.leaf_injective r).ne fun h =>
      R.turn_ne a (R.advance_inj (mem_univ _) (mem_univ _) h)
  have bigB : 2 ≤ #B.S := one_lt_card.mpr ⟨_,B.first,_,B.last,bne⟩
  have bigA : 3 ≤ #A.S := by
    have hm := mem_erase.mp (A.step _ (mem_erase.mpr ⟨ane,A.first⟩))
    have he : A.f A.start ≠ A.stop := by
      rw [cuts.pathA _ A.first,hA,R.f_leaf,cuts.stopA]
      intro h
      have e := congrArg Prod.fst (G.leaf_injective r h)
      rw [R.fst,three,R.turn_pos] at e
      exact R.distinct (b := x) (mem_univ _) (j := 0) (k := 3) (by decide)
        (by simp [Branch]) e.symm
    have sub : ({A.f A.start,A.start,A.stop} : Finset V) ⊆ A.S := by
      intro t ht
      simp only [mem_insert,mem_singleton] at ht
      rcases ht with rfl|rfl|rfl
      · exact hm.2
      · exact A.first
      · exact A.last
    simpa [hm.1,he,ane] using card_le_card sub
  have hxa : X ∈ G.N A.stop := by
    rw [cuts.stopA]
    have h := G.symm (G.leaf_mem r (R.turn a)).2
    rw [R.turn_pos] at h; exact h
  have hza : Z ∈ G.N A.start := by
    rw [hA]
    have h := G.symm (G.leaf_mem r (R.advance (R.advance a))).2
    rw [three] at h; exact h
  have hyb : Y ∈ G.N B.stop := by
    rw [cuts.stopB]
    have h := G.symm (G.leaf_mem r (R.advance a)).2
    rw [one] at h; exact h
  have hyb' : Y ∈ G.N B.start := by
    rw [hB]
    have h := G.symm (G.leaf_mem r (R.advance (R.turn a))).2
    rw [two] at h; exact h
  have away {v : V} (hv : v ∉ chosen G r univ) : v ∉ A.S ∧ v ∉ B.S := by
    rw [← cuts.support,mem_union,mem_union] at hv
    tauto
  have hx := away (free (G := G) (r := r) x)
  have hy := away (free (G := G) (r := r) y)
  have hz := away (free (G := G) (r := r) z)
  have hr := away (root_free G r)
  let W := if ham then ({X,Z,r} : Finset V) else ∅
  obtain ⟨E,hE,kb⟩ := B.single bigB hy.2 hyb hyb'
  obtain ⟨D,hD,ka⟩ : ∃ D : Cycle G, D.S = W ∪ A.S ∧ A.keeps D := by
    cases ham
    · obtain ⟨D,hD,k⟩ := A.direct bigA (by rw [hA,cuts.stopA]; exact G.symm (R.turn_edge a))
      exact ⟨D,by simpa [W] using hD,k⟩
    · obtain ⟨D,hD,_,k⟩ := A.triple hr.1 hx.1 hz.1 ((G.centre_injective r).ne xz)
        hxa (G.centre_mem r x) (G.centre_mem r z) hza
      exact ⟨D,by simpa [W,X,Z] using hD,k⟩
  have p := R.arcCarries x A cuts.pathA ⟨_,hA,.inr three⟩
    ⟨_,cuts.stopA,.inl (R.turn_pos a)⟩ ane D ka
  have q := R.arcCarries x B cuts.pathB ⟨_,hB,.inl two⟩
    ⟨_,cuts.stopB,.inr one⟩ bne E kb
  have hW : Disjoint W (chosen G r univ) := by
    cases ham <;> simp [W,X,Z,disjoint_insert_left,free,root_free]
  refine ⟨D,E,?_,?_,R.extendCarry _ _ _ p W hW hD,?_,ka,kb⟩
  · rw [hD,hE]
    change W ∪ A.S ∪ insert Y B.S = R.added x ham ∪ (A.S ∪ B.S)
    cases ham <;> ext t <;>
      simp [W,X,Y,Z,added,y,z,or_comm,or_left_comm,or_assoc]
  · have a1 := (G.centre_injective r).ne xy
    have a2 := (G.centre_injective r).ne yz
    have a3 := G.edge_ne (G.centre_mem r y)
    rw [hD,hE]
    cases ham <;> simp [W,X,Z,disjoint_insert_left,disjoint_insert_right,
      hx.2,hy.1,hz.2,hr.2,cuts.dis,a1.symm,a2,a3.symm]
  · rw [hE]
    exact R.fresh q (free y)

end Route
end
end MooreWindows.Short

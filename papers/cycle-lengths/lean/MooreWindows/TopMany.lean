import MooreWindows.TopSlots
import MooreWindows.SurgeryTrim

/-! # Lengths 3196 to 3248 when the matching system has at least two cycles

Delete d vertices from any first cycle. Say its ends now lie in positions
x and y. Pair the 56 other positions in order starting just after x. Use
the pair containing y to open a second cycle. Join as in TopJoin, then
use the remaining 27 pairs. Cutting the second cycle ensures that the
joined cycle still offers every edge position we need, even if very little
of the first cycle remains. -/
namespace MooreWindows.Short.Route
open Finset
noncomputable section
variable {V : Type} [Fintype V] [DecidableEq V] {G : Moore V} {r : V}
  (R : Route G r univ) {C D : Cycle G} {L : List (Cycle G)}

theorem manyOffers (sys : System G (chosen G r univ) R.f (C::D::L))
    {A : Arc G} {F : Cycle G} (sub : A.S ⊆ C.S) (af : A.f = C.next)
    (keep : A.keeps F) (i : Branch)
    (stop : ∀ u : Fin 56, G.leaf r (i,u) ≠ A.stop)
    (loss : #(level G r i C.S) ≤ #(level G r i A.S)+1)
    (old : ∀ u ∈ level G r i D.S, F.uses (G.leaf r (i,u)) (G.leaf r (R.advance (i,u)))) :
    R.offers (F::L) i := by
  have hc : C ∈ C::D::L := by simp
  have hd : D ∈ C::D::L := by simp
  constructor
  · have h1 : level G r i (A.S ∪ cover (D::L)) ⊆ R.present (F::L) i := by
      intro a ha
      apply R.mem_present.mpr
      rcases mem_union.mp (at_level.mp ha) with h|h
      · exact ⟨F,by simp,R.arcEdge sys hc sub af keep (stop a) (at_level.mpr h)⟩
      rw [cover] at h
      rcases mem_union.mp h with h|h
      · exact ⟨F,by simp,old a (at_level.mpr h)⟩
      obtain ⟨E,hE,he⟩ := in_cover.mp h
      exact ⟨E,List.mem_cons_of_mem _ hE,R.edgeFrom sys
        (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hE)) (at_level.mpr he)⟩
    have h2 : level G r i (cover (C::D::L)) = univ := by
      ext a; rw [sys.support,at_level,chosen_leaf]; simp
    have h3 := congrArg card h2
    have h4 := card_le_card h1
    have sep := apart_cover sys.sep
    rw [cover,level_union,card_union_of_disjoint (level_disjoint _ _ _ sep),
      card_univ,Fintype.card_fin] at h3
    rw [level_union,card_union_of_disjoint (level_disjoint _ _ _ (Disjoint.mono_left sub sep))] at h4
    omega
  · intro E hE
    rcases List.mem_cons.mp hE with rfl|hE
    · obtain ⟨u,hu⟩ := R.every sys hd i (mem_univ _)
      exact ⟨u,old _ hu⟩
    have hE' := List.mem_cons_of_mem C (List.mem_cons_of_mem D hE)
    obtain ⟨u,hu⟩ := R.every sys hE' i (mem_univ _)
    exact ⟨u,R.edgeFrom sys hE' hu⟩

private theorem avoids {r : V} {G : Moore V} {S : Finset Branch} {T : Finset V}
    (h : T ⊆ chosen G r S) : r ∉ T ∧ ∀ i, G.centre r i ∉ T := by
  constructor
  · intro hr
    obtain ⟨a,_,he⟩ := chosen_mem.mp (h hr)
    exact (G.leaf_mem r a).1 he
  · exact fun i hi => free i (h hi)

theorem assembled {F : Cycle G} {A : Arc G}
    (sys : System G (chosen G r univ) R.f (C::D::L)) (sub : A.S ⊆ C.S)
    {x y z : Branch} (hxy : x ≠ y) (hzx : z ≠ x) (hzy : z ≠ y)
    (hF : F.S = insert (G.centre r x) (insert (G.centre r y)
      (insert (G.centre r z) (insert r (A.S ∪ D.S))))) :
    Separate (F :: L) ∧
    #(cover (F::L)) + #C.S = 3192 + #A.S + 4 ∧
    ∀ i ∉ ({x,y,z} : Finset Branch), G.centre r i ∉ cover (F::L) := by
  have allT : A.S ∪ D.S ∪ cover L ⊆ chosen G r univ := by
    rw [← sys.support,cover,cover,union_assoc]
    exact union_subset_union_left sub
  obtain ⟨root,cent⟩ := avoids (S := univ) (r := r) (G := G) allT
  have hcr (i) := (G.edge_ne (G.centre_mem r i)).symm
  have inj := G.centre_injective r
  have eq : cover (F::L) = insert (G.centre r x) (insert (G.centre r y)
      (insert (G.centre r z) (insert r (A.S ∪ D.S ∪ cover L)))) := by
    rw [cover,hF]; simp only [insert_union]
  have tail := (List.pairwise_cons.mp sys.sep).2
  have dis := apart_cover sys.sep
  have dis' := apart_cover tail
  rw [cover] at dis
  refine ⟨List.pairwise_cons.mpr ⟨?_,(List.pairwise_cons.mp tail).2⟩,?_,?_⟩
  · intro E he
    apply disjoint_right.mpr
    intro v hv
    have hl : v ∈ cover L := in_cover.mpr ⟨E,he,hv⟩
    rw [hF]
    intro h
    simp only [mem_insert,mem_union] at h
    rcases h with rfl|rfl|rfl|rfl|h|h
    · exact cent x (mem_union_right _ hl)
    · exact cent y (mem_union_right _ hl)
    · exact cent z (mem_union_right _ hl)
    · exact root (mem_union_right _ hl)
    · exact disjoint_left.mp dis (sub h) (mem_union_right _ hl)
    · exact disjoint_left.mp dis' h hl
  · have size := congrArg card sys.support
    rw [cover,cover,card_union_of_disjoint dis,chosen_size,card_univ,Fintype.card_fin] at size
    rw [eq,card_insert_of_notMem (by simp [-mem_union,-union_assoc,inj.ne hxy,inj.ne hzx.symm,hcr,cent]),
      card_insert_of_notMem (by simp [-mem_union,-union_assoc,inj.ne hzy.symm,hcr,cent]),
      card_insert_of_notMem (by simp [-mem_union,-union_assoc,hcr,cent]),card_insert_of_notMem root,
      union_assoc,card_union_of_disjoint (Disjoint.mono_left sub dis)]
    omega
  · intro i hi
    simp only [mem_insert,mem_singleton,not_or] at hi
    rw [eq]
    simp [-mem_union,-union_assoc,inj.ne hi.1,inj.ne hi.2.1,inj.ne hi.2.2,hcr,cent]


theorem topMany (sys : System G (chosen G r univ) R.f (C::D::L))
    (n : ℕ) (lo : 3196 ≤ n) (hi : n ≤ 3248) : HasCycle G n := by
  let d := 3250-n
  have hd : 1 ≤ d := by omega
  have hd' : d ≤ 54 := by omega
  have hm : C ∈ C::D::L := by simp
  obtain ⟨A,x,a,b,sub,size,af,stop,start,loss⟩ := R.trim sys hm d hd hd'
  let y := R.σ^[d+1] x
  obtain ⟨xy,z,adj,zx,zy,P,hP,indep,away⟩ := R.pairIndices x d hd hd'
  obtain ⟨B,bs,be,kb⟩ := R.second sys (show D ∈ C::D::L by simp) adj
  have hs : Disjoint A.S B.S := by
    rw [bs]
    exact Disjoint.mono_left sub ((List.pairwise_cons.mp sys.sep).1 D (by simp))
  have inside : A.S ∪ B.S ⊆ chosen G r univ := by
    rw [bs,← sys.support,cover,cover]
    exact union_subset_union sub subset_union_left
  obtain ⟨hr,cent⟩ := avoids (S := univ) (G := G) (r := r) inside
  have ex : G.centre r x ∈ G.N A.stop := by rw [stop]; exact G.symm (G.leaf_mem r (x,a)).2
  have ey : G.centre r y ∈ G.N A.start := by rw [start]; exact G.symm (G.leaf_mem r (y,b)).2
  have inj := G.centre_injective r
  obtain ⟨F,hF,kA,kB⟩ := A.viaRoot B hs (cent x) (cent y) (cent z) hr
    (inj.ne xy) (inj.ne zx.symm) (inj.ne zy.symm)
    (G.centre_mem r x) (G.centre_mem r y) (G.centre_mem r z) ex ey be
  rw [bs] at hF
  obtain ⟨sep,siz,unused⟩ := R.assembled sys sub xy zx zy hF
  have offers : ∀ i ∈ P, R.offers (F::L) i := by
    intro i hi
    have haa : i ∉ ({x,y,z} : Finset Branch) := (away i hi).1
    simp only [mem_insert,mem_singleton,not_or] at haa
    apply R.manyOffers sys sub af kA i _ (loss i) (kb F kB i haa.2.1 haa.2.2)
    intro u he
    rw [stop] at he
    exact haa.1 (congrArg Prod.fst (G.leaf_injective r he))
  have hl := (R.limit sys).2
  simp only [List.length_cons] at hl
  have hfinal := R.finishPairs P hP indep sep (by simp)
    (by rw [List.length_cons]; omega) offers
    (fun i hi => ⟨unused _ (away i hi).1,unused _ (away i hi).2⟩)
  rwa [show #(cover (F::L)) + 54 = n by omega] at hfinal

end
end MooreWindows.Short.Route

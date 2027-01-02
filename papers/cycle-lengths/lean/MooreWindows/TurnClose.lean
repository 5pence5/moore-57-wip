import MooreWindows.SurgeryArc

/-!
# Closing the switch at length 3249

A direct closing edge consumes no additional vertex. When the switch
joins two different cycles, only the other cut needs a centre.
-/
namespace MooreWindows.Short.Arc
open Finset
variable {V : Type} [Fintype V] [DecidableEq V] {G : Moore V}
    (A : Arc G)

theorem direct (h : 3 ≤ #A.S) (e : A.start ∈ G.N A.stop) :
    ∃ C : Cycle G, C.S = A.S ∧ A.keeps C := by
  let f := fun t => if t = A.stop then A.start else A.f t
  have hs : f A.stop = A.start := by simp [f]
  have old : ∀ t ∈ A.S.erase A.stop, f t = A.f t :=
    fun _ ht => ite_eq_right (mem_erase.mp ht).1
  have walk : ∀ t ∈ A.S, f t ∈ A.S ∧ f t ∈ G.N t := by
    intro t ht
    by_cases he : t = A.stop
    · rw [he,hs]; exact ⟨A.first,e⟩
    have hm := mem_erase.mpr ⟨he,ht⟩
    rw [old t hm]
    exact ⟨mem_of_mem_erase (A.step t hm),A.edge t hm⟩
  refine ⟨⟨A.S,f,h,fun t ht => (walk t ht).1,fun t ht => (walk t ht).2,?_⟩,rfl,
    fun t ht => .inl ⟨mem_of_mem_erase ht,old t ht⟩⟩
  intro P hp step
  have hstep : ∀ t ∈ A.S.erase A.stop, P t → P (A.f t) := by
    intro t ht pt
    rw [← old t ht]
    exact step _ (mem_of_mem_erase ht) pt
  apply A.reach P _ hstep
  rw [← hs]
  exact step _ A.last (A.reachesStop P hp hstep)

theorem joinDirect (B : Arc G) {a : V} (hd : Disjoint A.S B.S)
    (ha : a ∉ A.S ∪ B.S) (e : B.start ∈ G.N A.stop)
    (e₁ : a ∈ G.N A.start) (e₂ : a ∈ G.N B.stop) :
    ∃ D : Cycle G, D.S = insert a (A.S ∪ B.S) ∧ A.keeps D ∧ B.keeps D := by
  let T := insert a (A.S ∪ B.S)
  let f := fun t => if t = a then A.start else
    if t ∈ A.S then (if t = A.stop then B.start else A.f t)
    else (if t = B.stop then a else B.f t)
  have ht : 3 ≤ #T := by
    have hA := card_pos.mpr (show A.S.Nonempty from ⟨_,A.first⟩)
    have hB := card_pos.mpr (show B.S.Nonempty from ⟨_,B.first⟩)
    rw [show T = _ from rfl,card_insert_of_notMem ha,card_union_of_disjoint hd]
    omega
  have ma : a ∈ T := mem_insert_self _ _
  have left : A.S ⊆ T := fun _ h => mem_insert_of_mem (mem_union_left _ h)
  have right : B.S ⊆ T := fun _ h => mem_insert_of_mem (mem_union_right _ h)
  have fa : f a = A.start := by simp [f]
  have onA : ∀ t ∈ A.S, f t = if t = A.stop then B.start else A.f t := by
    intro t h
    have ne : t ≠ a := fun he => ha (mem_union_left _ (he ▸ h))
    simp [f,ne,h]
  have onB : ∀ t ∈ B.S, f t = if t = B.stop then a else B.f t := by
    intro t h
    have ne : t ≠ a := fun he => ha (mem_union_right _ (he ▸ h))
    simp [f,ne,disjoint_right.mp hd h]
  have endA : f A.stop = B.start := by rw [onA _ A.last,ite_eq_left rfl]
  have endB : f B.stop = a := by rw [onB _ B.last,ite_eq_left rfl]
  have useA : ∀ t ∈ A.S.erase A.stop, f t = A.f t := by
    intro t h
    rw [onA t (mem_of_mem_erase h),ite_eq_right (mem_erase.mp h).1]
  have useB : ∀ t ∈ B.S.erase B.stop, f t = B.f t := by
    intro t h
    rw [onB t (mem_of_mem_erase h),ite_eq_right (mem_erase.mp h).1]
  have walk : ∀ t ∈ T, f t ∈ T ∧ f t ∈ G.N t := by
    intro t h
    rcases mem_insert.mp h with rfl|h
    · rw [fa]; exact ⟨left A.first,G.symm e₁⟩
    rcases mem_union.mp h with h|h
    · by_cases he : t = A.stop
      · rw [he,endA]; exact ⟨right B.first,e⟩
      have hu := mem_erase.mpr ⟨he,h⟩
      rw [useA _ hu]
      exact ⟨left (mem_of_mem_erase (A.step t hu)),A.edge t hu⟩
    · by_cases he : t = B.stop
      · rw [he,endB]; exact ⟨ma,e₂⟩
      have hu := mem_erase.mpr ⟨he,h⟩
      rw [useB _ hu]
      exact ⟨right (mem_of_mem_erase (B.step t hu)),B.edge t hu⟩
  refine ⟨⟨T,f,ht,fun t h => (walk t h).1,fun t h => (walk t h).2,?_⟩,rfl,
    fun t h => .inl ⟨left (mem_of_mem_erase h), useA t h⟩,
    fun t h => .inl ⟨right (mem_of_mem_erase h), useB t h⟩⟩
  intro P hp step
  have sA : ∀ t ∈ A.S.erase A.stop, P t → P (A.f t) := by
    intro t h p
    rw [← useA _ h]; exact step _ (left (mem_of_mem_erase h)) p
  have sB : ∀ t ∈ B.S.erase B.stop, P t → P (B.f t) := by
    intro t h p
    rw [← useB _ h]; exact step _ (right (mem_of_mem_erase h)) p
  have fromA (h : ∃ t ∈ A.S, P t) : P B.start := by
    rw [← endA]
    exact step _ (left A.last) (A.reachesStop P h sA)
  have fromB (h : ∃ t ∈ B.S, P t) : P a := by
    rw [← endB]
    exact step _ (right B.last) (B.reachesStop P h sB)
  have pa : P a := by
    obtain ⟨t,h,p⟩ := hp
    rcases mem_insert.mp h with rfl|h
    · exact p
    rcases mem_union.mp h with h|h
    · exact fromB ⟨_,B.first,fromA ⟨_,h,p⟩⟩
    · exact fromB ⟨_,h,p⟩
  have ps : P A.start := by rw [← fa]; exact step _ ma pa
  intro t hm
  rcases mem_insert.mp hm with rfl|hm
  · exact pa
  rcases mem_union.mp hm with h|h
  · exact A.reach P ps sA t h
  · exact B.reach P (fromA ⟨_,A.first,ps⟩) sB t h

end MooreWindows.Short.Arc

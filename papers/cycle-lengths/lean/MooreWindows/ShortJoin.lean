import MooreWindows.ShortArc

/-!
# Rejoining paths through a pair of unused centres

These statements retain the actual vertices and surviving edges. They
apply to two cuts of one cycle and to a cut of each of two disjoint cycles.
-/

namespace MooreWindows.Short
open Finset
variable {V : Type} [Fintype V] [DecidableEq V] {G : Moore V}

namespace Arc
variable (A B : Arc G)

theorem reachesStop (P : V → Prop) (h : ∃ t ∈ A.S, P t)
    (hs : ∀ t ∈ A.S.erase A.stop, P t → P (A.f t)) : P A.stop := by
  by_contra hn
  obtain ⟨t,ht,hp⟩ := h
  refine A.backwards (fun u => ¬P u) hn ?_ t ht hp
  intro u hu hno hprev
  have hh := hs _ (A.prev_spec hu).1 hprev
  rw [(A.prev_spec hu).2] at hh
  exact hno hh

def keeps (C : Cycle G) := ∀ t ∈ A.S.erase A.stop, C.uses t (A.f t)

theorem keeps_rev {C : Cycle G} (h : A.reverse.keeps C) : A.keeps C := by
  intro t ht
  have hh : C.uses (A.f t) (A.prev (A.f t)) := h (A.f t) (A.step t ht)
  rw [A.prev_next ht] at hh
  exact Cycle.flip hh

theorem chain {a b : V} (hd : Disjoint A.S B.S) (hab : a ≠ b)
    (ha : a ∉ A.S ∪ B.S) (hb : b ∉ A.S ∪ B.S)
    (e₁ : a ∈ G.N A.stop) (e₂ : a ∈ G.N B.start)
    (e₃ : b ∈ G.N B.stop) (e₄ : b ∈ G.N A.start) :
    ∃ C : Cycle G, C.S = insert a (insert b (A.S ∪ B.S)) ∧ A.keeps C ∧ B.keeps C := by
  let T := insert a (insert b (A.S ∪ B.S))
  let f := fun t => if t = a then B.start else if t = b then A.start
    else if t ∈ A.S then (if t = A.stop then a else A.f t)
    else (if t = B.stop then b else B.f t)
  have ht : 3 ≤ #T := by
    have h1 : a ∉ insert b (A.S ∪ B.S) := by simp [hab,ha]
    have h2 := card_pos.mpr (show (A.S ∪ B.S).Nonempty from ⟨_,mem_union_left _ A.first⟩)
    unfold T
    rw [card_insert_of_notMem h1, card_insert_of_notMem hb]
    omega
  have ma : a ∈ T := by simp [T]
  have mb : b ∈ T := by simp [T]
  have left : A.S ⊆ T := fun _ h => mem_insert_of_mem (mem_insert_of_mem (mem_union_left _ h))
  have right : B.S ⊆ T := fun _ h => mem_insert_of_mem (mem_insert_of_mem (mem_union_right _ h))
  have fa : f a = B.start := by simp [f]
  have fb : f b = A.start := by simp [f,hab.symm]
  have onA : ∀ t ∈ A.S, f t = if t = A.stop then a else A.f t := by
    intro t ht'
    have ta : t ≠ a := fun he => ha (mem_union_left _ (he ▸ ht'))
    have tb : t ≠ b := fun he => hb (mem_union_left _ (he ▸ ht'))
    simp [f,ta,tb,ht']
  have onB : ∀ t ∈ B.S, f t = if t = B.stop then b else B.f t := by
    intro t ht'
    have ta : t ≠ a := fun he => ha (mem_union_right _ (he ▸ ht'))
    have tb : t ≠ b := fun he => hb (mem_union_right _ (he ▸ ht'))
    simp [f,ta,tb,disjoint_right.mp hd ht']
  have useA : ∀ t ∈ A.S.erase A.stop, f t = A.f t := by
    intro t h
    rw [onA t (mem_erase.mp h).2, ite_eq_right (mem_erase.mp h).1]
  have useB : ∀ t ∈ B.S.erase B.stop, f t = B.f t := by
    intro t h
    rw [onB t (mem_erase.mp h).2, ite_eq_right (mem_erase.mp h).1]
  have walk : ∀ t ∈ T, f t ∈ T ∧ f t ∈ G.N t := by
    intro t h
    rcases mem_insert.mp h with rfl|h
    · rw [fa]; exact ⟨right B.first,G.symm e₂⟩
    rcases mem_insert.mp h with rfl|h
    · rw [fb]; exact ⟨left A.first,G.symm e₄⟩
    rcases mem_union.mp h with h|h
    · by_cases he : t = A.stop
      · subst t; rw [onA _ A.last, ite_eq_left rfl]; exact ⟨ma,e₁⟩
      have hu := mem_erase.mpr ⟨he,h⟩
      rw [useA _ hu]
      exact ⟨left (mem_erase.mp (A.step t hu)).2,A.edge t hu⟩
    · by_cases he : t = B.stop
      · subst t; rw [onB _ B.last, ite_eq_left rfl]; exact ⟨mb,e₃⟩
      have hu := mem_erase.mpr ⟨he,h⟩
      rw [useB _ hu]
      exact ⟨right (mem_erase.mp (B.step t hu)).2,B.edge t hu⟩
  refine ⟨⟨T,f,ht,fun t h => (walk t h).1,fun t h => (walk t h).2,?_⟩,rfl,
    fun t h => .inl ⟨left (mem_erase.mp h).2, useA t h⟩,
    fun t h => .inl ⟨right (mem_erase.mp h).2, useB t h⟩⟩
  intro P hp step
  have sA : ∀ t ∈ A.S.erase A.stop, P t → P (A.f t) := by
    intro t h p
    rw [← useA _ h]; exact step _ (left (mem_erase.mp h).2) p
  have sB : ∀ t ∈ B.S.erase B.stop, P t → P (B.f t) := by
    intro t h p
    rw [← useB _ h]; exact step _ (right (mem_erase.mp h).2) p
  have fromA (h : ∃ t ∈ A.S, P t) : P a := by
    have := step _ (left A.last) (A.reachesStop P h sA)
    rwa [onA _ A.last, ite_eq_left rfl] at this
  have fromB (h : ∃ t ∈ B.S, P t) : P b := by
    have := step _ (right B.last) (B.reachesStop P h sB)
    rwa [onB _ B.last, ite_eq_left rfl] at this
  have aB (h : P a) : P B.start := by rw [← fa]; exact step _ ma h
  have bA (h : P b) : P A.start := by rw [← fb]; exact step _ mb h
  have pa : P a := by
    obtain ⟨t,h,p⟩ := hp
    rcases mem_insert.mp h with rfl|h
    · exact p
    rcases mem_insert.mp h with rfl|h
    · exact fromA ⟨_,A.first,bA p⟩
    rcases mem_union.mp h with h|h
    · exact fromA ⟨t,h,p⟩
    · exact fromA ⟨_,A.first,bA (fromB ⟨t,h,p⟩)⟩
  have pb : P b := fromB ⟨_,B.first,aB pa⟩
  intro t hm
  rcases mem_insert.mp hm with rfl|hm
  · exact pa
  rcases mem_insert.mp hm with rfl|hm
  · exact pb
  rcases mem_union.mp hm with h|h
  · exact A.reach P (bA pb) sA t h
  · exact B.reach P (aB pa) sB t h

theorem join {a b : V} (hd : Disjoint A.S B.S) (hab : a ≠ b)
    (ha : a ∉ A.S ∪ B.S) (hb : b ∉ A.S ∪ B.S)
    (e₁ : a ∈ G.N A.stop) (e₂ : a ∈ G.N B.stop)
    (e₃ : b ∈ G.N A.start) (e₄ : b ∈ G.N B.start) :
    ∃ C : Cycle G, C.S = insert a (insert b (A.S ∪ B.S)) ∧ A.keeps C ∧ B.keeps C := by
  obtain ⟨C,hc,ka,kb⟩ := A.chain B.reverse hd hab ha hb e₁ e₂ e₄ e₃
  exact ⟨C,hc,ka,B.keeps_rev kb⟩

end Arc


namespace Cycle
variable (C : Cycle G)

/-- A spanning path with a prescribed orientation of the cut.
Only endpoints of the removed edge lie outside the preservation promise. -/
theorem openEdge {x y : V} (h : C.uses x y) :
    ∃ A : Arc G, A.S = C.S ∧ A.stop = x ∧ A.start = y ∧
      ∀ D : Cycle G, A.keeps D →
        ∀ t ∈ C.S, t ≠ x → t ≠ y → D.uses t (C.next t) := by
  rcases h with ⟨hx,rfl⟩|⟨hy,rfl⟩
  · exact ⟨C.cut x hx,rfl,rfl,rfl,fun _ hD _ ht hn _ => hD _ (mem_erase.mpr ⟨hn,ht⟩)⟩
  · exact ⟨(C.cut y hy).reverse,rfl,rfl,rfl,fun _ hD _ ht _ hn =>
      (C.cut y hy).keeps_rev hD _ (mem_erase.mpr ⟨hn,ht⟩)⟩

/-- Rejoin two cuts of the same orientation, keeping every other edge. -/
theorem sameDirection {x y a b : V} (hx : x ∈ C.S) (hy : y ∈ C.S) (hxy : x ≠ y)
    (hab : a ≠ b) (ha : a ∉ C.S) (hb : b ∉ C.S)
    (e₁ : a ∈ G.N x) (e₂ : a ∈ G.N y) (e₃ : b ∈ G.N (C.next x)) (e₄ : b ∈ G.N (C.next y)) :
    ∃ D : Cycle G, D.S = insert a (insert b C.S) ∧
      ∀ t ∈ C.S, t ≠ x → t ≠ y → D.uses t (C.next t) := by
  obtain ⟨A,B,hd,hu,as',at',bs',bt',af,bf⟩ := C.splitPaths hx hy hxy
  obtain ⟨D,hD,hA,hB⟩ := A.join B hd hab (by rwa [hu]) (by rwa [hu])
    (by rwa [at']) (by rwa [bt']) (by rwa [as']) (by rwa [bs'])
  refine ⟨D,by rwa [hu] at hD,?_⟩
  intro t ht htx hty
  rw [← hu] at ht
  rcases mem_union.mp ht with ht|ht
  · rw [← af]; exact hA _ (mem_erase.mpr ⟨by rwa [at'],ht⟩)
  · rw [← bf]; exact hB _ (mem_erase.mpr ⟨by rwa [bt'],ht⟩)

end Cycle

/-- A pair of centres and the present matching edges between their
branches. Edges are listed with the a-branch endpoint first. -/
structure Slot (G : Moore V) where
  a : V
  b : V
  diff : a ≠ b
  E : Finset (V × V)
  size : 3 ≤ #E
  joins : ∀ e ∈ E, a ∈ G.N e.1 ∧ b ∈ G.N e.2

namespace Slot
variable (p : Slot G)

def sites : Finset V := p.E.biUnion fun e => {e.1,e.2}

theorem ends {e : V × V} (h : e ∈ p.E) : e.1 ∈ p.sites ∧ e.2 ∈ p.sites :=
  ⟨mem_biUnion.mpr ⟨e,h,by simp⟩,mem_biUnion.mpr ⟨e,h,by simp⟩⟩

def retains (C D : Cycle G) := ∀ t ∈ C.S, t ∉ p.sites → D.uses t (C.next t)

end Slot
end MooreWindows.Short

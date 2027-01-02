import MooreWindows.Short

/-!
# Cutting an oriented cycle into paths

Internal successors exclude the final vertex. This convention allows
a one-vertex path. Reversal preserves every internal edge.
-/
namespace MooreWindows.Short
open Finset
variable {V : Type} [Fintype V] [DecidableEq V] {G : Moore V}

def Cycle.uses (C : Cycle G) (x y : V) :=
  (x ∈ C.S ∧ C.next x = y) ∨ (y ∈ C.S ∧ C.next y = x)

theorem Cycle.flip {C : Cycle G} {x y : V} (h : C.uses x y) : C.uses y x := h.symm

structure Arc (G : Moore V) where
  S : Finset V
  start : V
  stop : V
  f : V → V
  first : start ∈ S
  last : stop ∈ S
  step : ∀ t ∈ S.erase stop, f t ∈ S.erase start
  edge : ∀ t ∈ S.erase stop, f t ∈ G.N t
  inj : Set.InjOn f ↑(S.erase stop)
  reach : ∀ P : V → Prop, P start → (∀ t ∈ S.erase stop, P t → P (f t)) → ∀ t ∈ S, P t

namespace Arc
variable (A : Arc G)

theorem range_eq : (A.S.erase A.stop).image A.f = A.S.erase A.start := by
  apply eq_of_subset_of_card_le
  · intro t ht
    obtain ⟨s,hs,rfl⟩ := mem_image.mp ht
    exact A.step _ hs
  rw [card_image_iff.mpr A.inj, card_erase_of_mem A.first, card_erase_of_mem A.last]

theorem prev_exists {t} (ht : t ∈ A.S.erase A.start) : ∃ s ∈ A.S.erase A.stop, A.f s = t := by
  rw [← A.range_eq] at ht
  exact mem_image.mp ht

noncomputable def prev (t : V) :=
  if ht : t ∈ A.S.erase A.start then (A.prev_exists ht).choose else A.stop

theorem prev_spec {t} (ht : t ∈ A.S.erase A.start) :
    A.prev t ∈ A.S.erase A.stop ∧ A.f (A.prev t) = t := by
  rw [prev, dite_eq_left ht]
  exact (A.prev_exists ht).choose_spec

theorem prev_next {t} (ht : t ∈ A.S.erase A.stop) : A.prev (A.f t) = t :=
  A.inj (A.prev_spec (A.step _ ht)).1 ht (A.prev_spec (A.step _ ht)).2

theorem backwards (P : V → Prop) (h : P A.stop)
    (hs : ∀ t ∈ A.S.erase A.start, P t → P (A.prev t)) : ∀ t ∈ A.S, P t := by
  classical
  let D := A.S.filter fun t => ¬ P t
  have sub : D ⊆ A.S.erase A.stop := by
    intro t ht
    obtain ⟨ht',hn⟩ := mem_filter.mp ht
    exact mem_erase.mpr ⟨fun he => hn (he.symm ▸ h),ht'⟩
  have onto : D.image A.f = D := by
    apply eq_of_subset_of_card_le
    · intro t ht
      obtain ⟨s,hS,rfl⟩ := mem_image.mp ht
      have hf := A.step _ (sub hS)
      refine mem_filter.mpr ⟨(mem_erase.mp hf).2,fun h' => ?_⟩
      have := hs _ hf h'
      rw [A.prev_next (sub hS)] at this
      exact (mem_filter.mp hS).2 this
    · exact (card_image_iff.mpr (show Set.InjOn A.f ↑D from
        fun _ hx _ hy => A.inj (sub hx) (sub hy))).ge
  have pre {t} (ht : t ∈ D) : ∃ s ∈ D, A.f s = t :=
    mem_image.mp (onto.symm ▸ ht : t ∈ D.image A.f)
  apply A.reach P
  · by_contra hn
    obtain ⟨s,hs',he⟩ := pre (mem_filter.mpr ⟨A.first,hn⟩)
    exact (mem_erase.mp (A.step _ (sub hs'))).1 he
  · intro t ht hp
    by_contra hn
    obtain ⟨s,hs',he⟩ := pre (mem_filter.mpr ⟨(mem_erase.mp (A.step _ ht)).2,hn⟩)
    exact (mem_filter.mp hs').2 ((A.inj (sub hs') ht he).symm ▸ hp)

noncomputable def reverse : Arc G where
  S := A.S
  start := A.stop
  stop := A.start
  f := A.prev
  first := A.last
  last := A.first
  step := fun _ h => (A.prev_spec h).1
  edge := by
    intro t ht
    have hh := A.edge _ (A.prev_spec ht).1
    rw [(A.prev_spec ht).2] at hh
    exact G.symm hh
  inj := fun _ hx _ hy he =>
    (A.prev_spec hx).2.symm.trans ((congrArg A.f he).trans (A.prev_spec hy).2)
  reach := A.backwards

end Arc

namespace Cycle
variable (C : Cycle G)

/-- Cutting the directed edge x → next x leaves a spanning path. -/
def cut (x : V) (hx : x ∈ C.S) : Arc G where
  S := C.S
  start := C.next x
  stop := x
  f := C.next
  first := C.closed x hx
  last := hx
  step := by
    intro t ht
    obtain ⟨hne,hm⟩ := mem_erase.mp ht
    exact mem_erase.mpr ⟨fun he => hne (C.inj hm hx he), C.closed t hm⟩
  edge := fun t ht => C.edge t (mem_erase.mp ht).2
  inj := fun _ hs _ ht => C.inj (mem_erase.mp hs).2 (mem_erase.mp ht).2
  reach := by
    intro P hp h
    apply C.orbit P ⟨_,C.closed x hx,hp⟩
    intro t ht pt
    by_cases he : t = x
    · rwa [he]
    exact h t (mem_erase.mpr ⟨he,ht⟩) pt


/-- Two distinct directed cuts leave disjoint paths, including all and
only the old vertices. Endpoints follow the original orientation. -/
theorem splitPaths {x y : V} (hx : x ∈ C.S) (hy : y ∈ C.S) (hxy : x ≠ y) :
    ∃ A B : Arc G, Disjoint A.S B.S ∧ A.S ∪ B.S = C.S ∧
      A.start = C.next y ∧ A.stop = x ∧ B.start = C.next x ∧ B.stop = y ∧
      A.f = C.next ∧ B.f = C.next := by
  classical
  -- R consists of the vertices reached from next y up to and including x.
  let R := C.S.filter (fun t => ∀ P : V → Prop, P (C.next y) →
    (∀ v ∈ C.S, v ≠ x → P v → P (C.next v)) → P t)
  have sub : R ⊆ C.S := filter_subset _ _
  have first : C.next y ∈ R := mem_filter.mpr ⟨C.closed _ hy,fun _ h _ => h⟩
  have step : ∀ t ∈ R, t ≠ x → C.next t ∈ R := by
    intro t ht hn
    exact mem_filter.mpr ⟨C.closed _ (sub ht),
      fun P hp hs => hs t (sub ht) hn ((mem_filter.mp ht).2 P hp hs)⟩
  have reach : ∀ P : V → Prop, P (C.next y) →
      (∀ t ∈ R.erase x, P t → P (C.next t)) → ∀ t ∈ R, P t := by
    intro P h hs t ht
    apply And.right (a := t ∈ R)
    apply (mem_filter.mp ht).2 (fun u => u ∈ R ∧ P u) ⟨first,h⟩
    exact fun u _ hn hu =>
      ⟨step u hu.1 hn,hs u (mem_erase.mpr ⟨hn,hu.1⟩) hu.2⟩
  have last : x ∈ R := by
    by_contra hn
    have hh := C.orbit (fun t => t ∈ R) ⟨_, C.closed _ hy,first⟩
      (fun t _ ht => step t ht (fun he => hn (he ▸ ht)))
    exact hn (hh _ hx)
  have yout : y ∉ R := by
    intro h
    let D := (R.erase x).image C.next
    have leak : R ⊆ D :=
      reach (fun t => t ∈ D) (mem_image_of_mem _ (mem_erase.mpr ⟨hxy.symm,h⟩))
        (fun _ hu _ => mem_image_of_mem _ hu)
    have hh := (card_le_card leak).trans card_image_le
    have := card_erase_add_one last
    omega
  let A : Arc G := {
    S := R
    start := C.next y
    stop := x
    f := C.next
    first := first
    last := last
    step := by
      intro t ht
      obtain ⟨hn,hm⟩ := mem_erase.mp ht
      exact mem_erase.mpr ⟨fun he => yout ((C.inj (sub hm) hy he) ▸ hm),step t hm hn⟩
    edge := fun _ ht => C.edge _ (sub (mem_erase.mp ht).2)
    inj := fun _ ht _ hu => C.inj (sub (mem_erase.mp ht).2) (sub (mem_erase.mp hu).2)
    reach := reach }
  have escape {t : V} (ht : t ∈ C.S) (hne : t ≠ y) (h : C.next t ∈ R) :
      t ∈ R.erase x := by
    have h' : C.next t ∈ R.erase (C.next y) :=
      mem_erase.mpr ⟨fun he => hne (C.inj ht hy he),h⟩
    obtain ⟨u,hu,hut⟩ := A.prev_exists (t := C.next t) h'
    have he : u = t := C.inj (sub (mem_erase.mp hu).2) ht hut
    exact he ▸ (show u ∈ R.erase x from hu)
  have xf : C.next x ∈ C.S \ R := mem_sdiff.mpr ⟨C.closed _ hx,
    fun h => (mem_erase.mp (escape hx hxy h)).1 rfl⟩
  refine ⟨A,⟨C.S \ R,C.next x,y,C.next,xf,mem_sdiff.mpr ⟨hy,yout⟩,?_,?_,?_,?_⟩,
    disjoint_sdiff,union_sdiff_of_subset sub,rfl,rfl,rfl,rfl,rfl,rfl⟩
  · intro t ht
    obtain ⟨hn,hm⟩ := mem_erase.mp ht
    obtain ⟨hs,ho⟩ := mem_sdiff.mp hm
    exact mem_erase.mpr ⟨fun he => ho ((C.inj hs hx he).symm ▸ last),
      mem_sdiff.mpr ⟨C.closed _ hs,fun h => ho (mem_erase.mp (escape hs hn h)).2⟩⟩
  · exact fun _ ht => C.edge _ (mem_sdiff.mp (mem_erase.mp ht).2).1
  · exact fun _ ht _ hu =>
      C.inj (mem_sdiff.mp (mem_erase.mp ht).2).1 (mem_sdiff.mp (mem_erase.mp hu).2).1
  · intro P hp hs
    have all : ∀ t ∈ C.S, t ∈ R ∨ P t := by
      apply C.orbit (fun t => t ∈ R ∨ P t) ⟨x,hx,.inl last⟩
      intro t ht h
      by_cases htx : t = x
      · rw [htx]; exact .inr hp
      by_cases hty : t = y
      · rw [hty]; exact .inl first
      by_cases hm : t ∈ R
      · exact .inl (step t hm htx)
      exact .inr (hs t (mem_erase.mpr ⟨hty,mem_sdiff.mpr ⟨ht,hm⟩⟩) (h.resolve_left hm))
    intro t ht
    exact (all t (mem_sdiff.mp ht).1).resolve_left (mem_sdiff.mp ht).2

end Cycle
end MooreWindows.Short


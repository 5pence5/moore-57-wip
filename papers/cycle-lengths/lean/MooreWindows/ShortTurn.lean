import MooreWindows.RouteSwitch
import MooreWindows.TopSlots

/-! # Paper 9, the two cuts for the final lengths -/
namespace MooreWindows.Short
open Finset
noncomputable section
variable {V : Type} [Fintype V] [DecidableEq V] {G : Moore V} {r : V}

theorem System.reorder {T : Finset V} {f : V → V} {L M : List (Cycle G)}
    (sys : System G T f L) (perm : L.Perm M) : System G T f M := by
  refine ⟨perm.pairwise sys.sep (fun h => Disjoint.symm h),?_,
    fun C hc => sys.edges _ (perm.mem_iff.mpr hc)⟩
  rw [← sys.support]
  ext t
  simp only [in_cover,perm.mem_iff]

namespace Route
variable (R : Route G r univ)

structure Cuts (a : Label) (A B : Arc G) (T : List (Cycle G)) : Prop where
  stopA : A.stop = G.leaf r (R.turn a)
  stopB : B.stop = G.leaf r (R.advance a)
  rest : Separate T
  dis : Disjoint A.S B.S
  apartT : Disjoint (A.S ∪ B.S) (cover T)
  support : A.S ∪ B.S ∪ cover T = chosen G r univ
  pathA : ∀ x ∈ A.S, A.f x = R.f x
  pathB : ∀ x ∈ B.S, B.f x = R.f x
  original : ∀ C ∈ T, ∀ x ∈ C.S, C.next x = R.f x
  cases :
    (T.length ≤ 27 ∧ A.start = G.leaf r (R.advance (R.turn a)) ∧
      B.start = G.leaf r (R.advance (R.advance a))) ∨
    (T.length ≤ 26 ∧ A.start = G.leaf r (R.advance (R.advance a)) ∧
      B.start = G.leaf r (R.advance (R.turn a)))

theorem makeCuts : ∃ a A B T, R.Cuts a A B T := by
  classical
  obtain ⟨L,sys⟩ := R.system
  obtain ⟨C,hc,a,ha,hcase⟩ := R.chooseTurn sys
  have hu := R.follow sys hc ha
  let U := L.erase C
  have p : L.Perm (C::U) := List.perm_cons_erase hc
  have s := sys.reorder p
  have ec := sys.edges C hc
  have eu := (ec _ hu).trans (R.f_leaf _)
  have ne : G.leaf r (R.turn a) ≠ G.leaf r (R.advance a) := by
    intro h
    have he := congrArg Prod.fst (G.leaf_injective r h)
    rw [R.turn_pos,R.fst] at he
    exact R.diff (mem_univ _) he
  by_cases hw : G.leaf r (R.turn a) ∈ C.S
  · obtain ⟨A,B,hd,hAB,as',at',bs',bt',af,bf⟩ := C.splitPaths hw hu ne
    have ew := (ec _ hw).trans (R.f_leaf _)
    have hn := hcase.resolve_right (not_not.mpr hw)
    have hl := p.length_eq
    rw [List.length_cons] at hl
    refine ⟨a,A,B,U,at',bt',(List.pairwise_cons.mp s.sep).2,hd,
      by rw [hAB]; exact apart_cover s.sep,by rw [hAB]; exact s.support,?_,?_,
      fun D hD => s.edges _ (List.mem_cons_of_mem _ hD),
      .inr ⟨by omega,as'.trans eu,bs'.trans ew⟩⟩
    · intro x hx
      rw [af,ec _ (by rw [← hAB]; exact mem_union_left _ hx)]
    · intro x hx
      rw [bf,ec _ (by rw [← hAB]; exact mem_union_right _ hx)]
  · have hm : G.leaf r (R.turn a) ∈ C.S ∪ cover U := by
      rw [show C.S ∪ cover U = chosen G r univ from s.support,chosen_leaf]; simp
    obtain ⟨D,hd,hdw⟩ := in_cover.mp ((mem_union.mp hm).resolve_left hw)
    let T := U.erase D
    have p' : L.Perm (C::D::T) := p.trans ((List.perm_cons_erase hd).cons C)
    have s' := sys.reorder p'
    have ed := s'.edges D (by simp)
    have sep := apart_cover s'.sep
    rw [cover,disjoint_union_right] at sep
    have st := (List.pairwise_cons.mp s'.sep).2
    have hl := p'.length_eq
    simp only [List.length_cons] at hl
    have := (R.limit sys).2
    refine ⟨a,D.cut _ hdw,C.cut _ hu,T,rfl,rfl,(List.pairwise_cons.mp st).2,
      sep.1.symm,disjoint_union_left.mpr ⟨apart_cover st,sep.2⟩,?_,ed,ec,
      fun E hE => s'.edges _ (by simp [hE]),.inl ⟨by omega,(ed _ hdw).trans (R.f_leaf _),eu⟩⟩
    change D.S ∪ C.S ∪ cover T = _
    rw [union_comm D.S C.S,union_assoc]
    exact s'.support


/-- The two switched positions need no later matching edges. Every other
position has a surviving edge here, and every old edge there survives. -/
def carries (x : Branch) (U : Finset V) (D : Cycle G) :=
  ∀ i, i ≠ x → i ≠ R.σ x →
    (level G r i U).Nonempty ∧ ∀ b ∈ level G r i U,
      D.uses (G.leaf r (i,b)) (G.leaf r (R.advance (i,b)))

theorem arcCarries (x : Branch) (A : Arc G) (hf : ∀ t ∈ A.S, A.f t = R.f t)
    (hs : ∃ a, A.start = G.leaf r a ∧ (a.1 = R.σ x ∨ a.1 = R.σ (R.σ x)))
    (ht : ∃ a, A.stop = G.leaf r a ∧ (a.1 = x ∨ a.1 = R.σ x))
    (hne : A.start ≠ A.stop) (D : Cycle G) (hk : A.keeps D) : R.carries x A.S D := by
  have inside {a} (ha : G.leaf r a ∈ A.S) (hn : G.leaf r a ≠ A.stop) :
      G.leaf r (R.advance a) ∈ A.S := by
    rw [← R.f_leaf,← hf _ ha]
    exact mem_of_mem_erase (A.step _ (mem_erase.mpr ⟨hn,ha⟩))
  let P := fun i => i = x ∨ i = R.σ x ∨ ∃ a, G.leaf r a ∈ A.S ∧ a.1 = i
  have start : P (R.σ (R.σ x)) := by
    obtain ⟨a,ha,hh⟩ := hs
    rw [ha] at hne
    have m : G.leaf r a ∈ A.S := ha ▸ A.first
    right; right
    rcases hh with h|h
    · exact ⟨_,inside m hne,by rw [R.fst,h]⟩
    exact ⟨_,m,h⟩
  obtain ⟨e,he,eh⟩ := ht
  have intact {a : Label} (h1 : a.1 ≠ x) (h2 : a.1 ≠ R.σ x) : G.leaf r a ≠ A.stop := by
    rw [he]
    intro h
    have := G.leaf_injective r h
    subst a
    exact eh.elim h1 h2
  have all : ∀ i ∈ univ, P i := by
    apply R.orbit P ⟨x,mem_univ _,.inl rfl⟩
    intro i _ hi
    by_cases h : i = x
    · rw [h]; exact .inr (.inl rfl)
    by_cases h' : i = R.σ x
    · rw [h']; exact start
    obtain ⟨a,ha,rfl⟩ := (hi.resolve_left h).resolve_left h'
    exact .inr (.inr ⟨_,inside ha (intact h h'), R.fst a⟩)
  intro i h h'
  obtain ⟨⟨j,b⟩,hm,hi⟩ := ((all i (mem_univ _)).resolve_left h).resolve_left h'
  have hji : j = i := hi
  subst j
  refine ⟨⟨b,at_level.mpr hm⟩,?_⟩
  intro c hc
  have mem := at_level.mp hc
  have u := hk _ (mem_erase.mpr ⟨intact (a := (i,c)) h h',mem⟩)
  rwa [hf _ mem,R.f_leaf] at u

set_option maxRecDepth 10000 in
theorem fromOriginal (x : Branch) (C : Cycle G) (sub : ∀ t ∈ C.S, t ∈ chosen G r univ)
    (hf : ∀ t ∈ C.S, C.next t = R.f t) : R.carries x C.S C := by
  have all : ∀ i ∈ univ, (level G r i C.S).Nonempty := by
    obtain ⟨t,ht⟩ := card_pos.mp (show 0 < #C.S by have := C.length; omega)
    have z : t ∈ chosen G r univ := sub t ht
    obtain ⟨⟨i,b⟩,_,rfl⟩ := chosen_mem.mp z
    refine R.orbit (fun j => (level G r j C.S).Nonempty)
      ⟨i,mem_univ _,b,at_level.mpr ht⟩ ?_
    rintro j _ ⟨c,hc⟩
    have hm := C.closed _ (at_level.mp hc)
    rw [hf _ (at_level.mp hc),R.f_leaf] at hm
    refine ⟨(R.advance (j,c)).2,at_level.mpr ?_⟩
    rwa [← show (R.advance (j,c)).1 = R.σ j from R.fst _,Prod.mk.eta]
  exact fun i _ _ => ⟨all i (mem_univ _),fun _ h => .inl
    ⟨at_level.mp h,(hf _ (at_level.mp h)).trans (R.f_leaf _)⟩⟩

theorem both {x : Branch} {A B : Finset V} {D : Cycle G}
    (h : R.carries x A D) (k : R.carries x B D) : R.carries x (A ∪ B) D := by
  intro i hi hne
  have u := h i hi hne
  have v := k i hi hne
  rw [level_union]
  exact ⟨u.1.mono subset_union_left,fun b hb =>
    (mem_union.mp hb).elim (u.2 b) (v.2 b)⟩

theorem fresh {x : Branch} {A : Finset V} {D : Cycle G}
    (h : R.carries x A D) {v : V} (new : v ∉ chosen G r univ) :
    R.carries x (insert v A) D := by
  intro i hi hn
  have eq : level G r i (insert v A) = level G r i A := by
    ext b
    have ne : G.leaf r (i,b) ≠ v := by
      intro he
      apply new
      rw [← he,chosen_leaf]; simp
    simp [ne]
  rw [eq]; exact h i hi hn

end Route
end
end MooreWindows.Short

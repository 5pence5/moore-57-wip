import MooreWindows.ShortRounds
import MooreWindows.SurgeryArc
import MooreWindows.PairIndices

/-! # Trimming a cyclic ordering of all 57 branches -/
namespace MooreWindows.Short
open Finset
variable {V : Type} [Fintype V] [DecidableEq V] {G : Moore V} {r : V}

/-- Track each vertex lost, irrespective of the number of laps. -/
theorem Arc.trimAt (A : Arc G) (d : ℕ) (hd : d < #A.S) :
    ∃ B : Arc G, B.S ⊆ A.S ∧ #B.S + d = #A.S ∧ B.stop = A.stop ∧ B.f = A.f ∧
      B.start = A.f^[d] A.start ∧
      ∀ t ∈ A.S, t ∉ B.S → ∃ j < d, A.f^[j] A.start = t := by
  induction d generalizing A with
  | zero => exact ⟨A,Subset.rfl,rfl,rfl,rfl,rfl,fun _ h hn => (hn h).elim⟩
  | succ d ih =>
    have h : 2 ≤ #A.S := by omega
    have ht : #(A.tail h).S + 1 = #A.S := card_erase_add_one A.first
    obtain ⟨B,hs,hb,he,hf,hstart,lose⟩ := ih (A.tail h) (by omega)
    refine ⟨B,hs.trans (erase_subset _ _),by omega,he,hf,hstart,?_⟩
    intro t hm hn
    by_cases e : t = A.start
    · exact ⟨0,by omega,e.symm⟩
    obtain ⟨j,hj,eq⟩ := lose t (mem_erase.mpr ⟨e,hm⟩) hn
    exact ⟨j+1,by omega,eq⟩

namespace Route
variable (R : Route G r univ) {L : List (Cycle G)} {C : Cycle G}


theorem full_length (sys : System G (chosen G r univ) R.f L) (hc : C ∈ L) :
    57 ≤ #C.S := by
  have all := fun i => R.every sys hc i (mem_univ _)
  let f := fun i => G.leaf r (i,(all i).choose)
  have sub : univ.image f ⊆ C.S := by
    intro t ht
    obtain ⟨i,_,rfl⟩ := mem_image.mp ht
    exact at_level.mp (all i).choose_spec
  have he := card_le_card sub
  rw [card_image_of_injective _ (show Function.Injective f from
    fun _ _ h => congrArg Prod.fst (G.leaf_injective r h)),card_univ,Fintype.card_fin] at he
  exact he

theorem track (sys : System G (chosen G r univ) R.f L) (hc : C ∈ L)
    {x : Label} (hx : G.leaf r x ∈ C.S) (j : ℕ) :
    C.next^[j] (G.leaf r x) = G.leaf r (R.advance^[j] x) ∧
    G.leaf r (R.advance^[j] x) ∈ C.S ∧
    (R.advance^[j] x).1 = R.σ^[j] x.1 := by
  induction j with
  | zero => exact ⟨rfl,hx,rfl⟩
  | succ j ih =>
    simp only [Function.iterate_succ_apply']
    rw [ih.1,sys.edges C hc _ ih.2.1,R.f_leaf,R.fst,ih.2.2]
    exact ⟨rfl,R.follow sys hc ih.2.1,rfl⟩


/-- Trim at an arbitrary prescribed last branch. Each loss has a
unique index among the first d steps forward from the last vertex. -/
theorem trimFrom (sys : System G (chosen G r univ) R.f L) (hc : C ∈ L)
    (x : Branch) (d : ℕ) (hi : d ≤ 56) :
    ∃ (A : Arc G) (a b : Fin 56),
      A.S ⊆ C.S ∧ #A.S + d = #C.S ∧ A.f = C.next ∧
      A.stop = G.leaf r (x,a) ∧ A.start = G.leaf r (R.σ^[d+1] x,b) ∧
      ∀ i, #(level G r i C.S) ≤ #(level G r i A.S)+1 := by
  obtain ⟨a,ha⟩ := R.every sys hc x (mem_univ _)
  let u : Label := (x,a)
  have hx : G.leaf r u ∈ C.S := at_level.mp ha
  have hl := R.full_length sys hc
  obtain ⟨A,hsub,hsize,hstop,hf,hstart,loss⟩ := (C.cut _ hx).trimAt d
    (show d < #C.S by omega)
  refine ⟨A,a,(R.advance^[d+1] u).2,hsub,hsize,hf,hstop,?_,?_⟩
  · have ht := R.track sys hc hx (d+1)
    change A.start = C.next^[d+1] (G.leaf r u) at hstart
    rw [hstart,ht.1]
    exact congrArg (G.leaf r) (Prod.ext ht.2.2 rfl)
  intro i
  have trackLoss (b : Fin 56) (hb : b ∈ level G r i C.S \ level G r i A.S) :
      ∃ j < d, R.advance^[j+1] u = (i,b) := by
    obtain ⟨hm,hn⟩ := mem_sdiff.mp hb
    obtain ⟨j,hj,he⟩ := loss _ (at_level.mp hm) (fun h => hn (at_level.mpr h))
    change C.next^[j+1] (G.leaf r u) = G.leaf r (i,b) at he
    rw [(R.track sys hc hx (j+1)).1] at he
    exact ⟨j,hj,G.leaf_injective r he⟩
  have small : #(level G r i C.S \ level G r i A.S) ≤ 1 := by
    apply card_le_one.mpr
    intro b hb b' hb'
    obtain ⟨j,hj,ej⟩ := trackLoss b hb
    obtain ⟨k,hk,ek⟩ := trackLoss b' hb'
    have hstep : R.σ^[j+1] x = R.σ^[k+1] x :=
      (R.track sys hc hx (j+1)).2.2.symm.trans
        ((congrArg Prod.fst ej).trans ((congrArg Prod.fst ek).symm.trans
          (R.track sys hc hx (k+1)).2.2))
    have e := R.orbit_inj x (j+1) (k+1) (by omega) (by omega) hstep
    rw [e] at ej
    exact congrArg Prod.snd (ej.symm.trans ek)
  have hle : level G r i A.S ⊆ level G r i C.S :=
    fun _ h => at_level.mpr (hsub (at_level.mp h))
  have := card_sdiff_add_card_eq_card hle
  omega

theorem trim (sys : System G (chosen G r univ) R.f L) (hc : C ∈ L)
    (d : ℕ) (_lo : 1 ≤ d) (hi : d ≤ 54) :
    ∃ (A : Arc G) (x : Branch) (a b : Fin 56),
      A.S ⊆ C.S ∧ #A.S + d = #C.S ∧ A.f = C.next ∧
      A.stop = G.leaf r (x,a) ∧ A.start = G.leaf r (R.σ^[d+1] x,b) ∧
      ∀ i, #(level G r i C.S) ≤ #(level G r i A.S)+1 := by
  obtain ⟨A,a,b,h⟩ := R.trimFrom sys hc R.i d (by omega)
  exact ⟨A,R.i,a,b,h⟩

end Route
end MooreWindows.Short

import MooreWindows.ShortRoute

/-! # The cycles obtained by following all the consecutive matchings -/
namespace MooreWindows.Short
open Finset Laps
noncomputable section
variable {V : Type} [Fintype V] [DecidableEq V] {G : Moore V} {r : V}
  {S : Finset Branch}

def chosen (G : Moore V) (r : V) (S : Finset Branch) :=
  (S ×ˢ (univ : Finset (Fin 56))).image (G.leaf r)

theorem chosen_size : #(chosen G r S) = #S * 56 := by
  rw [chosen,card_image_of_injective _ (G.leaf_injective r),card_product,card_univ,Fintype.card_fin]

theorem chosen_mem {x : V} : x ∈ chosen G r S ↔ ∃ a, a.1 ∈ S ∧ G.leaf r a = x := by
  simp [chosen]

theorem chosen_leaf {a : Label} : G.leaf r a ∈ chosen G r S ↔ a.1 ∈ S := by
  rw [chosen_mem]
  constructor
  · rintro ⟨b,hb,he⟩
    exact (G.leaf_injective r he) ▸ hb
  exact fun h => ⟨a,h,rfl⟩

theorem free (i : Branch) : G.centre r i ∉ chosen G r S := by
  intro h
  obtain ⟨a,_,he⟩ := chosen_mem.mp h
  exact G.leaf_not_centre r a (he.symm ▸ G.centre_mem r i)

def level (G : Moore V) (r : V) (i : Branch) (T : Finset V) :=
  (univ : Finset (Fin 56)).filter fun a => G.leaf r (i,a) ∈ T

@[simp] theorem at_level {i : Branch} {T : Finset V} {a : Fin 56} :
    a ∈ level G r i T ↔ G.leaf r (i,a) ∈ T := by simp [level]

namespace Route
variable (R : Route G r S)

def advance (x : Label) := move (G.fibres r) x (R.σ x.1)

theorem fst (x : Label) : (R.advance x).1 = R.σ x.1 := branch _ _ _

theorem adj {x : Label} (hx : x.1 ∈ S) : (G.fibres r).adj x (R.advance x) :=
  step _ (R.diff hx)

theorem advance_inj {x y : Label} (hx : x.1 ∈ S) (hy : y.1 ∈ S)
    (he : R.advance x = R.advance y) : x = y := by
  have h : x.1 = y.1 := R.inj hx hy ((R.fst x).symm.trans
    ((congrArg Prod.fst he).trans (R.fst y)))
  have e1 := (G.fibres r).symm (R.adj hx)
  rw [he] at e1
  exact (G.fibres r).along e1 ((G.fibres r).symm (R.adj hy)) h

def f (t : V) := G.leaf r (R.advance (Function.invFun (G.leaf r) t))

theorem f_leaf (x : Label) : R.f (G.leaf r x) = G.leaf r (R.advance x) := by
  unfold f
  rw [Function.leftInverse_invFun (G.leaf_injective r) x]

theorem system : ∃ L, System G (chosen G r S) R.f L := by
  apply decompose
  · intro t ht
    obtain ⟨a,ha,rfl⟩ := chosen_mem.mp ht
    rw [R.f_leaf,chosen_leaf,R.fst]
    exact R.next ha
  · intro t ht
    obtain ⟨a,ha,rfl⟩ := chosen_mem.mp ht
    rw [R.f_leaf]
    exact R.adj ha
  · intro u hu v hv he
    obtain ⟨a,ha,rfl⟩ := chosen_mem.mp hu
    obtain ⟨b,hb,rfl⟩ := chosen_mem.mp hv
    rw [R.f_leaf,R.f_leaf] at he
    rw [R.advance_inj ha hb (G.leaf_injective r he)]
  · intro t ht he
    obtain ⟨a,ha,rfl⟩ := chosen_mem.mp ht
    rw [R.f_leaf,R.f_leaf] at he
    have h := congrArg Prod.fst (G.leaf_injective r he)
    rw [R.fst,R.fst] at h
    exact R.apart ha h

variable {L : List (Cycle G)} {C : Cycle G}

theorem follow (sys : System G (chosen G r S) R.f L) (hc : C ∈ L)
    {a : Label} (ha : G.leaf r a ∈ C.S) : G.leaf r (R.advance a) ∈ C.S := by
  rw [← R.f_leaf, ← sys.edges C hc _ ha]
  exact C.closed _ ha

theorem every (sys : System G (chosen G r S) R.f L) (hc : C ∈ L) :
    ∀ i ∈ S, (level G r i C.S).Nonempty := by
  obtain ⟨t,ht⟩ := card_pos.mp (show 0 < #C.S by have := C.length; omega)
  have hm : t ∈ chosen G r S := sys.support ▸ in_cover.mpr ⟨C,hc,ht⟩
  obtain ⟨⟨i,b⟩,hi,rfl⟩ := chosen_mem.mp hm
  refine R.orbit (fun j => (level G r j C.S).Nonempty)
    ⟨i,hi,b,at_level.mpr ht⟩ ?_
  rintro j _ ⟨b,hb⟩
  have h := R.follow sys hc (a := (j,b)) (at_level.mp hb)
  refine ⟨(R.advance (j,b)).2,at_level.mpr ?_⟩
  rwa [← show (R.advance (j,b)).1 = R.σ j from R.fst _, Prod.mk.eta]

theorem equal_levels (sys : System G (chosen G r S) R.f L) (hc : C ∈ L) :
    ∀ i ∈ S, #(level G r i C.S) = #(level G r R.i C.S) := by
  have mono : ∀ i ∈ S, #(level G r i C.S) ≤ #(level G r (R.σ i) C.S) := by
    intro i hi
    apply card_le_card_of_injOn (fun a => (R.advance (i,a)).2)
    · intro a ha
      apply at_level.mpr
      rw [← show (R.advance (i,a)).1 = R.σ i from R.fst _,Prod.mk.eta]
      exact R.follow sys hc (at_level.mp ha)
    · intro a _ b _ he
      have eq : R.advance (i,a) = R.advance (i,b) :=
        Prod.ext (by rw [R.fst,R.fst]) he
      exact congrArg Prod.snd (R.advance_inj (x := (i,a)) (y := (i,b)) hi hi eq)
  have all (i : Branch) (hi : i ∈ S) :=
    R.orbit (fun j => #(level G r i C.S) ≤ #(level G r j C.S))
      ⟨i,hi,le_rfl⟩ (fun j hj h => le_trans h (mono j hj))
  exact fun i hi => le_antisymm (all i hi _ R.start) (all _ R.start i hi)

end Route
end
end MooreWindows.Short

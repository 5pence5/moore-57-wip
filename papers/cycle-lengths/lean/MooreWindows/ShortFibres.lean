import MooreWindows.Short
import MooreWindows.GraphPentagons

/-!
# Coordinates at any root of the original graph

Index all 57 neighbours of the root, then all 56 other neighbours of each
centre. The coordinates cover precisely the vertices at distance two.
Adjacency between leaves is inherited from the original graph.
-/
namespace MooreWindows.Short.Moore
open Finset
noncomputable section
variable {V : Type} [Fintype V] [DecidableEq V] (G : Moore V) (r : V)

def centres : Fin 57 ≃ ↥(G.N r) := (equivFinOfCardEq (G.reg r)).symm

def centre (i : Fin 57) : V := G.centres r i

theorem centre_mem (i : Fin 57) : G.centre r i ∈ G.N r := (G.centres r i).property

theorem centre_injective : Function.Injective (G.centre r) := by
  intro i j he
  exact (G.centres r).injective (Subtype.ext he)

theorem centre_image {x : V} (hx : x ∈ G.N r) : ∃ i, G.centre r i = x := by
  obtain ⟨i,hi⟩ := (G.centres r).surjective ⟨x,hx⟩
  exact ⟨i,congrArg Subtype.val hi⟩

def labels (i : Fin 57) : Fin 56 ≃ ↥((G.N (G.centre r i)).erase r) :=
  (equivFinOfCardEq (by rw [card_erase_of_mem (G.symm (G.centre_mem r i)), G.reg])).symm

def leaf (x : Leaf (Fin 57)) : V := G.labels r x.1 x.2

theorem leaf_mem (x : Leaf (Fin 57)) :
    G.leaf r x ≠ r ∧ G.leaf r x ∈ G.N (G.centre r x.1) :=
  mem_erase.mp (G.labels r x.1 x.2).property

theorem leaf_not_centre (x : Leaf (Fin 57)) : G.leaf r x ∉ G.N r :=
  G.apart (G.centre_mem r x.1) (G.symm (G.leaf_mem r x).2)

theorem leaf_position {x : Leaf (Fin 57)} {i : Fin 57}
    (h : G.leaf r x ∈ G.N (G.centre r i)) : x.1 = i :=
  G.centre_injective r (G.unique (G.leaf_mem r x).1 (G.symm (G.leaf_mem r x).2)
    (G.centre_mem r x.1) (G.symm h) (G.centre_mem r i))

theorem leaf_injective : Function.Injective (G.leaf r) := by
  rintro ⟨i,a⟩ ⟨j,b⟩ he
  have hij : i = j := G.leaf_position r (x := (i,a)) (by rw [he]; exact (G.leaf_mem r (j,b)).2)
  subst j
  have eq : a = b := (G.labels r i).injective (Subtype.ext he)
  rw [eq]

def leafEmbedding : Leaf (Fin 57) ↪ V := ⟨G.leaf r,G.leaf_injective r⟩

theorem leaf_image {z : V} : (∃ x, G.leaf r x = z) ↔ z ≠ r ∧ z ∉ G.N r := by
  constructor
  · rintro ⟨x,rfl⟩
    exact ⟨(G.leaf_mem r x).1,G.leaf_not_centre r x⟩
  · rintro ⟨hne,hno⟩
    obtain ⟨w,hw⟩ := card_pos.mp (show 0 < #(G.N r ∩ G.N z) by
      rw [G.one hne.symm hno]; decide)
    obtain ⟨i,hi⟩ := G.centre_image r (mem_inter.mp hw).1
    have h : z ∈ (G.N (G.centre r i)).erase r := by
      rw [hi]; exact mem_erase.mpr ⟨hne,G.symm (mem_inter.mp hw).2⟩
    obtain ⟨a,ha⟩ := (G.labels r i).surjective ⟨z,h⟩
    exact ⟨(i,a),congrArg Subtype.val ha⟩

private theorem matched (x : Leaf (Fin 57)) (i : Fin 57) (h : x.1 ≠ i) :
    ∃! y : Leaf (Fin 57), y.1 = i ∧ G.leaf r y ∈ G.N (G.leaf r x) := by
  have hne : G.leaf r x ≠ G.centre r i := by
    intro he
    exact G.leaf_not_centre r x (he.symm ▸ G.centre_mem r i)
  have hno : G.centre r i ∉ G.N (G.leaf r x) :=
    fun e => h (G.leaf_position r (G.symm e))
  obtain ⟨z,hz⟩ := card_pos.mp (show 0 < #(G.N (G.leaf r x) ∩ G.N (G.centre r i)) by
    rw [G.one hne hno]; decide)
  obtain ⟨hx,hi⟩ := mem_inter.mp hz
  have hzr : z ≠ r := by
    rintro rfl
    exact G.leaf_not_centre _ x (G.symm hx)
  have hzn : z ∉ G.N r := G.apart (G.centre_mem r i) (G.symm hi)
  obtain ⟨y,rfl⟩ := (G.leaf_image r).mpr ⟨hzr,hzn⟩
  refine ⟨y,⟨G.leaf_position r hi,hx⟩,?_⟩
  rintro w ⟨hwi,hw⟩
  apply G.leaf_injective r
  exact G.unique hne hw (by rw [← hwi]; exact (G.leaf_mem r w).2) hx hi

private theorem closure {x y : Leaf (Fin 57)} (h : x.1 ≠ y.1)
    (hno : G.leaf r y ∉ G.N (G.leaf r x)) :
    ∃! z, G.leaf r z ∈ G.N (G.leaf r x) ∧ G.leaf r z ∈ G.N (G.leaf r y) := by
  have hne : G.leaf r x ≠ G.leaf r y :=
    fun he => h (congrArg Prod.fst (G.leaf_injective r he))
  obtain ⟨z,hz⟩ := card_pos.mp (show 0 < #(G.N (G.leaf r x) ∩ G.N (G.leaf r y)) by
    rw [G.one hne hno]; decide)
  obtain ⟨hx,hy⟩ := mem_inter.mp hz
  have hzr : z ≠ r := fun he => G.leaf_not_centre r x (G.symm (he ▸ hx))
  have hzn : z ∉ G.N r := by
    intro hz'
    obtain ⟨i,rfl⟩ := G.centre_image r hz'
    exact h ((G.leaf_position r (G.symm hx)).trans (G.leaf_position r (G.symm hy)).symm)
  obtain ⟨w,rfl⟩ := (G.leaf_image r).mpr ⟨hzr,hzn⟩
  exact ⟨w,⟨hx,hy⟩,fun _ e => G.leaf_injective r (G.unique hne e.1 e.2 hx hy)⟩

/-- The same fibre system is available both for choosing a sparse window
and for the cycle argument. -/
def fibres : Fibres (Fin 57) where
  adj x y := G.leaf r y ∈ G.N (G.leaf r x)
  symm := G.symm
  diff := by
    intro x y hxy he
    have h' := (G.leaf_mem r y).2
    rw [← he] at h'
    exact G.apart (G.symm (G.leaf_mem r x).2) (G.symm h') hxy
  matching := G.matched r
  clean := fun h h' => G.apart (G.symm h) (G.symm h')
  close := G.closure r

theorem fibres_iff (x y : Leaf (Fin 57)) :
    (G.fibres r).adj x y ↔ G.leafEmbedding r y ∈ G.N (G.leafEmbedding r x) := Iff.rfl

end
end MooreWindows.Short.Moore

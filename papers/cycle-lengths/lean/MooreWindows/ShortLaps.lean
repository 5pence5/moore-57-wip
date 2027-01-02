import MooreWindows.ShortRounds

/-! # The actual lap partition of the cycles in the original graph -/
namespace MooreWindows.Short
open Finset Laps
noncomputable section
variable {V : Type} [Fintype V] [DecidableEq V] {G : Moore V} {r : V}
  {S : Finset Branch} {L : List (Cycle G)} {C : Cycle G}

theorem level_union (G : Moore V) (r : V) (i : Branch) (A B : Finset V) :
    level G r i (A ∪ B) = level G r i A ∪ level G r i B := by
  ext; simp

theorem level_disjoint (G : Moore V) (r : V) (i : Branch) {A B : Finset V}
    (h : Disjoint A B) : Disjoint (level G r i A) (level G r i B) :=
  disjoint_left.mpr (fun _ ha hb => disjoint_left.mp h (at_level.mp ha) (at_level.mp hb))

theorem sum_level (r : V) (i : Branch) (hs : Separate L) :
    (L.map fun C => #(level G r i C.S)).sum = #(level G r i (cover L)) := by
  induction L with
  | nil => simp [cover,level]
  | cons C L ih =>
    rw [List.map_cons,List.sum_cons,cover,level_union,
      card_union_of_disjoint (level_disjoint _ _ _ (apart_cover hs)),ih (List.pairwise_cons.mp hs).2]

theorem ones_le (r : V) (i : Branch) (A : Finset (Fin 56)) (hs : Separate L)
    (h : ∀ C ∈ L, #(level G r i C.S) = 1 → level G r i C.S ⊆ A) :
    (L.map fun C => #(level G r i C.S)).count 1 ≤ #(level G r i (cover L) ∩ A) := by
  induction L with
  | nil => simp
  | cons C L ih =>
    have d := level_disjoint G r i (apart_cover hs)
    have d' : Disjoint (level G r i C.S ∩ A) (level G r i (cover L) ∩ A) :=
      disjoint_left.mpr (fun _ ha hb =>
        disjoint_left.mp d (mem_inter.mp ha).1 (mem_inter.mp hb).1)
    have k := ih (List.pairwise_cons.mp hs).2 (fun D hd => h _ (List.mem_cons_of_mem _ hd))
    rw [List.map_cons,List.count_cons,cover,level_union,union_inter_distrib_right,
      card_union_of_disjoint d']
    split
    next ht =>
      have ht' := eq_of_beq ht
      rw [inter_eq_left.mpr (h C (by simp) ht'),ht']
      omega
    next => omega

namespace Route
variable (R : Route G r S)

def laps (C : Cycle G) := #(level G r R.i C.S)

theorem lap_size (sys : System G (chosen G r S) R.f L) (hc : C ∈ L) :
    #C.S = #S * R.laps C := by
  let X := fun j => (level G r j C.S).image fun a => G.leaf r (j,a)
  have split : C.S = S.biUnion X := by
    ext x
    constructor
    · intro hx
      have hm : x ∈ chosen G r S := sys.support ▸ in_cover.mpr ⟨C,hc,hx⟩
      obtain ⟨⟨j,b⟩,hj,rfl⟩ := chosen_mem.mp hm
      exact mem_biUnion.mpr ⟨j,hj,mem_image.mpr ⟨b,at_level.mpr hx,rfl⟩⟩
    · intro hx
      obtain ⟨j,_,hj⟩ := mem_biUnion.mp hx
      obtain ⟨b,hb,rfl⟩ := mem_image.mp hj
      exact at_level.mp hb
  have dis : (↑S : Set Branch).PairwiseDisjoint X := by
    intro j _ k _ hjk
    apply disjoint_left.mpr
    intro x h1 h2
    obtain ⟨b,_,he⟩ := mem_image.mp h1
    obtain ⟨a,_,he'⟩ := mem_image.mp h2
    exact hjk (congrArg Prod.fst (G.leaf_injective r (he.trans he'.symm)))
  rw [split, card_biUnion dis]
  apply sum_const_nat
  intro j hj
  have inj : Function.Injective (fun a => G.leaf r (j,a)) :=
    fun _ _ h => congrArg Prod.snd (G.leaf_injective r h)
  unfold X
  rw [card_image_of_injective _ inj]
  exact R.equal_levels sys hc _ hj


theorem traverse (sys : System G (chosen G r S) R.f L) (hc : C ∈ L)
    (x : Label) (l : List Branch) (hx : G.leaf r x ∈ C.S) (h : Runs R.σ R.i x.1 l) :
    G.leaf r (walk (G.fibres r) x l) ∈ C.S ∧ R.σ (walk (G.fibres r) x l).1 = R.i := by
  induction l generalizing x with
  | nil => exact ⟨hx,h⟩
  | cons j l ih =>
    rw [Runs] at h
    have h' : R.advance x = move (G.fibres r) x j := by rw [advance,h.1]
    have hy := R.follow sys hc hx
    rw [h'] at hy
    exact ih _ hy (by rw [branch]; exact h.2)

theorem returns (sys : System G (chosen G r S) R.f L) (hc : C ∈ L) (one : R.laps C = 1)
    {a : Fin 56} (ha : a ∈ level G r R.i C.S) :
    (G.fibres r).adj (walk (G.fibres r) (R.i,a) R.l) (R.i,a) := by
  let y := walk (G.fibres r) (R.i,a) R.l
  obtain ⟨hy,hi⟩ := R.traverse sys hc (R.i,a) R.l (at_level.mp ha) R.run
  have hs : G.leaf r y ∈ chosen G r S := sys.support ▸ in_cover.mpr ⟨C,hc,hy⟩
  have hm := R.follow sys hc (a := y) hy
  have hpos : (R.advance y).1 = R.i := (R.fst y).trans hi
  have hnew : (R.advance y).2 ∈ level G r R.i C.S := by
    rw [at_level]
    rwa [← hpos,Prod.mk.eta]
  have he : R.advance y = (R.i,a) :=
    Prod.ext hpos (card_le_one.mp one.le _ hnew _ ha)
  have adj := R.adj (x := y) (chosen_leaf.mp hs)
  rw [he] at adj
  exact adj

theorem partition (sys : System G (chosen G r S) R.f L) : Lengths.Partition (L.map R.laps) := by
  classical
  constructor
  · intro n hn
    obtain ⟨D,hd,rfl⟩ := List.mem_map.mp hn
    exact card_pos.mpr (R.every sys hd _ R.start)
  · have eq : level G r R.i (cover L) = univ := by
      ext a; rw [sys.support,at_level,chosen_leaf]
      simp [R.start]
    unfold laps
    rw [sum_level _ _ sys.sep, eq,card_univ,Fintype.card_fin]
  · let A := univ.filter fun a : Fin 56 =>
      (G.fibres r).adj (walk (G.fibres r) (R.i,a) R.l) (R.i,a)
    have h : ∀ C ∈ L, #(level G r R.i C.S) = 1 → level G r R.i C.S ⊆ A :=
      fun _ hc e _ ha => mem_filter.mpr ⟨mem_univ _,R.returns sys hc e ha⟩
    exact (ones_le r R.i A sys.sep h).trans ((card_le_card inter_subset_right).trans R.few)

theorem limit (sys : System G (chosen G r S) R.f L) : 0 < L.length ∧ L.length ≤ 29 := by
  have h := R.partition sys
  have ht := h.total
  have hl := h.limit
  rw [List.length_map] at hl
  refine ⟨?_,hl⟩
  by_contra! hn
  have : L = [] := List.length_eq_zero_iff.mp (by omega)
  simp [this] at ht

end Route
end
end MooreWindows.Short

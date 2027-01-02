/-
The exchange of points and planes, and the two graphs
(working paper 68, `../../second-graph.tex`).
-/
import SpaceSets.Planes

open Finset CocliqueOverlap

namespace SpaceSets

variable {V : Type*} [Fintype V] [DecidableEq V] {G G' : SimpleGraph V} [DecidableRel G.Adj]
  [DecidableRel G'.Adj] {C : Finset V} {Ds : Finset (Finset V)}

/-- `G'` comes from `G` by giving each vertex `x` of `C` the lines of the plane `β x` as
neighbours. The graph outside `C` is kept. -/
structure Exch (G G' : SimpleGraph V) (C : Finset V) (Ds : Finset (Finset V)) (β : V → Finset V) :
    Prop where
  sp : Space G C Ds
  mem : ∀ x ∈ C, β x ∈ Ds
  inj : Set.InjOn β C
  same : ∀ l ∉ C, ∀ m ∉ C, (G'.Adj l m ↔ G.Adj l m)
  new : ∀ x ∈ C, ∀ l ∉ C, (G'.Adj l x ↔ l ∈ β x)
  ind : ∀ x ∈ C, ∀ y ∈ C, ¬ G'.Adj x y

variable {β : V → Finset V}

namespace Exch

variable (h : Exch G G' C Ds β) (hG : G.IsSRGWith 3250 57 0 1)
include h hG

theorem image : C.image β = Ds :=
  eq_of_subset_of_card_le (image_subset_iff.2 h.mem)
    (by rw [card_image_of_injOn h.inj, h.sp.card, h.sp.planes])

theorem isPlane {x : V} (hx : x ∈ C) : IsPlane G (C \ β x) (β x \ C) :=
  plane_of_overlap hG h.sp.ind (h.sp.indD _ (h.mem x hx)) h.sp.card (h.sp.cardD _ (h.mem x hx))
    (h.sp.meet _ (h.mem x hx))

theorem two {x y : V} (hx : x ∈ C) (hy : y ∈ C) (hxy : x ≠ y) :
    #(β y ∩ (β x \ C)) = 1 ∧ #((C \ β x) \ β y) = 8 :=
  (meet_planes hG h.sp (h.mem x hx) (h.sp.indD _ (h.mem y hy)) (h.sp.cardD _ (h.mem y hy))
    (by rw [inter_comm]; exact h.sp.meet _ (h.mem y hy)) fun e => hxy (h.inj hy hx e).symm).2

theorem two' {x y l m : V} (hx : x ∈ C) (hy : y ∈ C) (hxy : x ≠ y) (hl : l ∉ C) (hm : m ∉ C)
    (h1 : l ∈ β x) (h2 : l ∈ β y) (h3 : m ∈ β x) (h4 : m ∈ β y) : l = m :=
  card_le_one.1 (h.two hG hx hy hxy).1.le l (by simp [h1, h2, hl]) m (by simp [h3, h4, hm])

/-- **The exchange gives a Moore graph.** -/
theorem srg : G'.IsSRGWith 3250 57 0 1 := by
  have nC : ∀ {a x}, x ∈ C → G'.Adj a x → a ∉ C := fun hx ha hC => h.ind _ hC _ hx ha
  have ne : ∀ {x l m}, x ∈ C → l ∈ β x → m ∈ β x → ¬ G.Adj l m := fun hx h1 h2 ha =>
    h.sp.indD _ (h.mem _ hx) (mem_coe.2 h1) (mem_coe.2 h2) ha.ne ha
  refine srg_of hG.card (fun v => ?_) ?_ ?_
  · by_cases hv : v ∈ C
    · rw [← (h.isPlane hG hv).cardL]; congr 1; ext l
      rw [SimpleGraph.mem_neighborFinset, mem_sdiff]
      exact ⟨fun ha => ⟨(h.new v hv l (nC hv ha.symm)).1 ha.symm, nC hv ha.symm⟩,
        fun ha => ((h.new v hv l ha.2).2 ha.1).symm⟩
    · have e : G'.neighborFinset v = {x ∈ C | v ∈ β x} ∪ (G.neighborFinset v ∩ Cᶜ) := by
        ext w
        simp only [SimpleGraph.mem_neighborFinset, mem_union, mem_filter, mem_inter, mem_compl]
        by_cases hw : w ∈ C
        · simp [hw, h.new w hw v hv]
        · simp [hw, h.same v hv w hw]
      have c1 : #{x ∈ C | v ∈ β x} = 8 := by
        rw [← h.sp.planes_on hG hv, ← h.image hG, filter_image,
          card_image_of_injOn (h.inj.mono (coe_subset.2 (filter_subset _ _)))]
      have c2 := eight hG h.sp.ind h.sp.card hv
      have c3 := card_sdiff_add_card_inter (G.neighborFinset v) C
      rw [G.card_neighborFinset_eq_degree, hG.regular.degree_eq] at c3
      rw [e, card_union_of_disjoint (disjoint_left.2 fun a b c => by simp at b c; tauto), c1,
        ← sdiff_eq_inter_compl]
      unfold dg at c2; omega
  · intro a b w hab h1 h2
    have key : ∀ {x l m}, x ∈ C → l ∉ C → m ∉ C → G'.Adj l x → G'.Adj m x → G'.Adj l m → False :=
      fun hx hl hm a1 a2 a3 => ne hx ((h.new _ hx _ hl).1 a1) ((h.new _ hx _ hm).1 a2)
        ((h.same _ hl _ hm).1 a3)
    by_cases ha : a ∈ C
    · exact key ha (nC ha hab.symm) (nC ha h1) hab.symm h1 h2.symm
    by_cases hb : b ∈ C
    · exact key hb ha (nC hb h2) hab h2 h1.symm
    by_cases hw : w ∈ C
    · exact key hw ha hb h1.symm h2.symm hab
    · exact no_triangle hG ((h.same _ ha _ hb).1 hab) ((h.same _ hw _ ha).1 h1) ((h.same _ hw _ hb).1 h2)
  · intro a b w w' hab h1 h2 h3 h4
    -- one end in `C`, the other not
    have mix : ∀ {a b w w'}, a ∈ C → b ∉ C → G'.Adj w a → G'.Adj w b → G'.Adj w' a → G'.Adj w' b →
        w = w' := by
      intro a b w w' ha hb h1 h2 h3 h4
      have hw := nC ha h1
      have hw' := nC ha h3
      have g1 := (h.new a ha w hw).1 h1
      have g3 := (h.new a ha w' hw').1 h3
      have g2 := (h.same w hw b hb).1 h2
      have g4 := (h.same w' hw' b hb).1 h4
      have hbD : b ∉ β a := fun hh => ne ha g1 hh g2
      have := (outside_diff hG 7 8 (by norm_num) (by norm_num) h.sp.ind (h.sp.indD _ (h.mem a ha))
        (by rw [h.sp.card]; norm_num) (by rw [h.sp.cardD _ (h.mem a ha)]; norm_num) (by norm_num)
        (by norm_num) (by rw [h.sp.meet _ (h.mem a ha)]; norm_num)
        (by rw [mem_union, not_or]; exact ⟨hb, hbD⟩ : b ∉ C ∪ β a)).2
      unfold dg at this
      exact card_le_one.1 (by omega : #(G.neighborFinset b ∩ (β a \ C)) ≤ 1) w
        (by simp [g2.symm, g1, hw]) w' (by simp [g4.symm, g3, hw'])
    by_cases ha : a ∈ C
    · by_cases hb : b ∈ C
      · have hw := nC ha h1
        have hw' := nC ha h3
        exact h.two' hG ha hb hab hw hw' ((h.new a ha w hw).1 h1) ((h.new b hb w hw).1 h2)
          ((h.new a ha w' hw').1 h3) ((h.new b hb w' hw').1 h4)
      · exact mix ha hb h1 h2 h3 h4
    by_cases hb : b ∈ C
    · exact mix hb ha h2 h1 h4 h3
    by_cases hw : w ∈ C
    · by_contra hne
      refine hab ?_
      by_cases hw' : w' ∈ C
      · exact h.two' hG hw hw' hne ha hb ((h.new w hw a ha).1 h1.symm) ((h.new w' hw' a ha).1 h3.symm)
          ((h.new w hw b hb).1 h2.symm) ((h.new w' hw' b hb).1 h4.symm)
      · exact mix hw hw' h1.symm h3.symm h2.symm h4.symm
    by_cases hw' : w' ∈ C
    · by_contra hne
      exact hab (mix hw' hw h3.symm h1.symm h4.symm h2.symm)
    · exact uc hG hab ((h.same _ hw _ ha).1 h1) ((h.same _ hw _ hb).1 h2) ((h.same _ hw' _ ha).1 h3)
        ((h.same _ hw' _ hb).1 h4)

/-- The planes of the new geometry come from the old points. -/
def old (G : SimpleGraph V) [DecidableRel G.Adj] (C : Finset V) (β : V → Finset V) (p : V) : Finset V :=
  {x ∈ C | p ∈ β x} ∪ G.neighborFinset p

omit h hG [DecidableRel G'.Adj] in
theorem mem_old {p x : V} : x ∈ old G C β p ↔ (x ∈ C ∧ p ∈ β x) ∨ G.Adj p x := by simp [old]

theorem space : Space G' C (C.image (old G C β)) := by
  have nC : ∀ {p l}, p ∈ C → G.Adj p l → l ∉ C := fun hp ha hC =>
    h.sp.ind (mem_coe.2 hp) (mem_coe.2 hC) ha.ne ha
  have mo : ∀ {p x}, p ∈ C → x ∈ C → (x ∉ old G C β p ↔ p ∉ β x) := fun {p x} hp hx => by
    rw [mem_old]
    have := fun ha => nC hp ha hx
    tauto
  have c57 : ∀ x ∈ C, #{p ∈ C | p ∉ β x} = 57 := fun x hx => by
    rw [← (h.isPlane hG hx).cardP]; congr 1; ext; simp
  have p57 : ∀ p ∈ C, #{x ∈ C | p ∉ β x} = 57 := fun p hp => by
    rw [← h.sp.one p hp, ← h.image hG, filter_image, card_image_of_injOn (h.inj.mono (coe_subset.2 (filter_subset _ _)))]
  have e343 : ∀ p ∈ C, C ∩ old G C β p = {x ∈ C | p ∈ β x} := fun p hp => by
    ext x; simp only [mem_inter, mem_old, mem_filter]
    have := @nC p x hp
    tauto
  have c343 : ∀ p ∈ C, #{x ∈ C | p ∈ β x} = 343 := fun p hp => by
    have := card_filter_add_card_filter_not (s := C) (fun x => p ∈ β x)
    rw [p57 p hp, h.sp.card] at this; omega
  have inj : Set.InjOn (old G C β) C := fun p hp q _ e => by
    refine star_inj hG h.sp.ind hp fun l hl ha => ?_
    have : l ∈ old G C β q := by rw [← e]; exact mem_old.2 (Or.inr ha.symm)
    rcases mem_old.1 this with h' | h'
    · exact absurd h'.1 hl
    · exact h'.symm
  refine ⟨fun x hx y hy _ => h.ind x hx y hy, h.sp.card, by rw [card_image_of_injOn inj, h.sp.card],
    ?_, ?_, ?_, ?_, ?_⟩
  · intro D hD
    obtain ⟨p, hp, rfl⟩ := mem_image.1 hD
    intro a ha b hb hab hadj
    have key : ∀ {x l}, x ∈ C → p ∈ β x → G.Adj p l → ¬ G'.Adj l x := fun hx h1 h2 h3 =>
      h.sp.indD _ (h.mem _ hx) (mem_coe.2 h1) (mem_coe.2 ((h.new _ hx _ (nC hp h2)).1 h3)) h2.ne h2
    rcases mem_old.1 (mem_coe.1 ha) with a1 | a1 <;> rcases mem_old.1 (mem_coe.1 hb) with b1 | b1
    · exact h.ind a a1.1 b b1.1 hadj
    · exact key a1.1 a1.2 b1 hadj.symm
    · exact key b1.1 b1.2 a1 hadj
    · exact no_triangle hG ((h.same a (nC hp a1) b (nC hp b1)).1 hadj) a1 b1
  · intro D hD
    obtain ⟨p, hp, rfl⟩ := mem_image.1 hD
    rw [old, card_union_of_disjoint (disjoint_left.2 fun x hx hx' => ?_), c343 p hp,
      G.card_neighborFinset_eq_degree, hG.regular.degree_eq]
    exact nC hp ((SimpleGraph.mem_neighborFinset _ _ _).1 hx') (mem_filter.1 hx).1
  · intro D hD
    obtain ⟨p, hp, rfl⟩ := mem_image.1 hD
    rw [e343 p hp, c343 p hp]
  · intro x hx
    rw [filter_image, card_image_of_injOn (inj.mono (coe_subset.2 (filter_subset _ _))), ← c57 x hx]
    congr 1; exact filter_congr fun p hp => mo hp hx
  · intro x hx y hy hxy
    rw [filter_image, card_image_of_injOn (inj.mono (coe_subset.2 (filter_subset _ _))), ← (h.two hG hx hy hxy).2]
    congr 1; ext p
    simp only [mem_filter, mem_sdiff]
    constructor
    · rintro ⟨a, b, c⟩; exact ⟨⟨a, (mo a hx).1 b⟩, (mo a hy).1 c⟩
    · rintro ⟨⟨a, b⟩, c⟩; exact ⟨a, (mo a hx).2 b, (mo a hy).2 c⟩

end Exch

omit [Fintype V] [DecidableRel G.Adj] [DecidableRel G'.Adj] in
/-- An isomorphism carries sets of space type to such sets. -/
theorem Space.map (h : Space G C Ds) (ψ : G ≃g G') :
    Space G' (C.image ψ) (Ds.image fun D => D.image ψ) := by
  have hi : Function.Injective ψ := ψ.injective
  have hI : Function.Injective fun D : Finset V => D.image ψ := image_injective hi
  have ind : ∀ {S : Finset V}, G.IsIndepSet S → G'.IsIndepSet (S.image ψ : Finset V) := by
    intro S hS a ha b hb hab hadj
    obtain ⟨a, ha', rfl⟩ := mem_image.1 (mem_coe.1 ha)
    obtain ⟨b, hb', rfl⟩ := mem_image.1 (mem_coe.1 hb)
    exact hS (mem_coe.2 ha') (mem_coe.2 hb') (fun e => hab (by rw [e])) (ψ.map_rel_iff.1 hadj)
  have mi : ∀ x (D : Finset V), ψ x ∈ D.image ψ ↔ x ∈ D := fun x D => hi.mem_finset_image
  refine ⟨ind h.ind, by rw [card_image_of_injective _ hi, h.card],
    by rw [card_image_of_injective _ hI, h.planes], ?_, ?_, ?_, ?_, ?_⟩
  · intro D hD; obtain ⟨D, hD', rfl⟩ := mem_image.1 hD; exact ind (h.indD D hD')
  · intro D hD; obtain ⟨D, hD', rfl⟩ := mem_image.1 hD
    rw [card_image_of_injective _ hi, h.cardD D hD']
  · intro D hD; obtain ⟨D, hD', rfl⟩ := mem_image.1 hD
    rw [← image_inter _ _ hi, card_image_of_injective _ hi, h.meet D hD']
  · intro x hx; obtain ⟨x, hx', rfl⟩ := mem_image.1 hx
    rw [filter_image, card_image_of_injective _ hI, ← h.one x hx']
    congr 1; exact filter_congr fun D _ => by rw [mi]
  · intro x hx y hy hxy; obtain ⟨x, hx', rfl⟩ := mem_image.1 hx; obtain ⟨y, hy', rfl⟩ := mem_image.1 hy
    rw [filter_image, card_image_of_injective _ hI, ← h.two x hx' y hy' fun e => hxy (by rw [e])]
    congr 1; exact filter_congr fun D _ => by rw [mi, mi]

end SpaceSets

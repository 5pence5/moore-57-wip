/-
383 planes are enough: an independent set of 400 vertices with at least 383 planes has all 400,
so it is of space type. At degree 7 the same bound reads "more than 7 of 15", and seven occurs.
-/
import SpaceSets.TwoGraphs

open Finset CocliqueOverlap

namespace SpaceSets

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
variable {C : Finset V}

/-- The independent 400-sets that meet `C` in 343 vertices. `C \ D` runs through the planes of `C`. -/
def planes (G : SimpleGraph V) [DecidableRel G.Adj] (C : Finset V) : Finset (Finset V) :=
  {D | (∀ a ∈ D, ∀ b ∈ D, ¬ G.Adj a b) ∧ #D = 400 ∧ #(C ∩ D) = 343}

theorem mem_planes {D : Finset V} :
    D ∈ planes G C ↔ G.IsIndepSet D ∧ #D = 400 ∧ #(C ∩ D) = 343 := by
  simp only [planes, mem_filter, mem_univ, true_and]
  refine and_congr_left fun _ => ⟨fun h a ha b hb _ => h a ha b hb, fun h a ha b hb hab =>
    h (mem_coe.2 ha) (mem_coe.2 hb) hab.ne hab⟩

/-- planes on a line -/
def on (G : SimpleGraph V) [DecidableRel G.Adj] (C : Finset V) (l : V) : Finset (Finset V) :=
  {D ∈ planes G C | l ∈ D}
/-- planes on a point -/
def at' (G : SimpleGraph V) [DecidableRel G.Adj] (C : Finset V) (x : V) : Finset (Finset V) :=
  {D ∈ planes G C | x ∉ D}

theorem mem_on {D : Finset V} {l : V} : D ∈ on G C l ↔ D ∈ planes G C ∧ l ∈ D := mem_filter
theorem mem_at {D : Finset V} {x : V} : D ∈ at' G C x ↔ D ∈ planes G C ∧ x ∉ D := mem_filter

variable (hG : G.IsSRGWith 3250 57 0 1) (hC : G.IsIndepSet C) (hc : #C = 400)
include hG hC hc

theorem pl_isPlane {D : Finset V} (hD : D ∈ planes G C) : IsPlane G (C \ D) (D \ C) :=
  have h := mem_planes.1 hD
  plane_of_overlap hG hC h.1 hc h.2.1 h.2.2

theorem pl_two {D D' : Finset V} (hD : D ∈ planes G C) (hD' : D' ∈ planes G C) (hne : D' ≠ D) :
    #(D' ∩ (D \ C)) = 1 ∧ #((C \ D) \ D') = 8 := by
  have h := mem_planes.1 hD
  have h' := mem_planes.1 hD'
  have hyC : D' ≠ C := fun e => by have := h'.2.2; rw [e, inter_self, hc] at this; omega
  have t := third_294 hG hC h.1 hc h.2.1 h.2.2 h'.1 h'.2.1 hyC hne
  have h3 := card_sdiff_add_card_inter (D' ∩ C) D
  rw [inter_assoc] at h3
  have h4 := card_sdiff_add_card_inter (C \ D) D'
  have h5 := card_sdiff_add_card_inter C D
  have e : (C \ D) ∩ D' = (D' ∩ C) \ D := by ext; simp; tauto
  have e' : D' ∩ (C \ D) = (D' ∩ C) \ D := by ext; simp; tauto
  have h6 := h'.2.2
  rw [inter_comm] at h6
  rw [e] at h4
  rw [e'] at t
  have := h.2.2
  omega

theorem sub_pl {D : Finset V} (hD : D ∈ planes G C) {l y : V} (hl : l ∈ D) (ha : G.Adj l y) :
    y ∉ D := fun hy => (mem_planes.1 hD).1 (mem_coe.2 hl) (mem_coe.2 hy) ha.ne ha

/-- A plane through two points contains their line. -/
theorem line_in {D : Finset V} (hD : D ∈ planes G C) {l y z : V} (hy : y ∈ C) (hz : z ∈ C)
    (hyz : y ≠ z) (h1 : G.Adj l y) (h2 : G.Adj l z) (hyD : y ∉ D) (hzD : z ∉ D) : l ∈ D := by
  obtain ⟨g, hg, -⟩ := (pl_isPlane hG hC hc hD).one_line hG (mem_sdiff.2 ⟨hy, hyD⟩)
    (mem_sdiff.2 ⟨hz, hzD⟩) hyz
  rw [uc hG hyz h1 h2 hg.2.1 hg.2.2]
  exact (mem_sdiff.1 hg.1).1

theorem line_thru {y z : V} (hy : y ∈ C) (hz : z ∈ C) (hyz : y ≠ z) :
    ∃ l ∉ C, G.Adj l y ∧ G.Adj l z := by
  obtain ⟨l, h1, h2⟩ := common hG hyz fun ha => hC (mem_coe.2 hy) (mem_coe.2 hz) hyz ha
  exact ⟨l, fun h => hC (mem_coe.2 h) (mem_coe.2 hy) h1.ne h1, h1, h2⟩

/-- A line outside a plane meets it in one point. -/
theorem meets {D : Finset V} (hD : D ∈ planes G C) {l : V} (hl : l ∉ C) (hlD : l ∉ D) :
    #(G.neighborFinset l ∩ (C \ D)) = 1 := by
  have h := mem_planes.1 hD
  have := (outside_diff hG 7 8 (by norm_num) (by norm_num) hC h.1
    (by rw [hc]; norm_num) (by rw [h.2.1]; norm_num) (by norm_num)
    (by norm_num) (by rw [h.2.2]; norm_num)
    (by rw [mem_union, not_or]; exact ⟨hl, hlD⟩ : l ∉ C ∪ D)).1
  unfold dg at this; omega

theorem eight' {l : V} (hl : l ∉ C) : #(G.neighborFinset l ∩ C) = 8 := by
  have := eight hG hC hc hl; unfold dg at this; exact_mod_cast this

/-- Two planes on `l` share no other point. -/
theorem share {D D' : Finset V} {l y : V} (hl : l ∉ C) (hD : D ∈ on G C l) (hD' : D' ∈ on G C l)
    (hne : D ≠ D') (hy : y ∈ C) (h1 : y ∉ D) (h2 : y ∉ D') : G.Adj l y := by
  rw [mem_on] at hD hD'
  have e : G.neighborFinset l ∩ C = (C \ D) \ D' := by
    apply eq_of_subset_of_card_le
    · intro z hz
      simp only [mem_inter, SimpleGraph.mem_neighborFinset] at hz
      exact mem_sdiff.2 ⟨mem_sdiff.2 ⟨hz.2, sub_pl hG hC hc hD.1 hD.2 hz.1⟩, sub_pl hG hC hc hD'.1 hD'.2 hz.1⟩
    · rw [(pl_two hG hC hc hD.1 hD'.1 hne.symm).2, eight' hG hC hc hl]
  have : y ∈ G.neighborFinset l ∩ C := by rw [e]; simp [hy, h1, h2]
  simpa using (mem_inter.1 this).1

/-- The points off `l` in the planes on `l`: 49 for each. -/
theorem cover_card {l : V} (hl : l ∉ C) :
    #{y ∈ C | ¬ G.Adj l y ∧ ∃ D ∈ on G C l, y ∉ D} = #(on G C l) * 49 := by
  have e : ({y ∈ C | ¬ G.Adj l y ∧ ∃ D ∈ on G C l, y ∉ D} : Finset V) =
      (on G C l).biUnion fun D => (C \ D) \ G.neighborFinset l := by
    ext y; simp only [mem_filter, mem_biUnion, mem_sdiff, SimpleGraph.mem_neighborFinset]; tauto
  rw [e, card_biUnion]
  · refine sum_const_nat fun D hD => ?_
    have hD := mem_on.1 hD
    have h1 := (pl_isPlane hG hC hc hD.1).cardP
    have h2 := card_sdiff_add_card_inter (C \ D) (G.neighborFinset l)
    have e : (C \ D) ∩ G.neighborFinset l = G.neighborFinset l ∩ C := by
      ext y; simp only [mem_inter, mem_sdiff, SimpleGraph.mem_neighborFinset]
      exact ⟨fun h => ⟨h.2, h.1.1⟩, fun h => ⟨⟨h.2, sub_pl hG hC hc hD.1 hD.2 h.1⟩, h.1⟩⟩
    rw [e, eight' hG hC hc hl] at h2
    omega
  · intro D hD D' hD' hne
    rw [Function.onFun, disjoint_left]
    intro y h1 h2
    simp only [mem_sdiff, SimpleGraph.mem_neighborFinset] at h1 h2
    exact h1.2 (share hG hC hc hl hD hD' hne h1.1.1 h1.1.2 h2.1.2)

theorem off_card {l : V} (hl : l ∉ C) : #{y ∈ C | ¬ G.Adj l y} = 392 := by
  have h1 := card_filter_add_card_filter_not (s := C) (fun y => G.Adj l y)
  have e : ({y ∈ C | G.Adj l y} : Finset V) = G.neighborFinset l ∩ C := by ext; simp [and_comm]
  rw [e, eight' hG hC hc hl, hc] at h1
  omega

theorem on_le {l : V} (hl : l ∉ C) : #(on G C l) ≤ 8 := by
  have h1 := cover_card hG hC hc hl
  have h2 := off_card hG hC hc hl
  have h3 : #{y ∈ C | ¬ G.Adj l y ∧ ∃ D ∈ on G C l, y ∉ D} ≤ #{y ∈ C | ¬ G.Adj l y} :=
    card_le_card fun y hy => by simp only [mem_filter] at hy ⊢; tauto
  omega

/-- With eight planes on `l`, every point is in one of them. -/
theorem full_cover {l : V} (hl : l ∉ C) (h8 : #(on G C l) = 8) {y : V} (hy : y ∈ C) :
    ∃ D ∈ on G C l, y ∉ D := by
  by_cases ha : G.Adj l y
  · obtain ⟨D, hD⟩ : (on G C l).Nonempty := card_pos.1 (by omega)
    exact ⟨D, hD, sub_pl hG hC hc (mem_on.1 hD).1 (mem_on.1 hD).2 ha⟩
  · have h1 := cover_card hG hC hc hl
    have h2 := off_card hG hC hc hl
    have e : ({y ∈ C | ¬ G.Adj l y ∧ ∃ D ∈ on G C l, y ∉ D} : Finset V) = {y ∈ C | ¬ G.Adj l y} :=
      eq_of_subset_of_card_le (fun y hy => by simp only [mem_filter] at hy ⊢; tauto) (by omega)
    have : y ∈ ({y ∈ C | ¬ G.Adj l y} : Finset V) := mem_filter.2 ⟨hy, ha⟩
    rw [← e] at this
    exact (mem_filter.1 this).2.2

/-- A set of 57 points that contains the line of any two of its points is a plane. -/
theorem plane_of_closed {P : Finset V} (hP : P ⊆ C) (h57 : #P = 57)
    (cl : ∀ l ∉ C, ∀ y ∈ P, ∀ z ∈ P, y ≠ z → G.Adj l y → G.Adj l z → ∀ w ∈ C, G.Adj l w → w ∈ P) :
    ∃ D ∈ planes G C, C \ D = P := by
  let L : Finset V := {l | l ∉ C ∧ ∀ w ∈ C, G.Adj l w → w ∈ P}
  have hL : ∀ {l}, l ∈ L ↔ l ∉ C ∧ ∀ w ∈ C, G.Adj l w → w ∈ P := by simp [L]
  have pts : ∀ l ∈ L, dg G P l = 8 := fun l hl => by
    have hl := hL.1 hl
    rw [← eight hG hC hc hl.1]; unfold dg; congr 2; ext w
    simp only [mem_inter, SimpleGraph.mem_neighborFinset]
    exact ⟨fun h => ⟨h.1, hP h.2⟩, fun h => ⟨h.1, hl.2 w h.2 h.1⟩⟩
  have lns : ∀ p ∈ P, dg G L p = 8 := fun p hp => by
    have e : P.erase p = (G.neighborFinset p ∩ L).biUnion fun l => (G.neighborFinset l ∩ P).erase p := by
      ext y; simp only [mem_erase, mem_biUnion, mem_inter, SimpleGraph.mem_neighborFinset]
      constructor
      · rintro ⟨h1, h2⟩
        obtain ⟨l, l1, l2, l3⟩ := line_thru hG hC hc (hP hp) (hP h2) (Ne.symm h1)
        exact ⟨l, ⟨l2.symm, hL.2 ⟨l1, cl l l1 p hp y h2 (Ne.symm h1) l2 l3⟩⟩, h1, l3, h2⟩
      · rintro ⟨l, -, h1, -, h2⟩; exact ⟨h1, h2⟩
    have h1 := congrArg card e
    rw [card_erase_of_mem hp, h57, card_biUnion, sum_const_nat (m := 7)] at h1
    · unfold dg; omega
    · intro l hl
      simp only [mem_inter, SimpleGraph.mem_neighborFinset] at hl
      have := pts l hl.2; unfold dg at this
      rw [card_erase_of_mem (by simp [hl.1.symm, hp])]; omega
    · intro l hl m hm hlm
      simp only [mem_coe, mem_inter, SimpleGraph.mem_neighborFinset] at hl hm
      rw [Function.onFun, disjoint_left]; intro y h1 h2
      simp only [mem_erase, mem_inter, SimpleGraph.mem_neighborFinset] at h1 h2
      exact hlm (uc hG h1.1 h1.2.1 hl.1.symm h2.2.1 hm.1.symm)
  have hL57 : #L = 57 := by
    have := sum_dg_comm (G := G) P L
    rw [sum_congr rfl lns, sum_congr (s₁ := L) rfl pts, sum_const, sum_const, nsmul_eq_mul,
      nsmul_eq_mul, h57] at this
    push_cast at this; omega
  have hd : Disjoint P L := disjoint_left.2 fun a h1 h2 => (hL.1 h2).1 (hP h1)
  have ip : IsPlane G P L := ⟨hd, h57, hL57, lns, pts⟩
  have hLi := ip.symm.indep hG
  have hCL : Disjoint (C \ P) L := disjoint_left.2 fun a h1 h2 => (hL.1 h2).1 (mem_sdiff.1 h1).1
  have e1 : C ∩ ((C \ P) ∪ L) = C \ P := by
    ext a; simp only [mem_inter, mem_union, mem_sdiff]
    have := @hL a; tauto
  have c1 : #(C \ P) = 343 := by rw [card_sdiff_of_subset hP, hc, h57]
  refine ⟨(C \ P) ∪ L, mem_planes.2 ⟨?_, by rw [card_union_of_disjoint hCL, c1, hL57], by rw [e1, c1]⟩, ?_⟩
  · intro a ha b hb hab hadj
    have key : ∀ {a b}, a ∈ C \ P → b ∈ L → ¬ G.Adj b a := fun h1 h2 h3 =>
      (mem_sdiff.1 h1).2 ((hL.1 h2).2 _ (mem_sdiff.1 h1).1 h3)
    rcases mem_union.1 (mem_coe.1 ha) with a1 | a1 <;> rcases mem_union.1 (mem_coe.1 hb) with b1 | b1
    · exact hC (mem_coe.2 (mem_sdiff.1 a1).1) (mem_coe.2 (mem_sdiff.1 b1).1) hab hadj
    · exact key a1 b1 hadj.symm
    · exact key b1 a1 hadj
    · exact hLi (mem_coe.2 a1) (mem_coe.2 b1) hab hadj
  · ext a; simp only [mem_union, mem_sdiff]
    have := @hL a
    have := @hP a
    tauto

/-- **Seven planes on a line give the eighth.** -/
theorem not_seven {l : V} (hl : l ∉ C) : #(on G C l) ≠ 7 := fun h7 => by
  let P : Finset V := {y ∈ C | G.Adj l y ∨ ∀ D ∈ on G C l, y ∈ D}
  have hP : P ⊆ C := filter_subset _ _
  have mP : ∀ {y}, y ∈ P ↔ y ∈ C ∧ (G.Adj l y ∨ ∀ D ∈ on G C l, y ∈ D) := mem_filter
  have h57 : #P = 57 := by
    have h1 := cover_card hG hC hc hl
    have e : ({y ∈ C | ¬ G.Adj l y ∧ ∃ D ∈ on G C l, y ∉ D} : Finset V) = C \ P := by
      ext y; simp only [mem_filter, mem_sdiff, P]; push Not; tauto
    rw [e, card_sdiff_of_subset hP, hc, h7] at h1
    have := card_le_card hP
    omega
  -- the seven meeting points
  have cl : ∀ m ∉ C, ∀ y ∈ P, ∀ z ∈ P, y ≠ z → G.Adj m y → G.Adj m z → ∀ w ∈ C, G.Adj m w → w ∈ P := by
    intro m hm y hy z hz hyz h1 h2 w hw h3
    by_cases hml : m = l
    · subst hml; exact mP.2 ⟨hw, Or.inl h3⟩
    have hmD : ∀ D ∈ on G C l, m ∉ D := fun D hD hmD => by
      have in1 : ∀ {y}, y ∈ P → G.Adj m y → G.Adj l y := fun hy ha =>
        (mP.1 hy).2.resolve_right fun h => sub_pl hG hC hc (mem_on.1 hD).1 hmD ha (h D hD)
      exact hml (uc hG hyz h1 h2 (in1 hy h1) (in1 hz h2))
    -- `m` meets `l`
    have hx : ∃ x ∈ C, G.Adj m x ∧ G.Adj l x := by
      by_contra hno
      push Not at hno
      have one : ∀ D ∈ on G C l, ∃ x ∈ C, G.Adj m x ∧ x ∉ D := fun D hD => by
        obtain ⟨x, hx⟩ := card_pos.1 (by rw [meets hG hC hc (mem_on.1 hD).1 hm (hmD D hD)]; norm_num :
          0 < #(G.neighborFinset m ∩ (C \ D)))
        simp only [mem_inter, mem_sdiff, SimpleGraph.mem_neighborFinset] at hx
        exact ⟨x, hx.2.1, hx.1, hx.2.2⟩
      have : Nonempty V := ⟨l⟩
      choose! f f1 f2 f3 using one
      have finj : Set.InjOn f (on G C l) := fun D hD D' hD' e => by
        by_contra hne
        exact hno _ (f1 D hD) (f2 D hD) (share hG hC hc hl hD hD' hne (f1 D hD) (f3 D hD) (e ▸ f3 D' hD'))
      have hyo : ∀ {y}, y ∈ P → G.Adj m y → ∀ D ∈ on G C l, y ∈ D := fun hy ha =>
        (mP.1 hy).2.resolve_left fun h => hno _ (hP hy) ha h
      have s : insert y (insert z ((on G C l).image f)) ⊆ G.neighborFinset m ∩ C := by
        intro a ha
        simp only [mem_insert, mem_image] at ha
        rcases ha with rfl | rfl | ⟨D, hD, rfl⟩
        · simp [h1, hP hy]
        · simp [h2, hP hz]
        · simp [f1 D hD, f2 D hD]
      have hzn : z ∉ (on G C l).image f := fun h => by
        obtain ⟨D, hD, e⟩ := mem_image.1 h
        exact f3 D hD (e ▸ hyo hz h2 D hD)
      have hyn : y ∉ insert z ((on G C l).image f) := fun h => by
        rcases mem_insert.1 h with h | h
        · exact hyz h
        · obtain ⟨D, hD, e⟩ := mem_image.1 h
          exact f3 D hD (e ▸ hyo hy h1 D hD)
      have := card_le_card s
      rw [card_insert_of_notMem hyn, card_insert_of_notMem hzn, card_image_of_injOn finj, h7,
        eight' hG hC hc hm] at this
      omega
    obtain ⟨x, hx, mx, lx⟩ := hx
    refine mP.2 ⟨hw, ?_⟩
    by_cases hwx : w = x
    · left; rwa [hwx]
    · right; intro D hD
      by_contra hwD
      exact hmD D hD (line_in hG hC hc (mem_on.1 hD).1 hw hx hwx h3 mx hwD
        (sub_pl hG hC hc (mem_on.1 hD).1 (mem_on.1 hD).2 lx))
  obtain ⟨D, hD, e⟩ := plane_of_closed hG hC hc hP h57 cl
  -- it contains `l` and is not one of the seven
  have lP : ∀ y ∈ C, G.Adj l y → y ∉ D := fun y hy ha => by
    have : y ∈ C \ D := by rw [e]; exact mP.2 ⟨hy, Or.inl ha⟩
    exact (mem_sdiff.1 this).2
  have h8 := eight' hG hC hc hl
  obtain ⟨a, b, ha, hb, hab⟩ := one_lt_card_iff.1 (by omega : 1 < #(G.neighborFinset l ∩ C))
  simp only [mem_inter, SimpleGraph.mem_neighborFinset] at ha hb
  have hlD : D ∈ on G C l := mem_on.2 ⟨hD, line_in hG hC hc hD ha.2 hb.2 hab ha.1 hb.1
    (lP a ha.2 ha.1) (lP b hb.2 hb.1)⟩
  have : C \ D ⊆ G.neighborFinset l ∩ C := fun y hy => by
    have h1 := mem_sdiff.1 hy
    rw [e] at hy
    rcases (mP.1 hy).2 with h | h
    · simp [h, h1.1]
    · exact absurd (h D hlD) h1.2
  have := card_le_card this
  rw [e, h57, h8] at this
  omega

/-- Two planes on `x` share one line, and it is on `x`. -/
theorem shared_line {D D' : Finset V} {x : V} (hD : D ∈ at' G C x) (hD' : D' ∈ at' G C x)
    (hx : x ∈ C) (hne : D' ≠ D) : ∃ m ∈ D \ C, m ∈ D' ∧ G.Adj m x := by
  rw [mem_at] at hD hD'
  obtain ⟨m, hm⟩ := card_pos.1 (by rw [(pl_two hG hC hc hD.1 hD'.1 hne).1]; norm_num :
    0 < #(D' ∩ (D \ C)))
  have hm := mem_inter.1 hm
  have hmD := mem_sdiff.1 hm.2
  exact ⟨m, hm.2, hm.1, share hG hC hc hmD.2 (mem_on.2 ⟨hD.1, hmD.1⟩) (mem_on.2 ⟨hD'.1, hm.1⟩)
    hne.symm hx hD.2 hD'.2⟩

theorem line_unique {D D' : Finset V} (hD : D ∈ planes G C) (hD' : D' ∈ planes G C) (hne : D' ≠ D)
    {l m : V} (hl : l ∉ C) (hm : m ∉ C) (h1 : l ∈ D) (h2 : l ∈ D') (h3 : m ∈ D) (h4 : m ∈ D') : l = m :=
  card_le_one.1 (pl_two hG hC hc hD hD' hne).1.le l (by simp [h1, h2, hl]) m (by simp [h3, h4, hm])

/-- The planes on `x`, sorted by their line in `D0`. -/
theorem at_card {D0 : Finset V} {x : V} (hx : x ∈ C) (h0 : D0 ∈ at' G C x) :
    #(at' G C x) ≤ 1 + ∑ m ∈ G.neighborFinset x ∩ (D0 \ C), (#(on G C m) - 1) := by
  have e : (at' G C x).erase D0 ⊆
      (G.neighborFinset x ∩ (D0 \ C)).biUnion fun m => (on G C m).erase D0 := fun D hD => by
    obtain ⟨h1, h2⟩ := mem_erase.1 hD
    obtain ⟨m, m1, m2, m3⟩ := shared_line hG hC hc h0 h2 hx h1
    exact mem_biUnion.2 ⟨m, by simp only [mem_inter, SimpleGraph.mem_neighborFinset]; exact ⟨m3.symm, m1⟩,
      mem_erase.2 ⟨h1, mem_on.2 ⟨(mem_at.1 h2).1, m2⟩⟩⟩
  have h1 := (card_le_card e).trans card_biUnion_le
  rw [card_erase_of_mem h0, sum_congr rfl fun m hm => card_erase_of_mem (mem_on.2
    ⟨(mem_at.1 h0).1, (mem_sdiff.1 (mem_inter.1 hm).2).1⟩)] at h1
  omega

/-- The lines of a plane at one of its points. -/
theorem pencil {D : Finset V} {x : V} (hx : x ∈ C) (hD : D ∈ at' G C x) :
    #(G.neighborFinset x ∩ (D \ C)) = 8 := by
  have := (pl_isPlane hG hC hc (mem_at.1 hD).1).lines x (mem_sdiff.2 ⟨hx, (mem_at.1 hD).2⟩)
  unfold dg at this; exact_mod_cast this

/-- Two lines on `x` in no common plane: neither has eight planes. -/
theorem le_six {l m x : V} (hl : l ∉ C) (hm : m ∉ C) (hx : x ∈ C) (hlm : l ≠ m) (h1 : G.Adj l x)
    (h2 : G.Adj m x) (hno : ∀ D ∈ on G C l, m ∉ D) : #(on G C l) ≤ 6 := by
  have a := on_le hG hC hc hl
  have b := not_seven hG hC hc hl
  have c : #(on G C l) ≠ 8 := fun h8 => by
    have h := eight' hG hC hc hm
    obtain ⟨y, hy, hyx⟩ := exists_mem_ne (by omega : 1 < #(G.neighborFinset m ∩ C)) x
    simp only [mem_inter, SimpleGraph.mem_neighborFinset] at hy
    obtain ⟨D, hD, hyD⟩ := full_cover hG hC hc hl h8 hy.2
    exact hno D hD (line_in hG hC hc (mem_on.1 hD).1 hy.2 hx hyx hy.1 h2 hyD
      (sub_pl hG hC hc (mem_on.1 hD).1 (mem_on.1 hD).2 h1))
  omega

/-- A line with at most six planes: a point on it is in at most 47 more. -/
theorem at_le {l x : V} (hl : l ∉ C) (hx : x ∈ C) (ha : G.Adj l x) (h6 : #(on G C l) ≤ 6) :
    #(at' G C x) ≤ #(on G C l) + 47 := by
  -- a line `m` on `x` in no plane with `l`
  obtain ⟨m, hm, mx, hml, hno⟩ : ∃ m ∉ C, G.Adj m x ∧ l ≠ m ∧ ∀ D ∈ on G C l, m ∉ D := by
    have h1 := cover_card hG hC hc hl
    have h2 := off_card hG hC hc hl
    obtain ⟨y, hy, hy'⟩ : ∃ y ∈ ({y ∈ C | ¬ G.Adj l y} : Finset V),
        y ∉ ({y ∈ C | ¬ G.Adj l y ∧ ∃ D ∈ on G C l, y ∉ D} : Finset V) := by
      by_contra hh
      push Not at hh
      have := card_le_card (show ({y ∈ C | ¬ G.Adj l y} : Finset V) ⊆ _ from hh)
      omega
    have hy := mem_filter.1 hy
    have hyx : y ≠ x := by rintro rfl; exact hy.2 ha
    obtain ⟨m, m1, m2, m3⟩ := line_thru hG hC hc hy.1 hx hyx
    refine ⟨m, m1, m3, by rintro rfl; exact hy.2 m2, fun D hD hmD => hy' (mem_filter.2 ⟨hy.1, hy.2, D, hD,
      sub_pl hG hC hc (mem_on.1 hD).1 hmD m2⟩)⟩
  have hno' : ∀ D ∈ on G C m, l ∉ D := fun D hD hlD =>
    hno D (mem_on.2 ⟨(mem_on.1 hD).1, hlD⟩) (mem_on.1 hD).2
  by_cases hz : #(on G C l) = 0
  · -- `l` is in no plane
    by_cases he : at' G C x = ∅
    · rw [he]; simp
    obtain ⟨D0, h0⟩ := nonempty_iff_ne_empty.2 he
    have h1 := at_card hG hC hc hx h0
    have h2 : ∑ k ∈ G.neighborFinset x ∩ (D0 \ C), (#(on G C k) - 1) ≤
        ∑ k ∈ G.neighborFinset x ∩ (D0 \ C), 5 := sum_le_sum fun k hk => by
      simp only [mem_inter, mem_sdiff, SimpleGraph.mem_neighborFinset] at hk
      have hkn : ∀ D ∈ on G C k, l ∉ D := fun D hD hlD => by
        have : D ∈ on G C l := mem_on.2 ⟨(mem_on.1 hD).1, hlD⟩
        rw [card_eq_zero.1 hz] at this; simp at this
      have := le_six hG hC hc hk.2.2 hl hx (by
        rintro rfl; exact hkn D0 (mem_on.2 ⟨(mem_at.1 h0).1, hk.2.1⟩) hk.2.1) hk.1.symm ha hkn
      omega
    rw [sum_const, pencil hG hC hc hx h0, smul_eq_mul] at h2
    omega
  obtain ⟨D0, h0⟩ : (on G C l).Nonempty := card_pos.1 (by omega)
  have h0' := mem_on.1 h0
  have h0x : D0 ∈ at' G C x := mem_at.2 ⟨h0'.1, sub_pl hG hC hc h0'.1 h0'.2 ha⟩
  have hm6 := le_six hG hC hc hm hl hx hml.symm mx ha hno'
  have hlB : l ∈ G.neighborFinset x ∩ (D0 \ C) := by simp [ha.symm, h0'.2, hl]
  -- a second line of `D0` on `x` with at most six planes
  obtain ⟨k, hk, hk6⟩ : ∃ k ∈ (G.neighborFinset x ∩ (D0 \ C)).erase l, #(on G C k) ≤ 6 := by
    have : Nonempty V := ⟨l⟩
    have hs : ∀ D ∈ on G C m, ∃ k ∈ (G.neighborFinset x ∩ (D0 \ C)).erase l, k ∈ D := fun D hD => by
      have hD' := mem_on.1 hD
      obtain ⟨k, k1, k2, k3⟩ := shared_line hG hC hc h0x
        (mem_at.2 ⟨hD'.1, sub_pl hG hC hc hD'.1 hD'.2 mx⟩) hx (by
          rintro rfl; exact hno' D hD h0'.2)
      refine ⟨k, mem_erase.2 ⟨?_, by simp only [mem_inter, SimpleGraph.mem_neighborFinset]; exact ⟨k3.symm, k1⟩⟩, k2⟩
      rintro rfl; exact hno' D hD k2
    choose! f f1 f2 using hs
    have hc7 : #((on G C m).image f) < #((G.neighborFinset x ∩ (D0 \ C)).erase l) := by
      rw [card_erase_of_mem hlB, pencil hG hC hc hx h0x]
      have := card_image_le (s := on G C m) (f := f)
      omega
    obtain ⟨k, hk, hkf⟩ := exists_mem_notMem_of_card_lt_card hc7
    refine ⟨k, hk, ?_⟩
    have hk' := mem_inter.1 (mem_of_mem_erase hk)
    have hk2 := mem_sdiff.1 hk'.2
    rw [SimpleGraph.mem_neighborFinset] at hk'
    have hmD0 := hno D0 h0
    refine le_six hG hC hc hk2.2 hm hx (by rintro rfl; exact hmD0 hk2.1) hk'.1.symm mx fun D hD hmD => hkf ?_
    have hDm : D ∈ on G C m := mem_on.2 ⟨(mem_on.1 hD).1, hmD⟩
    have hf := f1 D hDm
    have hf' := mem_sdiff.1 (mem_inter.1 (mem_of_mem_erase hf)).2
    have : k = f D := line_unique hG hC hc h0'.1 (mem_on.1 hD).1 (by rintro rfl; exact hmD0 hmD)
      hk2.2 hf'.2 hk2.1 (mem_on.1 hD).2 hf'.1 (f2 D hDm)
    exact mem_image.2 ⟨D, hDm, this.symm⟩
  have h1 := at_card hG hC hc hx h0x
  rw [← add_sum_erase _ _ hlB, ← add_sum_erase _ _ hk] at h1
  have h2 : ∑ k ∈ ((G.neighborFinset x ∩ (D0 \ C)).erase l).erase k, (#(on G C k) - 1) ≤
      ∑ k ∈ ((G.neighborFinset x ∩ (D0 \ C)).erase l).erase k, 7 := sum_le_sum fun j hj => by
    have := on_le hG hC hc (mem_sdiff.1 (mem_inter.1 (mem_of_mem_erase (mem_of_mem_erase hj))).2).2
    omega
  rw [sum_const, card_erase_of_mem hk, card_erase_of_mem hlB, pencil hG hC hc hx h0x, smul_eq_mul] at h2
  omega

/-- **383 planes are enough**: every line is then in eight of them. -/
theorem on_eight (h : 383 ≤ #(planes G C)) {l : V} (hl : l ∉ C) : #(on G C l) = 8 := by
  have a := on_le hG hC hc hl
  have b := not_seven hG hC hc hl
  by_contra h8
  have h6 : #(on G C l) ≤ 6 := by omega
  have e : planes G C \ on G C l ⊆
      (G.neighborFinset l ∩ C).biUnion fun x => at' G C x \ on G C l := fun D hD => by
    obtain ⟨h1, h2⟩ := mem_sdiff.1 hD
    have hlD : l ∉ D := fun h => h2 (mem_on.2 ⟨h1, h⟩)
    obtain ⟨x, hx⟩ := card_pos.1 (by rw [meets hG hC hc h1 hl hlD]; norm_num :
      0 < #(G.neighborFinset l ∩ (C \ D)))
    simp only [mem_inter, mem_sdiff] at hx
    exact mem_biUnion.2 ⟨x, mem_inter.2 ⟨hx.1, hx.2.1⟩, mem_sdiff.2 ⟨mem_at.2 ⟨h1, hx.2.2⟩, h2⟩⟩
  have h1 := (card_le_card e).trans card_biUnion_le
  have h2 : ∑ x ∈ G.neighborFinset l ∩ C, #(at' G C x \ on G C l) ≤ ∑ x ∈ G.neighborFinset l ∩ C, 47 :=
    sum_le_sum fun x hx => by
      simp only [mem_inter, SimpleGraph.mem_neighborFinset] at hx
      have h3 := at_le hG hC hc hl hx.2 hx.1 h6
      have h4 : on G C l ⊆ at' G C x := fun D hD => mem_at.2 ⟨(mem_on.1 hD).1,
        sub_pl hG hC hc (mem_on.1 hD).1 (mem_on.1 hD).2 hx.1⟩
      rw [card_sdiff_of_subset h4]; omega
  rw [sum_const, eight' hG hC hc hl, smul_eq_mul] at h2
  have h3 := card_sdiff_of_subset (filter_subset (fun D => l ∈ D) (planes G C))
  unfold on at h1 h2 h6
  omega

/-- An independent set of 400 vertices with at least 383 planes is of space type. -/
theorem space_of_383 (h : 383 ≤ #(planes G C)) : Space G C (planes G C) := by
  have h8 := fun {l} (hl : l ∉ C) => on_eight hG hC hc h hl
  have two : ∀ x ∈ C, ∀ y ∈ C, x ≠ y → #{D ∈ planes G C | x ∉ D ∧ y ∉ D} = 8 := fun x hx y hy hxy => by
    obtain ⟨l, l1, l2, l3⟩ := line_thru hG hC hc hx hy hxy
    rw [← h8 l1]; congr 1
    exact filter_congr fun D hD => ⟨fun hh => line_in hG hC hc hD hx hy hxy l2 l3 hh.1 hh.2,
      fun hh => ⟨sub_pl hG hC hc hD hh l2, sub_pl hG hC hc hD hh l3⟩⟩
  have s1 : ∀ D ∈ planes G C, #(C \ D) = 57 := fun D hD => (pl_isPlane hG hC hc hD).cardP
  have one : ∀ x ∈ C, #{D ∈ planes G C | x ∉ D} = 57 := fun x hx => by
    -- count pairs (D, y), y ≠ x
    have e : ∑ D ∈ at' G C x, #((C \ D).erase x) = ∑ y ∈ C.erase x, #{D ∈ planes G C | x ∉ D ∧ y ∉ D} := by
      have h1 : ∀ D, #((C \ D).erase x) = ∑ y ∈ C.erase x, if y ∉ D then 1 else 0 := fun D => by
        rw [← card_filter]; congr 1; ext; simp; tauto
      have h2 : ∀ y, #{D ∈ planes G C | x ∉ D ∧ y ∉ D} = ∑ D ∈ at' G C x, if y ∉ D then 1 else 0 := fun y => by
        rw [← card_filter, at', filter_filter]
      simp_rw [h1, h2]; exact sum_comm
    rw [sum_const_nat (m := 56) fun D hD => by
        rw [card_erase_of_mem (mem_sdiff.2 ⟨hx, (mem_at.1 hD).2⟩), s1 D (mem_at.1 hD).1],
      sum_const_nat (m := 8) fun y hy => two x hx y (mem_of_mem_erase hy) (ne_of_mem_erase hy).symm,
      card_erase_of_mem hx, hc] at e
    unfold at' at e; omega
  have T : #(planes G C) = 400 := by
    have h1 : ∑ D ∈ planes G C, #(C \ D) = ∑ x ∈ C, #{D ∈ planes G C | x ∉ D} := by
      have h1 : ∀ D, #(C \ D) = ∑ y ∈ C, if y ∉ D then 1 else 0 := fun D => by
        rw [← card_filter]; congr 1; ext; simp
      simp_rw [h1, card_filter]; exact sum_comm
    rw [sum_const_nat s1, sum_const_nat one, hc] at h1
    omega
  exact ⟨hC, hc, T, fun D hD => (mem_planes.1 hD).1, fun D hD => (mem_planes.1 hD).2.1,
    fun D hD => (mem_planes.1 hD).2.2, one, two⟩

/-- **A Moore graph of degree 57 with an independent set of 400 vertices and 383 planes in it is not
the only Moore graph of degree 57.** -/
theorem two_graphs_383 (h : 383 ≤ #(planes G C)) : ∃ G' : SimpleGraph V, ∃ _ : DecidableRel G'.Adj,
    G'.IsSRGWith 3250 57 0 1 ∧ IsEmpty (G ≃g G') :=
  two_graphs hG (space_of_383 hG hC hc h)

end SpaceSets

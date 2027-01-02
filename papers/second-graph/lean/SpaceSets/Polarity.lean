/-
No polarity of the 3-space preserves the graph on the lines
(working paper 68, `../../second-graph.tex`). No classification of polarities is used: the
number `a` of absolute points is at most 64 or equal to 400, by counting.
-/
import SpaceSets.Polar
import SpaceSets.Trace

open Finset CocliqueOverlap

namespace SpaceSets

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
variable {C : Finset V} {Ds : Finset (Finset V)}

/-- `τ` acts on the lines, `pl x` is the plane to which the point `x` is sent. -/
structure Polarity (G : SimpleGraph V) (C : Finset V) (Ds : Finset (Finset V)) (τ : V → V)
    (pl : V → Finset V) : Prop where
  sp : Space G C Ds
  tt : ∀ v, τ (τ v) = v
  out : ∀ l ∉ C, τ l ∉ C
  adj : ∀ l ∉ C, ∀ m ∉ C, (G.Adj (τ l) (τ m) ↔ G.Adj l m)
  mem : ∀ x ∈ C, pl x ∈ Ds
  star : ∀ x ∈ C, ∀ l ∉ C, (G.Adj l x ↔ τ l ∈ pl x)

namespace Polarity

variable {τ : V → V} {pl : V → Finset V}

/-- The absolute points. -/
def Ab (C : Finset V) (pl : V → Finset V) : Finset V := {x ∈ C | x ∉ pl x}
/-- The fixed lines. -/
def Fx (C : Finset V) (τ : V → V) : Finset V := {l ∈ Cᶜ | τ l = l}

theorem mem_Ab {x : V} : x ∈ Ab C pl ↔ x ∈ C ∧ x ∉ pl x := mem_filter
theorem mem_Fx {l : V} : l ∈ Fx C τ ↔ l ∉ C ∧ τ l = l := by simp [Fx]

variable (h : Polarity G C Ds τ pl)
include h

omit [Fintype V] [DecidableRel G.Adj] in
theorem star' {x l : V} (hx : x ∈ C) (hl : l ∉ C) : G.Adj (τ l) x ↔ l ∈ pl x := by
  rw [h.star x hx _ (h.out l hl), h.tt]

omit [Fintype V] [DecidableRel G.Adj] in
/-- A point on a line of a plane is in that plane. -/
theorem notin {x l y : V} (hx : x ∈ C) (hl : l ∈ pl x) (ha : G.Adj l y) : y ∉ pl x := fun hy =>
  h.sp.indD _ (h.mem x hx) (mem_coe.2 hl) (mem_coe.2 hy) ha.ne ha

variable (hG : G.IsSRGWith 3250 57 0 1)
include hG

theorem isPlane {x : V} (hx : x ∈ C) : IsPlane G (C \ pl x) (pl x \ C) :=
  plane_of_overlap hG h.sp.ind (h.sp.indD _ (h.mem x hx)) h.sp.card (h.sp.cardD _ (h.mem x hx))
    (h.sp.meet _ (h.mem x hx))

theorem symm {x y : V} (hx : x ∈ C) (hy : y ∈ C) (hxy : y ∉ pl x) : x ∉ pl y := by
  have h8 := (h.isPlane hG hx).lines y (mem_sdiff.2 ⟨hy, hxy⟩)
  obtain ⟨l, hl⟩ : (G.neighborFinset y ∩ (pl x \ C)).Nonempty := card_pos.1 (by unfold dg at h8; omega)
  simp only [mem_inter, mem_sdiff, SimpleGraph.mem_neighborFinset] at hl
  exact h.notin hy ((h.star y hy l hl.2.2).1 hl.1.symm) ((h.star' hx hl.2.2).2 hl.2.1)

theorem inj : Set.InjOn pl C := fun x hx y hy e => by
  by_contra hne
  have h8 := dg_nonneg (G := G) C x
  have h0 : ∀ l, G.Adj l x → G.Adj l y := fun l hl => by
    have hlC : l ∉ C := fun hC => h.sp.ind (mem_coe.2 hC) (mem_coe.2 hx) hl.ne hl
    exact (h.star y hy l hlC).2 (e ▸ (h.star x hx l hlC).1 hl)
  have hd : #(G.neighborFinset x) = 57 := by
    rw [G.card_neighborFinset_eq_degree, hG.regular.degree_eq]
  obtain ⟨a, b, ha, hb, hab⟩ := one_lt_card_iff.1 (by omega : 1 < #(G.neighborFinset x))
  rw [SimpleGraph.mem_neighborFinset] at ha hb
  exact hab (uc hG hne ha.symm (h0 a ha.symm) hb.symm (h0 b hb.symm))

theorem image : C.image pl = Ds :=
  eq_of_subset_of_card_le (image_subset_iff.2 h.mem)
    (by rw [card_image_of_injOn (h.inj hG), h.sp.card, h.sp.planes])

/-- Two points and a third: the planes through both are the planes on their line. -/
theorem through {y z g w : V} (hy : y ∈ C) (hz : z ∈ C) (hyz : y ≠ z) (hw : w ∈ C)
    (h1 : G.Adj g y) (h2 : G.Adj g z) : (y ∉ pl w ∧ z ∉ pl w) ↔ G.Adj (τ g) w := by
  have hg : g ∉ C := fun hC => h.sp.ind (mem_coe.2 hC) (mem_coe.2 hy) h1.ne h1
  rw [h.star' hw hg]
  refine ⟨fun hh => ?_, fun hh => ⟨h.notin hw hh h1, h.notin hw hh h2⟩⟩
  obtain ⟨l, hl, -⟩ := (h.isPlane hG hw).one_line hG (mem_sdiff.2 ⟨hy, hh.1⟩) (mem_sdiff.2 ⟨hz, hh.2⟩) hyz
  rw [uc hG hyz h1 h2 hl.2.1 hl.2.2]
  exact (mem_sdiff.1 hl.1).1

theorem one_point {x l : V} (hx : x ∈ C) (hl : l ∉ C) (hlx : l ∉ pl x) : dg G (C \ pl x) l = 1 := by
  have := (outside_diff hG 7 8 (by norm_num) (by norm_num) h.sp.ind (h.sp.indD _ (h.mem x hx))
    (by rw [h.sp.card]; norm_num) (by rw [h.sp.cardD _ (h.mem x hx)]; norm_num) (by norm_num)
    (by norm_num) (by rw [h.sp.meet _ (h.mem x hx)]; norm_num)
    (by rw [mem_union, not_or]; exact ⟨hl, hlx⟩ : l ∉ C ∪ pl x)).1
  linarith

/-- Two planes share eight points. -/
theorem two_planes {x y : V} (hx : x ∈ C) (hy : y ∈ C) (hxy : x ≠ y) :
    #((C \ pl x) \ pl y) = 8 := by
  have hne : pl y ≠ pl x := fun e => hxy (h.inj hG hy hx e).symm
  have hyC : pl y ≠ C := fun e => by
    have := h.sp.meet _ (h.mem y hy); rw [e, inter_self, h.sp.card] at this; omega
  have f := form hG h.sp (h.sp.indD _ (h.mem y hy)) (h.sp.cardD _ (h.mem y hy)) hyC (h.mem x hx)
  have t := (third_294 hG h.sp.ind (h.sp.indD _ (h.mem x hx)) h.sp.card (h.sp.cardD _ (h.mem x hx))
    (h.sp.meet _ (h.mem x hx)) (h.sp.indD _ (h.mem y hy)) (h.sp.cardD _ (h.mem y hy)) hyC hne).2
  have m1 := h.sp.meet _ (h.mem y hy)
  have m2 := h.sp.meet _ (h.mem x hx)
  have c0 := h.sp.card
  rw [inter_comm] at m1
  have h3 := card_sdiff_add_card_inter (pl y ∩ C) (pl x)
  rw [inter_assoc] at h3
  have h4 := card_sdiff_add_card_inter (C \ pl x) (pl y)
  have h5 := card_sdiff_add_card_inter C (pl x)
  have e : (C \ pl x) ∩ pl y = (pl y ∩ C) \ pl x := by ext; simp; tauto
  rw [e] at h4
  omega

/-- A plane that does not contain its point has eight absolute points. -/
theorem nonabsolute {z : V} (hz : z ∈ C) (hzz : z ∈ pl z) : #(Ab C pl \ pl z) = 8 := by
  let P := C \ pl z
  have hm : ∀ {y}, y ∈ P ↔ y ∈ C ∧ y ∉ pl z := mem_sdiff
  have hP := h.isPlane hG hz
  have key := absolute_eight (n := P) (fun x y => (y : V) ∉ pl x)
    (by rw [Fintype.card_coe]; exact hP.cardP)
    (fun x y hxy => h.symm hG (hm.1 x.2).1 (hm.1 y.2).1 hxy) ?_ ?_
  · rw [← key, ← card_map (Function.Embedding.subtype _)]
    congr 1; ext y
    simp only [mem_sdiff, mem_Ab, mem_map, mem_filter, mem_univ, true_and,
      Function.Embedding.subtype_apply, Subtype.exists, exists_and_right, exists_eq_right, hm, P]
    tauto
  · intro x
    have hx := hm.1 x.2
    rw [← h.two_planes hG hz hx.1 (by rintro e; exact hx.2 (e ▸ hzz)),
      ← card_map (Function.Embedding.subtype _)]
    congr 1; ext y
    simp only [mem_sdiff, mem_map, mem_filter, mem_univ, true_and,
      Function.Embedding.subtype_apply, Subtype.exists, exists_and_right, exists_eq_right, P]
    tauto
  · intro x y hxy
    have hx := hm.1 x.2
    have hy := hm.1 y.2
    have hne : (x : V) ≠ y := fun e => hxy (Subtype.ext e)
    obtain ⟨g, hg, -⟩ := hP.one_line hG x.2 y.2 hne
    have hgC := (mem_sdiff.1 hg.1).2
    have hgz : ¬ G.Adj g z := fun ha => h.notin hz (mem_sdiff.1 hg.1).1 ha hzz
    have h1 := h.one_point hG hz (h.out g hgC) fun hh => hgz ((h.star z hz g hgC).2 hh)
    rw [dg, Nat.cast_eq_one] at h1
    rw [← h1, ← card_map (Function.Embedding.subtype _)]
    congr 1; ext w
    simp only [mem_sdiff, mem_map, mem_filter, mem_univ, true_and, mem_inter,
      SimpleGraph.mem_neighborFinset, Function.Embedding.subtype_apply, Subtype.exists,
      exists_and_right, exists_eq_right, P]
    constructor
    · rintro ⟨⟨⟨a1, a2⟩, a3⟩, a4⟩
      exact ⟨(h.through hG hx.1 hy.1 hne a1 hg.2.1 hg.2.2).1
        ⟨h.symm hG hx.1 a1 a3, h.symm hG hy.1 a1 a4⟩, a1, a2⟩
    · rintro ⟨a3, a1, a2⟩
      have := (h.through hG hx.1 hy.1 hne a1 hg.2.1 hg.2.2).2 a3
      exact ⟨⟨⟨a1, a2⟩, h.symm hG a1 hx.1 this.1⟩, h.symm hG a1 hy.1 this.2⟩

omit hG in
/-- A line that meets its image does so in absolute points. -/
theorem abs_of {l c : V} (hc : c ∈ C) (hl : l ∉ C) (h1 : G.Adj l c) (h2 : G.Adj (τ l) c) :
    c ∈ Ab C pl := mem_Ab.2 ⟨hc, h.notin hc ((h.star' hc hl).1 h2) h1⟩

theorem fixed_eight {l : V} (hl : l ∈ Fx C τ) : dg G (Ab C pl) l = 8 := by
  have hl := mem_Fx.1 hl
  rw [← eight hG h.sp.ind h.sp.card hl.1]
  unfold dg; congr 2; ext c
  simp only [mem_inter, SimpleGraph.mem_neighborFinset]
  exact ⟨fun hc => ⟨hc.1, (mem_Ab.1 hc.2).1⟩, fun hc => ⟨hc.1, h.abs_of hc.2 hl.1 hc.1 (hl.2.symm ▸ hc.1)⟩⟩

/-- A plane that contains its point `z`: its absolute points are on the fixed lines through `z`. -/
theorem absolute {z : V} (hz : z ∈ Ab C pl) :
    (#(Ab C pl \ pl z) : ℤ) = 1 + 7 * dg G (Fx C τ) z := by
  have hzC := (mem_Ab.1 hz).1
  have hzz := (mem_Ab.1 hz).2
  have e : (Ab C pl \ pl z).erase z =
      (G.neighborFinset z ∩ Fx C τ).biUnion fun l => (G.neighborFinset l ∩ Ab C pl).erase z := by
    ext y
    simp only [mem_erase, mem_sdiff, mem_biUnion, mem_inter, SimpleGraph.mem_neighborFinset]
    constructor
    · rintro ⟨hyz, hy, hyP⟩
      have hyC := (mem_Ab.1 hy).1
      obtain ⟨g, g1, g2⟩ := common hG hyz fun ha => h.sp.ind (mem_coe.2 hyC) (mem_coe.2 hzC) hyz ha
      have hgC : g ∉ C := fun hC => h.sp.ind (mem_coe.2 hC) (mem_coe.2 hyC) g1.ne g1
      have t1 := (h.through hG hyC hzC hyz hzC g1 g2).1 ⟨hyP, hzz⟩
      have t2 := (h.through hG hyC hzC hyz hyC g1 g2).1 ⟨(mem_Ab.1 hy).2, h.symm hG hzC hyC hyP⟩
      exact ⟨g, ⟨g2.symm, mem_Fx.2 ⟨hgC, uc hG hyz t2 t1 g1 g2⟩⟩, hyz, g1, hy⟩
    · rintro ⟨l, ⟨l1, l2⟩, hyz, l3, hy⟩
      refine ⟨hyz, hy, ?_⟩
      have l2 := mem_Fx.1 l2
      exact h.notin hzC ((h.star' hzC l2.1).1 (l2.2.symm ▸ l1.symm)) l3
  have c1 : #((Ab C pl \ pl z).erase z) = #(Ab C pl \ pl z) - 1 :=
    card_erase_of_mem (mem_sdiff.2 ⟨hz, hzz⟩)
  have c2 : 0 < #(Ab C pl \ pl z) := card_pos.2 ⟨z, mem_sdiff.2 ⟨hz, hzz⟩⟩
  have c3 : #((Ab C pl \ pl z).erase z) = #(G.neighborFinset z ∩ Fx C τ) * 7 := by
    rw [e, card_biUnion]
    · rw [sum_const_nat fun l hl => ?_]
      have hl := mem_inter.1 hl
      have := h.fixed_eight hG hl.2
      rw [card_erase_of_mem (by simpa [G.adj_comm, hz] using hl.1)]
      unfold dg at this; omega
    · intro l hl m hm hlm
      have hl := mem_inter.1 hl
      have hm := mem_inter.1 hm
      rw [SimpleGraph.mem_neighborFinset] at hl hm
      rw [Function.onFun, disjoint_left]
      intro y hy hy'
      simp only [mem_erase, mem_inter, SimpleGraph.mem_neighborFinset] at hy hy'
      exact hlm (uc hG hy.1 hy.2.1 hl.1.symm hy'.2.1 hm.1.symm)
  unfold dg; omega

/-- The counts: `7f = 8a - 400`, and `a ≤ 64` or `a = 400`. -/
theorem counts : 7 * (#(Fx C τ) : ℤ) = 8 * #(Ab C pl) - 400 ∧
    (#(Ab C pl) ≤ 64 ∨ #(Ab C pl) = 400) := by
  have hsub : Ab C pl ⊆ C := filter_subset _ _
  have hle : #(Ab C pl) ≤ 400 := h.sp.card ▸ card_le_card hsub
  have s1 : ∑ D ∈ Ds, (#(Ab C pl \ D) : ℤ) = 57 * #(Ab C pl) := by exact_mod_cast h.sp.sum_one hsub
  have s2 := h.sp.sum_two hsub
  rw [← h.image hG, sum_image (h.inj hG), ← sum_sdiff hsub] at s1 s2
  have hn : ∀ z ∈ C \ Ab C pl, (#(Ab C pl \ pl z) : ℤ) = 8 := fun z hz => by
    have hz := mem_sdiff.1 hz
    have := h.nonabsolute hG hz.1 (by by_contra hh; exact hz.2 (mem_Ab.2 ⟨hz.1, hh⟩))
    exact_mod_cast this
  have hc : (#(C \ Ab C pl) : ℤ) = 400 - #(Ab C pl) := by
    rw [card_sdiff_of_subset hsub, h.sp.card]; omega
  rw [sum_congr rfl hn, sum_congr (s₁ := Ab C pl) rfl fun z hz => h.absolute hG hz, sum_const,
    nsmul_eq_mul, hc, sum_add_distrib, ← mul_sum, sum_const, nsmul_eq_mul] at s1
  rw [sum_congr rfl fun z hz => by rw [hn z hz],
    sum_congr (s₁ := Ab C pl) rfl fun z hz => by rw [h.absolute hG hz], sum_const,
    nsmul_eq_mul, hc] at s2
  have s3 : ∑ z ∈ Ab C pl, dg G (Fx C τ) z = 8 * #(Fx C τ) := by
    rw [sum_dg_comm, sum_congr rfl fun l hl => h.fixed_eight hG hl, sum_const, nsmul_eq_mul, mul_comm]
  have s4 := sq_sum_le_card_mul_sum_sq (s := Ab C pl) (f := fun z => dg G (Fx C τ) z)
  have s5 : ∑ z ∈ Ab C pl, (1 + 7 * dg G (Fx C τ) z) ^ 2 =
      #(Ab C pl) + 14 * ∑ z ∈ Ab C pl, dg G (Fx C τ) z + 49 * ∑ z ∈ Ab C pl, dg G (Fx C τ) z ^ 2 := by
    rw [mul_sum, mul_sum, card_eq_sum_ones, Nat.cast_sum, ← sum_add_distrib, ← sum_add_distrib]
    exact sum_congr rfl fun z _ => by push_cast; ring
  rw [s5] at s2
  rw [s3] at s1 s2 s4
  have f1 : 7 * (#(Fx C τ) : ℤ) = 8 * #(Ab C pl) - 400 := by linarith
  refine ⟨f1, ?_⟩
  by_contra hno
  push Not at hno
  have a1 : (65 : ℤ) ≤ #(Ab C pl) := by exact_mod_cast hno.1
  have a2 : (#(Ab C pl) : ℤ) ≤ 399 := by have := lt_of_le_of_ne hle hno.2; omega
  generalize (#(Ab C pl) : ℤ) = a at *
  generalize (#(Fx C τ) : ℤ) = f at *
  generalize ∑ z ∈ Ab C pl, dg G (Fx C τ) z ^ 2 = q at *
  have q1 : 49 * q = 8 * a ^ 2 - 16 * a - 19200 := by linarith
  have q2 : 64 * (7 * f) ^ 2 ≤ a * (49 * q) := by nlinarith
  rw [q1, f1] at q2
  have q3 : 8 * ((a - 50) * ((a - 64) * (400 - a))) ≤ 0 := by nlinarith
  have q4 : 0 < (a - 50) * ((a - 64) * (400 - a)) :=
    mul_pos (by linarith) (mul_pos (by linarith) (by linarith))
  linarith

omit h in
theorem deg_out (h : Space G C Ds) {l : V} (hl : l ∉ C) : dg G Cᶜ l = 49 := by
  have h1 := eight hG h.ind h.card hl
  have h2 := dg_union (G := G) (disjoint_compl_right (a := C)) l
  have h3 : dg G (C ∪ Cᶜ) l = 57 := by
    rw [union_compl, dg, inter_univ, G.card_neighborFinset_eq_degree, hG.regular.degree_eq]; rfl
  linarith

/-- The lines that meet their image in one point. -/
def Rr (G : SimpleGraph V) [DecidableRel G.Adj] (C : Finset V) (τ : V → V) : Finset V :=
  {l ∈ Cᶜ | τ l ≠ l ∧ ∃ c ∈ C, G.Adj l c ∧ G.Adj (τ l) c}

theorem count_R : 8 * #(Fx C τ) + #(Rr G C τ) ≤ 8 * #(Ab C pl) := by
  let Q : V → V → Prop := fun l c => G.Adj l c ∧ G.Adj (τ l) c
  have h1 : ∑ c ∈ Ab C pl, #{l ∈ Cᶜ | Q l c} = 8 * #(Ab C pl) := by
    rw [sum_const_nat (m := 8), mul_comm]
    intro c hc
    have hc := mem_Ab.1 hc
    have := (h.isPlane hG hc.1).lines c (mem_sdiff.2 hc)
    unfold dg at this
    have e : ({l ∈ Cᶜ | Q l c} : Finset V) = G.neighborFinset c ∩ (pl c \ C) := by
      ext l
      simp only [mem_filter, mem_compl, mem_inter, mem_sdiff, SimpleGraph.mem_neighborFinset, Q]
      constructor
      · rintro ⟨a, b, d⟩; exact ⟨b.symm, (h.star' hc.1 a).1 d, a⟩
      · rintro ⟨b, d, a⟩; exact ⟨a, b.symm, (h.star' hc.1 a).2 d⟩
    rw [e]; exact_mod_cast this
  have h2 : ∑ c ∈ Ab C pl, #{l ∈ Cᶜ | Q l c} = ∑ l ∈ Cᶜ, #{c ∈ Ab C pl | Q l c} := by
    simp only [card_filter]; exact sum_comm
  have hd : Disjoint (Fx C τ) (Rr G C τ) := disjoint_left.2 fun l a b =>
    (mem_filter.1 b).2.1 (mem_filter.1 a).2
  have h3 : ∑ l ∈ Fx C τ ∪ Rr G C τ, #{c ∈ Ab C pl | Q l c} ≤ ∑ l ∈ Cᶜ, #{c ∈ Ab C pl | Q l c} :=
    sum_le_sum_of_subset (union_subset (filter_subset _ _) (filter_subset _ _))
  rw [sum_union hd] at h3
  have h4 : ∑ l ∈ Fx C τ, #{c ∈ Ab C pl | Q l c} = #(Fx C τ) * 8 := sum_const_nat fun l hl => by
    have := h.fixed_eight hG hl
    unfold dg at this
    rw [← Nat.cast_inj (R := ℤ), Nat.cast_ofNat, ← this]
    congr 2; ext c
    simp only [mem_filter, mem_inter, SimpleGraph.mem_neighborFinset, Q, (mem_Fx.1 hl).2]; tauto
  have h5 : ∑ l ∈ Rr G C τ, 1 ≤ ∑ l ∈ Rr G C τ, #{c ∈ Ab C pl | Q l c} := sum_le_sum fun l hl => by
    have hl := mem_filter.1 hl
    obtain ⟨-, c, hc, a, b⟩ := hl.2
    exact card_pos.2 ⟨c, mem_filter.2 ⟨h.abs_of hc (mem_compl.1 hl.1) a b, a, b⟩⟩
  rw [sum_const, smul_eq_mul, mul_one] at h5
  omega

/-- At most 64 absolute points: too few lines are left for the edges. -/
theorem small (ha : #(Ab C pl) ≤ 64) : False := by
  have hf := (h.counts hG).1
  have hR := h.count_R hG
  let B : Finset V := {l ∈ Cᶜ | ∃ m ∈ Fx C τ, G.Adj m l}
  let Gd : Finset V := {l ∈ Cᶜ | G.Adj l (τ l)}
  have hB : #B ≤ 49 * #(Fx C τ) := by
    have : B ⊆ (Fx C τ).biUnion fun m => G.neighborFinset m ∩ Cᶜ := fun l hl => by
      obtain ⟨h1, m, hm, h2⟩ := mem_filter.1 hl
      exact mem_biUnion.2 ⟨m, hm, mem_inter.2 ⟨by simpa using h2, h1⟩⟩
    refine (card_le_card this).trans (card_biUnion_le.trans ?_)
    rw [sum_const_nat (m := 49) fun m hm => ?_, mul_comm]
    have := deg_out hG h.sp (mem_Fx.1 hm).1
    unfold dg at this; exact_mod_cast this
  have cover : ∀ l ∉ C, l ∈ Fx C τ ∨ l ∈ Gd ∨ l ∈ Rr G C τ ∪ B := fun l hl => by
    by_cases h1 : τ l = l
    · exact Or.inl (mem_Fx.2 ⟨hl, h1⟩)
    by_cases h2 : G.Adj l (τ l)
    · exact Or.inr (Or.inl (mem_filter.2 ⟨mem_compl.2 hl, h2⟩))
    refine Or.inr (Or.inr (mem_union.2 ?_))
    obtain ⟨m, m1, m2⟩ := common hG (Ne.symm h1) h2
    by_cases hm : m ∈ C
    · exact Or.inl (mem_filter.2 ⟨mem_compl.2 hl, h1, m, hm, m1.symm, m2.symm⟩)
    · have m3 := (h.adj m hm l hl).2 m1
      have m4 := (h.adj m hm _ (h.out l hl)).2 m2
      rw [h.tt] at m4
      exact Or.inr (mem_filter.2 ⟨mem_compl.2 hl, m,
        mem_Fx.2 ⟨hm, uc hG (Ne.symm h1) m4 m3 m1 m2⟩, m1⟩)
  have hY : #Cᶜ = 2850 := by rw [card_compl, hG.card, h.sp.card]
  have h1 : 2850 ≤ #(Fx C τ) + (#Gd + (#(Rr G C τ) + #B)) := by
    rw [← hY]
    refine (card_le_card fun l hl => ?_ : _ ≤ #(Fx C τ ∪ (Gd ∪ (Rr G C τ ∪ B)))).trans ?_
    · rw [mem_union, mem_union]; exact cover l (mem_compl.1 hl)
    · exact (card_union_le _ _).trans (Nat.add_le_add_left ((card_union_le _ _).trans
        (Nat.add_le_add_left (card_union_le _ _) _)) _)
  have h2 : ∑ l ∈ Gd, (48 : ℤ) ≤ ∑ l ∈ Gd, dg G (Rr G C τ ∪ B) l := sum_le_sum fun l hl => by
    obtain ⟨hl, hlt⟩ := mem_filter.1 hl
    have hl := mem_compl.1 hl
    have e : (G.neighborFinset l ∩ Cᶜ).erase (τ l) ⊆ G.neighborFinset l ∩ (Rr G C τ ∪ B) := fun m hm => by
      simp only [mem_erase, mem_inter, SimpleGraph.mem_neighborFinset, mem_compl] at hm
      obtain ⟨hmt, hlm, hmC⟩ := hm
      refine mem_inter.2 ⟨by simpa using hlm, ?_⟩
      rcases cover m hmC with c | c | c
      · exfalso
        have := (h.adj l hl m hmC).2 hlm
        rw [(mem_Fx.1 c).2] at this
        exact no_triangle hG hlt hlm.symm this.symm
      · exfalso
        have c := (mem_filter.1 c).2
        have hne : l ≠ τ m := fun e => hmt (by rw [e, h.tt])
        exact hmt (uc hG hne hlm.symm c hlt.symm ((h.adj l hl m hmC).2 hlm))
      · exact c
    have h3 := card_le_card e
    have h4 := deg_out hG h.sp hl
    rw [card_erase_of_mem (mem_inter.2 ⟨by simpa using hlt, mem_compl.2 (h.out l hl)⟩)] at h3
    unfold dg at h4 ⊢
    omega
  have h3 : ∑ m ∈ Rr G C τ ∪ B, dg G Gd m ≤ ∑ m ∈ Rr G C τ ∪ B, 49 := sum_le_sum fun m hm => by
    have hm : m ∉ C := by
      rcases mem_union.1 hm with c | c <;> exact mem_compl.1 (mem_filter.1 c).1
    rw [← deg_out hG h.sp hm]
    unfold dg
    exact_mod_cast card_le_card (inter_subset_inter_left (filter_subset _ _))
  rw [sum_dg_comm, sum_const, nsmul_eq_mul] at h2
  rw [sum_const, nsmul_eq_mul] at h3
  have h4 := card_union_le (Rr G C τ) B
  omega

/-- All points absolute: the fixed lines carry an impossible graph. -/
theorem large (ha : #(Ab C pl) = 400) : False := by
  have hf := (h.counts hG).1
  have hF : #(Fx C τ) = 400 := by omega
  have hAC : Ab C pl = C := eq_of_subset_of_card_le (filter_subset _ _) (by rw [ha, h.sp.card])
  set F := Fx C τ with hFd
  have mF : ∀ {l}, l ∈ F ↔ l ∉ C ∧ τ l = l := mem_Fx
  -- each point is on eight fixed lines
  have pt : ∀ z ∈ C, dg G F z = 8 := by
    have s3 : ∑ z ∈ C, dg G F z = ∑ z ∈ C, 8 := by
      rw [sum_dg_comm, sum_congr (s₁ := F) rfl fun l hl => eight hG h.sp.ind h.sp.card (mF.1 hl).1,
        sum_const, sum_const, hF, h.sp.card]
    refine (sum_eq_sum_iff_of_le fun z hz => ?_).1 s3
    rw [← (h.isPlane hG hz).lines z (mem_sdiff.2 ⟨hz, (mem_Ab.1 (hAC.symm ▸ hz)).2⟩)]
    unfold dg
    refine Int.ofNat_le.2 (card_le_card fun l hl => ?_)
    have hl := mem_inter.1 hl
    have hl2 := mF.1 hl.2
    rw [SimpleGraph.mem_neighborFinset] at hl
    exact mem_inter.2 ⟨by simpa using hl.1, mem_sdiff.2
      ⟨(h.star' hz hl2.1).1 (hl2.2.symm ▸ hl.1.symm), hl2.1⟩⟩
  -- the sum rule
  have rule : ∀ x ∈ F, ∑ m ∈ G.neighborFinset x ∩ F, dg G F m = 343 := fun x hx => by
    have hx' := mF.1 hx
    have s := sum_nbr_card hG F x
    have hCF : Disjoint C F := disjoint_left.2 fun a b c => (mF.1 c).1 b
    have e : G.neighborFinset x = (G.neighborFinset x ∩ C) ∪ ((G.neighborFinset x ∩ F) ∪
        (G.neighborFinset x ∩ (C ∪ F)ᶜ)) := by ext; simp; tauto
    have hc : (#(G.neighborFinset x) : ℤ) = 57 := by
      rw [G.card_neighborFinset_eq_degree, hG.regular.degree_eq]; rfl
    have d1 : Disjoint (G.neighborFinset x ∩ C) ((G.neighborFinset x ∩ F) ∪
        (G.neighborFinset x ∩ (C ∪ F)ᶜ)) := disjoint_left.2 fun a b c => by
      have := (mF (l := a)).1; simp at b c; tauto
    have d2 : Disjoint (G.neighborFinset x ∩ F) (G.neighborFinset x ∩ (C ∪ F)ᶜ) :=
      disjoint_left.2 fun a b c => by simp at b c; tauto
    rw [e, card_union_of_disjoint d1, card_union_of_disjoint d2] at hc
    rw [e, sum_union d1, sum_union d2] at s
    have c8 := eight hG h.sp.ind h.sp.card hx'.1
    have t1 : ∑ y ∈ G.neighborFinset x ∩ C, dg G F y = 64 := by
      rw [sum_congr rfl fun y hy => pt y (mem_inter.1 hy).2, sum_const, nsmul_eq_mul]
      unfold dg at c8; rw [c8]; norm_num
    have t2 : ∑ y ∈ G.neighborFinset x ∩ (C ∪ F)ᶜ, dg G F y = #(G.neighborFinset x ∩ (C ∪ F)ᶜ) := by
      rw [sum_congr (g := fun _ => 1) rfl fun y hy => ?_]
      · simp
      simp only [mem_inter, SimpleGraph.mem_neighborFinset, mem_compl, mem_union, not_or] at hy
      rw [dg, Nat.cast_eq_one, card_eq_one]
      refine ⟨x, ?_⟩
      ext w
      simp only [mem_inter, SimpleGraph.mem_neighborFinset, mem_singleton]
      refine ⟨fun hw => ?_, fun e => e ▸ ⟨hy.1.symm, hx⟩⟩
      by_contra hwx
      have hw' := mF.1 hw.2
      have a1 := (h.adj y hy.2.1 w hw'.1).2 hw.1
      have a2 := (h.adj y hy.2.1 x hx'.1).2 hy.1.symm
      rw [hw'.2] at a1; rw [hx'.2] at a2
      exact hy.2.2 (mF.2 ⟨hy.2.1, uc hG hwx a1 a2 hw.1 hy.1.symm⟩)
    rw [t1, t2, hF, ite_eq_left hx] at s
    unfold dg at c8 s ⊢
    push_cast at hc s
    linarith
  have le49 : ∀ x ∈ F, dg G F x ≤ 49 := fun x hx => by
    rw [← deg_out hG h.sp (mF.1 hx).1]
    unfold dg
    exact_mod_cast card_le_card (inter_subset_inter_left fun a b => mem_compl.2 (mF.1 b).1)
  have hne : F.Nonempty := card_pos.1 (by rw [hF]; norm_num)
  obtain ⟨p, hp, hpm⟩ := exists_max_image F (fun x => dg G F x) hne
  obtain ⟨q, hq, hqm⟩ := exists_min_image F (fun x => dg G F x) hne
  have b1 : dg G F p * dg G F q ≤ 343 := by
    rw [← rule p hp, dg, ← nsmul_eq_mul, ← sum_const]
    exact sum_le_sum fun m hm => hqm m (mem_inter.1 hm).2
  have b2 : 343 ≤ dg G F q * dg G F p := by
    have e : dg G F q * dg G F p = ∑ m ∈ G.neighborFinset q ∩ F, dg G F p := by
      rw [sum_const, nsmul_eq_mul]; rfl
    rw [← rule q hq, e]
    exact sum_le_sum fun m hm => hpm m (mem_inter.1 hm).2
  have b3 := le49 p hp
  have b4 := hpm q hq
  have b5 := dg_nonneg (G := G) F q
  have b6 := dg_nonneg (G := G) F p
  have b7 : dg G F p = 49 ∧ dg G F q = 7 := by
    have e : dg G F p * dg G F q = 343 := by linarith
    generalize dg G F p = a at *
    generalize dg G F q = b at *
    have : b ≤ 49 := by linarith
    interval_cases a <;> omega
  rw [b7.1] at hpm
  rw [b7.2] at hqm
  let M : Finset V := {x ∈ F | dg G F x = 49}
  let N : Finset V := {x ∈ F | dg G F x = 7}
  have hMN : ∀ x ∈ F, dg G F x = 49 → ∀ m ∈ G.neighborFinset x ∩ F, dg G F m = 7 := fun x hx h49 => by
    have := (sum_eq_sum_iff_of_le (s := G.neighborFinset x ∩ F) (f := fun _ => (7 : ℤ))
      (g := fun m => dg G F m) fun m hm => hqm m (mem_inter.1 hm).2).1 (by
        rw [rule x hx, sum_const, nsmul_eq_mul]; unfold dg at h49; rw [h49]; norm_num)
    exact fun m hm => (this m hm).symm
  have hNM : ∀ x ∈ F, dg G F x = 7 → ∀ m ∈ G.neighborFinset x ∩ F, dg G F m = 49 := fun x hx h7 =>
    (sum_eq_sum_iff_of_le (s := G.neighborFinset x ∩ F) (g := fun _ => (49 : ℤ))
      (f := fun m => dg G F m) fun m hm => hpm m (mem_inter.1 hm).2).1 (by
        rw [rule x hx, sum_const, nsmul_eq_mul]; unfold dg at h7; rw [h7]; norm_num)
  have e1 : ∀ x ∈ M, dg G N x = 49 := fun x hx => by
    obtain ⟨hx, h49⟩ := mem_filter.1 hx
    rw [← h49]; unfold dg; congr 2; ext m
    simp only [mem_inter, N, mem_filter]
    exact ⟨fun a => ⟨a.1, a.2.1⟩, fun a => ⟨a.1, a.2, hMN x hx h49 m (mem_inter.2 a)⟩⟩
  have e2 : ∀ x ∈ N, dg G M x = 7 := fun x hx => by
    obtain ⟨hx, h7⟩ := mem_filter.1 hx
    rw [← h7]; unfold dg; congr 2; ext m
    simp only [mem_inter, M, mem_filter]
    exact ⟨fun a => ⟨a.1, a.2.1⟩, fun a => ⟨a.1, a.2, hNM x hx h7 m (mem_inter.2 a)⟩⟩
  have c1 := sum_dg_comm (G := G) M N
  rw [sum_congr rfl e1, sum_congr (s₁ := N) rfl e2, sum_const, sum_const, nsmul_eq_mul,
    nsmul_eq_mul] at c1
  have hpM : p ∈ M := mem_filter.2 ⟨hp, b7.1⟩
  let W := G.neighborFinset p ∩ N
  have hW : (#W : ℤ) = 49 := e1 p hpM
  have c2 := sum_dg_comm (G := G) M W
  rw [sum_congr (s₁ := W) rfl fun x hx => e2 x (mem_inter.1 hx).2, sum_const, nsmul_eq_mul, hW,
    ← add_sum_erase _ _ hpM] at c2
  have c3 : ∑ y ∈ M.erase p, dg G W y ≤ ∑ y ∈ M.erase p, 1 := sum_le_sum fun y hy => by
    have := card_le_one.2 fun a (ha : a ∈ G.neighborFinset y ∩ W) b (hb : b ∈ G.neighborFinset y ∩ W) => by
      simp only [W, mem_inter, SimpleGraph.mem_neighborFinset] at ha hb
      exact uc hG (ne_of_mem_erase hy) ha.1.symm ha.2.1.symm hb.1.symm hb.2.1.symm
    unfold dg; exact_mod_cast this
  have c4 : dg G W p ≤ 49 := by
    rw [← hW]; unfold dg; exact_mod_cast card_le_card inter_subset_right
  have c5 : #N ≤ 400 := hF ▸ card_le_card (filter_subset _ _)
  rw [sum_const, card_erase_of_mem hpM, nsmul_eq_mul, mul_one] at c3
  omega

/-- **No polarity of the 3-space preserves the graph on the lines.** -/
theorem false : False := (h.counts hG).2.elim (h.small hG) (h.large hG)

end Polarity
end SpaceSets

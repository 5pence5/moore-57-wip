import PetersenParity.Pictures
import PetersenParity.Ident
/-! # `F₂` minus an edge occurs at degree 57 (Proposition 3.2 of the paper)

The group of order 120 used in the paper is replaced by a short identity in two generators. -/
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
namespace PetersenParity
variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj] {k : ℕ}

/-- `F₂` without the edge `0-10`. -/
def F2_0A : List (Fin 12 × Fin 12) := [(0,4),(0,7),(1,5),(1,7),(1,8),(2,6),(2,8),(2,11),(3,7),(3,9),(3,11),
  (4,8),(4,9),(5,10),(5,11),(6,9),(6,10)]
/-- `F₂` without the edge `0-4`. -/
def F2_04 : List (Fin 12 × Fin 12) := [(0,7),(0,10),(1,5),(1,7),(1,8),(2,6),(2,8),(2,11),(3,7),(3,9),(3,11),
  (4,8),(4,9),(5,10),(5,11),(6,9),(6,10)]

/-- The leaf `t` of the branch `a` lies in a pentagon of leaves whose branches are `a, b, c, d, e` in order. -/
def W (G : SimpleGraph V) (r a b c d e t : V) : Prop :=
  t ≠ r ∧ G.Adj a t ∧ ∃ t1 t2 t3 t4, G.Adj b t1 ∧ G.Adj c t2 ∧ G.Adj d t3 ∧ G.Adj e t4 ∧
    G.Adj t t1 ∧ G.Adj t1 t2 ∧ G.Adj t2 t3 ∧ G.Adj t3 t4 ∧ G.Adj t4 t

/-- Five different neighbours of `r`. -/
structure Hubs (G : SimpleGraph V) (r a b c d e : V) : Prop where
  ra : G.Adj r a
  rb : G.Adj r b
  rc : G.Adj r c
  rd : G.Adj r d
  re : G.Adj r e
  nd : [a, b, c, d, e].Nodup

theorem W.rev {r a b c d e t : V} (h : W G r a b c d e t) : W G r a e d c b t := by
  obtain ⟨h0, h1, t1, t2, t3, t4, b1, c2, d3, e4, x1, x2, x3, x4, x5⟩ := h
  exact ⟨h0, h1, t4, t3, t2, t1, e4, d3, c2, b1, x5.symm, x4.symm, x3.symm, x2.symm, x1.symm⟩

theorem Hubs.rot {r a b c d e : V} (h : Hubs G r a b c d e) : Hubs G r a c d b e := by
  obtain ⟨h1, h2, h3, h4, h5, nd⟩ := h
  exact ⟨h1, h3, h4, h2, h5, by simp at nd ⊢; tauto⟩

theorem Hubs.rev {r a b c d e : V} (h : Hubs G r a b c d e) : Hubs G r a e d c b := by
  obtain ⟨h1, h2, h3, h4, h5, nd⟩ := h
  exact ⟨h1, h5, h4, h3, h2, by simp at nd ⊢; grind⟩

theorem Hubs.shift {r a b c d e : V} (h : Hubs G r a b c d e) : Hubs G r b c d e a := by
  obtain ⟨h1, h2, h3, h4, h5, nd⟩ := h
  exact ⟨h2, h3, h4, h5, h1, by simp at nd ⊢; grind⟩

namespace Moore
variable (hG : Moore G k)
include hG

theorem leaf_shift {r a b t t1 : V} (ra : G.Adj r a) (h1 : G.Adj a t) (x : G.Adj t t1) : t1 ≠ r := by
  rintro rfl; exact hG.tri h1 x ra

theorem W_shift {r a b c d e t : V} (H : Hubs G r a b c d e) (h : W G r a b c d e t) :
    ∃ t1, G.Adj b t1 ∧ G.Adj t t1 ∧ W G r b c d e a t1 := by
  obtain ⟨h0, h1, t1, t2, t3, t4, b1, c2, d3, e4, x1, x2, x3, x4, x5⟩ := h
  exact ⟨t1, b1, x1, hG.leaf_shift (b := b) H.ra h1 x1, b1, t2, t3, t4, t, c2, d3, e4, h1, x2, x3, x4, x5, x1⟩

/-- Rotating three consecutive branches of a pentagon of leaves gives another one on the same edge. -/
theorem W_rot (hF : ¬ Occurs G F2_0A) (hF' : ¬ Occurs G F2_04) {r a b c d e t : V}
    (H : Hubs G r a b c d e) (h : W G r a b c d e t) : W G r a c d b e t := by
  obtain ⟨h0, h1, x1, y1, z1, s, b1, c2, d3, e4, tx, xy, yz, zs, st⟩ := h
  obtain ⟨ra, rX, rY, rZ, re, nd⟩ := H
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, not_or, or_false, List.nodup_nil,
    and_true, not_false_eq_true] at nd
  obtain ⟨⟨n1, n2, n3, n4⟩, ⟨n5, n6, n7⟩, ⟨n8, n9⟩, n10⟩ := nd
  rename' b => X, c => Y, d => Z
  have S : ∀ {a b}, G.Adj a b → G.Adj b a := fun h => h.symm
  have I : ∀ {a b}, G.Adj a b → a ≠ b := fun h => h.ne
  have T : ∀ {x y z}, G.Adj x y → G.Adj y z → G.Adj z x → False := hG.tri
  have U : ∀ {p q w w'}, p ≠ q → G.Adj w p → G.Adj w q → G.Adj w' p → G.Adj w' q → w = w' := hG.uniq
  have i1 : t ≠ Y := by grind
  have i2 : ¬ G.Adj t Y := fun h => n2 (U h0 h1 ra.symm.symm.symm h.symm rY.symm)
  obtain ⟨y2, p1, p2⟩ := hG.ex i1 i2
  have i3 : y2 ≠ r := by grind
  have i4 : y2 ≠ Z := by grind
  have i5 : ¬ G.Adj y2 Z := fun h => n8 (U i3 p2.symm rY.symm h.symm rZ.symm)
  obtain ⟨z2, p3, p4⟩ := hG.ex i4 i5
  have i6 : z2 ≠ r := by grind
  have i7 : z2 ≠ X := by grind
  have i8 : ¬ G.Adj z2 X := fun h => n6 (U i6 h.symm rX.symm p4.symm rZ.symm)
  obtain ⟨x2, p5, p6⟩ := hG.ex i7 i8
  by_cases hs : G.Adj x2 s
  · exact ⟨h0, h1, y2, z2, x2, s, p2.symm, p4.symm, p6.symm, e4, p1.symm, p3.symm, p5.symm, hs, st⟩
  · exfalso
    have d0_1 : x2 ≠ Z := by first | assumption | grind
    have d0_2 : x2 ≠ y1 := by first | assumption | grind
    have d0_3 : x2 ≠ y2 := by first | assumption | grind
    have d0_4 : x2 ≠ s := by first | assumption | grind
    have d0_5 : x2 ≠ r := by first | assumption | grind
    have d0_6 : x2 ≠ x1 := by
      rintro rfl
      have : x2 = y2 := U (show t ≠ z2 by grind) tx.symm p5 p1 p3.symm
      subst this; exact n5 (U i3 p6.symm rX.symm p2.symm rY.symm)
    have d0_7 : x2 ≠ z2 := by first | assumption | grind
    have d0_8 : x2 ≠ z1 := by first | assumption | grind
    have d0_9 : x2 ≠ t := by first | assumption | grind
    have d0_10 : x2 ≠ X := by first | assumption | grind
    have d0_11 : x2 ≠ Y := by first | assumption | grind
    have d1_2 : Z ≠ y1 := by first | assumption | grind
    have d1_3 : Z ≠ y2 := by first | assumption | grind
    have d1_4 : Z ≠ s := by first | assumption | grind
    have d1_5 : Z ≠ r := by first | assumption | grind
    have d1_6 : Z ≠ x1 := by first | assumption | grind
    have d1_7 : Z ≠ z2 := by first | assumption | grind
    have d1_8 : Z ≠ z1 := by first | assumption | grind
    have d1_9 : Z ≠ t := by first | assumption | grind
    have d1_10 : Z ≠ X := by first | assumption | grind
    have d1_11 : Z ≠ Y := by first | assumption | grind
    have d2_3 : y1 ≠ y2 := by first | assumption | grind
    have d2_4 : y1 ≠ s := by first | assumption | grind
    have d2_5 : y1 ≠ r := by first | assumption | grind
    have d2_6 : y1 ≠ x1 := by first | assumption | grind
    have d2_7 : y1 ≠ z2 := by first | assumption | grind
    have d2_8 : y1 ≠ z1 := by first | assumption | grind
    have d2_9 : y1 ≠ t := by first | assumption | grind
    have d2_10 : y1 ≠ X := by first | assumption | grind
    have d2_11 : y1 ≠ Y := by first | assumption | grind
    have d3_4 : y2 ≠ s := by first | assumption | grind
    have d3_5 : y2 ≠ r := by first | assumption | grind
    have d3_6 : y2 ≠ x1 := by first | assumption | grind
    have d3_7 : y2 ≠ z2 := by first | assumption | grind
    have d3_8 : y2 ≠ z1 := by first | assumption | grind
    have d3_9 : y2 ≠ t := by first | assumption | grind
    have d3_10 : y2 ≠ X := by first | assumption | grind
    have d3_11 : y2 ≠ Y := by first | assumption | grind
    have d4_5 : s ≠ r := by first | assumption | grind
    have d4_6 : s ≠ x1 := by first | assumption | grind
    have d4_7 : s ≠ z2 := by first | assumption | grind
    have d4_8 : s ≠ z1 := by first | assumption | grind
    have d4_9 : s ≠ t := by first | assumption | grind
    have d4_10 : s ≠ X := by first | assumption | grind
    have d4_11 : s ≠ Y := by first | assumption | grind
    have d5_6 : r ≠ x1 := by first | assumption | grind
    have d5_7 : r ≠ z2 := by first | assumption | grind
    have d5_8 : r ≠ z1 := by first | assumption | grind
    have d5_9 : r ≠ t := by first | assumption | grind
    have d5_10 : r ≠ X := by first | assumption | grind
    have d5_11 : r ≠ Y := by first | assumption | grind
    have d6_7 : x1 ≠ z2 := by first | assumption | grind
    have d6_8 : x1 ≠ z1 := by first | assumption | grind
    have d6_9 : x1 ≠ t := by first | assumption | grind
    have d6_10 : x1 ≠ X := by first | assumption | grind
    have d6_11 : x1 ≠ Y := by first | assumption | grind
    have d7_8 : z2 ≠ z1 := by
      rintro rfl
      have : y1 = y2 := U (show z2 ≠ Y by grind) yz c2.symm p3.symm p2
      subst this; exact T tx xy p1
    have d7_9 : z2 ≠ t := by first | assumption | grind
    have d7_10 : z2 ≠ X := by first | assumption | grind
    have d7_11 : z2 ≠ Y := by first | assumption | grind
    have d8_9 : z1 ≠ t := by first | assumption | grind
    have d8_10 : z1 ≠ X := by first | assumption | grind
    have d8_11 : z1 ≠ Y := by first | assumption | grind
    have d9_10 : t ≠ X := by first | assumption | grind
    have d9_11 : t ≠ Y := by first | assumption | grind
    have d10_11 : X ≠ Y := by first | assumption | grind
    have nd : [x2, Z, y1, y2, s, r, x1, z2, z1, t, X, Y].Nodup := by
      simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, not_or, or_false, List.nodup_nil,
        and_true, not_false_eq_true]
      refine ⟨⟨d0_1, d0_2, d0_3, d0_4, d0_5, d0_6, d0_7, d0_8, d0_9, d0_10, d0_11⟩, ⟨d1_2, d1_3, d1_4, d1_5, d1_6, d1_7, d1_8, d1_9, d1_10, d1_11⟩, ⟨d2_3, d2_4, d2_5, d2_6, d2_7, d2_8, d2_9, d2_10, d2_11⟩, ⟨d3_4, d3_5, d3_6, d3_7, d3_8, d3_9, d3_10, d3_11⟩, ⟨d4_5, d4_6, d4_7, d4_8, d4_9, d4_10, d4_11⟩, ⟨d5_6, d5_7, d5_8, d5_9, d5_10, d5_11⟩, ⟨d6_7, d6_8, d6_9, d6_10, d6_11⟩, ⟨d7_8, d7_9, d7_10, d7_11⟩, ⟨d8_9, d8_10, d8_11⟩, ⟨d9_10, d9_11⟩, d10_11⟩
    refine hF' (hG.occurs (X := [(0,4)]) (by decide +kernel) ![x2, Z, y1, y2, s, r, x1, z2, z1, t, X, Y] ?_ ?_ ?_)
    · simp only [F2_04, List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true]
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp <;>
        first | assumption | (apply SimpleGraph.Adj.symm; assumption)
    · exact List.nodup_ofFn.1 (by simpa [List.ofFn_succ] using nd)
    · simpa using hs

/-- Following the matchings `b`, `c` and back to `a`. -/
noncomputable def F (a b c t : V) : V := hG.cn (hG.cn (hG.cn t b) c) a

theorem cn_leaf {r a b t t1 : V} (ra : G.Adj r a) (rb : G.Adj r b) (ab : a ≠ b) (h0 : t ≠ r) (h1 : G.Adj a t)
    (b1 : G.Adj b t1) (x : G.Adj t t1) : hG.cn t b = t1 :=
  hG.cn_eq (by rintro rfl; exact hG.tri ra h1 rb.symm) x.symm b1.symm

theorem F_eq {r a b c d e t t1 t2 s : V} (H : Hubs G r a b c d e) (h0 : t ≠ r) (h1 : G.Adj a t)
    (b1 : G.Adj b t1) (c2 : G.Adj c t2) (a3 : G.Adj a s) (x1 : G.Adj t t1) (x2 : G.Adj t1 t2)
    (x3 : G.Adj t2 s) : hG.F a b c t = s := by
  have nd := H.nd
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, not_or, or_false] at nd
  have l1 := hG.leaf_shift (b := b) H.ra h1 x1
  have l2 := hG.leaf_shift (b := c) H.rb b1 x2
  rw [F, hG.cn_leaf H.ra H.rb nd.1.1 h0 h1 b1 x1, hG.cn_leaf H.rb H.rc nd.2.1.1 l1 b1 c2 x2,
    hG.cn_leaf H.rc H.ra (Ne.symm nd.1.2.1) l2 c2 a3 x3]

/-- All the even reorderings that are needed. -/
theorem W_orders (hF : ¬ Occurs G F2_0A) (hF' : ¬ Occurs G F2_04) {r a b c d e t : V}
    (H : Hubs G r a b c d e) (h : W G r a b c d e t) :
    W G r a c d b e t ∧ W G r a d b c e t ∧ W G r a d e b c t ∧ W G r a c b e d t ∧ W G r a b d e c t ∧
      W G r a b e c d t := by
  have R := fun {a b c d e t : V} => hG.W_rot hF hF' (r := r) (a := a) (b := b) (c := c) (d := d) (e := e) (t := t)
  have h1 := R H h
  have h2 := R H.rot h1
  -- reversed: e d c b
  have k0 := h.rev
  have k1 := R H.rev k0          -- d c e b
  have k2 := R H.rev.rot k1      -- c e d b
  have m1 := k1.rev              -- b e c d
  have m2 := k2.rev              -- b d e c
  have H1 := H.rev.rot.rev       -- b e c d
  have n1 := R H1 m1             -- e c b d
  have n2 := R H1.rot n1         -- c b e d
  have q := n2.rev               -- d e b c
  exact ⟨h1, h2, q, n2, m2, m1⟩

/-- One round `a, b, c, a` starting at a leaf of an even pentagon ends at such a leaf. -/
theorem F_spec (hF : ¬ Occurs G F2_0A) (hF' : ¬ Occurs G F2_04) {r a b c d e t : V}
    (H : Hubs G r a b c d e) (h : W G r a b c d e t) :
    W G r a b c d e (hG.F a b c t) ∧ hG.F a c b (hG.F a b c t) = t := by
  have O := fun {a b c d e t : V} => hG.W_orders hF hF' (r := r) (a := a) (b := b) (c := c) (d := d) (e := e) (t := t)
  obtain ⟨t1, b1, x1, w1⟩ := hG.W_shift H h
  obtain ⟨t2, c2, x2, w2⟩ := hG.W_shift H.shift w1
  -- w2 : c d e a b; rotate to c a d e b
  obtain ⟨-, w3, -⟩ := O H.shift.shift w2
  have H3 := H.shift.shift.rot.rot
  obtain ⟨s, a3, x3, w4⟩ := hG.W_shift H3 w3
  -- w4 : a d e b c
  obtain ⟨-, -, w5, -⟩ := O H3.shift w4
  have e1 := hG.F_eq H h.1 h.2.1 b1 c2 a3 x1 x2 x3
  rw [e1]
  refine ⟨w5, ?_⟩
  have H' : Hubs G r a c b e d := by
    obtain ⟨h1, h2, h3, h4, h5, nd⟩ := H
    exact ⟨h1, h3, h2, h5, h4, by simp at nd ⊢; grind⟩
  exact hG.F_eq H' w5.1 a3 c2 b1 h.2.1 x3.symm x2.symm x1.symm

/-- An even pentagon, as a relation between rounds. -/
theorem F_rel {r a b c d e t : V} (hF : ¬ Occurs G F2_0A) (hF' : ¬ Occurs G F2_04)
    (H : Hubs G r a b c d e) (h : W G r a b c d e t) :
    hG.F a d e (hG.F a c d (hG.F a b c t)) = t := by
  have hh := h
  obtain ⟨h0, h1, t1, t2, t3, t4, b1, c2, d3, e4, x1, x2, x3, x4, x5⟩ := h
  have nd := H.nd
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, not_or, or_false] at nd
  have l1 := hG.leaf_shift (b := b) H.ra h1 x1
  have l2 := hG.leaf_shift (b := c) H.rb b1 x2
  have l3 := hG.leaf_shift (b := d) H.rc c2 x3
  have ex : ∀ {p u}, G.Adj r p → p ≠ a → u ≠ r → G.Adj p u → ∃ s, G.Adj a s ∧ G.Adj u s ∧ s ≠ r := by
    intro p u rp pa ur pu
    obtain ⟨s, s1, s2⟩ := hG.ex (p := u) (q := a) (by rintro rfl; exact hG.tri rp pu H.ra.symm)
      (fun h => pa (hG.uniq ur pu rp.symm h.symm H.ra.symm))
    exact ⟨s, s2.symm, s1.symm, by rintro rfl; exact hG.tri rp pu s1.symm⟩
  obtain ⟨s, s1, s2, s3⟩ := ex H.rc (Ne.symm nd.1.2.1) l2 c2
  obtain ⟨s', s1', s2', s3'⟩ := ex H.rd (Ne.symm nd.1.2.2.1) l3 d3
  have H2 : Hubs G r a c d b e := H.rot
  have H3 : Hubs G r a d e b c := by
    obtain ⟨h1, h2, h3, h4, h5, nd⟩ := H
    exact ⟨h1, h4, h5, h2, h3, by simp at nd ⊢; grind⟩
  rw [hG.F_eq H h0 h1 b1 c2 s1 x1 x2 s2, hG.F_eq H2 s3 s1 c2 d3 s1' s2.symm x3 s2',
    hG.F_eq H3 s3' s1' d3 e4 h1 s2'.symm x4 x5]

/-- Going twice round `a, b, c, a` never returns to the start. -/
theorem F_twice (hF : ¬ Occurs G F2_0A) (hF' : ¬ Occurs G F2_04) {r a b c d e q0 : V}
    (H : Hubs G r a b c d e) (h : W G r a b c d e q0) : hG.F a b c (hG.F a b c q0) ≠ q0 := by
  intro hw
  have O := fun {a b c d e t : V} => hG.W_orders hF hF' (r := r) (a := a) (b := b) (c := c) (d := d) (e := e) (t := t)
  have hh := h
  obtain ⟨h0, h1, q3, q2, s1, p4, b1, c2, d3, e4', x1, x2, x3, x4, x5⟩ := h
  obtain ⟨q3_, y1, y2, w1⟩ := hG.W_shift H hh
  have nd := H.nd
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, not_or, or_false, List.nodup_nil,
    and_true, not_false_eq_true] at nd
  obtain ⟨⟨n1, n2, n3, n4⟩, ⟨n5, n6, n7⟩, ⟨n8, n9⟩, n10⟩ := nd
  have ra := H.ra
  have rb := H.rb
  have rc := H.rc
  have rd := H.rd
  have re := H.re
  have S : ∀ {a b}, G.Adj a b → G.Adj b a := fun h => h.symm
  have I : ∀ {a b}, G.Adj a b → a ≠ b := fun h => h.ne
  have T : ∀ {x y z}, G.Adj x y → G.Adj y z → G.Adj z x → False := hG.tri
  have U : ∀ {p q w w'}, p ≠ q → G.Adj w p → G.Adj w q → G.Adj w' p → G.Adj w' q → w = w' := hG.uniq
  have : q3_ = q3 := U (show b ≠ q0 by grind) y1.symm y2.symm b1.symm x1.symm
  subst this
  obtain ⟨q2_, y3, y4, w2⟩ := hG.W_shift H.shift w1
  have : q2_ = q2 := U (show c ≠ q3_ by grind) y3.symm y4.symm c2.symm x2.symm
  subst this
  obtain ⟨-, -, w3, -⟩ := O H.shift.shift w2
  have H3 : Hubs G r c a b d e := ⟨rc, ra, rb, rd, re, by simp; grind⟩
  obtain ⟨q0', a1, z1, w4⟩ := hG.W_shift H3 w3
  obtain ⟨q3', a2, z2, w5⟩ := hG.W_shift H3.shift w4
  obtain ⟨-, -, w6, -⟩ := O H3.shift.shift w5
  obtain ⟨-, -, t1, t2, j1, e4, v1, v2, v3, v4, u1, u2, u3, u4, u5⟩ := w3
  have : t1 = q0' := U (show a ≠ q2_ by grind) v1.symm u1.symm a1.symm z1.symm
  subst this
  have : t2 = q3' := U (show b ≠ t1 by grind) v2.symm u2.symm a2.symm z2.symm
  subst this
  obtain ⟨r0, -, q2', s0, h1', g4, o1, o2, o3, o4, l1, l2, l3, l4, l5⟩ := w6
  have f1 := hG.F_eq H h0 h1 b1 c2 a1 x1 x2 z1
  have f2 := hG.F_eq H w4.1 a1 a2 o1 o2 z2 l1 l2
  rw [f1, f2] at hw
  subst hw
  rename' q3_ => q3, q2_ => q2, t1 => q0', t2 => q3', h1' => hh1
  rename' hh1 => h1, h1 => aq0
  have hne : q0' ≠ s0 := by rintro rfl; exact T x1 x2 z1
  have h33 : q3' ≠ q3 := by rintro rfl; exact hne (U (show a ≠ q3' by grind) a1.symm z2 aq0.symm x1)
  have hna : ¬ G.Adj q3' q3 := fun h => T a2 h b1.symm
  have d0_1 : q3' ≠ h1 := by first | assumption | grind
  have d0_2 : q3' ≠ s1 := by first | assumption | grind
  have d0_3 : q3' ≠ e := by first | assumption | grind
  have d0_4 : q3' ≠ j1 := by first | assumption | grind
  have d0_5 : q3' ≠ s0 := by first | assumption | grind
  have d0_6 : q3' ≠ q2 := by first | assumption | grind
  have d0_7 : q3' ≠ g4 := by first | assumption | grind
  have d0_8 : q3' ≠ d := by first | assumption | grind
  have d0_9 : q3' ≠ e4 := by first | assumption | grind
  have d0_10 : q3' ≠ q3 := by first | assumption | grind
  have d0_11 : q3' ≠ p4 := by first | assumption | grind
  have d1_2 : h1 ≠ s1 := by first | assumption | grind
  have d1_3 : h1 ≠ e := by first | assumption | grind
  have d1_4 : h1 ≠ j1 := by first | assumption | grind
  have d1_5 : h1 ≠ s0 := by first | assumption | grind
  have d1_6 : h1 ≠ q2 := by first | assumption | grind
  have d1_7 : h1 ≠ g4 := by first | assumption | grind
  have d1_8 : h1 ≠ d := by first | assumption | grind
  have d1_9 : h1 ≠ e4 := by first | assumption | grind
  have d1_10 : h1 ≠ q3 := by first | assumption | grind
  have d1_11 : h1 ≠ p4 := by first | assumption | grind
  have d2_3 : s1 ≠ e := by first | assumption | grind
  have d2_4 : s1 ≠ j1 := by first | assumption | grind
  have d2_5 : s1 ≠ s0 := by first | assumption | grind
  have d2_6 : s1 ≠ q2 := by first | assumption | grind
  have d2_7 : s1 ≠ g4 := by first | assumption | grind
  have d2_8 : s1 ≠ d := by first | assumption | grind
  have d2_9 : s1 ≠ e4 := by first | assumption | grind
  have d2_10 : s1 ≠ q3 := by first | assumption | grind
  have d2_11 : s1 ≠ p4 := by first | assumption | grind
  have d3_4 : e ≠ j1 := by first | assumption | grind
  have d3_5 : e ≠ s0 := by first | assumption | grind
  have d3_6 : e ≠ q2 := by first | assumption | grind
  have d3_7 : e ≠ g4 := by first | assumption | grind
  have d3_8 : e ≠ d := by first | assumption | grind
  have d3_9 : e ≠ e4 := by first | assumption | grind
  have d3_10 : e ≠ q3 := by first | assumption | grind
  have d3_11 : e ≠ p4 := by first | assumption | grind
  have d4_5 : j1 ≠ s0 := by first | assumption | grind
  have d4_6 : j1 ≠ q2 := by first | assumption | grind
  have d4_7 : j1 ≠ g4 := by first | assumption | grind
  have d4_8 : j1 ≠ d := by first | assumption | grind
  have d4_9 : j1 ≠ e4 := by first | assumption | grind
  have d4_10 : j1 ≠ q3 := by first | assumption | grind
  have d4_11 : j1 ≠ p4 := by first | assumption | grind
  have d5_6 : s0 ≠ q2 := by first | assumption | grind
  have d5_7 : s0 ≠ g4 := by first | assumption | grind
  have d5_8 : s0 ≠ d := by first | assumption | grind
  have d5_9 : s0 ≠ e4 := by first | assumption | grind
  have d5_10 : s0 ≠ q3 := by first | assumption | grind
  have d5_11 : s0 ≠ p4 := by first | assumption | grind
  have d6_7 : q2 ≠ g4 := by first | assumption | grind
  have d6_8 : q2 ≠ d := by first | assumption | grind
  have d6_9 : q2 ≠ e4 := by first | assumption | grind
  have d6_10 : q2 ≠ q3 := by first | assumption | grind
  have d6_11 : q2 ≠ p4 := by first | assumption | grind
  have d7_8 : g4 ≠ d := by first | assumption | grind
  have d7_9 : g4 ≠ e4 := by first | assumption | grind
  have d7_10 : g4 ≠ q3 := by first | assumption | grind
  have d7_11 : g4 ≠ p4 := by first | assumption | grind
  have d8_9 : d ≠ e4 := by first | assumption | grind
  have d8_10 : d ≠ q3 := by first | assumption | grind
  have d8_11 : d ≠ p4 := by first | assumption | grind
  have d9_10 : e4 ≠ q3 := by first | assumption | grind
  have d9_11 : e4 ≠ p4 := by first | assumption | grind
  have d10_11 : q3 ≠ p4 := by first | assumption | grind
  have nd : [q3', h1, s1, e, j1, s0, q2, g4, d, e4, q3, p4].Nodup := by
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, not_or, or_false, List.nodup_nil,
      and_true, not_false_eq_true]
    refine ⟨⟨d0_1, d0_2, d0_3, d0_4, d0_5, d0_6, d0_7, d0_8, d0_9, d0_10, d0_11⟩, ⟨d1_2, d1_3, d1_4, d1_5, d1_6, d1_7, d1_8, d1_9, d1_10, d1_11⟩, ⟨d2_3, d2_4, d2_5, d2_6, d2_7, d2_8, d2_9, d2_10, d2_11⟩, ⟨d3_4, d3_5, d3_6, d3_7, d3_8, d3_9, d3_10, d3_11⟩, ⟨d4_5, d4_6, d4_7, d4_8, d4_9, d4_10, d4_11⟩, ⟨d5_6, d5_7, d5_8, d5_9, d5_10, d5_11⟩, ⟨d6_7, d6_8, d6_9, d6_10, d6_11⟩, ⟨d7_8, d7_9, d7_10, d7_11⟩, ⟨d8_9, d8_10, d8_11⟩, ⟨d9_10, d9_11⟩, d10_11⟩
  refine hF (hG.occurs (X := [(0,10)]) (by decide +kernel) ![q3', h1, s1, e, j1, s0, q2, g4, d, e4, q3, p4] ?_ ?_ ?_)
  · simp only [F2_0A, List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp <;>
      first | assumption | (apply SimpleGraph.Adj.symm; assumption)
  · exact List.nodup_ofFn.1 (by simpa [List.ofFn_succ] using nd)
  · simpa using hna

end Moore
end PetersenParity

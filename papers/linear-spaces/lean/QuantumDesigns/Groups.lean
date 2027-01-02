import QuantumDesigns.Basic

/-! Transversal designs, that is, sets of mutually orthogonal Latin squares. -/

open Finset

variable {A : Type*} [CStarAlgebra A]

/-- A transversal design: the points are split into groups, every block has exactly one point
in each group, two points of different groups lie on exactly one block, every point lies on two
blocks, and there are at least three groups. Two points in one group lie on no common block. -/
structure TransDesign {P L G : Type*} (I : P → L → Prop) (γ : P → G) : Prop where
  ne : Nonempty G
  lin : Linear I
  meet : ∀ B j, ∃ p, γ p = j ∧ I p B
  one : ∀ B p q, I p B → I q B → γ p = γ q → p = q
  join : ∀ p q, γ p ≠ γ q → ∃ B, I p B ∧ I q B
  two : ∀ p, ∃ B C, B ≠ C ∧ I p B ∧ I p C
  three : ∀ i : G, ∃ j k, j ≠ i ∧ k ≠ i ∧ j ≠ k

namespace QSys

variable {P L P' L' : Type*} [Fintype P] [Fintype L] [Fintype P'] [Fintype L']
  {I : P → L → Prop} {I' : P' → L' → Prop} (Q : QSys I I' A)

def symm : QSys I' I A where
  pt := ⟨fun x p => Q.pt.u p x, fun _ _ => Q.pt.star_u _ _, fun _ _ => Q.pt.idem _ _,
    Q.pt.col, Q.pt.row⟩
  bl := ⟨fun x p => Q.bl.u p x, fun _ _ => Q.bl.star_u _ _, fun _ _ => Q.bl.idem _ _,
    Q.bl.col, Q.bl.row⟩
  compat := fun _ _ _ _ h => Q.compat _ _ _ _ (fun e => h e.symm)

variable {G G' : Type*} [Fintype G'] [DecidableEq G'] {γ : P → G} {γ' : P' → G'}

theorem group_zero (T : TransDesign I γ) (T' : TransDesign I' γ') {a b x y} (h : ¬ (γ a = γ b ↔ γ' x = γ' y)) :
    Q.pt.u a x * Q.pt.u b y = 0 := by
  by_cases h1 : γ a = γ b
  · have h2 : γ' x ≠ γ' y := fun e => h ⟨fun _ => e, fun _ => h1⟩
    obtain ⟨C, hx, hy⟩ := T'.join x y h2
    by_cases hab : a = b
    · subst hab; exact Q.pt.row_orth a (fun e => h2 (by rw [e]))
    exact Q.symm.no_block hx hy (fun B hB => hab (T.one B a b hB.1 hB.2 h1))
  · have h2 : γ' x = γ' y := by by_contra e; exact h ⟨fun a => absurd a h1, fun a => absurd a e⟩
    obtain ⟨B, ha, hb⟩ := T.join a b h1
    by_cases hxy : x = y
    · subst hxy; exact Q.pt.col_orth x (fun e => h1 (by rw [e]))
    exact Q.no_block ha hb (fun C hC => hxy (T'.one C x y hC.1 hC.2 h2))

/-- The entry for the group of `a` and the group `j`. -/
def gr (γ' : P' → G') (a : P) (j : G') : A := ∑ y with γ' y = j, Q.pt.u a y

theorem gr_mul_pt {a : P} {j : G'} {y : P'} :
    Q.gr γ' a j * Q.pt.u a y = if γ' y = j then Q.pt.u a y else 0 := by
  classical
  rw [gr, Finset.sum_mul]
  split_ifs with h
  · rw [Finset.sum_eq_single y, Q.pt.idem]
    · intro z _ hz; exact Q.pt.row_orth a hz
    · intro hn; exact absurd (by simpa using h) hn
  · apply Finset.sum_eq_zero
    intro z hz
    exact Q.pt.row_orth a (fun e => h (by rw [← e]; simpa using hz))

theorem pt_mul_gr {a : P} {j : G'} {y : P'} :
    Q.pt.u a y * Q.gr γ' a j = if γ' y = j then Q.pt.u a y else 0 := by
  classical
  rw [gr, Finset.mul_sum]
  split_ifs with h
  · rw [Finset.sum_eq_single y, Q.pt.idem]
    · intro z _ hz; exact Q.pt.row_orth a hz.symm
    · intro hn; exact absurd (by simpa using h) hn
  · apply Finset.sum_eq_zero
    intro z hz
    exact Q.pt.row_orth a (fun e => h (by rw [e]; simpa using hz))

theorem gr_sum (a : P) : ∑ j, Q.gr γ' a j = 1 := by
  rw [← Q.pt.row a]
  exact Finset.sum_fiberwise _ _ _

theorem gr_mul_zero (T : TransDesign I γ) (T' : TransDesign I' γ') {a b : P} (h : γ a = γ b) {j k : G'}
    (hjk : j ≠ k) : Q.gr γ' a j * Q.gr γ' b k = 0 := by
  rw [gr, gr, Finset.sum_mul]
  apply Finset.sum_eq_zero
  intro y hy
  rw [Finset.mul_sum]
  apply Finset.sum_eq_zero
  intro z hz
  have hy : γ' y = j := by simpa using hy
  have hz : γ' z = k := by simpa using hz
  exact Q.group_zero T T' (by simp [h, hy, hz, hjk])

/-- The group entry depends only on the group. -/
theorem gr_eq (T : TransDesign I γ) (T' : TransDesign I' γ') {a b : P} (h : γ a = γ b) (j : G') :
    Q.gr γ' a j = Q.gr γ' b j := by
  calc Q.gr γ' a j = Q.gr γ' a j * ∑ k, Q.gr γ' b k := by rw [gr_sum, mul_one]
    _ = Q.gr γ' a j * Q.gr γ' b j := by
      rw [Finset.mul_sum, Finset.sum_eq_single j]
      · intro k _ hk; exact Q.gr_mul_zero T T' h hk.symm
      · simp
    _ = (∑ k, Q.gr γ' a k) * Q.gr γ' b j := by
      rw [Finset.sum_mul, Finset.sum_eq_single j]
      · intro k _ hk; exact Q.gr_mul_zero T T' h hk
      · simp
    _ = _ := by rw [gr_sum, one_mul]

/-- Under a block entry a group entry is a point entry. -/
theorem gr_bl (T' : TransDesign I' γ') {a x B C} (ha : I a B) (hx : I' x C) :
    Q.gr γ' a (γ' x) * Q.bl.u B C = Q.pt.u a x * Q.bl.u B C := by
  classical
  rw [gr, Finset.sum_mul, Finset.sum_eq_single x]
  · intro y hy hyx
    have : ¬ I' y C := fun h => hyx (T'.one C y x h hx (by simpa using hy))
    exact Q.compat _ _ _ _ (by simp [ha, this])
  · simp

theorem bl_gr (T' : TransDesign I' γ') {a x B C} (ha : I a B) (hx : I' x C) :
    Q.bl.u B C * Q.gr γ' a (γ' x) = Q.bl.u B C * Q.pt.u a x := by
  classical
  rw [gr, Finset.mul_sum, Finset.sum_eq_single x]
  · intro y hy hyx
    have : ¬ I' y C := fun h => hyx (T'.one C y x h hx (by simpa using hy))
    exact Q.compat' (by simp [ha, this])
  · simp

theorem gr_bl_comm (T : TransDesign I γ) (T' : TransDesign I' γ') (a : P) (j : G') (B : L) (C : L') :
    Q.gr γ' a j * Q.bl.u B C = Q.bl.u B C * Q.gr γ' a j := by
  obtain ⟨b, hb, hbB⟩ := T.meet B (γ a)
  obtain ⟨x, rfl, hxC⟩ := T'.meet C j
  rw [Q.gr_eq T T' hb.symm, Q.gr_bl T' hbB hxC, Q.bl_gr T' hbB hxC, Q.flag_comm T'.lin hbB hxC]

/-- Two blocks on `a` reveal the image of its group. -/
theorem bb_gr (T' : TransDesign I' γ') {a : P} {B D : L} (hB : I a B) (hD : I a D)
    (j : G') (C E : L') (hCE : ∀ x y, I' x C → I' x E → I' y C → I' y E → x = y) :
    Q.bl.u B C * Q.bl.u D E * Q.gr γ' a j = 0 ∨
      Q.bl.u B C * Q.bl.u D E * Q.gr γ' a j = Q.bl.u B C * Q.bl.u D E := by
  classical
  have h0 : ∀ y, ¬ (I' y C ∧ I' y E) → Q.bl.u B C * Q.bl.u D E * Q.pt.u a y = 0 := by
    intro y hy
    by_cases hE : I' y E
    · have hC : ¬ I' y C := fun h => hy ⟨h, hE⟩
      rw [mul_assoc, ← Q.flag_comm T'.lin hD hE, ← mul_assoc, Q.compat' (by simp [hB, hC]), zero_mul]
    · rw [mul_assoc, Q.compat' (by simp [hD, hE]), mul_zero]
  by_cases hx : ∃ x, γ' x = j ∧ I' x C ∧ I' x E
  · right
    obtain ⟨x, hj, hxC, hxE⟩ := hx
    have h1 : ∀ y, y ≠ x → Q.bl.u B C * Q.bl.u D E * Q.pt.u a y = 0 :=
      fun y hy => h0 y (fun h => hy (hCE y x h.1 h.2 hxC hxE))
    have e1 : Q.bl.u B C * Q.bl.u D E * Q.gr γ' a j = Q.bl.u B C * Q.bl.u D E * Q.pt.u a x := by
      rw [gr, Finset.mul_sum, Finset.sum_eq_single x]
      · intro y _ hy; exact h1 y hy
      · intro hn; exact absurd (by simpa using hj) hn
    have e2 : Q.bl.u B C * Q.bl.u D E * ∑ y, Q.pt.u a y =
        Q.bl.u B C * Q.bl.u D E * Q.pt.u a x := by
      rw [Finset.mul_sum, Finset.sum_eq_single x]
      · intro y _ hy; exact h1 y hy
      · simp
    rw [e1, ← e2, Q.pt.row, mul_one]
  · left
    rw [gr, Finset.mul_sum]
    apply Finset.sum_eq_zero
    intro y hy
    exact h0 y (fun h => hx ⟨y, by simpa using hy, h.1, h.2⟩)

theorem gr_comm (T : TransDesign I γ) (T' : TransDesign I' γ') (a b : P) (j k : G') :
    Q.gr γ' a j * Q.gr γ' b k = Q.gr γ' b k * Q.gr γ' a j := by
  classical
  obtain ⟨B, D, hBD, hB, hD⟩ := T.two a
  have e : Q.gr γ' a j = ∑ C, ∑ E, Q.bl.u B C * Q.bl.u D E * Q.gr γ' a j := by
    simp_rw [← Finset.sum_mul, ← Finset.mul_sum, Q.bl.row, mul_one, Q.bl.row, one_mul]
  rw [e, Finset.sum_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun C _ => ?_
  rw [Finset.sum_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun E _ => ?_
  by_cases hCE : C = E
  · subst hCE; rw [Q.bl.col_orth C hBD]; simp
  have hone : ∀ x y, I' x C → I' x E → I' y C → I' y E → x = y := by
    intro x y h1 h2 h3 h4
    by_contra hxy
    exact hCE (T'.lin x y C E hxy h1 h3 h2 h4)
  have hc : Q.bl.u B C * Q.bl.u D E * Q.gr γ' b k = Q.gr γ' b k * (Q.bl.u B C * Q.bl.u D E) := by
    rw [mul_assoc, ← Q.gr_bl_comm T T', ← mul_assoc, ← Q.gr_bl_comm T T', mul_assoc]
  rcases Q.bb_gr T' hB hD j C E hone with h | h <;> rw [h]
  · simp
  · exact hc

theorem gr_bl' (T' : TransDesign I' γ') {a x B C} (ha : I a B) (hx : I' x C) :
    Q.pt.u a x * Q.bl.u B C = Q.gr γ' a (γ' x) * Q.bl.u B C := (Q.gr_bl T' ha hx).symm

/-- Points in different groups. -/
theorem cross_comm (T : TransDesign I γ) (T' : TransDesign I' γ') {a b : P} (hab : γ a ≠ γ b) (x y : P') :
    Q.pt.u a x * Q.pt.u b y = Q.pt.u b y * Q.pt.u a x := by
  by_cases hxy : γ' x = γ' y
  · rw [Q.group_zero T T' (by simp [hab, hxy]), Q.group_zero T T' (by simp [hab.symm, hxy])]
  obtain ⟨B, ha, hb⟩ := T.join a b hab
  obtain ⟨C, hx, hy⟩ := T'.join x y hxy
  have hxy' : x ≠ y := fun e => hxy (by rw [e])
  have e1 : Q.pt.u a x * Q.pt.u b y = Q.gr γ' a (γ' x) * Q.gr γ' b (γ' y) * Q.bl.u B C := by
    rw [Q.insert_block T'.lin hxy' ha hb hx hy, Q.gr_bl' T' ha hx, mul_assoc, ← Q.bl_gr T' hb hy,
      ← Q.gr_bl_comm T T', mul_assoc]
  have e2 : Q.pt.u b y * Q.pt.u a x = Q.gr γ' b (γ' y) * Q.gr γ' a (γ' x) * Q.bl.u B C := by
    rw [Q.insert_block T'.lin hxy'.symm hb ha hy hx, Q.gr_bl' T' hb hy, mul_assoc,
      ← Q.bl_gr T' ha hx, ← Q.gr_bl_comm T T', mul_assoc]
  rw [e1, e2, Q.gr_comm T T']

theorem trans_comm (T : TransDesign I γ) (T' : TransDesign I' γ') (a x b y) :
    Q.pt.u a x * Q.pt.u b y = Q.pt.u b y * Q.pt.u a x := by
  classical
  by_cases hab : γ a = γ b
  swap
  · exact Q.cross_comm T T' hab x y
  obtain ⟨B, -, -, hB, -⟩ := T.two a
  obtain ⟨j, k, hj, hk, hjk⟩ := T.three (γ a)
  obtain ⟨c, rfl, hc⟩ := T.meet B j
  obtain ⟨d, rfl, hd⟩ := T.meet B k
  have hcd : c ≠ d := fun e => hjk (by rw [e])
  have hw : ∀ C, Q.bl.u B C * Q.pt.u b y = Q.pt.u b y * Q.bl.u B C := fun C =>
    Q.bl_comm_of T'.lin hcd hc hd _ (fun z => Q.cross_comm T T' (hab ▸ hj) z y)
      (fun z => Q.cross_comm T T' (hab ▸ hk) z y)
  have hg : Q.gr γ' a (γ' x) * Q.pt.u b y = Q.pt.u b y * Q.gr γ' a (γ' x) := by
    rw [Q.gr_eq T T' hab, gr_mul_pt, pt_mul_gr]
  rw [Q.pt_eq_sum (x := x) hB, Finset.sum_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun C hC => ?_
  have hxC : I' x C := by simpa using hC
  rw [Q.gr_bl' T' hB hxC, mul_assoc, hw, ← mul_assoc, hg, mul_assoc]

end QSys

/-- **Sets of mutually orthogonal Latin squares**: no quantum symmetry, and quantum isomorphic
implies isomorphic. One Latin square is the case of three groups. -/
theorem trans_rigid {P L P' L' G G' : Type*} [Fintype P] [Fintype L] [Fintype P'] [Fintype L']
    [Finite G'] {I : P → L → Prop} {I' : P' → L' → Prop} {γ : P → G} {γ' : P' → G'}
    (T : TransDesign I γ) (T' : TransDesign I' γ') (Q : QSys I I' A) :
    (∀ p x q y, Q.pt.u p x * Q.pt.u q y = Q.pt.u q y * Q.pt.u p x) ∧
      (Nontrivial A → QSys.SysIso I I') := by
  classical
  have := Fintype.ofFinite G'
  have h := Q.trans_comm T T'
  refine ⟨h, fun _ => Q.iso_of_comm T'.lin h fun B => ?_⟩
  obtain ⟨i⟩ := T.ne
  obtain ⟨j, -, hj, -, -⟩ := T.three i
  obtain ⟨a, ha, haB⟩ := T.meet B i
  obtain ⟨b, hb, hbB⟩ := T.meet B j
  exact ⟨a, b, fun e => hj (by rw [← hb, ← ha, e]), haB, hbB⟩

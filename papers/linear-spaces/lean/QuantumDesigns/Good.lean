import QuantumDesigns.Basic

/-! Finite linear spaces, and the triples of collinear points that project well. -/

open Finset

/-- A finite linear space: two points lie on exactly one line, and every line has at least three
points. We also ask that no line contains all points. -/
structure LinSpace {P L : Type*} (I : P → L → Prop) : Prop where
  lin : Linear I
  join : ∀ p q, p ≠ q → ∃ B, I p B ∧ I q B
  three : ∀ B p q, ∃ r, I r B ∧ r ≠ p ∧ r ≠ q
  off : ∀ B, ∃ p, ¬ I p B

section
variable {P L : Type*} {I : P → L → Prop}

def Mt (I : P → L → Prop) (D E : L) : Prop := ∃ p, I p D ∧ I p E

/-- From every `z` off `C`, a line that meets `zi` and `zj` also meets `zl`. -/
def Good (I : P → L → Prop) (C : L) (i j l : P) : Prop :=
  ∀ z, ¬ I z C → ∀ L1 L2 L3, I z L1 → I i L1 → I z L2 → I j L2 → I z L3 → I l L3 →
    ∀ D, ¬ I z D → Mt I D L1 → Mt I D L2 → Mt I D L3

/-- From every `z` off `C`, the line `zi` has at most as many points as `zj`. -/
def Le [Fintype P] (I : P → L → Prop) (C : L) (i j : P) : Prop :=
  ∀ z, ¬ I z C → ∀ L1 L2, I z L1 → I i L1 → I z L2 → I j L2 →
    Nat.card {p // I p L1} ≤ Nat.card {p // I p L2}

theorem Good.swap {C : L} {i j l : P} (h : Good I C i j l) : Good I C j i l :=
  fun z hz L1 L2 L3 a b c d e f D hD m1 m2 => h z hz L2 L1 L3 c d a b e f D hD m2 m1

/-- Counting along a relation. -/
theorem rel_count {S T : Type*} [Finite S] [Finite T] (R : S → T → Prop)
    (h1 : ∀ s, ∃ t, R s t) (h2 : ∀ s s' t, R s t → R s' t → s = s') :
    Nat.card S ≤ Nat.card T ∧ (Nat.card T ≤ Nat.card S → ∀ t, ∃ s, R s t) := by
  choose f hf using h1
  have hi : Function.Injective f := fun s s' e => h2 s s' (f s) (hf s) (e ▸ hf s')
  refine ⟨Nat.card_le_card_of_injective f hi, fun h t => ?_⟩
  obtain ⟨s, rfl⟩ := ((Nat.bijective_iff_injective_and_card f).2
    ⟨hi, le_antisymm (Nat.card_le_card_of_injective f hi) h⟩).2 t
  exact ⟨s, hf s⟩

variable [Fintype P] (S : LinSpace I)
include S

theorem LinSpace.ne_line {C : L} {z i j : P} {L1 L2 : L} (hz : ¬ I z C) (hij : i ≠ j) (hi : I i C)
    (hj : I j C) (z1 : I z L1) (i1 : I i L1) (j2 : I j L2) : L1 ≠ L2 := by
  rintro rfl
  exact hz (S.lin i j L1 C hij i1 j2 hi hj ▸ z1)

/-- The counting step: with `x` fixed on `zi`, lines through `x` match `zj` into `zl`. -/
theorem LinSpace.count {C : L} {i j l : P} (hij : i ≠ j) (hil : i ≠ l)
    (hi : I i C) (hj : I j C) (hl : I l C) (g : Good I C i j l) {z : P} (hz : ¬ I z C)
    {L1 L2 L3 : L} (z1 : I z L1) (i1 : I i L1) (z2 : I z L2) (j2 : I j L2) (z3 : I z L3)
    (l3 : I l L3) {x : P} (hx : I x L1) (hxz : x ≠ z) :
    Nat.card {p // I p L2} ≤ Nat.card {p // I p L3} ∧
      (Nat.card {p // I p L3} ≤ Nat.card {p // I p L2} →
        ∀ D, I x D → ¬ I z D → Mt I D L3 → Mt I D L2) := by
  have h12 : L1 ≠ L2 := S.ne_line hz hij hi hj z1 i1 j2
  have h13 : L1 ≠ L3 := S.ne_line hz hil hi hl z1 i1 l3
  have x2 : ¬ I x L2 := fun h => h12 (S.lin x z _ _ hxz hx z1 h z2)
  have x3 : ¬ I x L3 := fun h => h13 (S.lin x z _ _ hxz hx z1 h z3)
  -- `s` and `t` are on a line through `x`
  let R : {p // I p L2} → {p // I p L3} → Prop := fun s t => ∃ D, I x D ∧ I s.1 D ∧ I t.1 D
  have key := rel_count R
    (by
      rintro ⟨s, hs⟩
      have hxs : x ≠ s := by rintro rfl; exact x2 hs
      obtain ⟨D, d1, d2⟩ := S.join x s hxs
      by_cases hsz : s = z
      · subst hsz; exact ⟨⟨s, z3⟩, D, d1, d2, d2⟩
      have zD : ¬ I z D := fun h => hsz.elim (by
        have := S.lin x z _ _ hxz d1 h hx z1
        subst this
        by_contra hn
        exact h12 (S.lin s z _ _ hn d2 z1 hs z2))
      obtain ⟨t, t1, t2⟩ := g z hz L1 L2 L3 z1 i1 z2 j2 z3 l3 D zD ⟨x, d1, hx⟩ ⟨s, d2, hs⟩
      exact ⟨⟨t, t2⟩, D, d1, d2, t1⟩)
    (by
      rintro ⟨s, hs⟩ ⟨s', hs'⟩ ⟨t, ht⟩ ⟨D, d1, d2, d3⟩ ⟨D', e1, e2, e3⟩
      have hxt : x ≠ t := by rintro rfl; exact x3 ht
      have hD := S.lin x t _ _ hxt d1 d3 e1 e3
      subst hD
      by_contra hn
      have hn : s ≠ s' := fun h => hn (Subtype.ext h)
      exact x2 (S.lin s s' _ _ hn d2 e2 hs hs' ▸ d1))
  refine ⟨key.1, fun hc D xD zD ⟨t, t1, t2⟩ => ?_⟩
  obtain ⟨⟨s, hs⟩, D', d1, d2, d3⟩ := key.2 hc ⟨t, t2⟩
  have hxt : x ≠ t := by rintro rfl; exact x3 t2
  exact ⟨s, S.lin x t _ _ hxt d1 d3 xD t1 ▸ d2, hs⟩

theorem LinSpace.le_of_good {C : L} {i j l : P} (hij : i ≠ j) (hil : i ≠ l)
    (hi : I i C) (hj : I j C) (hl : I l C) (g : Good I C i j l) : Le I C j l := by
  intro z hz L2 L3 z2 j2 z3 l3
  have hzi : z ≠ i := by rintro rfl; exact hz hi
  obtain ⟨L1, z1, i1⟩ := S.join z i hzi
  exact (S.count hij hil hi hj hl g hz z1 i1 z2 j2 z3 l3 i1 hzi.symm).1

theorem LinSpace.rot {C : L} {i j l : P} (hij : i ≠ j) (hil : i ≠ l)
    (hi : I i C) (hj : I j C) (hl : I l C) (g : Good I C i j l) (hle : Le I C l j) :
    Good I C i l j := by
  intro z hz L1 L3 L2 z1 i1 z3 l3 z2 j2 D zD ⟨x, x1, x2⟩ m
  exact (S.count hij hil hi hj hl g hz z1 i1 z2 j2 z3 l3 x2
    (by rintro rfl; exact zD x1)).2 (hle z hz L3 L2 z3 l3 z2 j2) D x1 zD m

/-- Three collinear points that project well in every order. -/
def Tri (I : P → L → Prop) (i j l : P) : Prop :=
  i ≠ j ∧ j ≠ l ∧ i ≠ l ∧ ∃ C, I i C ∧ I j C ∧ I l C ∧ Good I C i j l ∧ Good I C i l j ∧
    Good I C j l i ∧ Le I C i j ∧ Le I C j i ∧ Le I C j l ∧ Le I C l j

omit S in
theorem Le.trans {C : L} (S : LinSpace I) {i j l : P} (hj : I j C) (h : Le I C i j) (h' : Le I C j l) : Le I C i l := by
  intro z hz L1 L3 z1 i1 z3 l3
  obtain ⟨L2, z2, j2⟩ := S.join z j (by rintro rfl; exact hz hj)
  exact (h z hz L1 L2 z1 i1 z2 j2).trans (h' z hz L2 L3 z2 j2 z3 l3)

theorem Tri.mk' {i j l : P} (hij : i ≠ j) (hjl : j ≠ l) (hil : i ≠ l) {C : L} (hi : I i C)
    (hj : I j C) (hl : I l C) (g : Good I C i j l) (h1 : Le I C l i) (h2 : Le I C l j) :
    Tri I i j l := by
  have a1 := S.le_of_good hij hil hi hj hl g
  have a2 := S.le_of_good hij.symm hjl hj hi hl g.swap
  exact ⟨hij, hjl, hil, C, hi, hj, hl, g, S.rot hij hil hi hj hl g h2,
    S.rot hij.symm hjl hj hi hl g.swap h1, a2.trans S hl h2, a1.trans S hl h1, a1, h2⟩

theorem Tri.s1 {i j l : P} (h : Tri I i j l) : Tri I j i l := by
  obtain ⟨h1, h2, h3, C, c1, c2, c3, g1, g2, g3, l1, l2, l3, l4⟩ := h
  exact ⟨h1.symm, h3, h2, C, c2, c1, c3, g1.swap, g3, g2, l2, l1, l1.trans S c2 l3, l4.trans S c2 l2⟩

theorem Tri.s2 {i j l : P} (h : Tri I i j l) : Tri I i l j := by
  obtain ⟨h1, h2, h3, C, c1, c2, c3, g1, g2, g3, l1, l2, l3, l4⟩ := h
  exact ⟨h3, h2.symm, h1, C, c1, c3, c2, g2, g1, g3.swap, l1.trans S c2 l3, l4.trans S c2 l2, l4, l3⟩

theorem Tri.tr {i j l m : P} (h : Tri I i j l) (h' : Tri I i j m) (hlm : l ≠ m) : Tri I i l m := by
  obtain ⟨h1, h2, h3, C, c1, c2, c3, g1, g2, g3, l1, l2, l3, l4⟩ := h
  obtain ⟨h1', h2', h3', C', c1', c2', c3', g1', g2', g3', l1', l2', l3', l4'⟩ := h'
  obtain rfl := S.lin i j C C' h1 c1 c2 c1' c2'
  refine Tri.mk' S h3 hlm h3' c1 c3 c3' ?_ (l4'.trans S c2 l2) (l4'.trans S c2 l3)
  intro z hz L1 L2 L3 z1 i1 z2 j2 z3 k3 D zD m1 m2
  obtain ⟨Lj, zj, jj⟩ := S.join z j (by rintro rfl; exact hz c2)
  exact g1' z hz L1 Lj L3 z1 i1 zj jj z3 k3 D zD m1
    (g2 z hz L1 L2 Lj z1 i1 z2 j2 zj jj D zD m1 m2)

/-- Two perspectivities that fix `i`, `m` and move `j` to `j'`. -/
theorem Tri.persp {i m j j' : P} (h : Tri I i m j) (h' : Tri I i m j') (hjj : j ≠ j')
    {C : L} (hi : I i C) (hm : I m C) :
    ∃ (o o' n r : P) (k a b c a' b' c' : L), ¬ I o C ∧ ¬ I o k ∧ ¬ I o' k ∧ ¬ I o' C ∧
      I i k ∧ I n k ∧ I r k ∧ I o a ∧ I o b ∧ I o c ∧ I o' a' ∧ I o' b' ∧ I o' c' ∧
      I i a ∧ I m b ∧ I j c ∧ I n b ∧ I r c ∧ I i a' ∧ I n b' ∧ I r c' ∧ I m b' ∧ I j' c' := by
  have h'' : Tri I j j' m := (((h.s1 S).tr S (h'.s1 S) hjj).s1 S).s2 S
  obtain ⟨him, hmj, hij, C1, c1, c2, c3, g1, g2, -⟩ := h
  obtain rfl := S.lin i m C C1 him hi hm c1 c2
  obtain ⟨-, hmj', hij', C2, c1', c2', c3', -⟩ := h'
  obtain rfl := S.lin i m C C2 him hi hm c1' c2'
  obtain ⟨-, -, -, C3, d1, d2, d3, g3, -⟩ := h''
  obtain rfl := S.lin j j' C C3 hjj c3 c3' d1 d2
  obtain ⟨o, ho⟩ := S.off C
  have on : ∀ {x}, I x C → o ≠ x := fun hx e => ho (e ▸ hx)
  obtain ⟨a, oa, ia⟩ := S.join o i (on hi)
  obtain ⟨b, ob, mb⟩ := S.join o m (on hm)
  obtain ⟨c, oc, jc⟩ := S.join o j (on c3)
  obtain ⟨d, od, jd⟩ := S.join o j' (on c3')
  have bc : b ≠ c := S.ne_line ho hmj hm c3 ob mb jc
  obtain ⟨r, rc, ro, rj⟩ := S.three c o j
  have rC : ¬ I r C := fun h => ho (S.lin r j _ _ rj rc jc h c3 ▸ oc)
  have ir : i ≠ r := by rintro rfl; exact rC hi
  obtain ⟨k, ik, rk⟩ := S.join i r ir
  have ok : ¬ I o k := by
    intro h
    have := S.lin r o _ _ ro rk h rc oc
    subst this
    exact ho (S.lin i j _ _ hij ik jc hi c3 ▸ oc)
  obtain ⟨n, nk, nb⟩ := g2 o ho a c b oa ia oc jc ob mb k ok ⟨i, ik, ia⟩ ⟨r, rk, rc⟩
  have rj' : r ≠ j' := by rintro rfl; exact rC c3'
  obtain ⟨e, re, je⟩ := S.join r j' rj'
  have oe : ¬ I o e := by
    intro h
    have := S.lin r o _ _ ro re h rc oc
    subst this
    exact ho (S.lin j j' _ _ hjj jc je c3 c3' ▸ oc)
  obtain ⟨o', oe', ob'⟩ := g3 o ho c d b oc jc od jd ob mb e oe ⟨r, re, rc⟩ ⟨j', je, jd⟩
  have oC' : ¬ I o' C := by
    intro h
    have e1 : o' = m := by
      by_contra hn
      exact ho (S.lin o' m _ _ hn ob' mb h hm ▸ ob)
    subst e1
    exact rC (S.lin o' j' _ _ hmj' oe' je hm c3' ▸ re)
  have ok' : ¬ I o' k := by
    intro h
    by_cases e1 : o' = r
    · subst e1; exact bc (S.lin o' o _ _ ro ob' ob rc oc)
    · have := S.lin o' r _ _ e1 h rk oe' re
      subst this
      exact rC (S.lin i j' _ _ hij' ik je hi c3' ▸ rk)
  obtain ⟨a', oa', ia'⟩ := S.join o' i (by rintro rfl; exact oC' hi)
  exact ⟨o, o', n, r, k, a, b, c, a', b, e, ho, ok, ok', oC', ik, nk, rk, oa, ob, oc, oa', ob', oe',
    ia, mb, jc, nb, rc, ia', nb, re, mb, je⟩

end

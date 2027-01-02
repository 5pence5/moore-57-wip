import PetersenParity.Main
/-! # Some return map has a cycle of length at least four (Theorem 1.2 of the paper) -/
set_option linter.unusedSectionVars false
namespace PetersenParity
variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj] {k : ℕ}

/-- Every cycle of every return map has length at most three. The walk `w0 w1 ... w9` goes three times
round the branches of `a`, `b`, `c` at `r`, so `w3, w6, w9` are the first three images of `w0`. -/
def ShortCycles (G : SimpleGraph V) : Prop :=
  ∀ r a b c w0 w1 w2 w3 w4 w5 w6 w7 w8 w9 : V, G.Adj r a → G.Adj r b → G.Adj r c →
    a ≠ b → b ≠ c → a ≠ c →
    G.Adj a w0 → G.Adj b w1 → G.Adj c w2 → G.Adj a w3 → G.Adj b w4 → G.Adj c w5 →
    G.Adj a w6 → G.Adj b w7 → G.Adj c w8 → G.Adj a w9 →
    w0 ≠ r → w1 ≠ r → w2 ≠ r → w3 ≠ r → w4 ≠ r → w5 ≠ r → w6 ≠ r → w7 ≠ r → w8 ≠ r → w9 ≠ r →
    G.Adj w0 w1 → G.Adj w1 w2 → G.Adj w2 w3 → G.Adj w3 w4 → G.Adj w4 w5 → G.Adj w5 w6 →
    G.Adj w6 w7 → G.Adj w7 w8 → G.Adj w8 w9 → w3 = w0 ∨ w6 = w0 ∨ w9 = w0

namespace Moore
variable (hG : Moore G k)
include hG

theorem step1 (H : ShortCycles G) {u β γ v β' γ' x b c r d t y : V}
    (h1 : G.Adj u β) (h2 : G.Adj β γ) (h3 : G.Adj γ v) (h4 : G.Adj v β') (h5 : G.Adj β' γ')
    (h6 : G.Adj γ' u) (hx1 : G.Adj x u) (hx2 : G.Adj x v) (hb1 : G.Adj b β) (hb2 : G.Adj b β')
    (hc1 : G.Adj c γ) (hc2 : G.Adj c γ') (hr1 : G.Adj r b) (hr2 : G.Adj r c)
    (hrx : ¬ G.Adj r x) (n1 : u ≠ v) (n2 : β ≠ β') (_n3 : γ ≠ γ') (_n4 : r ≠ x)
    (hd1 : G.Adj d r) (hd2 : G.Adj d u) (ht1 : G.Adj t d) (ht2 : G.Adj t γ)
    (hy1 : G.Adj y x) (hy2 : G.Adj y b) : G.Adj t y := by
  have S : ∀ {a b}, G.Adj a b → G.Adj b a := fun h => h.symm
  have I : ∀ {a b}, G.Adj a b → a ≠ b := fun h => h.ne
  have T : ∀ {x y z}, G.Adj x y → G.Adj y z → G.Adj z x → False := hG.tri
  have U : ∀ {p q w w'}, p ≠ q → G.Adj w p → G.Adj w q → G.Adj w' p → G.Adj w' q → w = w' := hG.uniq
  have a1 : t ≠ b := by rintro rfl; exact T hb1 h2 ht2.symm
  have a2 : ¬ G.Adj t b := fun h => by
    have : t = β := U (by grind) ht2 h h2 hb1.symm
    subst this; exact T hd2 h1 ht1
  obtain ⟨y', e1, e2⟩ := hG.ex a1 a2
  have a3 : y' ≠ u := by rintro rfl; exact T e2 hb1 h1.symm
  have a4 : ¬ G.Adj y' u := fun h => by
    have : y' = β := U (by grind) h e2 h1.symm hb1.symm
    subst this; exact T e1 ht2 h2.symm
  obtain ⟨z, f1, f2⟩ := hG.ex a3 a4
  have := H β u γ b x v β' γ' c r d t y' z h1.symm h2 hb1.symm
    (by grind) (by grind) (by grind) hx1.symm h3 hb2 h6.symm hc1.symm hr1.symm hd2.symm ht2.symm e2.symm f2.symm
    (by grind) (by grind) (by grind) (by grind) (by grind) (by grind) (by grind) (by grind) (by grind) (by grind)
    hx2 h4 h5 hc2.symm hr2.symm hd1.symm ht1.symm e1.symm f1.symm
  rcases this with h | h | h
  · grind
  · exact absurd (h ▸ hd1.symm) hrx
  · rw [h] at f1
    have : y = y' := U (by rintro rfl; exact hrx hr1) hy1 hy2 f1.symm e2
    exact this ▸ e1.symm

/-- `cn(a, β) ~ cn(v, d)`, where `d = cn(r, u)` and `a = cn(r, x)`. -/
theorem step2 (H : ShortCycles G) {u β γ v β' γ' x b c r d a p q : V}
    (h1 : G.Adj u β) (h2 : G.Adj β γ) (h3 : G.Adj γ v) (h4 : G.Adj v β') (h5 : G.Adj β' γ')
    (h6 : G.Adj γ' u) (hx1 : G.Adj x u) (hx2 : G.Adj x v) (hb1 : G.Adj b β) (hb2 : G.Adj b β')
    (hc1 : G.Adj c γ) (hc2 : G.Adj c γ') (hr1 : G.Adj r b) (hr2 : G.Adj r c)
    (hrx : ¬ G.Adj r x) (n1 : u ≠ v) (n2 : β ≠ β') (n3 : γ ≠ γ') (n4 : r ≠ x)
    (hd1 : G.Adj d r) (hd2 : G.Adj d u) (ha1 : G.Adj a r) (ha2 : G.Adj a x)
    (hp1 : G.Adj p a) (hp2 : G.Adj p β) (hq1 : G.Adj q v) (hq2 : G.Adj q d) : G.Adj p q := by
  have S : ∀ {a b}, G.Adj a b → G.Adj b a := fun h => h.symm
  have I : ∀ {a b}, G.Adj a b → a ≠ b := fun h => h.ne
  have T : ∀ {x y z}, G.Adj x y → G.Adj y z → G.Adj z x → False := hG.tri
  have U : ∀ {p q w w'}, p ≠ q → G.Adj w p → G.Adj w q → G.Adj w' p → G.Adj w' q → w = w' := hG.uniq
  obtain ⟨t, t1, t2⟩ := hG.ex (show d ≠ γ by grind) (fun h => by
    have : d = c := U (show r ≠ γ by rintro rfl; exact T hr1 hb1 h2) hd1 h hr2.symm hc1
    subst this; exact T hc2 h6 hd2.symm)
  obtain ⟨y, y1, y2⟩ := hG.ex (show x ≠ b by grind) (fun h => by
    have : x = β := U (show u ≠ b by rintro rfl; grind) hx1 h h1.symm hb1.symm
    subst this; exact T h2 h3 hx2.symm)
  have ty := hG.step1 H h1 h2 h3 h4 h5 h6 hx1 hx2 hb1 hb2 hc1 hc2 hr1 hr2 hrx n1 n2 n3 n4 hd1 hd2
    t1 t2 y1 y2
  exact hG.step1 H (u := x) (β := u) (γ := β) (v := γ) (β' := t) (γ' := y) (x := v) (b := d) (c := b)
    (r := r) (d := a) hx1 h1 h2 t2.symm ty y1 hx2.symm h3.symm hd2 t1.symm hb1 y2.symm hd1.symm hr1
    (fun h => by
      have : r = β' := U (show b ≠ v by grind) hr1 h hb2.symm h4.symm
      subst this; exact T hr2 hc2 h5.symm)
    (by grind) (by grind) (by grind) (by grind) ha1 ha2 hp1 hp2 hq1 hq2

/-- If every cycle of every return map has length at most three, all return maps are involutions. -/
theorem involutional_of_short (H : ShortCycles G) : Involutional G := by
  by_contra hI
  unfold Involutional InvolutiveAt at hI
  push Not at hI
  obtain ⟨o, a, b, c, w0, w1, w2, w3, w4, w5, oa, ob, oc, ab, ac, bc, a0, b1, c2, a3, b4, c5, n0,
    e01, e12, e23, e34, e45, hne⟩ := hI
  have S : ∀ {a b}, G.Adj a b → G.Adj b a := fun h => h.symm
  have I : ∀ {a b}, G.Adj a b → a ≠ b := fun h => h.ne
  have T : ∀ {x y z}, G.Adj x y → G.Adj y z → G.Adj z x → False := hG.tri
  have U : ∀ {p q w w'}, p ≠ q → G.Adj w p → G.Adj w q → G.Adj w' p → G.Adj w' q → w = w' := hG.uniq
  -- the Petersen graph minus the edge `w5 w0`
  have g1 : o ≠ w2 := by rintro rfl; exact T ob b1 e12
  have g2 : b ≠ w3 := by rintro rfl; exact T oa a3 ob.symm
  have g3 : a ≠ w1 := by rintro rfl; exact T oa b1.symm ob.symm
  have g4 : w5 ≠ w0 := by rintro rfl; exact ac (U n0.symm oa.symm a0 oc.symm c5)
  have hr : ¬ G.Adj w5 w0 := hne
  obtain ⟨d, d1, d2⟩ := hG.ex (show w5 ≠ a by rintro rfl; exact T oc c5 oa.symm) (fun h => by
    exact T e34 e45 (by
      have : a = w4 := by
        by_contra hh
        exact absurd (U (show o ≠ w5 by rintro rfl; exact T ob b4 e45) oa.symm h.symm oc.symm c5) ac
      exact absurd this (by rintro rfl; exact T oa b4.symm ob.symm)))
  obtain ⟨a', k1, k2⟩ := hG.ex g4 hr
  obtain ⟨q, q1, q2⟩ := hG.ex (show w1 ≠ d by rintro rfl; exact T a0 e01 d2) (fun h => by
    have : d = w0 := U g3 d2 h.symm a0.symm e01
    exact hr (this ▸ d1.symm))
  have X : ∀ m, a' ≠ m → (G.Adj m a' → False) → ∃ p, G.Adj p a' ∧ G.Adj p m := fun m h h' =>
    hG.ex h fun e => h' e.symm
  obtain ⟨p1, r1, r2⟩ := X o (by rintro rfl; exact T oa a0 k2.symm) (fun h => by
    have : a' = c := U (show o ≠ w5 by rintro rfl; exact T ob b4 e45) h.symm k1 oc.symm c5
    subst this; exact ac (U n0.symm oa.symm a0 oc.symm k2))
  obtain ⟨p2, r3, r4⟩ := X w3 (by rintro rfl; exact T a3 k2 a0.symm) (fun h => by
    have : a' = w4 := U (show w3 ≠ w5 by rintro rfl; exact T c2 e23 c5.symm) h.symm k1 e34.symm e45
    subst this
    have : b = w0 := U (show w1 ≠ a' by rintro rfl; exact T e12 e23 e34) b1 b4 e01 k2.symm
    subst this; exact T oa a0 ob.symm)
  have z1 := hG.step2 H (u := a) (β := o) (γ := b) (v := w1) (β' := w2) (γ' := w3) (x := w0) (b := c)
    (c := w4) (r := w5) (d := d) (a := a') oa.symm ob b1 e12 e23 a3.symm a0.symm e01 oc.symm c2
    b4.symm e34.symm c5.symm e45.symm hr g3 g1 g2 g4 d1 d2 k1 k2 r1 r2 q1 q2
  have z2 := hG.step2 H (u := a) (β := w3) (γ := w2) (v := w1) (β' := b) (γ' := o) (x := w0) (b := w4)
    (c := c) (r := w5) (d := d) (a := a') a3 e23.symm e12.symm b1.symm ob.symm oa a0.symm e01 e34.symm b4.symm
    c2 oc.symm e45.symm c5.symm hr g3 g2.symm g1.symm g4 d1 d2 k1 k2 r3 r4 q1 q2
  have a'q : a' ≠ q := by
    rintro rfl; exact T k1 d1.symm q2.symm
  have : p1 = p2 := U a'q r1 z1 r3 z2
  subst this
  have : p1 = a := U (show o ≠ w3 by rintro rfl; exact T ob b4 e34.symm) r2 r4 oa.symm a3
  subst this
  exact T r1 k2 a0.symm

/-- **Some return map has a cycle of length at least four**, if some return map is not an involution. -/
theorem long_cycle (hI : ¬ Involutional G) : ¬ ShortCycles G := fun H =>
  hI (hG.involutional_of_short H)
end Moore

/-- In a Moore graph of degree 57 some return map has a cycle of length at least four. -/
theorem long_cycle_57 (G : SimpleGraph V) [DecidableRel G.Adj]
    (hreg : G.IsRegularOfDegree 57) (hcard : Fintype.card V = 57 ^ 2 + 1) (hgirth : 5 ≤ G.egirth) :
    ¬ ShortCycles G := by
  have hG := Moore.of_girth hreg hcard hgirth
  have : Nonempty V := Fintype.card_pos_iff.1 (by omega)
  exact hG.long_cycle fun hI => absurd (hG.mod_four hI (by decide) (by decide)) (by decide)
end PetersenParity

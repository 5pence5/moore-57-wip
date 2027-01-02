import Hom99

/-!
# Subsets of an abelian group that look like the points of a projective space

`A x` is a set of `q` elements of a finite abelian group `G` for each `x`, and different sets meet
only in `0`. A line is a set `l` of `q + 1` indices such that the union of its sets lies in
`A s + A t` for any two of its indices. If nearly all pairs of elements of `G` lie in a common line,
then `q` is a prime power and `G` is a vector space over a field of `q` elements.
-/

open Finset Pointwise

namespace NearProjective

section
variable {G : Type*} [AddCommGroup G] [DecidableEq G] {X : Type*} [DecidableEq X]

structure Pts (A : X → Finset G) (q : ℕ) : Prop where
  zero : ∀ x, 0 ∈ A x
  card : ∀ x, #(A x) = q
  disj : ∀ {x y g}, g ∈ A x → g ∈ A y → g ≠ 0 → x = y
  two : 2 ≤ q

def Ln (A : X → Finset G) (q : ℕ) (l : Finset X) : Prop :=
  #l = q + 1 ∧ ∀ s ∈ l, ∀ t ∈ l, s ≠ t → l.biUnion A ⊆ A s + A t

variable {A : X → Finset G} {q : ℕ} (P : Pts A q) {l m : Finset X}
include P

lemma Ln.card_union (hl : Ln A q l) : #(l.biUnion A) = q * q := by
  have h1 : l.biUnion A = insert 0 (l.biUnion fun x => (A x).erase 0) := by
    ext g; simp only [mem_biUnion, mem_insert, mem_erase]
    constructor
    · rintro ⟨x, hx, hg⟩
      by_cases h : g = 0
      · exact Or.inl h
      · exact Or.inr ⟨x, hx, h, hg⟩
    · rintro (rfl | ⟨x, hx, -, hg⟩)
      · obtain ⟨x, hx⟩ : l.Nonempty := card_pos.1 (by rw [hl.1]; omega)
        exact ⟨x, hx, P.zero x⟩
      · exact ⟨x, hx, hg⟩
  rw [h1, card_insert_of_notMem (by simp), card_biUnion]
  · rw [sum_congr rfl fun x _ => by rw [card_erase_of_mem (P.zero x), P.card x]]
    rw [sum_const, hl.1, smul_eq_mul]
    obtain ⟨k, rfl⟩ : ∃ k, q = k + 1 := ⟨q - 1, by have := P.two; omega⟩
    simp only [Nat.add_sub_cancel]; ring
  · intro x _ y _ hxy
    rw [Function.onFun, disjoint_left]
    intro g h1 h2
    exact hxy (P.disj (mem_erase.1 h1).2 (mem_erase.1 h2).2 (mem_erase.1 h1).1)

lemma Ln.sum_eq (hl : Ln A q l) {s t : X} (hs : s ∈ l) (ht : t ∈ l) (hst : s ≠ t) :
    A s + A t = l.biUnion A := by
  refine (eq_of_subset_of_card_le (hl.2 s hs t ht hst) ?_).symm
  rw [hl.card_union P]
  exact card_add_le.trans (by rw [P.card, P.card])

lemma Ln.inj (hl : Ln A q l) {s t : X} (hs : s ∈ l) (ht : t ∈ l) (hst : s ≠ t) {a a' b b' : G}
    (ha : a ∈ A s) (ha' : a' ∈ A s) (hb : b ∈ A t) (hb' : b' ∈ A t) (h : a + b = a' + b') :
    a = a' ∧ b = b' := by
  have h1 : #(A s + A t) = #(A s) * #(A t) := by
    rw [hl.sum_eq P hs ht hst, hl.card_union P, P.card, P.card]
  have h2 := card_add_iff.1 h1
  have h3 := @h2 (a, b) ⟨ha, hb⟩ (a', b') ⟨ha', hb'⟩ h
  exact ⟨congrArg Prod.fst h3, congrArg Prod.snd h3⟩

/-- the sum of elements of two points of a line lies in some point of the line -/
lemma Ln.add_mem (hl : Ln A q l) {s t : X} (hs : s ∈ l) (ht : t ∈ l) (hst : s ≠ t) {a b : G}
    (ha : a ∈ A s) (hb : b ∈ A t) : ∃ r ∈ l, a + b ∈ A r := by
  have : a + b ∈ l.biUnion A := by rw [← hl.sum_eq P hs ht hst]; exact add_mem_add ha hb
  simpa using this

lemma exists_ne (x : X) : ∃ g ∈ A x, g ≠ 0 := by
  by_contra h; push Not at h
  have : A x ⊆ {0} := fun g hg => mem_singleton.2 (h g hg)
  have := card_le_card this
  rw [P.card, card_singleton] at this
  have := P.two; omega

/-- two lines with two common points are equal -/
lemma Ln.eq (hl : Ln A q l) (hm : Ln A q m) {s t : X} (hst : s ≠ t) (h1 : s ∈ l) (h2 : t ∈ l)
    (h3 : s ∈ m) (h4 : t ∈ m) : l = m := by
  have hU : l.biUnion A = m.biUnion A := by
    rw [← hl.sum_eq P h1 h2 hst, ← hm.sum_eq P h3 h4 hst]
  have key : ∀ {l m : Finset X}, l.biUnion A = m.biUnion A → l ⊆ m := by
    intro l m h x hx
    obtain ⟨g, hg, h0⟩ := exists_ne P x
    have : g ∈ m.biUnion A := by rw [← h]; exact mem_biUnion.2 ⟨x, hx, hg⟩
    obtain ⟨y, hy, hg'⟩ := mem_biUnion.1 this
    rwa [P.disj hg hg' h0]
  exact (key hU).antisymm (key hU.symm)

/-- an element in the unions of two lines lies in their common point -/
lemma Ln.meet (hl : Ln A q l) (hm : Ln A q m) (hlm : l ≠ m) {r : X} (h1 : r ∈ l) (h2 : r ∈ m)
    {g : G} (g1 : ∃ s ∈ l, g ∈ A s) (g2 : ∃ s ∈ m, g ∈ A s) : g ∈ A r := by
  by_cases h0 : g = 0
  · rw [h0]; exact P.zero r
  obtain ⟨s, hs, gs⟩ := g1
  obtain ⟨t, ht, gt⟩ := g2
  have := P.disj gs gt h0
  subst this
  by_contra hr
  exact hlm (hl.eq P hm (show s ≠ r by rintro rfl; exact hr gs) hs h1 ht h2)

end

section
variable {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G] {X : Type*} [DecidableEq X]
variable (A : X → Finset G) (q : ℕ)

/-- `h` lies in another point of a line through `x` -/
def Ex (x : X) (h : G) : Prop := ∃ l y, Ln A q l ∧ x ∈ l ∧ y ∈ l ∧ x ≠ y ∧ h ∈ A y ∧ h ≠ 0

/-- `g` and `h` lie in different points of a line -/
def Eg (g h : G) : Prop := ∃ x, g ∈ A x ∧ g ≠ 0 ∧ Ex A q x h

open Classical in
/-- points that are on a line with nearly everything -/
def Nice (x : X) : Prop := 1000 * q ^ 2 * #{h | ¬ Ex A q x h} ≤ Fintype.card G

/-- nonzero elements of nice points -/
def Tm (h : G) : Prop := h ≠ 0 ∧ ∃ y, Nice A q y ∧ h ∈ A y

open Classical in
structure Core : Prop where
  pts : Pts A q
  pairs : 1000000 * q ^ 2 * #{p : G × G | ¬ Eg A q p.1 p.2} ≤ Fintype.card G ^ 2
  big : 10000 * q ^ 2 ≤ Fintype.card G

variable {A q}

omit [Fintype G] in
lemma Eg.symm (P : Pts A q) {g h : G} (H : Eg A q g h) : Eg A q h g := by
  obtain ⟨x, hg, g0, l, y, hl, hx, hy, hxy, hh, h0⟩ := H
  exact ⟨y, hh, h0, l, x, hl, hy, hx, hxy.symm, hg, g0⟩

omit [Fintype G] in
lemma Eg.ex (P : Pts A q) {g h : G} {x : X} (H : Eg A q g h) (hg : g ∈ A x) : Ex A q x h := by
  obtain ⟨x', hg', g0, H⟩ := H
  rwa [P.disj hg hg' g0]

lemma card_shift (a : G) (B : G → Prop) [DecidablePred B] : #{h | B (a + h)} = #{h | B h} := by
  rw [card_filter, card_filter]
  exact Equiv.sum_comp (Equiv.addLeft a) (fun h => if B h then 1 else 0)

variable (H : Core A q)
include H

open Classical in
lemma few_not_Tm : 1000 * #{h | ¬ Tm A q h} ≤ Fintype.card G := by
  set n := Fintype.card G with hn
  have hq := H.pts.two
  have hn0 : 0 < n := by have := H.big; have : 0 < q ^ 2 := by positivity
                         omega
  have key : ∀ h ∈ ({h | ¬ Tm A q h} : Finset G), n ≤ 1000 * q ^ 2 * #{h' | ¬ Eg A q h h'} := by
    intro h hh
    have hh' : ¬ Tm A q h := (mem_filter.1 hh).2
    by_cases hx : h ≠ 0 ∧ ∃ x, h ∈ A x
    · obtain ⟨h0, x, hx⟩ := hx
      have h1 : ¬ Nice A q x := fun hN => hh' ⟨h0, x, hN, hx⟩
      unfold Nice at h1; push Not at h1
      refine h1.le.trans (Nat.mul_le_mul_left _ (card_le_card fun h' hh' => ?_))
      refine mem_filter.2 ⟨mem_univ _, fun hE => (mem_filter.1 hh').2 (hE.ex H.pts hx)⟩
    · have : ({h' | ¬ Eg A q h h'} : Finset G) = univ := by
        refine filter_true_of_mem fun h' _ hE => hx ?_
        obtain ⟨x, h1, h2, -⟩ := hE
        exact ⟨h2, x, h1⟩
      rw [this, card_univ]
      have : 1 ≤ 1000 * q ^ 2 := by have : 0 < q ^ 2 := by positivity
                                    omega
      nlinarith
  have h1 := sum_le_sum key
  rw [sum_const, smul_eq_mul, ← mul_sum] at h1
  have h2 : ∑ h ∈ ({h | ¬ Tm A q h} : Finset G), #{h' | ¬ Eg A q h h'} ≤
      #{p : G × G | ¬ Eg A q p.1 p.2} := by
    refine (sum_le_sum_of_subset (subset_univ _)).trans ?_
    simp only [card_filter]; rw [Fintype.sum_prod_type]
  have h3 := H.pairs
  rw [← hn] at h3
  have h4 : (1000 * #{h | ¬ Tm A q h}) * n ≤ n * n := by nlinarith
  exact Nat.le_of_mul_le_mul_right h4 hn0

open Classical in
lemma Nice.few {x : X} (hx : Nice A q x) : 1000 * #{h | ¬ Ex A q x h} ≤ Fintype.card G := by
  unfold Nice at hx
  have : 1 ≤ q ^ 2 := by have := H.pts.two; exact Nat.one_le_pow _ _ (by omega)
  nlinarith

/-- a nice point is closed under addition -/
lemma Nice.add {x : X} (hx : Nice A q x) {a a' : G} (ha : a ∈ A x) (ha' : a' ∈ A x) :
    a + a' ∈ A x := by
  classical
  have P := H.pts
  set n := Fintype.card G with hn
  have hq := P.two
  let S : Finset G := {h | Ex A q x h}
  have hS : 1000 * (n - #S) ≤ n := by
    have h1 : #S + #{h | ¬ Ex A q x h} = n := by
      rw [hn, ← card_univ]; exact card_filter_add_card_filter_not _
    have h2 : 1000 * #{h | ¬ Ex A q x h} ≤ n := hx.few H
    omega
  have hSn : #S ≤ n := card_le_univ _
  have hc : ∀ h ∈ S, ∃ c ∈ A x, ∃ y h', h ∈ A y ∧ h' ∈ A y ∧ a + a' + h = c + h' := by
    intro h hh
    obtain ⟨l, y, hl, hxl, hyl, hxy, hhy, h0⟩ := (mem_filter.1 hh).2
    obtain ⟨s, hs, h1⟩ := hl.add_mem P hxl hyl hxy ha' hhy
    have hsx : x ≠ s := by
      rintro rfl
      have := (hl.inj P hxl hyl hxy ha' h1 hhy (P.zero y) (by rw [add_zero])).2
      exact h0 this
    have h2 : a + (a' + h) ∈ A x + A y := by
      rw [hl.sum_eq P hxl hyl hxy, ← hl.sum_eq P hxl hs hsx]; exact add_mem_add ha h1
    obtain ⟨c, hc, h', hh', h3⟩ := mem_add.1 h2
    exact ⟨c, hc, y, h', hhy, hh', by rw [add_assoc, ← h3]⟩
  choose! c hcA y h' hy hy' hcE using hc
  -- a large class
  obtain ⟨d, hd, hK⟩ : ∃ d ∈ A x, #S ≤ q * #{h ∈ S | c h = d} := by
    by_contra hcon; push Not at hcon
    have h1 := card_eq_sum_card_fiberwise (f := c) (s := S) (t := A x) (fun h hh => hcA h hh)
    have h2 := sum_lt_sum_of_nonempty ⟨0, P.zero x⟩ hcon
    rw [← mul_sum, ← h1, sum_const, P.card, smul_eq_mul] at h2
    exact lt_irrefl _ h2
  set K : Finset G := {h ∈ S | c h = d} with hKd
  have hex : ∃ h₁ ∈ K, ∃ h₂ ∈ K, Eg A q h₁ h₂ := by
    by_contra hcon; push Not at hcon
    have h1 : #K * #K ≤ #{p : G × G | ¬ Eg A q p.1 p.2} := by
      rw [← card_product]
      refine card_le_card fun p hp => ?_
      obtain ⟨p1, p2⟩ := mem_product.1 hp
      exact mem_filter.2 ⟨mem_univ _, hcon _ p1 _ p2⟩
    have h2 := H.pairs
    rw [← hn] at h2
    have h3 : #S * #S ≤ q ^ 2 * (#K * #K) := by nlinarith
    have h4 : 999 * n ≤ 1000 * #S := by omega
    have h5 : 1000000 * (#S * #S) ≤ n ^ 2 := by nlinarith
    have hn0 : 0 < n := by have := H.big; have : 0 < q ^ 2 := by positivity
                           omega
    nlinarith
  obtain ⟨h₁, k1, h₂, k2, x', hx', h10, l, z, hl, hxl, hzl, hxz, hz, h20⟩ := hex
  obtain ⟨s1, e1⟩ := mem_filter.1 k1
  obtain ⟨s2, e2⟩ := mem_filter.1 k2
  have y1 := P.disj (hy h₁ s1) hx' h10
  have y2 := P.disj (hy h₂ s2) hz h20
  have q1 := hcE h₁ s1; have q2 := hcE h₂ s2
  have m1 := hy' h₁ s1; have m2 := hy' h₂ s2
  rw [e1] at q1; rw [e2] at q2; rw [y1] at m1; rw [y2] at m2
  have hs : h' h₁ + h₂ = h₁ + h' h₂ := by
    have e3 : h' h₁ = a + a' + h₁ - d := by rw [q1]; abel
    have e4 : h' h₂ = a + a' + h₂ - d := by rw [q2]; abel
    rw [e3, e4]; abel
  have := (hl.inj P hxl hzl hxz m1 hx' hz m2 hs).1
  rw [this] at q1
  rw [add_right_cancel q1]; exact hd

/-- the subgroup of a nice point -/
def sg {x : X} (hx : Nice A q x) : AddSubgroup G :=
  { carrier := {g | g ∈ A x}
    zero_mem' := H.pts.zero x
    add_mem' := fun ha hb => hx.add H ha hb
    neg_mem' := fun {a} ha => by
      have h1 : ∀ k : ℕ, k • a ∈ A x := fun k => by
        induction k with
        | zero => rw [zero_smul]; exact H.pts.zero x
        | succ k ih => rw [succ_nsmul]; exact hx.add H ih ha
      have h2 : -a = (addOrderOf a - 1) • a := by
        rw [neg_eq_iff_add_eq_zero, ← succ_nsmul', Nat.sub_add_cancel (addOrderOf_pos a),
          addOrderOf_nsmul_eq_zero]
      change -a ∈ A x
      rw [h2]; exact h1 _ }

lemma Nice.neg {x : X} (hx : Nice A q x) {a : G} (ha : a ∈ A x) : -a ∈ A x :=
  (sg H hx).neg_mem ha

lemma Nice.sub {x : X} (hx : Nice A q x) {a b : G} (ha : a ∈ A x) (hb : b ∈ A x) : a - b ∈ A x :=
  (sg H hx).sub_mem ha hb

lemma Nice.nsmul {x : X} (hx : Nice A q x) {a : G} (ha : a ∈ A x) (k : ℕ) : k • a ∈ A x :=
  (sg H hx).nsmul_mem ha k

lemma pos : 0 < Fintype.card G := Fintype.card_pos

/-- pick an element outside a small set -/
lemma pick_out (B : Finset G) (hB : #B < Fintype.card G) : ∃ h, h ∉ B := by
  by_contra hc; push Not at hc
  exact absurd (card_le_card (fun h _ => hc h : (univ : Finset G) ⊆ B)) (by rw [card_univ]; omega)

open Classical in
/-- nearly all elements have the order of `a` -/
lemma order_eq {x : X} (hx : Nice A q x) {a : G} (ha : a ∈ A x) (h0 : a ≠ 0) :
    300 * #{h : G | addOrderOf h ≠ addOrderOf a} ≤ Fintype.card G := by
  have P := H.pts
  have h1 := few_not_Tm H
  have h2 := hx.few H
  have h3 := card_shift a (fun h => ¬ Tm A q h)
  have : ({h : G | addOrderOf h ≠ addOrderOf a} : Finset G) ⊆
      ({h | ¬ Ex A q x h} : Finset G) ∪ ({h | ¬ Tm A q h} : Finset G) ∪
        ({h | ¬ Tm A q (a + h)} : Finset G) := by
    intro h hh
    simp only [mem_union, mem_filter, mem_univ, true_and] at hh ⊢
    by_contra hc; push Not at hc
    obtain ⟨⟨⟨l, y, hl, hxl, hyl, hxy, hy, hh0⟩, -, y', hy', hhy'⟩, hah0, s, hs, has⟩ := hc
    have := P.disj hhy' hy hh0; subst this
    obtain ⟨s', hsl, has'⟩ := hl.add_mem P hxl hyl hxy ha hy
    have := P.disj has has' hah0; subst this
    have sx : s ≠ x := by
      rintro rfl
      exact hh0 (hl.inj P hxl hyl hxy ha has hy (P.zero _) (by rw [add_zero])).2
    have sy : s ≠ y' := by
      rintro rfl
      exact h0 (hl.inj P hxl hyl hxy ha (P.zero _) hy has (by rw [zero_add])).1
    apply hh
    apply Nat.dvd_antisymm
    · apply addOrderOf_dvd_of_nsmul_eq_zero
      by_contra hne
      have e : addOrderOf a • (a + h) = addOrderOf a • h := by
        rw [nsmul_add, addOrderOf_nsmul_eq_zero, zero_add]
      exact sy (P.disj (e ▸ hs.nsmul H has _) (hy'.nsmul H hy _) hne)
    · apply addOrderOf_dvd_of_nsmul_eq_zero
      by_contra hne
      have e : addOrderOf h • (a + h) = addOrderOf h • a := by
        rw [nsmul_add, addOrderOf_nsmul_eq_zero, add_zero]
      exact sx (P.disj (e ▸ hs.nsmul H has _) (hx.nsmul H ha _) hne)
  have h4 := card_le_card this
  have h5 := card_union_le (({h | ¬ Ex A q x h} : Finset G) ∪ ({h | ¬ Tm A q h} : Finset G))
    ({h | ¬ Tm A q (a + h)} : Finset G)
  have h6 := card_union_le ({h | ¬ Ex A q x h} : Finset G) ({h | ¬ Tm A q h} : Finset G)
  omega

lemma exists_nice : ∃ x, Nice A q x := by
  classical
  have := few_not_Tm H
  have hp := pos H
  obtain ⟨h, hh⟩ := pick_out H {h | ¬ Tm A q h} (by omega)
  simp only [mem_filter, mem_univ, true_and, not_not] at hh
  obtain ⟨-, x, hx, -⟩ := hh
  exact ⟨x, hx⟩

/-- **The size of the points is a prime power.** -/
theorem isPrimePow : IsPrimePow q := by
  classical
  have P := H.pts
  obtain ⟨x, hx⟩ := exists_nice H
  obtain ⟨a, ha, h0⟩ := exists_ne P x
  have hp := pos H
  have same : ∀ b ∈ A x, b ≠ 0 → addOrderOf b = addOrderOf a := by
    intro b hb hb0
    have h1 := order_eq H hx ha h0
    have h2 := order_eq H hx hb hb0
    obtain ⟨h, hh⟩ := pick_out H (({h : G | addOrderOf h ≠ addOrderOf a} : Finset G) ∪
      ({h : G | addOrderOf h ≠ addOrderOf b} : Finset G)) (by
        have := card_union_le ({h : G | addOrderOf h ≠ addOrderOf a} : Finset G)
          ({h : G | addOrderOf h ≠ addOrderOf b} : Finset G)
        omega)
    simp only [mem_union, mem_filter, mem_univ, true_and, not_or, not_not] at hh
    rw [← hh.1, ← hh.2]
  have hne1 : addOrderOf a ≠ 1 := fun h => h0 (AddMonoid.addOrderOf_eq_one_iff.1 h)
  obtain ⟨p, hpp, hpd⟩ := Nat.exists_prime_and_dvd hne1
  have hpa : addOrderOf a = p := by
    have h1 : addOrderOf ((addOrderOf a / p) • a) = p := by
      rw [addOrderOf_nsmul' a (Nat.div_pos (Nat.le_of_dvd (addOrderOf_pos a) hpd) hpp.pos).ne',
        Nat.gcd_eq_right (Nat.div_dvd_of_dvd hpd), Nat.div_div_self hpd (addOrderOf_pos a).ne']
    rw [← same _ (hx.nsmul H ha _) (fun h => by
      rw [h, addOrderOf_zero] at h1; exact hpp.one_lt.ne h1), h1]
  have : Fact p.Prime := ⟨hpp⟩
  have hcard : Nat.card (sg H hx) = q := by
    refine (Nat.card_congr (Equiv.refl _ : sg H hx ≃ {g // g ∈ A x})).trans ?_
    exact (Nat.card_eq_fintype_card.trans (Fintype.card_coe (A x))).trans (P.card x)
  have hM : ∀ g : sg H hx, p • g = 0 := by
    intro g
    by_cases hg : (g : G) = 0
    · have h9 : g = 0 := Subtype.ext hg
      rw [h9, nsmul_zero]
    · apply Subtype.ext
      have := same g g.2 hg
      rw [hpa] at this
      change p • (g : G) = 0
      rw [← this, addOrderOf_nsmul_eq_zero]
  let _ : Module (ZMod p) (sg H hx) := AddCommGroup.zmodModule hM
  have : Fintype (sg H hx) := Fintype.ofFinite _
  have h1 := Module.card_eq_pow_finrank (K := ZMod p) (V := sg H hx)
  rw [← Nat.card_eq_fintype_card, hcard, ZMod.card] at h1
  rw [h1]
  refine hpp.isPrimePow.pow fun h => ?_
  rw [h, pow_zero] at h1
  have := P.two; omega

end
end NearProjective

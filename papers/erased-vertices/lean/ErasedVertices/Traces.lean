import ErasedVertices.Basic

/-! # Step 1: the traces agree -/

namespace ErasedVertices

open Finset
open scoped Classical

variable {V : Type*} [Fintype V] {A B : SimpleGraph V} {S : Finset V} {k : ℕ}

/-- `x` is a vertex of `S` whose trace in `B` has two points and is not a trace in `A`. -/
def New (A B : SimpleGraph V) (S : Finset V) (x : V) : Prop :=
  x ∈ S ∧ 2 ≤ #(C B S x) ∧ ∀ y ∈ S, C A S y ≠ C B S x

/-- A largest new trace lies in no single trace of the other graph. -/
theorem not_subset (hB : Moore B k) {x : V} (hx : New A B S x)
    (hm : ∀ y, New B A S y → #(C A S y) ≤ #(C B S x)) {y : V} (hy : y ∈ S) :
    ¬ C B S x ⊆ C A S y := by
  intro hsub
  have hne := hx.2.2 y hy
  have hlt : #(C B S x) < #(C A S y) :=
    card_lt_card (hsub.ssubset_of_ne (Ne.symm hne))
  have : ¬ New B A S y := fun h => by have := hm y h; omega
  have h2 : ∃ z ∈ S, C B S z = C A S y := by
    by_contra h; push Not at h
    exact this ⟨hy, by have := hx.2.1; omega, h⟩
  obtain ⟨z, _, hz⟩ := h2
  obtain ⟨p, hp, q, hq, hpq⟩ := one_lt_card.1 (show 1 < #(C B S x) from hx.2.1)
  have hp' := hsub hp
  have hq' := hsub hq
  rw [← hz] at hp' hq'
  have := eq_of_two hB hpq (mem_C.1 hp).2 (mem_C.1 hq).2 (mem_C.1 hp').2 (mem_C.1 hq').2
  subst this
  exact hne hz.symm

/-- A new trace shares two points with no vertex of `S` in the other graph having a known trace. -/
theorem new_of_two (hA : Moore A k) (hB : Moore B k) {x y p p' q : V} (hx : x ∈ S) (hy : y ∈ S)
    (hpp : p ≠ p') (hp : p ∈ C B S x) (hp' : p' ∈ C B S x) (hq : q ∈ C B S x)
    (h1 : A.Adj y p) (h2 : A.Adj y p') (h3 : ¬ A.Adj y q) : New B A S y := by
  refine ⟨hy, one_lt_card.2 ⟨p, mem_C.2 ⟨(mem_C.1 hp).1, h1⟩, p', mem_C.2 ⟨(mem_C.1 hp').1, h2⟩,
    hpp⟩, fun z hz e => ?_⟩
  have a1 : p ∈ C B S z := e ▸ mem_C.2 ⟨(mem_C.1 hp).1, h1⟩
  have a2 : p' ∈ C B S z := e ▸ mem_C.2 ⟨(mem_C.1 hp').1, h2⟩
  have := eq_of_two hB hpp (mem_C.1 a1).2 (mem_C.1 a2).2 (mem_C.1 hp).2 (mem_C.1 hp').2
  subst this
  rw [e] at hq
  exact h3 (mem_C.1 hq).2

theorem card_adj (G : SimpleGraph V) (p : V) : #{y ∈ S | G.Adj y p} = #(I G S p) := by
  congr 1; ext y; simp [G.adj_comm]

/-- The lower count applied to a trace of `B`, cut by the vertices of `S` in `A`. -/
theorem lower (hA : Moore A k) (hB : Moore B k) (h : Agree A B S) {x : V} (hx : x ∈ S)
    (h2 : 2 ≤ #(C B S x)) (hn : ∀ y ∈ S, ¬ C B S x ⊆ C A S y) :
    3 ≤ #(C B S x) ∧ 3 * (#(C B S x) - 1) ≤ ∑ p ∈ C B S x, #(I B S p) ∧
    (∑ p ∈ C B S x, #(I B S p) ≤ 3 * (#(C B S x) - 1) ∨
        (6 ≤ #(C B S x) ∧ ∑ p ∈ C B S x, #(I B S p) ≤ 3 * (#(C B S x) - 1) + 1) →
      ∃ y ∈ S, ∃ q ∈ C B S x, ¬ A.Adj y q ∧ #(C B S x) - 1 ≤ #(I B S q) ∧
        ∀ p ∈ C B S x, p ≠ q → A.Adj y p ∧ 2 ≤ #(I B S p)) := by
  have e2 : ∑ p ∈ C B S x, #(I B S p) = ∑ p ∈ C B S x, #{y ∈ S | A.Adj y p} :=
    sum_congr rfl fun p hp => by rw [card_adj, card_I_eq hA hB h (mem_C.1 hp).1]
  have := linear_space (C B S x) S (fun y p => A.Adj y p) h2
    (fun p hp q hq hpq => share hA hB h (mem_C.1 hp).1 (mem_C.1 hq).1 hpq hx (mem_C.1 hp).2
      (mem_C.1 hq).2)
    (fun p q y z hpq a b c d => eq_of_two hA hpq a b c d)
    (fun y hy => by
      obtain ⟨p, hp, hp'⟩ := Finset.not_subset.1 (hn y hy)
      exact ⟨p, hp, fun h => hp' (mem_C.2 ⟨(mem_C.1 hp).1, h⟩)⟩)
  rw [e2]
  refine ⟨this.1, this.2.1, fun hle => ?_⟩
  obtain ⟨y, hy, q, hq, h3, h4, h5⟩ := this.2.2 hle
  refine ⟨y, hy, q, hq, h3, ?_, fun p hp hpq => ⟨(h5 p hp hpq).1, ?_⟩⟩
  · rw [card_adj] at h4; rwa [← card_I_eq hA hB h (mem_C.1 hq).1]
  · have := (h5 p hp hpq).2
    rw [card_adj] at this; rwa [← card_I_eq hA hB h (mem_C.1 hp).1]

theorem adj0 (hB : Moore B k) {x z : V} (hz : z ∈ I B S x) :
    z ≠ x ∧ ∀ p ∈ C B S x, ¬ B.Adj z p :=
  ⟨(mem_I.1 hz).2.ne', fun p hp h1 => hB.tri x z p (mem_I.1 hz).2 h1 (mem_C.1 hp).2⟩

/-- If every neighbour of `x` in `S` has another neighbour in `S`, the trace of `x` has few
incidences. -/
theorem noleaf (hB : Moore B k) {x : V} (hx : x ∈ S)
    (hcon : ∀ z ∈ I B S x, ∃ w ∈ I B S z, w ≠ x) :
    ∑ p ∈ C B S x, #(I B S p) + 2 * #(I B S x) + 1 ≤ #(C B S x) + #S := by
  choose! w hw hwx using hcon
  have hinj : Set.InjOn w (I B S x) := by
    intro z hz z' hz' e
    have a1 := hw z hz
    have a2 := hw z' hz'
    rw [← e] at a2
    exact (hB.quad x (w z) z z' (mem_I.1 hz).2 (mem_I.1 a1).2 (mem_I.1 hz').2
      (mem_I.1 a2).2).resolve_left (Ne.symm (hwx z hz))
  have hdis : Disjoint (I B S x) ((I B S x).image w) := by
    rw [disjoint_left]; intro y hy hy'
    obtain ⟨z, hz, rfl⟩ := mem_image.1 hy'
    exact hB.tri x z _ (mem_I.1 hz).2 (mem_I.1 (hw z hz)).2 (mem_I.1 hy).2
  have hu := upper hB hx (I B S x ∪ (I B S x).image w)
    (fun y hy => by
      rcases mem_union.1 hy with h1 | h1
      · exact (mem_I.1 h1).1
      · obtain ⟨z, hz, rfl⟩ := mem_image.1 h1; exact (mem_I.1 (hw z hz)).1)
    (fun y hy => by
      rcases mem_union.1 hy with h1 | h1
      · exact adj0 hB h1
      · obtain ⟨z, hz, rfl⟩ := mem_image.1 h1
        refine ⟨hwx z hz, fun p hp h2 => ?_⟩
        rcases hB.quad x (w z) z p (mem_I.1 hz).2 (mem_I.1 (hw z hz)).2 (mem_C.1 hp).2 h2.symm
          with h3 | h3
        · exact hwx z hz h3.symm
        · exact (mem_C.1 hp).1 (h3 ▸ (mem_I.1 hz).1))
  rw [card_union_of_disjoint hdis, card_image_of_injOn hinj] at hu
  simp only [card_adj] at hu
  omega

/-- A neighbour `z` in `S` of a largest new `x` with no other neighbour in `S` is itself new. -/
theorem leaf (hA : Moore A k) (hB : Moore B k) (h : Agree A B S) (hk : 3 ≤ k) {x z : V}
    (hx : New A B S x) (hnx : ∀ y ∈ S, ¬ C B S x ⊆ C A S y)
    (hm2 : ∀ y, New A B S y → #(C B S y) ≤ #(C B S x)) (hz : z ∈ I B S x)
    (hz1 : ∀ w ∈ I B S z, w = x) :
    New A B S z ∧ I B S x = {z} ∧ I B S z = {x} := by
  have hdx := card_C_add (S := S) hB x
  obtain ⟨hzS, hxz⟩ := mem_I.1 hz
  have hIz : I B S z = {x} := by
    ext w; rw [mem_singleton]
    exact ⟨hz1 w, fun e => e ▸ mem_I.2 ⟨hx.1, hxz.symm⟩⟩
  have hdz := card_C_add (S := S) hB z
  rw [hIz, card_singleton] at hdz
  -- its trace is new
  have hzN : New A B S z := by
    refine ⟨hzS, by omega, fun y hy e => ?_⟩
    have hdy := card_C_add (S := S) hA y
    rw [e] at hdy
    obtain ⟨u, hu⟩ := card_eq_one.1 (show #(I A S y) = 1 by omega)
    have huS : u ∈ I A S y := by rw [hu]; simp
    refine hnx u (mem_I.1 huS).1 fun p hp => ?_
    obtain ⟨hpS, hxp⟩ := mem_C.1 hp
    have hpz : ¬ B.Adj z p := (adj0 hB hz).2 p hp
    have hpy : ¬ A.Adj y p := fun h1 => hpz (mem_C.1 (e ▸ mem_C.2 ⟨hpS, h1⟩ : p ∈ C B S z)).2
    obtain ⟨w, hw1, hw2⟩ := hA.diam y p (by rintro rfl; exact hpS hy) hpy
    by_cases hwS : w ∈ S
    · have : w ∈ I A S y := mem_I.2 ⟨hwS, hw1⟩
      rw [hu, mem_singleton] at this
      subst this; exact mem_C.2 ⟨hpS, hw2⟩
    · have h1 : w ∈ C B S z := e ▸ mem_C.2 ⟨hwS, hw1⟩
      rcases hB.quad z p w x (mem_C.1 h1).2 ((h w p hwS hpS).1 hw2) hxz.symm hxp with h2 | h2
      · exact absurd (h2 ▸ hzS) hpS
      · exact absurd (h2 ▸ hx.1) hwS
  have hmz := hm2 z hzN
  have hIx : I B S x = {z} := by
    obtain ⟨u, hu⟩ := card_eq_one.1 (show #(I B S x) = 1 by
      have : 0 < #(I B S x) := card_pos.2 ⟨z, hz⟩
      omega)
    rw [hu] at hz ⊢; rw [mem_singleton.1 hz]
  exact ⟨hzN, hIx, hIz⟩

/-- `p` and `q` are points, each with exactly `k-1` neighbours in `S`, and none in common. -/
def Pair (G : SimpleGraph V) (S : Finset V) (k : ℕ) : Prop :=
  ∃ p q, p ∉ S ∧ q ∉ S ∧ p ≠ q ∧ #(I G S p) = k - 1 ∧ #(I G S q) = k - 1 ∧
    ∀ y ∈ S, G.Adj y p → ¬ G.Adj y q

theorem Pair.symm (hA : Moore A k) (hB : Moore B k) (h : Agree A B S) (hp : Pair B S k) :
    Pair A S k := by
  obtain ⟨p, q, hp, hq, hpq, h1, h2, h3⟩ := hp
  refine ⟨p, q, hp, hq, hpq, by rwa [card_I_eq hA hB h hp], by rwa [card_I_eq hA hB h hq], ?_⟩
  intro y hy h4 h5
  obtain ⟨z, hz, h6, h7⟩ := share hB hA h.symm hp hq hpq hy h4 h5
  exact h3 z hz h6 h7

/-- The case of an isolated edge `xz` inside `S`. -/
theorem isolated (hA : Moore A k) (hB : Moore B k) (h : Agree A B S) (hk : 7 ≤ k)
    (hS : #S + 2 ≤ 2 * k) {x z : V} (hx : New A B S x)
    (hm1 : ∀ y, New B A S y → #(C A S y) ≤ #(C B S x)) (hzN : New A B S z)
    (hIx : I B S x = {z}) (hIz : I B S z = {x}) : Pair A S k := by
  have hdx := card_C_add (S := S) hB x
  have hdz := card_C_add (S := S) hB z
  rw [hIx, card_singleton] at hdx
  rw [hIz, card_singleton] at hdz
  have hz : z ∈ I B S x := by rw [hIx]; simp
  have hz1 : ∀ w ∈ I B S z, w = x := fun w hw => by rw [hIz] at hw; simpa using hw
  obtain ⟨hzS, hxz⟩ := mem_I.1 hz
  have hnx := fun y hy => not_subset hB hx hm1 (y := y) hy
  have hlx := lower hA hB h hx.1 hx.2.1 hnx
  have hnz := fun y hy => not_subset hB hzN (fun y h1 => by have := hm1 y h1; omega) (y := y) hy
  have hlz := lower hA hB h hzS hzN.2.1 hnz
  have ux := upper hB hx.1 {z} (by simpa using hzS) (by simpa using adj0 hB hz)
  have uz := upper hB hzS {x} (by simpa using hx.1) (by
    simpa using ⟨hxz.ne, fun p (_ : p ∉ S) (h1 : B.Adj z p) => fun h2 => hB.tri x z p hxz h1 h2⟩)
  rw [card_singleton] at ux uz
  simp only [card_adj] at ux uz
  obtain ⟨y, hy, q, hq, hyq, hqc, hL⟩ := hlx.2.2 (.inr ⟨by omega, by omega⟩)
  obtain ⟨_, _, q1, hq1, _, hq1c, _⟩ := hlz.2.2 (.inr ⟨by omega, by omega⟩)
  have hf : ∀ p ∈ C B S x, 2 ≤ #(I B S p) := fun p hp => by
    by_cases e : p = q
    · subst e; omega
    · exact (hL p hp e).2
  obtain ⟨hqS, hxq⟩ := mem_C.1 hq
  obtain ⟨hq1S, hzq1⟩ := mem_C.1 hq1
  have hxq1 : ¬ B.Adj x q1 := fun h1 => hB.tri x z q1 hxz hzq1 h1
  have hq1C : q1 ∉ C B S x := fun h1 => hxq1 (mem_C.1 h1).2
  have hqq1 : q ≠ q1 := by rintro rfl; exact hq1C hq
  have hzq : ¬ B.Adj z q := (adj0 hB hz).2 q hq
  have tq : #(I B S q) ≤ k - 1 := by
    have := sum_ge (T := {q}) (by simpa using hq) hf
    rw [sum_singleton, card_singleton] at this; omega
  have big : ∀ G : SimpleGraph V, ∀ p, p ∉ S → Moore G k → (∃ r ∉ S, G.Adj p r) →
      #(I G S p) ≤ k - 1 := by
    intro G p _ hG ⟨r, hr, hpr⟩
    have h1 := card_C_add (S := S) hG p
    have : 0 < #(C G S p) := card_pos.2 ⟨r, mem_C.2 ⟨hr, hpr⟩⟩
    omega
  by_cases hyq1 : A.Adj y q1
  · -- `y` is adjacent to `q1`: then `q` and `q1` are the required pair
    have hs : ∀ p ∈ (C B S x).erase q, ∃ b ∈ S, B.Adj b p ∧ B.Adj b q1 := by
      intro p hp
      obtain ⟨hpq, hp⟩ := mem_erase.1 hp
      exact share hB hA h.symm (mem_C.1 hp).1 hq1S (by rintro rfl; exact hq1C hp) hy
        (hL p hp hpq).1 hyq1
    choose! b hb hb1 hb2 using hs
    have hbx : ∀ p ∈ (C B S x).erase q, b p ≠ x := fun p hp e => hxq1 (e ▸ hb2 p hp)
    have hinj : Set.InjOn b ((C B S x).erase q) := by
      intro p hp p' hp' e
      by_contra hne
      have h1 := hb1 p' hp'
      rw [← e] at h1
      exact hbx p hp (eq_of_two hB hne (hb1 p hp) h1 (mem_C.1 (mem_erase.1 hp).2).2
        (mem_C.1 (mem_erase.1 hp').2).2)
    have hsub : insert z (((C B S x).erase q).image b) ⊆ I B S q1 := by
      intro u hu
      rcases mem_insert.1 hu with h1 | h1
      · rw [h1]; exact mem_I.2 ⟨hzS, hzq1.symm⟩
      · obtain ⟨p, hp, rfl⟩ := mem_image.1 h1; exact mem_I.2 ⟨hb p hp, (hb2 p hp).symm⟩
    have hzn : z ∉ ((C B S x).erase q).image b := by
      intro h1
      obtain ⟨p, hp, e⟩ := mem_image.1 h1
      exact (adj0 hB hz).2 p (mem_erase.1 hp).2 (e ▸ hb1 p hp)
    have hcard : #(insert z (((C B S x).erase q).image b)) = k - 1 := by
      rw [card_insert_of_notMem hzn, card_image_of_injOn hinj, card_erase_of_mem hq]; omega
    have tq1 : #(I B S q1) ≤ k - 1 := by
      have hf1 : ∀ p ∈ C B S z, 2 ≤ #(I B S p) := by
        obtain ⟨_, _, q2, hq2, _, hq2c, h5⟩ := hlz.2.2 (.inr ⟨by omega, by omega⟩)
        intro p hp
        by_cases e : p = q2
        · subst e; omega
        · exact (h5 p hp e).2
      have := sum_ge (T := {q1}) (by simpa using hq1) hf1
      rw [sum_singleton, card_singleton] at this; omega
    have heq : insert z (((C B S x).erase q).image b) = I B S q1 :=
      eq_of_subset_of_card_le hsub (by omega)
    have hdisB : ∀ u ∈ S, B.Adj u q → ¬ B.Adj u q1 := by
      intro u hu h1 h2
      have : u ∈ I B S q1 := mem_I.2 ⟨hu, h2.symm⟩
      rw [← heq] at this
      rcases mem_insert.1 this with e | h3
      · exact hzq (e ▸ h1)
      · obtain ⟨p, hp, e⟩ := mem_image.1 h3
        obtain ⟨hpq, hpC⟩ := mem_erase.1 hp
        refine hbx p hp (eq_of_two hB hpq (hb1 p hp) ?_ (mem_C.1 hpC).2 hxq)
        rw [e]; exact h1
    have hdisA : ∀ u ∈ S, A.Adj u q → ¬ A.Adj u q1 := by
      intro u hu h1 h2
      obtain ⟨v, hv, h3, h4⟩ := share hB hA h.symm hqS hq1S hqq1 hu h1 h2
      exact hdisB v hv h3 h4
    have hq1k : #(I A S q1) = k - 1 := by
      rw [card_I_eq hA hB h hq1S, ← heq, hcard]
    refine ⟨q, q1, hqS, hq1S, hqq1, ?_, hq1k, hdisA⟩
    rw [card_I_eq hA hB h hqS]
    by_contra htq
    -- otherwise every neighbour of `q` in `S` is joined to `y` through a point
    have hs : ∀ p ∈ (C B S x).erase q, ∃ e ∈ S, A.Adj e p ∧ A.Adj e q := by
      intro p hp
      obtain ⟨hpq, hp⟩ := mem_erase.1 hp
      exact share hA hB h (mem_C.1 hp).1 hqS hpq hx.1 (mem_C.1 hp).2 hxq
    choose! e he he1 he2 using hs
    have hey : ∀ p ∈ (C B S x).erase q, e p ≠ y := fun p hp e1 => hyq (e1 ▸ he2 p hp)
    have heinj : Set.InjOn e ((C B S x).erase q) := by
      intro p hp p' hp' e1
      by_contra hne
      have h1 := he1 p' hp'
      rw [← e1] at h1
      obtain ⟨a1, a2⟩ := mem_erase.1 hp
      obtain ⟨a3, a4⟩ := mem_erase.1 hp'
      exact hey p hp (eq_of_two hA hne (he1 p hp) h1 (hL p a2 a1).1 (hL p' a4 a3).1)
    have hesub : ((C B S x).erase q).image e = I A S q := by
      refine eq_of_subset_of_card_le (fun u hu => ?_) ?_
      · obtain ⟨p, hp, rfl⟩ := mem_image.1 hu; exact mem_I.2 ⟨he p hp, (he2 p hp).symm⟩
      · rw [card_image_of_injOn heinj, card_erase_of_mem hq, card_I_eq hA hB h hqS]; omega
    obtain ⟨u, hu1, hu2⟩ := hA.diam y q (by rintro rfl; exact hqS hy) hyq
    by_cases huS : u ∈ S
    · have : u ∈ I A S q := mem_I.2 ⟨huS, hu2.symm⟩
      rw [← hesub] at this
      obtain ⟨p, hp, rfl⟩ := mem_image.1 this
      obtain ⟨a1, a2⟩ := mem_erase.1 hp
      exact hA.tri y (e p) p hu1 (he1 p hp) (hL p a2 a1).1
    · have hyN : New B A S y := by
        obtain ⟨p, hp, p', hp', hpp⟩ := one_lt_card.1
          (show 1 < #((C B S x).erase q) by rw [card_erase_of_mem hq]; omega)
        obtain ⟨a1, a2⟩ := mem_erase.1 hp
        obtain ⟨a3, a4⟩ := mem_erase.1 hp'
        exact new_of_two hA hB hx.1 hy hpp a2 a4 hq (hL p a2 a1).1 (hL p' a4 a3).1 hyq
      have huB : B.Adj u q := (h u q huS hqS).1 hu2
      have huC : u ∉ (C B S x).erase q := fun h1 =>
        hB.tri x u q (mem_C.1 (mem_erase.1 h1).2).2 huB hxq
      have huq1 : q1 ∉ insert u ((C B S x).erase q) := by
        intro h1
        rcases mem_insert.1 h1 with h1 | h1
        · subst h1
          rcases hB.quad q z x q1 hxq.symm hxz huB.symm hzq1.symm with h2 | h2
          · exact hqS (h2 ▸ hzS)
          · exact hq1S (h2 ▸ hx.1)
        · exact hq1C (mem_erase.1 h1).2
      have h1 : insert q1 (insert u ((C B S x).erase q)) ⊆ C A S y := by
        intro v hv
        rcases mem_insert.1 hv with h1 | h1
        · rw [h1]; exact mem_C.2 ⟨hq1S, hyq1⟩
        rcases mem_insert.1 h1 with h1 | h1
        · rw [h1]; exact mem_C.2 ⟨huS, hu1⟩
        · obtain ⟨a1, a2⟩ := mem_erase.1 h1
          exact mem_C.2 ⟨(mem_C.1 a2).1, (hL v a2 a1).1⟩
      have h2 := card_le_card h1
      rw [card_insert_of_notMem huq1, card_insert_of_notMem huC, card_erase_of_mem hq] at h2
      have := hm1 y hyN
      omega
  exfalso
  -- every other neighbour of `q1` in `S` shares a point with `x`
  have hs : ∀ u ∈ (I B S q1).erase z, ∃ p ∈ C B S x, B.Adj u p := by
    intro u hu
    obtain ⟨huz, hu⟩ := mem_erase.1 hu
    obtain ⟨huS, hu1⟩ := mem_I.1 hu
    have hux : ¬ B.Adj x u := fun h1 => huz (by
      have : u ∈ I B S x := mem_I.2 ⟨huS, h1⟩
      rw [hIx] at this; simpa using this)
    obtain ⟨p, hp1, hp2⟩ := hB.diam x u (by rintro rfl; exact hxq1 hu1.symm) hux
    refine ⟨p, mem_C.2 ⟨fun hpS => ?_, hp1⟩, hp2.symm⟩
    have h1 : p ∈ I B S x := mem_I.2 ⟨hpS, hp1⟩
    rw [hIx, mem_singleton] at h1
    subst h1
    have h2 := hz1 u (mem_I.2 ⟨huS, hp2⟩)
    exact hxq1 (h2 ▸ hu1.symm)
  choose! r hr hr1 using hs
  have hrinj : Set.InjOn r ((I B S q1).erase z) := by
    intro u hu u' hu' e
    have h1 := hr1 u' hu'
    rw [← e] at h1
    exact (hB.quad (r u) q1 u u' (hr1 u hu).symm (mem_I.1 (mem_erase.1 hu).2).2.symm h1.symm
      (mem_I.1 (mem_erase.1 hu').2).2.symm).resolve_left fun h2 => hq1C (h2 ▸ hr u hu)
  have hcard : 1 < #((((I B S q1).erase z).image r).erase q) := by
    have h1 := pred_card_le_card_erase (s := ((I B S q1).erase z).image r) (a := q)
    rw [card_image_of_injOn hrinj, card_erase_of_mem (mem_I.2 ⟨hzS, hzq1.symm⟩)] at h1
    omega
  obtain ⟨p1, hp1, p2, hp2, hp12⟩ := one_lt_card.1 hcard
  -- all but one of these points are on exactly two lines
  have hl0 : ∃ l0, ∀ p ∈ C B S x, p ≠ q → p ≠ l0 → #(I A S p) ≤ 2 := by
    by_contra hcon
    push Not at hcon
    obtain ⟨p, hp, hpq, _, hp3⟩ := hcon q
    obtain ⟨p', hp', hpq', hpp, hp3'⟩ := hcon p
    rw [card_I_eq hA hB h (mem_C.1 hp).1] at hp3
    rw [card_I_eq hA hB h (mem_C.1 hp').1] at hp3'
    have h1 : ({q, p, p'} : Finset V) ⊆ C B S x := by
      intro v hv
      simp only [mem_insert, mem_singleton] at hv
      rcases hv with rfl | rfl | rfl <;> assumption
    have h2 := sum_ge h1 hf
    rw [card_eq_three.2 ⟨q, p, p', hpq.symm, hpq'.symm, hpp.symm, rfl⟩,
      sum_insert (by simp [hpq.symm, hpq'.symm]), sum_pair hpp.symm] at h2
    omega
  obtain ⟨l0, hl0⟩ := hl0
  have hcard : 1 < #(((((I B S q1).erase z).image r).erase q).erase l0) := by
    have h1 := pred_card_le_card_erase (s := ((I B S q1).erase z).image r) (a := q)
    have h2 := pred_card_le_card_erase (s := (((I B S q1).erase z).image r).erase q) (a := l0)
    rw [card_image_of_injOn hrinj, card_erase_of_mem (mem_I.2 ⟨hzS, hzq1.symm⟩)] at h1
    omega
  obtain ⟨p1, hp1, p2, hp2, hp12⟩ := one_lt_card.1 hcard
  -- each such point meets `q1` in `A` at a common neighbour of `q` and `q1`
  have key : ∀ p ∈ ((((I B S q1).erase z).image r).erase q).erase l0,
      A.Adj y p ∧ ∃ e, A.Adj e p ∧ A.Adj e q ∧ A.Adj e q1 := by
    intro p hp
    obtain ⟨hpl, hp⟩ := mem_erase.1 hp
    obtain ⟨hpq, hp⟩ := mem_erase.1 hp
    obtain ⟨u, hu, rfl⟩ := mem_image.1 hp
    have hpC := hr u hu
    have hyp := (hL _ hpC hpq).1
    have h2 := hl0 _ hpC hpq hpl
    refine ⟨hyp, ?_⟩
    have hpS := (mem_C.1 hpC).1
    obtain ⟨e, he, he1, he2⟩ := share hA hB h hpS hq1S (by rintro h1; exact hq1C (h1 ▸ hpC))
      (mem_I.1 (mem_erase.1 hu).2).1 (hr1 u hu) (mem_I.1 (mem_erase.1 hu).2).2.symm
    obtain ⟨e', he', he1', he2'⟩ := share hA hB h hpS hqS hpq hx.1 (mem_C.1 hpC).2 hxq
    have hey : e ≠ y := by rintro rfl; exact hyq1 he2
    have hey' : e' ≠ y := by rintro rfl; exact hyq he2'
    have : e = e' := by
      by_contra hne
      have h3 : ({y, e, e'} : Finset V) ⊆ I A S (r u) := by
        intro v hv
        simp only [mem_insert, mem_singleton] at hv
        rcases hv with rfl | rfl | rfl
        exacts [mem_I.2 ⟨hy, hyp.symm⟩, mem_I.2 ⟨he, he1.symm⟩, mem_I.2 ⟨he', he1'.symm⟩]
      have := card_le_card h3
      rw [card_eq_three.2 ⟨y, e, e', hey.symm, hey'.symm, hne, rfl⟩] at this
      omega
    subst this
    exact ⟨e, he1, he2', he2⟩
  obtain ⟨a1, e1, b1, c1, d1⟩ := key p1 hp1
  obtain ⟨a2, e2, b2, c2, d2⟩ := key p2 hp2
  have : e1 = e2 := eq_of_two hA hqq1 c1 d1 c2 d2
  subst this
  have := eq_of_two hA hp12 a1 a2 b1 b2
  subst this
  exact hyq c1

/-- The case without an isolated edge. -/
theorem near_pencil (hA : Moore A k) (hB : Moore B k) (h : Agree A B S) (hk : 7 ≤ k)
    (hS : #S + 2 ≤ 2 * k) {x : V} (hx : New A B S x)
    (hm1 : ∀ y, New B A S y → #(C A S y) ≤ #(C B S x))
    (hm2 : ∀ y, New A B S y → #(C B S y) ≤ #(C B S x))
    (hcon : ∀ z ∈ I B S x, ∃ w ∈ I B S z, w ≠ x) : Pair A S k := by
  have hdx := card_C_add (S := S) hB x
  have hnx := fun y hy => not_subset hB hx hm1 (y := y) hy
  have hlx := lower hA hB h hx.1 hx.2.1 hnx
  have hux := noleaf hB hx.1 hcon
  obtain ⟨y, hy, q, hq, hyq, hqc, hL⟩ := hlx.2.2 (.inl (by omega))
  have hf : ∀ p ∈ C B S x, 2 ≤ #(I B S p) := fun p hp => by
    by_cases e : p = q
    · subst e; omega
    · exact (hL p hp e).2
  obtain ⟨hqS, hxq⟩ := mem_C.1 hq
  have tq : #(I A S q) = #(C B S x) - 1 := by
    have := sum_ge (T := {q}) (by simpa using hq) hf
    rw [sum_singleton, card_singleton] at this
    rw [card_I_eq hA hB h hqS]; omega
  set L := (C B S x).erase q with hLdef
  have cL : #L = #(C B S x) - 1 := card_erase_of_mem hq
  have hL1 : ∀ p ∈ L, p ∉ S ∧ B.Adj x p ∧ A.Adj y p := fun p hp => by
    obtain ⟨a1, a2⟩ := mem_erase.1 hp
    exact ⟨(mem_C.1 a2).1, (mem_C.1 a2).2, (hL p a2 a1).1⟩
  obtain ⟨l, hl, l', hl', hll⟩ := one_lt_card.1 (show 1 < #L by omega)
  have hyN : New B A S y := new_of_two hA hB hx.1 hy hll (mem_erase.1 hl).2 (mem_erase.1 hl').2 hq
    (hL1 l hl).2.2 (hL1 l' hl').2.2 hyq
  -- the neighbours of `q` in `S` correspond to the points of `L`
  have hs : ∀ p ∈ L, ∃ e ∈ S, A.Adj e p ∧ A.Adj e q := fun p hp =>
    share hA hB h (hL1 p hp).1 hqS (mem_erase.1 hp).1 hx.1 (hL1 p hp).2.1 hxq
  choose! e he he1 he2 using hs
  have hey : ∀ p ∈ L, e p ≠ y := fun p hp e1 => hyq (e1 ▸ he2 p hp)
  have heinj : Set.InjOn e L := by
    intro p hp p' hp' e1
    by_contra hne
    have h1 := he1 p' hp'
    rw [← e1] at h1
    exact hey p hp (eq_of_two hA hne (he1 p hp) h1 (hL1 p hp).2.2 (hL1 p' hp').2.2)
  have hesub : L.image e = I A S q := by
    refine eq_of_subset_of_card_le (fun u hu => ?_) ?_
    · obtain ⟨p, hp, rfl⟩ := mem_image.1 hu; exact mem_I.2 ⟨he p hp, (he2 p hp).symm⟩
    · rw [card_image_of_injOn heinj, tq, cL]
  have hyv : ∀ v ∈ S, A.Adj y v → ¬ A.Adj v q := by
    intro v hv h1 h2
    have : v ∈ I A S q := mem_I.2 ⟨hv, h2.symm⟩
    rw [← hesub] at this
    obtain ⟨p, hp, rfl⟩ := mem_image.1 this
    exact hA.tri y (e p) p h1 (he1 p hp) (hL1 p hp).2.2
  -- `y` has exactly one more point `g`, adjacent to `q`
  obtain ⟨g, hg1, hg2⟩ := hA.diam y q (by rintro rfl; exact hqS hy) hyq
  have hgS : g ∉ S := fun hgS => hyv g hgS hg1 hg2
  have hgqB : B.Adj g q := (h g q hgS hqS).1 hg2
  have hgL : g ∉ L := fun h1 => hB.tri x g q (hL1 g h1).2.1 hgqB hxq
  have hyC : insert g L = C A S y := by
    refine eq_of_subset_of_card_le (fun v hv => ?_) ?_
    · rcases mem_insert.1 hv with h1 | h1
      · rw [h1]; exact mem_C.2 ⟨hgS, hg1⟩
      · exact mem_C.2 ⟨(hL1 v h1).1, (hL1 v h1).2.2⟩
    · rw [card_insert_of_notMem hgL, cL]; have := hm1 y hyN; omega
  have cy : #(C A S y) = #(C B S x) := by
    rw [← hyC, card_insert_of_notMem hgL, cL]; omega
  have hdy := card_C_add (S := S) hA y
  -- an isolated edge at `y` is the other case
  by_cases hleaf : ∃ z ∈ I A S y, ∀ w ∈ I A S z, w = y
  · obtain ⟨z, hz, hz1⟩ := hleaf
    have hny := fun u hu => not_subset hA hyN (fun u h1 => by have := hm2 u h1; omega) (y := u) hu
    obtain ⟨a1, a2, a3⟩ := leaf hB hA h.symm (by omega) hyN hny
      (fun u h1 => by have := hm1 u h1; omega) hz hz1
    exact (isolated hB hA h.symm hk hS hyN (fun u h1 => by have := hm2 u h1; omega) a1 a2 a3).symm
      hA hB h
  push Not at hleaf
  have huy := noleaf hA hy hleaf
  have hxg : ¬ B.Adj x g := fun h1 => hB.tri x g q h1 hgqB hxq
  -- `g` has as many neighbours in `S` as `q`
  have hs : ∀ p ∈ L, ∃ b ∈ S, B.Adj b p ∧ B.Adj b g := fun p hp =>
    share hB hA h.symm (hL1 p hp).1 hgS (by rintro rfl; exact hgL hp) hy (hL1 p hp).2.2 hg1
  choose! b hb hb1 hb2 using hs
  have hbinj : Set.InjOn b L := by
    intro p hp p' hp' e1
    by_contra hne
    have h1 := hb1 p' hp'
    rw [← e1] at h1
    have := eq_of_two hB hne (hb1 p hp) h1 (hL1 p hp).2.1 (hL1 p' hp').2.1
    exact hxg (this ▸ hb2 p hp)
  have hLA : ∀ p ∈ L, 2 ≤ #(I A S p) := fun p hp => by
    rw [card_I_eq hA hB h (hL1 p hp).1]; exact hf p (mem_erase.1 hp).2
  have tg : #(C B S x) - 1 ≤ #(I A S g) := by
    rw [card_I_eq hA hB h hgS, ← cL, ← card_image_of_injOn hbinj]
    refine card_le_card fun u hu => ?_
    obtain ⟨p, hp, rfl⟩ := mem_image.1 hu
    exact mem_I.2 ⟨hb p hp, (hb2 p hp).symm⟩
  have tg' : #(I A S g) = #(C B S x) - 1 := by
    have h2 : #L * 2 ≤ ∑ p ∈ L, #(I A S p) := card_nsmul_le_sum _ _ _ hLA
    rw [← hyC, sum_insert hgL, card_insert_of_notMem hgL] at huy
    omega
  have hdisj : ∀ u ∈ S, A.Adj u q → ¬ A.Adj u g := fun u _ h1 h2 => hA.tri u g q h2 hg2 h1
  have hgq : g ≠ q := hg2.ne
  rcases Nat.eq_zero_or_pos #(I B S x) with hd | hd
  · exact ⟨q, g, hqS, hgS, hgq.symm, by omega, by omega, hdisj⟩
  exfalso
  -- the rest of `S`
  have d1 : Disjoint (I A S q) (I A S g) := by
    rw [disjoint_left]; intro u h1 h2
    exact hdisj u (mem_I.1 h1).1 (mem_I.1 h1).2.symm (mem_I.1 h2).2.symm
  have d2 : Disjoint (I A S q ∪ I A S g) (I A S y) := by
    rw [disjoint_left]; intro u h1 h2
    obtain ⟨huS, hyu⟩ := mem_I.1 h2
    rcases mem_union.1 h1 with h1 | h1
    · exact hyv u huS hyu (mem_I.1 h1).2.symm
    · exact hA.tri y u g hyu (mem_I.1 h1).2.symm hg1
  set R := S \ (I A S q ∪ I A S g ∪ I A S y) with hR
  have hsubS : I A S q ∪ I A S g ∪ I A S y ⊆ S := by
    intro u hu
    simp only [mem_union, mem_I] at hu
    rcases hu with (h1 | h1) | h1 <;> exact h1.1
  have cR : #R ≤ #(I B S x) := by
    have h1 := card_sdiff_add_card_eq_card hsubS
    rw [← hR] at h1
    rw [card_union_of_disjoint d2, card_union_of_disjoint d1, tq, tg'] at h1
    omega
  -- every neighbour of `y` in `S` is adjacent to another point of `q`
  have hpt : ∀ v ∈ I A S y, ∃ c ∈ (C A S q).erase g, A.Adj v c := by
    have hc : ∀ c ∈ (C A S q).erase g, ∃ v ∈ I A S y, A.Adj v c := by
      intro c hc
      obtain ⟨c1, c2⟩ := mem_erase.1 hc
      obtain ⟨c3, c4⟩ := mem_C.1 c2
      have c5 : ¬ A.Adj y c := fun h1 => by
        have : c ∈ C A S y := mem_C.2 ⟨c3, h1⟩
        rw [← hyC] at this
        rcases mem_insert.1 this with h2 | h2
        · exact c1 h2
        · exact hB.tri x c q (hL1 c h2).2.1 ((h c q c3 hqS).1 c4.symm) hxq
      obtain ⟨v, v1, v2⟩ := hA.diam y c (by rintro rfl; exact c3 hy) c5
      refine ⟨v, mem_I.2 ⟨?_, v1⟩, v2⟩
      by_contra hvS
      have : v ∈ C A S y := mem_C.2 ⟨hvS, v1⟩
      rw [← hyC] at this
      rcases mem_insert.1 this with h2 | h2
      · subst h2; exact hA.tri q v c hg2.symm v2 c4
      · rcases hA.quad v q c (e v) v2 c4.symm (he1 v h2).symm (he2 v h2) with h3 | h3
        · exact (mem_erase.1 h2).1 h3
        · exact c3 (h3 ▸ he v h2)
    choose! v hv hv1 using hc
    have hvinj : Set.InjOn v ((C A S q).erase g) := by
      intro c hc c' hc' e1
      by_contra hne
      have h1 := hv1 c' hc'
      rw [← e1] at h1
      have := eq_of_two hA hne (hv1 c hc) h1 (mem_C.1 (mem_erase.1 hc).2).2
        (mem_C.1 (mem_erase.1 hc').2).2
      exact hqS (this ▸ (mem_I.1 (hv c hc)).1)
    have hdq := card_C_add (S := S) hA q
    have hgq' : g ∈ C A S q := mem_C.2 ⟨hgS, hg2.symm⟩
    have heq : ((C A S q).erase g).image v = I A S y := by
      refine eq_of_subset_of_card_le (fun u hu => ?_) ?_
      · obtain ⟨c, hc, rfl⟩ := mem_image.1 hu; exact hv c hc
      · rw [card_image_of_injOn hvinj, card_erase_of_mem hgq']; omega
    intro u hu
    rw [← heq] at hu
    obtain ⟨c, hc, rfl⟩ := mem_image.1 hu
    exact ⟨c, hc, hv1 c hc⟩
  -- so every neighbour of `q` in `S` is adjacent to all of `R`
  have hall : ∀ p ∈ L, I A S (e p) = R := by
    intro p hp
    have heN : New B A S (e p) := by
      refine ⟨he p hp, one_lt_card.2 ⟨p, mem_C.2 ⟨(hL1 p hp).1, he1 p hp⟩, q,
        mem_C.2 ⟨hqS, he2 p hp⟩, (mem_erase.1 hp).1⟩, fun u _ h1 => ?_⟩
      have a1 : p ∈ C B S u := h1 ▸ mem_C.2 ⟨(hL1 p hp).1, he1 p hp⟩
      have a2 : q ∈ C B S u := h1 ▸ mem_C.2 ⟨hqS, he2 p hp⟩
      have := eq_of_two hB (mem_erase.1 hp).1 (mem_C.1 a1).2 (mem_C.1 a2).2 (hL1 p hp).2.1 hxq
      subst this
      have b1 : l ∈ C A S (e p) := h1 ▸ (mem_erase.1 hl).2
      have b2 : l' ∈ C A S (e p) := h1 ▸ (mem_erase.1 hl').2
      exact hey p hp (eq_of_two hA hll (mem_C.1 b1).2 (mem_C.1 b2).2 (hL1 l hl).2.2
        (hL1 l' hl').2.2)
    have h1 := hm1 _ heN
    have h2 := card_C_add (S := S) hA (e p)
    refine eq_of_subset_of_card_le (fun u hu => ?_) (by omega)
    obtain ⟨huS, hu1⟩ := mem_I.1 hu
    simp only [hR, mem_sdiff, mem_union, not_or]
    refine ⟨huS, ⟨fun h3 => ?_, fun h3 => ?_⟩, fun h3 => ?_⟩
    · exact hA.tri (e p) u q hu1 (mem_I.1 h3).2.symm (he2 p hp)
    · rcases hA.quad (e p) g u q hu1 (mem_I.1 h3).2.symm (he2 p hp) hg2.symm with h4 | h4
      · exact hgS (h4 ▸ he p hp)
      · exact hqS (h4 ▸ huS)
    · obtain ⟨c, hc, hc1⟩ := hpt u h3
      obtain ⟨c3, c4⟩ := mem_C.1 (mem_erase.1 hc).2
      rcases hA.quad u q (e p) c hu1.symm (he2 p hp) hc1 c4.symm with h4 | h4
      · exact hqS (h4 ▸ huS)
      · exact c3 (h4 ▸ he p hp)
  have hRpos : 0 < #R := by
    rw [← hall l hl]
    have : k ≤ #(C B S x) + #(I A S (e l)) := by
      have h2 := card_C_add (S := S) hA (e l)
      have h3 := card_le_card (s := I A S (e l)) (t := S) fun u hu => (mem_I.1 hu).1
      have h4 : 2 ≤ #(C A S (e l)) := one_lt_card.2 ⟨l, mem_C.2 ⟨(hL1 l hl).1, he1 l hl⟩, q,
        mem_C.2 ⟨hqS, he2 l hl⟩, (mem_erase.1 hl).1⟩
      have h5 : New B A S (e l) := by
        refine ⟨he l hl, h4, fun u _ h1 => ?_⟩
        have a1 : l ∈ C B S u := h1 ▸ mem_C.2 ⟨(hL1 l hl).1, he1 l hl⟩
        have a2 : q ∈ C B S u := h1 ▸ mem_C.2 ⟨hqS, he2 l hl⟩
        have := eq_of_two hB (mem_erase.1 hl).1 (mem_C.1 a1).2 (mem_C.1 a2).2 (hL1 l hl).2.1 hxq
        subst this
        have b2 : l' ∈ C A S (e l) := h1 ▸ (mem_erase.1 hl').2
        exact hey l hl (eq_of_two hA hll (he1 l hl) (mem_C.1 b2).2 (hL1 l hl).2.2
          (hL1 l' hl').2.2)
      have := hm1 _ h5; omega
    omega
  obtain ⟨r, hr⟩ := card_pos.1 hRpos
  have r1 : r ∈ I A S (e l) := by rw [hall l hl]; exact hr
  have r2 : r ∈ I A S (e l') := by rw [hall l' hl']; exact hr
  have := hA.quad (e l) (e l') r q (mem_I.1 r1).2 (mem_I.1 r2).2.symm (he2 l hl) (he2 l' hl').symm
  rcases this with h1 | h1
  · exact hll (heinj hl hl' h1)
  · exact hqS (h1 ▸ (mem_I.1 r1).1)

/-- A largest new trace exists only for a pair set. -/
theorem largest (hA : Moore A k) (hB : Moore B k) (h : Agree A B S) (hk : 7 ≤ k)
    (hS : #S + 2 ≤ 2 * k) {x : V} (hx : New A B S x)
    (hm1 : ∀ y, New B A S y → #(C A S y) ≤ #(C B S x))
    (hm2 : ∀ y, New A B S y → #(C B S y) ≤ #(C B S x)) : Pair A S k := by
  by_cases hleaf : ∃ z ∈ I B S x, ∀ w ∈ I B S z, w = x
  · obtain ⟨z, hz, hz1⟩ := hleaf
    obtain ⟨a1, a2, a3⟩ := leaf hA hB h (by omega) hx
      (fun y hy => not_subset hB hx hm1 hy) hm2 hz hz1
    exact isolated hA hB h hk hS hx hm1 a1 a2 a3
  · push Not at hleaf
    exact near_pencil hA hB h hk hS hx hm1 hm2 hleaf

/-- Every trace with at least two points is a trace of the other graph. -/
theorem traces (hA : Moore A k) (hB : Moore B k) (h : Agree A B S) (hk : 7 ≤ k)
    (hS : #S + 2 ≤ 2 * k) (hP : ¬ Pair A S k) {x : V} (hx : x ∈ S) (h2 : 2 ≤ #(C B S x)) :
    ∃ y ∈ S, C A S y = C B S x := by
  by_contra hcon
  push Not at hcon
  have hx' : New A B S x := ⟨hx, h2, hcon⟩
  obtain ⟨x1, hx1, hm1⟩ := exists_max_image ({x | New A B S x} : Finset V) (fun x => #(C B S x))
    ⟨x, by simpa using hx'⟩
  simp only [mem_filter, mem_univ, true_and] at hx1 hm1
  by_cases hne : ∀ y, New B A S y → #(C A S y) ≤ #(C B S x1)
  · exact hP (largest hA hB h hk hS hx1 hne hm1)
  · push Not at hne
    obtain ⟨y, hy, hlt⟩ := hne
    obtain ⟨y1, hy1, hm2⟩ := exists_max_image ({x | New B A S x} : Finset V) (fun x => #(C A S x))
      ⟨y, by simpa using hy⟩
    simp only [mem_filter, mem_univ, true_and] at hy1 hm2
    have := hm2 y hy
    exact hP ((largest hB hA h.symm hk hS hy1 (fun z hz => by have := hm1 z hz; omega) hm2).symm
      hA hB h)

end ErasedVertices

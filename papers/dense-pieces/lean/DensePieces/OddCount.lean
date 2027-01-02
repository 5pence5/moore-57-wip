import DensePieces.OddRow
/-! # Counting pairs of pentagons on a path

Fix an edge `a b` of a Moore graph of odd degree `k`. A *completion* is a path `a b c d e` with a pentagon `p q r s t`
attached to it. There are exactly `(k-1)²(k-2)` of them. Let `S` be the number of those with `a ~ e`; each of these is a
Petersen graph. Let `N` be the number of ordered pairs of different completions on the same path. Then
`(S - (k-1)²)² ≤ (k-1)² N`, and the pairs on paths with `a ≁ e` number at least `(k-1)² - S`. -/
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
namespace DensePieces
namespace OddCount
open FiveGraphs OddRow

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj] {k : ℕ}

/-- A path `c d e` and a pentagon `p q r s t`. -/
abbrev Tup (V : Type*) := (V × V × V) × (V × V × V × V × V)

/-- The pentagon is attached to the path `a b c d e`. -/
def IsC (G : SimpleGraph V) (a b : V) (x : Tup V) : Prop :=
  Pat G a b x.1.1 x.1.2.1 x.1.2.2 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2.1 x.2.2.2.2.2 ∧ G.Adj b x.1.1 ∧ a ≠ x.1.1 ∧ b ≠ x.1.2.1

open Classical in
/-- All completions at the edge `a b`. -/
noncomputable def comps (G : SimpleGraph V) (a b : V) : Finset (Tup V) := Finset.univ.filter (IsC G a b)

/-- The completions with `a ~ e`: each is a Petersen graph. -/
noncomputable def closed (G : SimpleGraph V) [DecidableRel G.Adj] (a b : V) : Finset (Tup V) := (comps G a b).filter fun x => G.Adj a x.1.2.2

open Classical in
/-- Ordered pairs of different completions on the same path. -/
noncomputable def pairs (G : SimpleGraph V) (a b : V) : Finset (Tup V × Tup V) :=
  (comps G a b ×ˢ comps G a b).filter fun x => x.1.1 = x.2.1 ∧ x.1 ≠ x.2

/-- Those on a path with `a ≁ e`. -/
noncomputable def openPairs (G : SimpleGraph V) [DecidableRel G.Adj] (a b : V) : Finset (Tup V × Tup V) :=
  (pairs G a b).filter fun x => ¬ G.Adj a x.1.1.2.2

theorem mem_comps {a b : V} {x : Tup V} : x ∈ comps G a b ↔ IsC G a b x := by simp [comps]

section
variable (hG : Five G k) (hex : ∀ p q, p ≠ q → ¬ G.Adj p q → ∃ w, G.Adj w p ∧ G.Adj w q)
include hG

/-- The path `a b c d` and `q` determine the rest. -/
theorem det {a b c d e p q r s t e' p' r' s' t' : V} (h : Pat G a b c d e p q r s t)
    (h' : Pat G a b c d e' p' q r' s' t') : e = e' ∧ p = p' ∧ r = r' ∧ s = s' ∧ t = t' := by
  have U : ∀ {p q w w'}, p ≠ q → G.Adj w p → G.Adj w q → G.Adj w' p → G.Adj w' q → w = w' := hG.uniq
  obtain ⟨-, -, c3, c4, -⟩ := hG.pat_ne h
  have i1 : p = p' := U h.n2.1 h.ap.symm h.pq h'.ap.symm h'.pq
  subst i1
  have i2 : t = t' := U h.n2.2.2.2.2.2.2.2.2.2 h.dt.symm h.tp h'.dt.symm h'.tp
  subst i2
  have i3 : s = s' := U h.n2.2.2.2.2.2.2.2.1 h.bs.symm h.st h'.bs.symm h'.st
  subst i3
  have i4 : r = r' := U (hG.pat_ne h).2.1 h.qr.symm h.rs h'.qr.symm h'.rs
  subst i4
  exact ⟨U h.n1.2.2.2.2.1.symm h.de.symm h.er h'.de.symm h'.er, rfl, rfl, rfl, rfl⟩

include hex

/-- Every neighbour `y` of `c` gives a completion. -/
theorem construct {a b c d y : V} (h1 : G.Adj a b) (h2 : G.Adj b c) (h3 : G.Adj c d) (n1 : a ≠ c) (n2 : b ≠ d)
    (k3 : G.Adj c y) (k2 : y ≠ b) (k1 : y ≠ d) : ∃ x p r s t, Pat G a b c d x p y r s t := by
  have T : ∀ {x y z}, G.Adj x y → G.Adj y z → G.Adj z x → False := hG.tri
  obtain ⟨g1, g2⟩ := far hG h1 h2 h3 n1 n2
  obtain ⟨a1, a2⟩ := far hG h1 h2 k3 n1 k2.symm
  obtain ⟨v0, v1⟩ := com_spec (hex a y a1 a2)
  set p := com G a y
  have pc : p ≠ c := by rintro h; rw [h] at v0; exact T h1 h2 v0
  have pb : p ≠ b := by rintro h; rw [h] at v1; exact T v1 k3.symm h2.symm
  obtain ⟨a3, a4⟩ := far hG v1 k3.symm h3 pc k1
  obtain ⟨v2, u1⟩ := com_spec (hex p d a3 a4)
  set t := com G p d
  have ta : t ≠ a := by rintro h; rw [h] at u1; exact g2 u1
  have ty : t ≠ y := by rintro h; rw [h] at u1; exact T u1 h3.symm k3
  obtain ⟨a5, a6⟩ := far hG v2 v0 h1 ta pb
  obtain ⟨u2, s3⟩ := com_spec (hex t b a5 a6)
  set s := com G t b
  have sp : s ≠ p := by rintro h; rw [h] at s3; exact T h1 s3.symm v0
  obtain ⟨a7, a8⟩ := far hG u2 v2 v1 sp ty
  obtain ⟨r1, r2⟩ := com_spec (hex s y a7 a8)
  set r := com G s y
  have rc : r ≠ c := by rintro h; rw [h] at r1; exact T h2 r1 s3
  have rb : r ≠ b := by rintro h; rw [h] at r2; exact T r2 k3.symm h2.symm
  obtain ⟨a9, a0⟩ := far hG r2 k3.symm h3 rc k1
  obtain ⟨t1, t2⟩ := com_spec (hex r d a9 a0)
  exact ⟨_, p, r, s, t, (built hG hex r2.symm r1 s3 a7.symm rb k3 h2.symm h3 k1.symm n2.symm u1 u2.symm v1 v2.symm h1 v0.symm t2 t1).1⟩

/-- **There are exactly `(k-1)²(k-2)` completions at an edge.** -/
theorem card_comps {a b : V} (ab : G.Adj a b) : (comps G a b).card = (k - 1) * (k - 1) * (k - 2) := by
  classical
  set P := (((G.neighborFinset b).erase a).sigma fun c => (G.neighborFinset c).erase b) with hP
  set Q := P.sigma fun x => ((G.neighborFinset x.1).erase b).erase x.2 with hQ
  have cP : P.card = (k - 1) * (k - 1) := by
    rw [hP, card_sigma_const _ _ (k - 1), hG.card_nb1 ab.symm]
    intro c hc
    simp only [Finset.mem_erase, SimpleGraph.mem_neighborFinset] at hc
    exact hG.card_nb1 hc.2.symm
  have cQ : Q.card = (k - 1) * (k - 1) * (k - 2) := by
    rw [hQ, card_sigma_const _ _ (k - 2), cP]
    rintro ⟨c, d⟩ hx
    simp only [hP, Finset.mem_sigma, Finset.mem_erase, SimpleGraph.mem_neighborFinset] at hx
    exact hG.card_nb2 hx.1.2.symm hx.2.2 hx.2.1.symm
  rw [← cQ]
  refine Finset.card_bij (fun x _ => ⟨⟨x.1.1, x.1.2.1⟩, x.2.2.1⟩) ?_ ?_ ?_
  · rintro ⟨⟨c, d, e⟩, p, q, r, s, t⟩ hx
    obtain ⟨h, h1, h2, h3⟩ := mem_comps.1 hx
    dsimp only at h h1 h2 h3 ⊢
    simp only [hQ, hP, Finset.mem_sigma, Finset.mem_erase, SimpleGraph.mem_neighborFinset]
    refine ⟨⟨⟨h2.symm, h1⟩, h3.symm, h.cd⟩, h.n1.2.2.2.1, ?_, h.cq⟩
    rintro rfl; exact hG.tri h.ab h.pq.symm h.ap.symm
  · rintro ⟨⟨c, d, e⟩, p, q, r, s, t⟩ hx ⟨⟨c', d', e'⟩, p', q', r', s', t'⟩ hx' i
    obtain ⟨h, -⟩ := mem_comps.1 hx
    obtain ⟨h', -⟩ := mem_comps.1 hx'
    dsimp only at h h' i
    simp only [Sigma.mk.injEq, heq_eq_eq] at i
    obtain ⟨⟨rfl, rfl⟩, rfl⟩ := i
    obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := det hG h h'
    rfl
  · rintro ⟨⟨c, d⟩, y⟩ hx
    simp only [hQ, hP, Finset.mem_sigma, Finset.mem_erase, SimpleGraph.mem_neighborFinset] at hx
    obtain ⟨⟨⟨h1, h2⟩, h3, h4⟩, h5, h6, h7⟩ := hx
    obtain ⟨e, p, r, s, t, h⟩ := construct hG hex ab h2 h4 h1.symm h3.symm h7 h6 h5
    exact ⟨⟨⟨c, d, e⟩, p, y, r, s, t⟩, mem_comps.2 ⟨h, h2, h1.symm, h3.symm⟩, rfl⟩

omit hex in
/-- The reflection that exchanges `c d` with `s r` is a completion again, with the same `e`. -/
theorem flip {a b c d e p q r s t : V} (h : Pat G a b c d e p q r s t) (bc : G.Adj b c) (ac : a ≠ c) (bd : b ≠ d) :
    Pat G a b s r e p t d c q := by
  obtain ⟨n1, n2, n3, n4, n5⟩ := hG.pat_ne h
  obtain ⟨ce, pb, sa, qd, rd, tc, te⟩ := h.n1
  obtain ⟨aq, at', cp, cr, eq, es, br, bt, ds, dp⟩ := h.n2
  have bq : b ≠ q := by rintro rfl; exact hG.tri h.ab h.pq.symm h.ap.symm
  exact ⟨h.ab, h.rs.symm, h.er.symm, h.tp.symm, h.dt.symm, h.cd.symm, h.cq, h.pq.symm, h.ap, h.st, h.de.symm, bc, h.qr.symm,
    ⟨es.symm, pb, ac.symm, n3.symm, rd.symm, n2, eq.symm⟩,
    ⟨at', aq, n4, ds.symm, te.symm, ce.symm, bd, bq, cr.symm, n1.symm⟩⟩

/-- The paths `a b c d e`. -/
noncomputable def cells (G : SimpleGraph V) [DecidableRel G.Adj] (a b : V) : Finset (V × V × V) :=
  Finset.univ.filter fun x => G.Adj b x.1 ∧ a ≠ x.1 ∧ G.Adj x.1 x.2.1 ∧ b ≠ x.2.1 ∧ G.Adj x.2.1 x.2.2 ∧ x.1 ≠ x.2.2

/-- The number of pentagons on a path. -/
noncomputable def M (G : SimpleGraph V) (a b : V) (z : V × V × V) : ℕ := ((comps G a b).filter fun x => x.1 = z).card

omit hG hex in
theorem maps_cells {a b : V} : ∀ x ∈ comps G a b, x.1 ∈ cells G a b := by
  rintro ⟨⟨c, d, e⟩, p, q, r, s, t⟩ hx
  obtain ⟨h, h1, h2, h3⟩ := mem_comps.1 hx
  simp only [cells, Finset.mem_filter, Finset.mem_univ, true_and]
  exact ⟨h1, h2, h.cd, h3, h.de, h.n1.1⟩

omit hex in
theorem card_cells {a b : V} (ab : G.Adj a b) : (cells G a b).card = (k - 1) * (k - 1) * (k - 1) := by
  classical
  set P := (((G.neighborFinset b).erase a).sigma fun c => (G.neighborFinset c).erase b) with hP
  set Q := P.sigma fun x => (G.neighborFinset x.2).erase x.1 with hQ
  have cP : P.card = (k - 1) * (k - 1) := by
    rw [hP, card_sigma_const _ _ (k - 1), hG.card_nb1 ab.symm]
    intro c hc
    simp only [Finset.mem_erase, SimpleGraph.mem_neighborFinset] at hc
    exact hG.card_nb1 hc.2.symm
  have cQ : Q.card = (k - 1) * (k - 1) * (k - 1) := by
    rw [hQ, card_sigma_const _ _ (k - 1), cP]
    rintro ⟨c, d⟩ hx
    simp only [hP, Finset.mem_sigma, Finset.mem_erase, SimpleGraph.mem_neighborFinset] at hx
    exact hG.card_nb1 hx.2.2.symm
  rw [← cQ]
  refine Finset.card_bij (fun x _ => ⟨⟨x.1, x.2.1⟩, x.2.2⟩) ?_ ?_ ?_
  · rintro ⟨c, d, e⟩ hx
    simp only [cells, Finset.mem_filter, Finset.mem_univ, true_and] at hx
    obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hx
    simp only [hQ, hP, Finset.mem_sigma, Finset.mem_erase, SimpleGraph.mem_neighborFinset]
    exact ⟨⟨⟨h2.symm, h1⟩, h4.symm, h3⟩, h6.symm, h5⟩
  · rintro ⟨c, d, e⟩ - ⟨c', d', e'⟩ - i
    simp only [Sigma.mk.injEq, heq_eq_eq] at i
    obtain ⟨⟨rfl, rfl⟩, rfl⟩ := i
    rfl
  · rintro ⟨⟨c, d⟩, e⟩ hx
    simp only [hQ, hP, Finset.mem_sigma, Finset.mem_erase, SimpleGraph.mem_neighborFinset] at hx
    obtain ⟨⟨⟨h1, h2⟩, h3, h4⟩, h5, h6⟩ := hx
    refine ⟨⟨c, d, e⟩, ?_, rfl⟩
    simp only [cells, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨h2, h1.symm, h4, h3.symm, h6, h5.symm⟩

/-- Exactly `(k-1)²` of the paths close up. -/
theorem card_cells_closed {a b : V} (ab : G.Adj a b) :
    ((cells G a b).filter fun z => G.Adj a z.2.2).card = (k - 1) * (k - 1) := by
  classical
  set P := (((G.neighborFinset b).erase a).sigma fun c => (G.neighborFinset c).erase b) with hP
  have cP : P.card = (k - 1) * (k - 1) := by
    rw [hP, card_sigma_const _ _ (k - 1), hG.card_nb1 ab.symm]
    intro c hc
    simp only [Finset.mem_erase, SimpleGraph.mem_neighborFinset] at hc
    exact hG.card_nb1 hc.2.symm
  rw [← cP]
  refine Finset.card_bij (fun x _ => ⟨x.1, x.2.1⟩) ?_ ?_ ?_
  · rintro ⟨c, d, e⟩ hx
    simp only [cells, Finset.mem_filter, Finset.mem_univ, true_and] at hx
    obtain ⟨⟨h1, h2, h3, h4, h5, h6⟩, h7⟩ := hx
    simp only [hP, Finset.mem_sigma, Finset.mem_erase, SimpleGraph.mem_neighborFinset]
    exact ⟨⟨h2.symm, h1⟩, h4.symm, h3⟩
  · rintro ⟨c, d, e⟩ hx ⟨c', d', e'⟩ hx' i
    simp only [Sigma.mk.injEq, heq_eq_eq] at i
    obtain ⟨rfl, rfl⟩ := i
    simp only [cells, Finset.mem_filter, Finset.mem_univ, true_and] at hx hx'
    obtain ⟨⟨h1, h2, h3, h4, h5, h6⟩, h7⟩ := hx
    have : e = e' := hG.uniq (far hG ab h1 h3 h2 h4).1 h7.symm h5.symm hx'.2.symm hx'.1.2.2.2.2.1.symm
    rw [this]
  · rintro ⟨c, d⟩ hx
    simp only [hP, Finset.mem_sigma, Finset.mem_erase, SimpleGraph.mem_neighborFinset] at hx
    obtain ⟨⟨h1, h2⟩, h3, h4⟩ := hx
    obtain ⟨g1, g2⟩ := far hG ab h2 h4 h1.symm h3.symm
    obtain ⟨w1, w2⟩ := com_spec (hex a d g1 g2)
    refine ⟨⟨c, d, com G a d⟩, ?_, rfl⟩
    simp only [cells, Finset.mem_filter, Finset.mem_univ, true_and]
    refine ⟨⟨h2, h1.symm, h4, h3.symm, w2.symm, ?_⟩, w1.symm⟩
    intro h; rw [← h] at w1; exact hG.tri ab h2 w1

/-- For `e` at distance two from both `a` and `b`, there are `k - 2` paths. -/
theorem card_row {a b e : V} (ab : G.Adj a b) (ae : ¬ G.Adj a e) (be : ¬ G.Adj b e) :
    ((cells G a b).filter fun z => z.2.2 = e).card = k - 2 := by
  classical
  have T : ∀ {x y z}, G.Adj x y → G.Adj y z → G.Adj z x → False := hG.tri
  have W : ∀ {p q w w'}, p ≠ q → G.Adj w p → G.Adj w q → G.Adj w' p → G.Adj w' q → w = w' := hG.uniq
  have ne : a ≠ e := by rintro rfl; exact be ab.symm
  have nbe : b ≠ e := by rintro rfl; exact ae ab
  obtain ⟨w1, w2⟩ := com_spec (hex a e ne ae)
  obtain ⟨m1, m2⟩ := com_spec (hex b e nbe be)
  set w := com G a e
  set m := com G b e
  have wm : w ≠ m := by intro h; rw [h] at w1; exact T ab m1.symm w1
  rw [← card_two_out hG w2.symm m2.symm wm]
  refine Finset.card_bij (fun x _ => x.2.1) ?_ ?_ ?_
  · rintro ⟨c, d, e'⟩ hx
    simp only [cells, Finset.mem_filter, Finset.mem_univ, true_and] at hx
    obtain ⟨⟨h1, h2, h3, h4, h5, h6⟩, h7⟩ := hx
    subst h7
    simp only [Finset.mem_erase, SimpleGraph.mem_neighborFinset]
    refine ⟨?_, ?_, h5.symm⟩
    · intro i; rw [← i] at m1; exact T h1 h3 m1
    · intro i; rw [← i] at w1; exact (far hG ab h1 h3 h2 h4).2 w1.symm
  · rintro ⟨c, d, e1⟩ hx ⟨c', d', e2⟩ hx' i
    simp only [cells, Finset.mem_filter, Finset.mem_univ, true_and] at hx hx' i
    obtain ⟨⟨h1, h2, h3, h4, h5, h6⟩, rfl⟩ := hx
    obtain ⟨⟨h1', h2', h3', h4', h5', h6'⟩, rfl⟩ := hx'
    subst i
    rw [W h4 h1.symm h3 h1'.symm h3']
  · intro d hx
    simp only [Finset.mem_erase, SimpleGraph.mem_neighborFinset] at hx
    obtain ⟨x1, x2, x3⟩ := hx
    have bx : b ≠ d := by rintro rfl; exact be x3.symm
    have nbx : ¬ G.Adj b d := fun h => x1 (W nbe h.symm x3.symm m1 m2)
    obtain ⟨c1, c2⟩ := com_spec (hex b d bx nbx)
    refine ⟨⟨com G b d, d, e⟩, ?_, rfl⟩
    simp only [cells, Finset.mem_filter, Finset.mem_univ, true_and, and_true]
    refine ⟨c1.symm, ?_, c2, bx, x3.symm, ?_⟩
    · intro h; rw [← h] at c2; exact x2 (W ne c2.symm x3.symm w1 w2)
    · intro h; rw [h] at c1; exact be c1.symm

/-- For odd `k`, one of these paths does not carry exactly one pentagon. -/
theorem row_ne_one (hk : Odd k) (hk3 : 3 ≤ k) {a b e : V} (ab : G.Adj a b) (ae : ¬ G.Adj a e) (be : ¬ G.Adj b e) :
    ∃ z ∈ (cells G a b).filter (fun z => z.2.2 = e), M G a b z ≠ 1 := by
  classical
  by_contra! hcon
  set R := (comps G a b).filter fun x => x.1.2.2 = e with hR
  have h1 : R.card = k - 2 := by
    rw [← card_row hG hex ab ae be, Finset.card_eq_sum_card_fiberwise (f := fun x => x.1)
      (t := (cells G a b).filter fun z => z.2.2 = e), Finset.card_eq_sum_ones]
    · refine Finset.sum_congr rfl fun z hz => ?_
      rw [← hcon z hz, M, hR, Finset.filter_filter]
      congr 1
      ext x
      simp only [Finset.mem_filter, and_congr_right_iff]
      intro _
      constructor
      · exact fun h => h.2
      · rintro rfl; exact ⟨(Finset.mem_filter.1 hz).2, rfl⟩
    · intro x hx
      have hx := Finset.mem_filter.1 (Finset.mem_coe.1 hx)
      exact Finset.mem_coe.2 (Finset.mem_filter.2 ⟨maps_cells x hx.1, hx.2⟩)
  have h2 : ∑ _x ∈ R, (1 : ZMod 2) = 0 := by
    refine Finset.sum_involution
      (fun x _ => ((x.2.2.2.2.1, x.2.2.2.1, x.1.2.2), (x.2.1, x.2.2.2.2.2, x.1.2.1, x.1.1, x.2.2.1))) (fun _ _ => by decide) ?_ ?_ ?_
    · rintro ⟨⟨c, d, e'⟩, p, q, r, s, t⟩ hx - i
      obtain ⟨h, -⟩ := mem_comps.1 (Finset.mem_filter.1 hx).1
      simp only [Prod.mk.injEq] at i
      exact h.n1.2.2.2.2.1 i.1.2.1
    · rintro ⟨⟨c, d, e'⟩, p, q, r, s, t⟩ hx
      have hx1 := (Finset.mem_filter.1 hx).1
      have hx2 : e' = e := (Finset.mem_filter.1 hx).2
      obtain ⟨h, g1, g2, g3⟩ := mem_comps.1 hx1
      exact Finset.mem_filter.2 ⟨mem_comps.2 ⟨flip hG h g1 g2 g3, h.bs, h.n1.2.2.1.symm, h.n2.2.2.2.2.2.2.1⟩, hx2⟩
    · rintro ⟨⟨c, d, e'⟩, p, q, r, s, t⟩ hx
      rfl
  rw [Finset.sum_const, h1, nsmul_one, ZMod.natCast_eq_zero_iff] at h2
  obtain ⟨j, rfl⟩ := hk
  omega

/-- The paths that do not close up, and do not carry exactly one pentagon, number at least `(k-1)²`. -/
theorem card_bad (hk : Odd k) (hk3 : 3 ≤ k) (hn : Fintype.card V = k ^ 2 + 1) {a b : V} (ab : G.Adj a b) :
    (k - 1) * (k - 1) ≤ ((cells G a b).filter fun z => ¬ G.Adj a z.2.2 ∧ M G a b z ≠ 1).card := by
  classical
  set E := Finset.univ \ (G.neighborFinset a ∪ G.neighborFinset b) with hE
  have cE : E.card = (k - 1) * (k - 1) := by
    have hd : Disjoint (G.neighborFinset a) (G.neighborFinset b) := by
      rw [Finset.disjoint_left]
      intro x h1 h2
      simp only [SimpleGraph.mem_neighborFinset] at h1 h2
      exact hG.tri ab h2 h1.symm
    rw [hE, Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, hn, Finset.card_union_of_disjoint hd,
      hG.card_nb, hG.card_nb]
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' (show 1 ≤ k by omega)
    simp only [Nat.add_sub_cancel]
    rw [show (m + 1) ^ 2 + 1 = m * m + (m + 1 + (m + 1)) by ring]; omega
  rw [← cE]
  have hz : ∀ e ∈ E, ∃ z ∈ (cells G a b).filter (fun z => z.2.2 = e), M G a b z ≠ 1 := by
    intro e he
    simp only [hE, Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_union, SimpleGraph.mem_neighborFinset, not_or] at he
    exact row_ne_one hG hex hk hk3 ab he.1 he.2
  choose! F hF hF' using hz
  refine Finset.card_le_card_of_injOn F ?_ ?_
  · intro e he
    have h1 := Finset.mem_filter.1 (hF e he)
    have he' := he
    simp only [hE, Finset.coe_sdiff, Set.mem_sdiff, Finset.coe_univ, Set.mem_univ, true_and, Finset.mem_coe, Finset.mem_union, SimpleGraph.mem_neighborFinset, not_or] at he'
    exact Finset.mem_coe.2 (Finset.mem_filter.2 ⟨h1.1, by rw [h1.2]; exact he'.1, hF' e he⟩)
  · intro e he e' he' i
    have h1 := (Finset.mem_filter.1 (hF e he)).2
    have h2 := (Finset.mem_filter.1 (hF e' he')).2
    rw [← h1, ← h2, i]

omit hG hex in
/-- Pairs are counted by `M (M - 1)`. -/
theorem card_pairs_fiber (a b : V) (z : V × V × V) :
    (((pairs G a b).filter fun x => x.1.1 = z).card : ℤ) = (M G a b z : ℤ) * M G a b z - M G a b z := by
  classical
  have : (pairs G a b).filter (fun x => x.1.1 = z) = ((comps G a b).filter fun x => x.1 = z).offDiag := by
    ext ⟨x, y⟩
    simp only [pairs, Finset.mem_filter, Finset.mem_product, Finset.mem_offDiag]
    constructor
    · rintro ⟨⟨⟨h1, h2⟩, h3, h4⟩, h5⟩; exact ⟨⟨h1, h5⟩, ⟨h2, h3 ▸ h5⟩, h4⟩
    · rintro ⟨⟨h1, h2⟩, ⟨h3, h4⟩, h5⟩; exact ⟨⟨⟨h1, h3⟩, h2.trans h4.symm, h5⟩, h2⟩
  rw [this, Finset.offDiag_card, M, Nat.cast_sub (Nat.le_mul_self _)]; push_cast; ring

/-- **Pairs of pentagons on a path that does not close up.** With the `S` completions that are Petersen graphs, they
number at least `(k-1)²`. -/
theorem openPairs_ge (hk : Odd k) (hk3 : 3 ≤ k) (hn : Fintype.card V = k ^ 2 + 1) {a b : V} (ab : G.Adj a b) :
    (k - 1) * (k - 1) ≤ (openPairs G a b).card + (closed G a b).card ∧
    (((closed G a b).card : ℤ) - ((k - 1) * (k - 1) : ℕ)) ^ 2 ≤ ((k - 1) * (k - 1) : ℕ) * (pairs G a b).card := by
  classical
  set C := (k - 1) * (k - 1) with hC
  set K := cells G a b with hK
  set Kc := K.filter fun z => G.Adj a z.2.2 with hKc
  set Ko := K.filter fun z => ¬ G.Adj a z.2.2 with hKo
  have cKc : Kc.card = C := card_cells_closed hG hex ab
  have cK : Kc.card + Ko.card = C * (k - 1) := by
    rw [hKc, hKo, Finset.card_filter_add_card_filter_not, card_cells hG ab]
  have sc : ∑ z ∈ Kc, (M G a b z : ℤ) = (closed G a b).card := by
    rw [Finset.card_eq_sum_card_fiberwise (s := closed G a b) (f := fun x => x.1) (t := Kc)]
    · push_cast
      refine Finset.sum_congr rfl fun z hz => ?_
      rw [M, closed, Finset.filter_filter]
      congr 2; ext x
      simp only [Finset.mem_filter, and_congr_right_iff]
      intro _
      exact ⟨fun h => ⟨h ▸ (Finset.mem_filter.1 hz).2, h⟩, fun h => h.2⟩
    · intro x hx
      have hx := Finset.mem_filter.1 (Finset.mem_coe.1 hx)
      exact Finset.mem_coe.2 (Finset.mem_filter.2 ⟨maps_cells x hx.1, hx.2⟩)
  have sa : ∑ z ∈ Kc, (M G a b z : ℤ) + ∑ z ∈ Ko, (M G a b z : ℤ) = C * (k - 2 : ℕ) := by
    rw [hKc, hKo, Finset.sum_filter_add_sum_filter_not, ← Nat.cast_sum, ← Nat.cast_mul, hC, ← card_comps hG hex ab,
      Finset.card_eq_sum_card_fiberwise (s := comps G a b) (f := fun x => x.1) (t := K) (fun x hx => maps_cells x hx)]
    rfl
  have po : ((openPairs G a b).card : ℤ) = ∑ z ∈ Ko, ((M G a b z : ℤ) * M G a b z - M G a b z) := by
    rw [Finset.card_eq_sum_card_fiberwise (s := openPairs G a b) (f := fun x => x.1.1) (t := Ko)]
    · push_cast
      refine Finset.sum_congr rfl fun z hz => ?_
      rw [← card_pairs_fiber, openPairs, Finset.filter_filter]
      congr 2; ext x
      simp only [Finset.mem_filter, and_congr_right_iff]
      intro _
      exact ⟨fun h => h.2, fun h => ⟨h ▸ (Finset.mem_filter.1 hz).2, h⟩⟩
    · intro x hx
      have hx := Finset.mem_filter.1 (Finset.mem_coe.1 hx)
      have h1 := Finset.mem_filter.1 hx.1
      exact Finset.mem_coe.2 (Finset.mem_filter.2 ⟨maps_cells _ (Finset.mem_product.1 h1.1).1, hx.2⟩)
  have pa : ((pairs G a b).card : ℤ) = ∑ z ∈ Kc, ((M G a b z : ℤ) * M G a b z - M G a b z) +
      ∑ z ∈ Ko, ((M G a b z : ℤ) * M G a b z - M G a b z) := by
    rw [hKc, hKo, Finset.sum_filter_add_sum_filter_not,
      Finset.card_eq_sum_card_fiberwise (s := pairs G a b) (f := fun x => x.1.1) (t := K)]
    · push_cast
      exact Finset.sum_congr rfl fun z _ => card_pairs_fiber a b z
    · intro x hx
      exact maps_cells _ (Finset.mem_product.1 (Finset.mem_filter.1 (Finset.mem_coe.1 hx)).1).1
  have bad : (C : ℤ) ≤ ∑ z ∈ Ko, ((M G a b z : ℤ) - 1) ^ 2 := by
    have h1 := card_bad hG hex hk hk3 hn ab
    rw [← Finset.filter_filter] at h1
    calc (C : ℤ) ≤ ((Ko.filter fun z => M G a b z ≠ 1).card : ℤ) := by exact_mod_cast h1
      _ = ∑ z ∈ Ko.filter (fun z => M G a b z ≠ 1), 1 := by simp
      _ ≤ ∑ z ∈ Ko.filter (fun z => M G a b z ≠ 1), ((M G a b z : ℤ) - 1) ^ 2 := by
          refine Finset.sum_le_sum fun z hz => ?_
          have h2 : (M G a b z : ℤ) - 1 ≠ 0 := by
            have := (Finset.mem_filter.1 hz).2
            intro h; apply this; omega
          have := sq_pos_of_ne_zero h2; omega
      _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ => sq_nonneg _
  have ex : ∀ s : Finset (V × V × V), ∑ z ∈ s, ((M G a b z : ℤ) - 1) ^ 2 =
      ∑ z ∈ s, ((M G a b z : ℤ) * M G a b z - M G a b z) - ∑ z ∈ s, (M G a b z : ℤ) + s.card := by
    intro s
    rw [← Finset.sum_sub_distrib, Finset.card_eq_sum_ones, Nat.cast_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun z _ => by push_cast; ring
  have cs : (∑ z ∈ Kc, ((M G a b z : ℤ) - 1)) ^ 2 ≤ Kc.card * ∑ z ∈ Kc, ((M G a b z : ℤ) - 1) ^ 2 := sq_sum_le_card_mul_sum_sq
  have s1 : ∑ z ∈ Kc, ((M G a b z : ℤ) - 1) = (closed G a b).card - C := by
    rw [Finset.sum_sub_distrib, sc]; simp [cKc]
  have k2 : ((k - 1 : ℕ) : ℤ) = ((k - 2 : ℕ) : ℤ) + 1 := by omega
  have cK' : (C : ℤ) + Ko.card = C * (k - 2 : ℕ) + C := by
    rw [cKc] at cK
    have : ((C + Ko.card : ℕ) : ℤ) = ((C * (k - 1) : ℕ) : ℤ) := by rw [cK]
    rw [Nat.cast_mul, k2, Nat.cast_add] at this
    rw [this]; ring
  rw [ex] at bad
  rw [s1, ex, cKc] at cs
  constructor
  · zify; rw [po]; linarith
  · refine cs.trans (mul_le_mul_of_nonneg_left ?_ (Int.natCast_nonneg _))
    rw [pa]; linarith

/-- **If no path starting with `a b` has two pentagons, every pentagon through `a b` is completed exactly once.** -/
theorem all_once (hk : Odd k) (hk3 : 3 ≤ k) (hn : Fintype.card V = k ^ 2 + 1) {a b : V} (ab : G.Adj a b)
    (h0 : pairs G a b = ∅) {z : V × V × V} (hz : z ∈ cells G a b) (hz' : G.Adj a z.2.2) : M G a b z = 1 := by
  classical
  have h1 := (openPairs_ge hG hex hk hk3 hn ab).2
  rw [h0, Finset.card_empty, Nat.cast_zero, mul_zero] at h1
  have h2 : ((closed G a b).card : ℤ) = ((k - 1) * (k - 1) : ℕ) := by
    have := pow_eq_zero_iff (two_ne_zero) |>.1 (le_antisymm h1 (sq_nonneg _)); linarith
  have h3 : (closed G a b).card = ((cells G a b).filter fun z => G.Adj a z.2.2).card := by
    rw [card_cells_closed hG hex ab]; exact_mod_cast h2
  have inj : Set.InjOn (fun x : Tup V => x.1) (closed G a b) := by
    intro x hx y hy i
    by_contra h
    have : (x, y) ∈ pairs G a b := by
      simp only [pairs, Finset.mem_filter, Finset.mem_product]
      exact ⟨⟨(Finset.mem_filter.1 hx).1, (Finset.mem_filter.1 hy).1⟩, i, h⟩
    rw [h0] at this; simp at this
  have maps : Set.MapsTo (fun x : Tup V => x.1) (closed G a b) ((cells G a b).filter fun z => G.Adj a z.2.2) := by
    intro x hx
    have hx := Finset.mem_filter.1 (Finset.mem_coe.1 hx)
    exact Finset.mem_coe.2 (Finset.mem_filter.2 ⟨maps_cells x hx.1, hx.2⟩)
  obtain ⟨x, hx, hxz⟩ := Finset.surjOn_of_injOn_of_card_le _ maps inj h3.ge (Finset.mem_coe.2 (Finset.mem_filter.2 ⟨hz, hz'⟩))
  rw [M, Finset.card_eq_one]
  refine ⟨x, ?_⟩
  ext y
  simp only [Finset.mem_filter, Finset.mem_singleton]
  constructor
  · rintro ⟨h4, h5⟩
    refine inj (Finset.mem_coe.2 (Finset.mem_filter.2 ⟨h4, ?_⟩)) hx (h5.trans hxz.symm)
    rw [h5]; exact hz'
  · rintro rfl
    exact ⟨(Finset.mem_filter.1 hx).1, hxz⟩
end

/-- A Petersen graph gives a completion of its pentagon. -/
theorem isC_of_pet (f : FiveGraphs.petersen ↪g G) :
    Pat G (f 0) (f 1) (f 2) (f 3) (f 4) (f 5) (f 7) (f 9) (f 6) (f 8) := by
  have A : ∀ i j, FiveGraphs.petersen.Adj i j → G.Adj (f i) (f j) := fun i j h => f.map_rel_iff.2 h
  have N : ∀ i j, i ≠ j → f i ≠ f j := fun i j h h' => h (f.injective h')
  constructor
  all_goals first
    | (apply A; decide)
    | (refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> (apply N; decide))
    | (refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> (apply N; decide))

/-- Two Petersen graphs that agree on the pentagon `0 1 2 3 4` and have no other common vertex. -/
def SharePentagon (f g : FiveGraphs.petersen ↪g G) : Prop :=
  (∀ i : Fin 10, i.1 < 5 → f i = g i) ∧ ∀ i j : Fin 10, 5 ≤ i.1 → f i ≠ g j

theorem foot_eq : ∀ i x : Fin 10, 5 ≤ i.1 → x.1 < 5 → FiveGraphs.petersen.Adj i x → i.1 = x.1 + 5 := by decide +kernel
theorem foot_ex : ∀ i : Fin 10, 5 ≤ i.1 → ∃ x : Fin 10, x.1 < 5 ∧ FiveGraphs.petersen.Adj i x := by decide +kernel

/-- Two Petersen graphs on one pentagon are equal or have no other common vertex. -/
theorem share_of_ne (hG : Five G k) (f g : FiveGraphs.petersen ↪g G) (h : ∀ i : Fin 10, i.1 < 5 → f i = g i) (hne : f ≠ g) :
    SharePentagon f g := by
  refine ⟨h, fun i j hi hj => ?_⟩
  have foot : ∀ i x : Fin 10, 5 ≤ i.1 → x.1 < 5 → FiveGraphs.petersen.Adj i x → i.1 = x.1 + 5 := foot_eq
  have ex : ∀ i : Fin 10, 5 ≤ i.1 → ∃ x : Fin 10, x.1 < 5 ∧ FiveGraphs.petersen.Adj i x := foot_ex
  have hj5 : 5 ≤ j.1 := by
    by_contra hj5
    rw [← h j (by omega)] at hj
    have := f.injective hj
    subst this; omega
  obtain ⟨x, hx, ix⟩ := ex i hi
  obtain ⟨y, hy, jy⟩ := ex j hj5
  have a1 : G.Adj (f i) (f y) := by rw [hj, h y hy]; exact g.map_rel_iff.2 jy
  have xy : x = y := Fin.ext (by have := foot i x hi hx ix; have := foot i y hi hy (f.map_rel_iff.1 a1); omega)
  subst xy
  have ij : i = j := Fin.ext (by have := foot i x hi hx ix; have := foot j x hj5 hx jy; omega)
  subst ij
  have p1 := isC_of_pet f
  have p2 := isC_of_pet g
  rw [← h 0 (by decide), ← h 1 (by decide), ← h 2 (by decide), ← h 3 (by decide), ← h 4 (by decide)] at p2
  have all : f 5 = g 5 ∧ f 7 = g 7 ∧ f 9 = g 9 ∧ f 6 = g 6 ∧ f 8 = g 8 := by
    have hc : ∀ i : Fin 10, 5 ≤ i.1 → i = 5 ∨ i = 6 ∨ i = 7 ∨ i = 8 ∨ i = 9 := by decide
    rcases hc i hi with rfl | rfl | rfl | rfl | rfl
    · exact hG.pat_eq p1 p2 (.inl hj)
    · exact hG.pat_eq p1 p2 (.inr (.inr (.inr hj)))
    · exact hG.pat_eq p1 p2 (.inr (.inl hj))
    · exact hG.pat_eq p1 p2 (.inl (hG.uniq p1.n2.2.1 p1.ap.symm p1.tp.symm p2.ap.symm (hj ▸ p2.tp.symm)))
    · exact hG.pat_eq p1 p2 (.inr (.inr (.inl hj)))
  obtain ⟨e5, e7, e9, e6, e8⟩ := all
  apply hne
  ext i
  fin_cases i
  exacts [h 0 (by decide), h 1 (by decide), h 2 (by decide), h 3 (by decide), h 4 (by decide), e5, e6, e7, e8, e9]
/-- A path that closes up and carries one pentagon is in exactly one Petersen graph. -/
theorem unique_of_one (hG : Five G k) {a b c d e : V} (bc : G.Adj b c) (ac : a ≠ c) (bd : b ≠ d) (ae : G.Adj a e)
    (h1 : ((comps G a b).filter fun x => x.1 = (c, d, e)).card = 1) :
    ∃! f : FiveGraphs.petersen ↪g G, f 0 = a ∧ f 1 = b ∧ f 2 = c ∧ f 3 = d ∧ f 4 = e := by
  obtain ⟨⟨z, p, q, r, s, t⟩, hx⟩ := Finset.card_eq_one.1 h1
  have hm := Finset.mem_singleton_self (((z, p, q, r, s, t)) : Tup V)
  rw [← hx] at hm
  obtain ⟨h2, h3⟩ := Finset.mem_filter.1 hm
  change z = (c, d, e) at h3
  subst h3
  have h : Pat G a b c d e p q r s t := (mem_comps.1 h2).1
  obtain ⟨f, hf⟩ := OddRow.pet_at hG h bc ac bd ae
  have f0 : f 0 = a := hf 0
  have f1 : f 1 = b := hf 1
  have f2 : f 2 = c := hf 2
  have f3 : f 3 = d := hf 3
  have f4 : f 4 = e := hf 4
  refine ⟨f, ⟨f0, f1, f2, f3, f4⟩, ?_⟩
  rintro g ⟨g0, g1, g2, g3, g4⟩
  have hp := isC_of_pet g
  rw [g0, g1, g2, g3, g4] at hp
  have hm' : (((c, d, e), g 5, g 7, g 9, g 6, g 8) : Tup V) ∈ (comps G a b).filter (fun x => x.1 = (c, d, e)) :=
    Finset.mem_filter.2 ⟨mem_comps.2 ⟨hp, bc, ac, bd⟩, rfl⟩
  rw [hx, Finset.mem_singleton] at hm'
  have e5 : g 5 = p := congrArg (fun x => x.2.1) hm'
  by_contra hne
  have hs := share_of_ne hG g f (by
    intro i hi
    have : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 := by omega
    rcases this with rfl | rfl | rfl | rfl | rfl
    exacts [g0.trans f0.symm, g1.trans f1.symm, g2.trans f2.symm, g3.trans f3.symm, g4.trans f4.symm]) hne
  have f5 : f 5 = p := hf 5
  exact hs.2 5 5 (le_refl _) (e5.trans f5.symm)

/-- Two completions of one closed path are two Petersen graphs that share only the pentagon. -/
theorem share_of_two (hG : Five G k) {a b c d e p q r s t p' q' r' s' t' : V} (h : Pat G a b c d e p q r s t)
    (h' : Pat G a b c d e p' q' r' s' t') (bc : G.Adj b c) (ac : a ≠ c) (bd : b ≠ d) (ae : G.Adj a e) (hp : p ≠ p') :
    ∃ f g : FiveGraphs.petersen ↪g G, SharePentagon f g ∧ f 0 = a ∧ f 1 = b := by
  obtain ⟨f, hf⟩ := OddRow.pet_at hG h bc ac bd ae
  obtain ⟨g, hg⟩ := OddRow.pet_at hG h' bc ac bd ae
  have f0 : f 0 = a := hf 0
  have f1 : f 1 = b := hf 1
  have f2 : f 2 = c := hf 2
  have f3 : f 3 = d := hf 3
  have f4 : f 4 = e := hf 4
  have g0 : g 0 = a := hg 0
  have g1 : g 1 = b := hg 1
  have g2 : g 2 = c := hg 2
  have g3 : g 3 = d := hg 3
  have g4 : g 4 = e := hg 4
  have f5 : f 5 = p := hf 5
  have g5 : g 5 = p' := hg 5
  refine ⟨f, g, share_of_ne hG f g ?_ ?_, f0, f1⟩
  · intro i hi
    have : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 := by omega
    rcases this with rfl | rfl | rfl | rfl | rfl
    exacts [f0.trans g0.symm, f1.trans g1.symm, f2.trans g2.symm, f3.trans g3.symm, f4.trans g4.symm]
  · intro h; rw [h] at f5; exact hp (f5.symm.trans g5)

/-- Two different completions of one path have no common vertex in the same place. -/
theorem apart (hG : Five G k) {a b c d e p q r s t p' q' r' s' t' : V} (h : Pat G a b c d e p q r s t)
    (h' : Pat G a b c d e p' q' r' s' t') (hne : ¬ (p = p' ∧ q = q' ∧ r = r' ∧ s = s' ∧ t = t')) :
    p ≠ p' ∧ q ≠ q' ∧ r ≠ r' ∧ s ≠ s' ∧ t ≠ t' := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> intro i <;> apply hne
  · exact hG.pat_eq h h' (.inl i)
  · exact hG.pat_eq h h' (.inr (.inl i))
  · exact hG.pat_eq h h' (.inr (.inr (.inl i)))
  · exact hG.pat_eq h h' (.inr (.inr (.inr i)))
  · subst i
    exact hG.pat_eq h h' (.inl (hG.uniq h.n2.2.1 h.ap.symm h.tp.symm h'.ap.symm h'.tp.symm))

/-- A pair, spelled out. -/
theorem of_pair {a b : V} (h : (pairs G a b).Nonempty) : ∃ c d e p q r s t p' q' r' s' t',
    Pat G a b c d e p q r s t ∧ Pat G a b c d e p' q' r' s' t' ∧ G.Adj b c ∧ a ≠ c ∧ b ≠ d ∧
      ¬ (p = p' ∧ q = q' ∧ r = r' ∧ s = s' ∧ t = t') := by
  obtain ⟨⟨⟨z, y⟩, ⟨z', y'⟩⟩, hx⟩ := h
  obtain ⟨h1, h2, h3⟩ := Finset.mem_filter.1 hx
  obtain ⟨h4, h5⟩ := Finset.mem_product.1 h1
  change z = z' at h2
  subst h2
  obtain ⟨c, d, e⟩ := z
  obtain ⟨p, q, r, s, t⟩ := y
  obtain ⟨p', q', r', s', t'⟩ := y'
  obtain ⟨h, g1, g2, g3⟩ := mem_comps.1 h4
  obtain ⟨h', -⟩ := mem_comps.1 h5
  refine ⟨c, d, e, p, q, r, s, t, p', q', r', s', t', h, h', g1, g2, g3, ?_⟩
  rintro ⟨rfl, rfl, rfl, rfl, rfl⟩
  exact h3 rfl
end OddCount

open OddCount in
/-- **Every edge `ab` of a Moore graph of odd degree `k ≥ 3`** is the edge `0 1` of an induced `U` (with at most two
further edges), or lies in the common pentagon of two Petersen graphs that meet only there, or each pentagon through it
is in exactly one Petersen graph. -/
theorem edge_three {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] {k : ℕ}
    (hk : Odd k) (hk3 : 3 ≤ k) (hreg : G.IsRegularOfDegree k) (hcard : Fintype.card V = k ^ 2 + 1) (hgirth : 5 ≤ G.egirth)
    {a b : V} (ab : G.Adj a b) :
    ((∃ f : OddRow.U ↪g G, f 0 = a ∧ f 1 = b) ∨ (∃ f : OddRow.U₁ ↪g G, f 0 = a ∧ f 1 = b) ∨
      (∃ f : OddRow.U₂ ↪g G, f 0 = a ∧ f 1 = b)) ∨
    (∃ f g : FiveGraphs.petersen ↪g G, SharePentagon f g ∧ f 0 = a ∧ f 1 = b) ∨
    (∀ c d e, G.Adj b c → G.Adj c d → G.Adj d e → G.Adj e a → a ≠ c → b ≠ d → c ≠ e →
      ∃! f : FiveGraphs.petersen ↪g G, f 0 = a ∧ f 1 = b ∧ f 2 = c ∧ f 3 = d ∧ f 4 = e) := by
  have hG := Five.of_girth hreg hgirth
  have hex : ∀ p q, p ≠ q → ¬ G.Adj p q → ∃ w, G.Adj w p ∧ G.Adj w q := hG.exists_common (by omega) hcard
  rcases (pairs G a b).eq_empty_or_nonempty with h0 | h0
  · refine .inr (.inr fun c d e bc cd de ea ac bd ce => unique_of_one hG bc ac bd ea.symm ?_)
    have hz : (c, d, e) ∈ cells G a b := by
      simp only [cells, Finset.mem_filter, Finset.mem_univ, true_and]; exact ⟨bc, ac, cd, bd, de, ce⟩
    have h1 := all_once hG hex hk hk3 hcard ab h0 hz ea.symm
    rw [M] at h1
    exact h1
  · obtain ⟨c, d, e, p, q, r, s, t, p', q', r', s', t', h, h', h1, h2, h3, h4⟩ := of_pair h0
    have n := apart hG h h' h4
    by_cases ae : G.Adj a e
    · exact .inr (.inl (share_of_two hG h h' h1 h2 h3 ae n.1))
    · exact .inl (OddRow.listed hG h h1 h2 h3 ae h' n)

namespace OddCount
/-- A set of vertices of the Petersen graph that contains the common neighbour of any two of its vertices that are not
adjacent has at most five vertices, or is everything. -/
theorem small_closed : ∀ S : Finset (Fin 10), (∀ i ∈ S, ∀ j ∈ S, ∀ m, i ≠ j → FiveGraphs.petersen.Adj m i →
    FiveGraphs.petersen.Adj m j → m ∈ S) → S.card ≤ 5 ∨ S = Finset.univ := by decide +kernel

theorem pet_common : ∀ i j : Fin 10, i ≠ j → ¬ FiveGraphs.petersen.Adj i j → ∃ m, FiveGraphs.petersen.Adj m i ∧ FiveGraphs.petersen.Adj m j := by
  decide +kernel
theorem pet_no_tri : ∀ i j m : Fin 10, FiveGraphs.petersen.Adj m i → FiveGraphs.petersen.Adj m j → ¬ FiveGraphs.petersen.Adj i j := by
  decide +kernel
end OddCount

open OddCount in
/-- **Two Petersen graphs in a graph without triangles and 4-cycles share at most five vertices, or are the same.** -/
theorem petersen_overlap {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] {k : ℕ}
    (hreg : G.IsRegularOfDegree k) (hgirth : 5 ≤ G.egirth) (f g : FiveGraphs.petersen ↪g G) :
    (Finset.univ.image f ∩ Finset.univ.image g).card ≤ 5 ∨ Finset.univ.image f = Finset.univ.image g := by
  have hG := Five.of_girth hreg hgirth
  set S : Finset (Fin 10) := Finset.univ.filter fun i => f i ∈ Finset.univ.image g with hS
  have cS : Finset.univ.image f ∩ Finset.univ.image g = S.image f := by
    ext x
    simp only [hS, Finset.mem_inter, Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_filter]
    constructor
    · rintro ⟨⟨i, rfl⟩, h⟩; exact ⟨i, h, rfl⟩
    · rintro ⟨i, h, rfl⟩; exact ⟨⟨i, rfl⟩, h⟩
  have h := small_closed S (by
    intro i hi j hj m ij mi mj
    simp only [hS, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image] at hi hj ⊢
    obtain ⟨i', hi⟩ := hi
    obtain ⟨j', hj⟩ := hj
    have n1 : i' ≠ j' := by rintro rfl; exact ij (f.injective (hi.symm.trans hj))
    have n2 : ¬ FiveGraphs.petersen.Adj i' j' := by
      intro h
      have h1 := g.map_rel_iff.2 h
      rw [hi, hj] at h1
      exact pet_no_tri i j m mi mj (f.map_rel_iff.1 h1)
    obtain ⟨m', a1, a2⟩ := pet_common i' j' n1 n2
    have b1 := g.map_rel_iff.2 a1
    have b2 := g.map_rel_iff.2 a2
    rw [hi] at b1
    rw [hj] at b2
    exact ⟨m', hG.uniq (fun h => ij (f.injective h)) b1 b2 (f.map_rel_iff.2 mi) (f.map_rel_iff.2 mj)⟩)
  rcases h with h | h
  · left; rw [cS, Finset.card_image_of_injective _ f.injective]; exact h
  · right
    refine Finset.eq_of_subset_of_card_le ?_ ?_
    · intro x hx
      obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hx
      have : i ∈ S := h ▸ Finset.mem_univ i
      exact (Finset.mem_filter.1 this).2
    · rw [Finset.card_image_of_injective _ f.injective, Finset.card_image_of_injective _ g.injective]

open OddCount in
/-- **How many.** At an edge of a Moore graph of odd degree, let `S` be the number of Petersen graphs placed on `a b`
(each Petersen graph through the edge counts four times). Then at least `(k-1)² - S` ordered pairs of pentagons share a
path from `a b` that does not close up, and the ordered pairs on all paths satisfy `(S - (k-1)²)² ≤ (k-1)² · pairs`. -/
theorem edge_count {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] {k : ℕ}
    (hk : Odd k) (hk3 : 3 ≤ k) (hreg : G.IsRegularOfDegree k) (hcard : Fintype.card V = k ^ 2 + 1) (hgirth : 5 ≤ G.egirth)
    {a b : V} (ab : G.Adj a b) :
    (k - 1) * (k - 1) ≤ (openPairs G a b).card + (closed G a b).card ∧
    (((closed G a b).card : ℤ) - ((k - 1) * (k - 1) : ℕ)) ^ 2 ≤ ((k - 1) * (k - 1) : ℕ) * (pairs G a b).card :=
  openPairs_ge (Five.of_girth hreg hgirth) ((Five.of_girth hreg hgirth).exists_common (by omega) hcard) hk hk3 hcard ab
end DensePieces

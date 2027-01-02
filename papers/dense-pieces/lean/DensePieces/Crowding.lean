import Mathlib
/-! # Crowding: a dense piece on at most 15 vertices

Pentagons attached to an edge `a b` and a path `c d e` are more numerous than such edge-and-path pairs, so two of
them share a pair. Together they give a set of at most 15 vertices in which every vertex has three neighbours.
`order_bound`: a `k`-regular graph of girth at least five without such a set has at least `(10 k² - 14 k) / 9` vertices.
`dense_piece`: a Moore graph of degree at least 7 has such a set. This file uses Mathlib only. -/
set_option linter.unusedSectionVars false
namespace DensePieces
variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj] {k : ℕ}

/-- A nonempty set of at most `m` vertices in which every vertex has at least three neighbours. -/
def HasDense (G : SimpleGraph V) [DecidableRel G.Adj] (m : ℕ) : Prop :=
  ∃ s : Finset V, s.Nonempty ∧ s.card ≤ m ∧ ∀ v ∈ s, 3 ≤ (s.filter (G.Adj v)).card

/-- Three distinct neighbours inside `s`. -/
def Three (G : SimpleGraph V) (s : Finset V) (v : V) : Prop :=
  ∃ x y z, x ∈ s ∧ y ∈ s ∧ z ∈ s ∧ G.Adj v x ∧ G.Adj v y ∧ G.Adj v z ∧ x ≠ y ∧ x ≠ z ∧ y ≠ z

theorem hasDense_of_three {m : ℕ} (s : Finset V) (h0 : s.Nonempty) (h1 : s.card ≤ m) (h : ∀ v ∈ s, Three G s v) :
    HasDense G m := by
  refine ⟨s, h0, h1, fun v hv => ?_⟩
  obtain ⟨x, y, z, hx, hy, hz, ax, ay, az, xy, xz, yz⟩ := h v hv
  rw [← Finset.card_eq_three.2 ⟨x, y, z, xy, xz, yz, rfl⟩]
  refine Finset.card_le_card fun w hw => ?_
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl <;> simp [*]

/-- The pentagon `p q r s t`, with `p~a`, `q~c`, `r~e`, `s~b`, `t~d`, the edge `ab` and the path `c d e`:
a Petersen graph minus two edges. -/
structure Pat (G : SimpleGraph V) (a b c d e p q r s t : V) : Prop where
  ab : G.Adj a b
  cd : G.Adj c d
  de : G.Adj d e
  pq : G.Adj p q
  qr : G.Adj q r
  rs : G.Adj r s
  st : G.Adj s t
  tp : G.Adj t p
  ap : G.Adj a p
  cq : G.Adj c q
  er : G.Adj e r
  bs : G.Adj b s
  dt : G.Adj d t
  n1 : c ≠ e ∧ p ≠ b ∧ s ≠ a ∧ q ≠ d ∧ r ≠ d ∧ t ≠ c ∧ t ≠ e
  n2 : a ≠ q ∧ a ≠ t ∧ c ≠ p ∧ c ≠ r ∧ e ≠ q ∧ e ≠ s ∧ b ≠ r ∧ b ≠ t ∧ d ≠ s ∧ d ≠ p

/-- A `k`-regular graph of girth at least five: no triangles and no four-cycles. -/
structure Five (G : SimpleGraph V) [DecidableRel G.Adj] (k : ℕ) : Prop where
  regular : G.IsRegularOfDegree k
  tri : ∀ {x y z}, G.Adj x y → G.Adj y z → G.Adj z x → False
  uniq : ∀ {p q w w'}, p ≠ q → G.Adj w p → G.Adj w q → G.Adj w' p → G.Adj w' q → w = w'

theorem Five.of_girth (hreg : G.IsRegularOfDegree k) (hgirth : 5 ≤ G.egirth) : Five G k where
  regular := hreg
  tri := by
    intro x y z xy yz zx
    have hc : (SimpleGraph.Walk.cons xy (.cons yz (.cons zx .nil))).IsCycle := by
      rw [SimpleGraph.Walk.isCycle_def]
      have := xy.ne; have := yz.ne; have := zx.ne
      simp_all [eq_comm]
    have := hgirth.trans hc.egirth_le_length
    simp at this; exact absurd this (by decide)
  uniq := by
    intro p q w w' hpq h1 h2 h3 h4
    by_contra hw
    have hc : (SimpleGraph.Walk.cons h1 (.cons h3.symm (.cons h4 (.cons h2.symm .nil)))).IsCycle := by
      rw [SimpleGraph.Walk.isCycle_def]
      have := h1.ne; have := h2.ne; have := h3.ne; have := h4.ne
      simp_all [eq_comm]
    have := hgirth.trans hc.egirth_le_length
    simp at this; exact absurd this (by decide)

/-- `p` and `q` are at distance at least three. -/
def Lost (G : SimpleGraph V) (p q : V) : Prop := p ≠ q ∧ ¬ G.Adj p q ∧ ¬ ∃ w, G.Adj w p ∧ G.Adj w q

open Classical in
/-- The common neighbour, when there is one. -/
noncomputable def com (G : SimpleGraph V) (p q : V) : V := if h : ∃ w, G.Adj w p ∧ G.Adj w q then h.choose else p

theorem com_spec {p q : V} (h : ∃ w, G.Adj w p ∧ G.Adj w q) : G.Adj (com G p q) p ∧ G.Adj (com G p q) q := by
  rw [com, dite_eq_left h]; exact h.choose_spec

namespace Five
variable (hG : Five G k)
include hG

/-- Two pentagons on the same five vertices, in the same position, are equal as soon as they share a vertex
next to an end. -/
theorem pat_eq {a b c d e p q r s t p' q' r' s' t' : V} (h : Pat G a b c d e p q r s t)
    (h' : Pat G a b c d e p' q' r' s' t') (e0 : p = p' ∨ q = q' ∨ r = r' ∨ s = s') :
    p = p' ∧ q = q' ∧ r = r' ∧ s = s' ∧ t = t' := by
  have S : ∀ {a b}, G.Adj a b → G.Adj b a := fun h => h.symm
  have U : ∀ {p q w w'}, p ≠ q → G.Adj w p → G.Adj w q → G.Adj w' p → G.Adj w' q → w = w' := hG.uniq
  obtain ⟨ab, cd, de, pq, qr, rs, st, tp, ap, cq, er, bs, dt, n1, m1, m2, m3, m4, m5, m6, m7, m8, m9, m10⟩ := h
  obtain ⟨-, -, -, pq', qr', rs', st', tp', ap', cq', er', bs', dt', -, l1, l2, l3, l4, l5, l6, l7, l8, l9, l10⟩ := h'
  have A : p = p' → q = q' := fun i => U m3 (S cq) (S pq) (S cq') (i ▸ S pq')
  have B : q = q' → r = r' := fun i => U m5 (S er) (S qr) (S er') (i ▸ S qr')
  have C : r = r' → s = s' := fun i => U m7 (S bs) (S rs) (S bs') (i ▸ S rs')
  have D : s = s' → t = t' := fun i => U m9 (S dt) (S st) (S dt') (i ▸ S st')
  have E : t = t' → p = p' := fun i => U m2 (S ap) (S tp) (S ap') (i ▸ S tp')
  grind

theorem pat_ne {a b c d e p q r s t : V} (h : Pat G a b c d e p q r s t) :
    p ≠ r ∧ q ≠ s ∧ r ≠ t ∧ s ≠ p ∧ t ≠ q := by
  have T : ∀ {x y z}, G.Adj x y → G.Adj y z → G.Adj z x → False := hG.tri
  have U : ∀ {p q w w'}, p ≠ q → G.Adj w p → G.Adj w q → G.Adj w' p → G.Adj w' q → w = w' := hG.uniq
  obtain ⟨ab, cd, de, pq, qr, rs, st, tp, ap, cq, er, bs, dt, ⟨y1, y2, y3, y4, y5, y6, y7⟩, -⟩ := h
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rintro rfl; exact y3 (U y2 rs.symm bs.symm ap ab)
  · rintro rfl; exact y2 (U y3 pq ap.symm bs ab.symm)
  · rintro rfl; exact T de er dt.symm
  · rintro rfl; exact T ab bs ap.symm
  · rintro rfl; exact T cd dt cq.symm

/-- The neighbours that a pentagon gives to its own vertices. -/
theorem pat_three {a b c d e p q r s t : V} (h : Pat G a b c d e p q r s t) {S : Finset V}
    (hS : {a, b, c, d, e, p, q, r, s, t} ⊆ S) :
    Three G S p ∧ Three G S q ∧ Three G S r ∧ Three G S s ∧ Three G S t ∧ Three G S d := by
  obtain ⟨n1, n2, n3, n4, n5⟩ := hG.pat_ne h
  obtain ⟨ab, cd, de, pq, qr, rs, st, tp, ap, cq, er, bs, dt, ⟨y1, y2, y3, y4, y5, y6, y7⟩, l1, l2, l3, l4, l5, l6, l7, l8, l9, l10⟩ := h
  have H : ∀ x ∈ ({a, b, c, d, e, p, q, r, s, t} : Finset V), x ∈ S := fun x hx => hS hx
  simp only [Finset.mem_insert, Finset.mem_singleton, forall_eq_or_imp, forall_eq] at H
  obtain ⟨ha, hb, hc, hd, he, hp, hq, hr, hs, ht⟩ := H
  exact ⟨⟨a, q, t, ha, hq, ht, ap.symm, pq, tp.symm, l1, l2, n5.symm⟩,
    ⟨c, p, r, hc, hp, hr, cq.symm, pq.symm, qr, l3, l4, n1⟩,
    ⟨e, q, s, he, hq, hs, er.symm, qr.symm, rs, l5, l6, n2⟩,
    ⟨b, r, t, hb, hr, ht, bs.symm, rs.symm, st, l7, l8, n3⟩,
    ⟨d, s, p, hd, hs, hp, dt.symm, st.symm, tp, l9, l10, n4⟩,
    ⟨c, e, t, hc, he, ht, cd.symm, de, dt, y1, y6.symm, y7.symm⟩⟩

/-- Two pentagons on the same five vertices, with no common vertex next to an end, give a dense piece. -/
theorem dense_disjoint {a b c d e p q r s t p' q' r' s' t' : V} (h : Pat G a b c d e p q r s t)
    (h1 : Pat G a b c d e p' q' r' s' t' ∨ Pat G a b e d c p' r' q' s' t')
    (n : p ≠ p' ∧ q ≠ q' ∧ r ≠ r' ∧ s ≠ s') : HasDense G 15 := by
  obtain ⟨x1, x2, x3, x4⟩ := n
  refine hasDense_of_three ([a, b, c, d, e, p, q, r, s, t, p', q', r', s', t'].toFinset) ⟨a, by simp⟩
    (List.toFinset_card_le _) ?_
  generalize hS : [a, b, c, d, e, p, q, r, s, t, p', q', r', s', t'].toFinset = S
  have H : ∀ x ∈ [a, b, c, d, e, p, q, r, s, t, p', q', r', s', t'], x ∈ S := fun x hx => hS ▸ List.mem_toFinset.2 hx
  obtain ⟨b1, b2, b3, b4, b5, b6⟩ := hG.pat_three h (S := S) (by rw [← hS]; intro x hx; simp at hx ⊢; tauto)
  have h2 : Three G S p' ∧ Three G S q' ∧ Three G S r' ∧ Three G S s' ∧ Three G S t' ∧
      G.Adj a p' ∧ G.Adj c q' ∧ G.Adj e r' ∧ G.Adj b s' ∧ p' ≠ b ∧ s' ≠ a ∧ q' ≠ d ∧ r' ≠ d := by
    rcases h1 with h1 | h1
    · obtain ⟨c1, c2, c3, c4, c5, -⟩ := hG.pat_three h1 (S := S) (by rw [← hS]; intro x hx; simp at hx ⊢; tauto)
      exact ⟨c1, c2, c3, c4, c5, h1.ap, h1.cq, h1.er, h1.bs, h1.n1.2.1, h1.n1.2.2.1, h1.n1.2.2.2.1, h1.n1.2.2.2.2.1⟩
    · obtain ⟨c1, c3, c2, c4, c5, -⟩ := hG.pat_three h1 (S := S) (by rw [← hS]; intro x hx; simp at hx ⊢; tauto)
      exact ⟨c1, c2, c3, c4, c5, h1.ap, h1.er, h1.cq, h1.bs, h1.n1.2.1, h1.n1.2.2.1, h1.n1.2.2.2.2.1, h1.n1.2.2.2.1⟩
  obtain ⟨c1, c2, c3, c4, c5, ap', cq', er', bs', w1, w2, w3, w4⟩ := h2
  simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at H
  obtain ⟨ha, hb, hc, hd, he, hp, hq, hr, hs, ht, hp', hq', hr', hs', ht'⟩ := H
  obtain ⟨y1, y2, y3, y4, y5, y6, y7⟩ := h.n1
  have A : Three G S a := ⟨b, p, p', hb, hp, hp', h.ab, h.ap, ap', y2.symm, w1.symm, x1⟩
  have B : Three G S b := ⟨a, s, s', ha, hs, hs', h.ab.symm, h.bs, bs', y3.symm, w2.symm, x4⟩
  have C : Three G S c := ⟨d, q, q', hd, hq, hq', h.cd, h.cq, cq', y4.symm, w3.symm, x2⟩
  have E : Three G S e := ⟨d, r, r', hd, hr, hr', h.de.symm, h.er, er', y5.symm, w4.symm, x3⟩
  intro v hv
  rw [← hS] at hv
  simp only [List.mem_toFinset, List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> assumption

/-- Two pentagons in opposite positions that share the vertex next to `a` or `b` lie in a Petersen graph with `d`. -/
theorem dense_opposite {a b c d e p q r s t p' q' r' s' t' : V} (h : Pat G a b c d e p q r s t)
    (h1 : Pat G a b e d c p' r' q' s' t') (n : p = p' ∨ s = s') : HasDense G 15 := by
  have T : ∀ {x y z}, G.Adj x y → G.Adj y z → G.Adj z x → False := hG.tri
  have U : ∀ {p q w w'}, p ≠ q → G.Adj w p → G.Adj w q → G.Adj w' p → G.Adj w' q → w = w' := hG.uniq
  have P : p = p' → t = t' := fun i => U h.n2.2.2.2.2.2.2.2.2.2 h.dt.symm h.tp h1.dt.symm (i ▸ h1.tp)
  have P' : s = s' → t = t' := fun i => U h.n2.2.2.2.2.2.2.2.2.1 h.dt.symm h.st.symm h1.dt.symm (i ▸ h1.st.symm)
  have Q : t = t' → p = p' := fun i => U h.n2.2.1 h.ap.symm h.tp.symm h1.ap.symm (i ▸ h1.tp.symm)
  have Q' : t = t' → s = s' := fun i => U h.n2.2.2.2.2.2.2.2.1 h.bs.symm h.st h1.bs.symm (i ▸ h1.st)
  have e1 : t = t' := n.elim P P'
  obtain rfl := e1
  obtain rfl := Q rfl
  obtain rfl := Q' rfl
  obtain ⟨n1, n2, n3, n4, n5⟩ := hG.pat_ne h
  obtain ⟨m1, m2, m3, m4, m5⟩ := hG.pat_ne h1
  have x1 : q ≠ r' := by rintro rfl; exact h.n1.2.2.2.1 (U h.n1.1 h.cq.symm h1.cq.symm h.cd.symm h.de)
  have x2 : r ≠ q' := by rintro rfl; exact h.n1.2.2.2.2.1 (U h.n1.1 h1.er.symm h.er.symm h.cd.symm h.de)
  have x3 : q ≠ q' := by rintro rfl; exact T h.pq h1.qr.symm h1.pq.symm
  have x4 : r ≠ r' := by rintro rfl; exact T h.qr h1.pq.symm h.pq
  refine hasDense_of_three ([c, d, e, p, s, t, q, r, q', r'].toFinset) ⟨c, by simp⟩
    ((List.toFinset_card_le _).trans (by simp)) ?_
  generalize hS : [c, d, e, p, s, t, q, r, q', r'].toFinset = S
  have H : ∀ x ∈ [c, d, e, p, s, t, q, r, q', r'], x ∈ S := fun x hx => hS ▸ List.mem_toFinset.2 hx
  simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at H
  obtain ⟨hc, hd, he, hp, hs, ht, hq, hr, hq', hr'⟩ := H
  obtain ⟨y1, y2, y3, y4, y5, y6, y7⟩ := h.n1
  obtain ⟨-, l2, l3, l4, l5, l6, l7, l8, l9, l10⟩ := h.n2
  obtain ⟨-, -, -, z4, z5, z6, z7⟩ := h1.n1
  obtain ⟨-, -, o3, o4, o5, o6, -⟩ := h1.n2
  intro v hv
  rw [← hS] at hv
  simp only [List.mem_toFinset, List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨d, q, q', hd, hq, hq', h.cd, h.cq, h1.er, y4.symm, z5.symm, x3⟩
  · exact ⟨c, e, t, hc, he, ht, h.cd.symm, h.de, h.dt, y1, y6.symm, y7.symm⟩
  · exact ⟨d, r, r', hd, hr, hr', h.de.symm, h.er, h1.cq, y5.symm, z4.symm, x4⟩
  · exact ⟨q, t, r', hq, ht, hr', h.pq, h.tp.symm, h1.pq, n5.symm, x1, m5⟩
  · exact ⟨r, t, q', hr, ht, hq', h.rs.symm, h.st, h1.rs.symm, n3, x2, m3.symm⟩
  · exact ⟨d, p, s, hd, hp, hs, h.dt.symm, h.tp, h.st.symm, l10, l9, n4.symm⟩
  · exact ⟨c, p, r, hc, hp, hr, h.cq.symm, h.pq.symm, h.qr, l3, l4, n1⟩
  · exact ⟨e, q, s, he, hq, hs, h.er.symm, h.qr.symm, h.rs, l5, l6, n2⟩
  · exact ⟨c, r', s, hc, hr', hs, h1.er.symm, h1.qr.symm, h1.rs, o5, o6, m2⟩
  · exact ⟨e, p, q', he, hp, hq', h1.cq.symm, h1.pq.symm, h1.qr, o3, o4, m1⟩

/-- The remaining overlap is determined by `a, b, p, p', s'`. -/
theorem weak_det {a b c d e p q r s t q' r' p' s' t' c₁ d₁ e₁ q₁ r₁ s₁ t₁ q₂ r₂ t₂ : V}
    (h : Pat G a b c d e p q r s t) (h1 : Pat G a b e d c p' r' q' s' t') (n : q = q' ∨ r = r')
    (g : Pat G a b c₁ d₁ e₁ p q₁ r₁ s₁ t₁) (g1 : Pat G a b e₁ d₁ c₁ p' r₂ q₂ s' t₂) (m : q₁ = q₂ ∨ r₁ = r₂) :
    c = c₁ ∧ d = d₁ ∧ e = e₁ ∧ q = q₁ ∧ r = r₁ ∧ s = s₁ ∧ t = t₁ := by
  have T : ∀ {x y z}, G.Adj x y → G.Adj y z → G.Adj z x → False := hG.tri
  have U : ∀ {p q w w'}, p ≠ q → G.Adj w p → G.Adj w q → G.Adj w' p → G.Adj w' q → w = w' := hG.uniq
  have key : ∀ {c d e q r s t q' r' t'}, Pat G a b c d e p q r s t → Pat G a b e d c p' r' q' s' t' → (q = q' ∨ r = r') →
      q = q' ∧ r = r' := by
    intro c d e q r s t q' r' t' h h1 n
    have A : q = q' → r = r' := fun i => U h.n2.2.2.2.2.1 h.er.symm h.qr.symm h1.cq.symm (i ▸ h1.qr)
    have B : r = r' → q = q' := fun i => U h.n2.2.2.2.1 h.cq.symm h.qr h1.er.symm (i ▸ h1.qr.symm)
    tauto
  obtain ⟨rfl, rfl⟩ := key h h1 n
  obtain ⟨rfl, rfl⟩ := key g g1 m
  have i1 : p ≠ s' := by rintro rfl; exact T h.ab h1.bs h.ap.symm
  obtain rfl : q = q₁ := U i1 h.pq.symm h1.rs g.pq.symm g1.rs
  have i2 : q ≠ p' := by rintro rfl; exact T h.ap h.pq h1.ap.symm
  obtain rfl : r = r₁ := U i2 h.qr.symm h1.pq.symm g.qr.symm g1.pq.symm
  obtain rfl : s = s₁ := U h.n2.2.2.2.2.2.2.1 h.bs.symm h.rs.symm g.bs.symm g.rs.symm
  obtain rfl : t = t₁ := U (hG.pat_ne h).2.2.2.1.symm h.tp h.st.symm g.tp g.st.symm
  obtain rfl : t' = t₂ := U (hG.pat_ne h1).2.2.2.1.symm h1.tp h1.st.symm g1.tp g1.st.symm
  have i3 : t ≠ t' := by
    rintro rfl
    have : p = p' := U h.n2.2.1 h.ap.symm h.tp.symm h1.ap.symm h1.tp.symm
    subst this; exact T h.pq h.qr h1.pq.symm
  obtain rfl : d = d₁ := U i3 h.dt h1.dt g.dt g1.dt
  exact ⟨U h.n1.2.2.2.1 h.cq h.cd g.cq g.cd, rfl, U h.n1.2.2.2.2.1 h.er h.de.symm g.er g.de.symm, rfl, rfl, rfl, rfl⟩

theorem com_eq {p q w : V} (n : p ≠ q) (h1 : G.Adj w p) (h2 : G.Adj w q) : com G p q = w :=
  hG.uniq n (com_spec ⟨w, h1, h2⟩).1 (com_spec ⟨w, h1, h2⟩).2 h1 h2

/-- A pentagon can be built from `a, b, p, s, q, d`, unless one of three pairs is lost. -/
theorem exists_pat {a b p s q d t : V} (ab : G.Adj a b) (ap : G.Adj a p) (pb : p ≠ b) (bs : G.Adj b s) (sa : s ≠ a)
    (tp : G.Adj t p) (ts : G.Adj t s)
    (pq : G.Adj p q) (qa : q ≠ a) (qt : q ≠ t) (td : G.Adj t d) (dp : d ≠ p) (ds : d ≠ s) :
    (∃ c e r, Pat G a b c d e p q r s t) ∨ Lost G q s ∨ Lost G q d ∨ ∃ r, G.Adj r q ∧ G.Adj r s ∧ Lost G r d := by
  have T : ∀ {x y z}, G.Adj x y → G.Adj y z → G.Adj z x → False := hG.tri
  have U : ∀ {p q w w'}, p ≠ q → G.Adj w p → G.Adj w q → G.Adj w' p → G.Adj w' q → w = w' := hG.uniq
  have ps : p ≠ s := by rintro rfl; exact T ab bs ap.symm
  have nps : ¬ G.Adj p s := fun h => pb (U sa.symm ap.symm h ab.symm bs)
  have qs : q ≠ s := by rintro rfl; exact nps pq
  have nqs : ¬ G.Adj q s := fun h => qt (U ps pq.symm h tp ts)
  by_cases H1 : ∃ r, G.Adj r q ∧ G.Adj r s
  swap; · exact Or.inr (Or.inl ⟨qs, nqs, H1⟩)
  obtain ⟨r, rq, rs⟩ := H1
  have rt : r ≠ t := by rintro rfl; exact T pq rq.symm tp
  have rp : r ≠ p := by rintro rfl; exact nps rs
  have qd : q ≠ d := by rintro rfl; exact T tp pq td.symm
  have nqd : ¬ G.Adj q d := fun h => qt (U dp.symm pq.symm h tp td)
  have rd : r ≠ d := by rintro rfl; exact T rs ts.symm td
  have nrd : ¬ G.Adj r d := fun h => rt (U ds.symm rs h ts td)
  by_cases H2 : ∃ c, G.Adj c q ∧ G.Adj c d
  swap; · exact Or.inr (Or.inr (Or.inl ⟨qd, nqd, H2⟩))
  by_cases H3 : ∃ e, G.Adj e r ∧ G.Adj e d
  swap; · exact Or.inr (Or.inr (Or.inr ⟨r, rq, rs, rd, nrd, H3⟩))
  obtain ⟨c, cq, cd⟩ := H2
  obtain ⟨e, er, ed⟩ := H3
  have at' : a ≠ t := by rintro rfl; exact T ab bs ts.symm
  have bt : b ≠ t := by rintro rfl; exact T ab.symm ap tp.symm
  have nad : ¬ G.Adj a d := fun h => at' (U dp.symm ap h tp td)
  have nbd : ¬ G.Adj b d := fun h => bt (U ds.symm bs h ts td)
  refine Or.inl ⟨c, e, r, ab, cd, ed.symm, pq, rq.symm, rs, ts.symm, tp, ap, cq, er, bs, td.symm,
    ⟨?_, pb, sa, qd, rd, ?_, ?_⟩, qa.symm, at', ?_, ?_, ?_, ?_, ?_, bt, ds, dp⟩
  · rintro rfl; exact T cq.symm er rq
  · rintro rfl; exact T pq cq.symm tp
  · rintro rfl; exact T rs ts.symm er
  · rintro rfl; exact T tp cd td.symm
  · rintro rfl; exact nrd cd
  · rintro rfl; exact nqd ed
  · rintro rfl; exact T ts ed td.symm
  · rintro rfl; exact pb (U qa pq ap.symm rq ab.symm)

end Five

/-- Dependent pairs as a finset, with constant size of the second part. -/
theorem card_sigma_const {α β : Type*} (P : Finset α) (F : α → Finset β) (m : ℕ) (h : ∀ x ∈ P, (F x).card = m) :
    (P.sigma F).card = P.card * m := by
  rw [Finset.card_sigma, Finset.sum_const_nat h]

namespace Five
variable (hG : Five G k)
include hG

theorem card_nb (v : V) : (G.neighborFinset v).card = k := hG.regular v

theorem card_nb1 {v x : V} (h : G.Adj v x) : ((G.neighborFinset v).erase x).card = k - 1 := by
  rw [Finset.card_erase_of_mem (by simpa using h), hG.card_nb]

theorem card_nb2 {v x y : V} (h : G.Adj v x) (h' : G.Adj v y) (n : x ≠ y) :
    (((G.neighborFinset v).erase x).erase y).card = k - 2 := by
  rw [Finset.card_erase_of_mem (by simpa using ⟨n.symm, h'⟩), hG.card_nb1 h]; rfl

/-- Ordered pairs at distance at least three. -/
noncomputable def lost (G : SimpleGraph V) : Finset (Σ _ : V, V) := by
  classical exact Finset.univ.filter fun x => Lost G x.1 x.2

/-- The number of lost pairs: `n (n - 1 - k²)`. -/
theorem card_lost : (lost G).card + Fintype.card V * (1 + k + k * (k - 1)) ≤ Fintype.card V * Fintype.card V := by
  classical
  let D : V → Finset V := fun p => Finset.univ.filter fun q => Lost G p q
  have e : (lost G).card = ∑ p : V, (D p).card := by
    rw [← Finset.card_sigma]; congr 1; ext ⟨p, q⟩; simp [lost, D]
  have key : ∀ p : V, (D p).card + (1 + k + k * (k - 1)) ≤ Fintype.card V := by
    intro p
    let S := (G.neighborFinset p).sigma (fun w => (G.neighborFinset w).erase p)
    have hS : S.card = k * (k - 1) := by
      rw [card_sigma_const _ _ (k - 1) fun w hw => hG.card_nb1 (by simpa using ((G.mem_neighborFinset _ _).1 hw).symm), hG.card_nb]
    have hi : Set.InjOn (fun x : (Σ _ : V, V) => x.2) S := by
      rintro ⟨w, q⟩ hw ⟨w', q'⟩ hw' (rfl : q = q')
      simp only [S, Finset.coe_sigma, Set.mem_sigma_iff, Finset.mem_coe, Finset.mem_erase, SimpleGraph.mem_neighborFinset] at hw hw'
      rw [hG.uniq hw.2.1.symm hw.1.symm hw.2.2 hw'.1.symm hw'.2.2]
    have hI := Finset.card_image_of_injOn hi
    have d1 : Disjoint (D p) (insert p (G.neighborFinset p)) := by
      rw [Finset.disjoint_left]; intro q hq h
      have hq := (Finset.mem_filter.1 hq).2
      rcases Finset.mem_insert.1 h with h | h
      · exact hq.1 h.symm
      · exact hq.2.1 (by simpa using h)
    have d2 : Disjoint (D p ∪ insert p (G.neighborFinset p)) (S.image fun x => x.2) := by
      rw [Finset.disjoint_right]; intro q hq h
      obtain ⟨⟨w, q'⟩, hw, rfl⟩ := Finset.mem_image.1 hq
      simp only [S, Finset.mem_sigma, Finset.mem_erase, SimpleGraph.mem_neighborFinset] at hw
      rcases Finset.mem_union.1 h with h | h
      · exact (Finset.mem_filter.1 h).2.2.2 ⟨w, hw.1.symm, hw.2.2⟩
      · rcases Finset.mem_insert.1 h with h | h
        · exact hw.2.1 h
        · exact hG.tri hw.1 hw.2.2 ((G.mem_neighborFinset _ _).1 h).symm
    have := Finset.card_le_univ ((D p ∪ insert p (G.neighborFinset p)) ∪ S.image fun x => x.2)
    rw [Finset.card_union_of_disjoint d2, Finset.card_union_of_disjoint d1, Finset.card_insert_of_notMem (by simp), hG.card_nb,
      hI, hS] at this
    omega
  have := Finset.sum_le_sum fun p (_ : p ∈ Finset.univ) => key p
  rw [Finset.sum_add_distrib, ← e] at this
  simpa [mul_comm] using this

/-- An edge `a b` and a path `c d e`, listed as `((a, b), (d, c), e)`. With `J` there is no edge between them. -/
noncomputable def Zs (G : SimpleGraph V) [DecidableRel G.Adj] (J : Prop) : Finset ((Σ _ : V, V) × (Σ _ : (Σ _ : V, V), V)) := by
  classical exact Finset.univ.filter fun x => G.Adj x.1.1 x.1.2 ∧ G.Adj x.2.1.1 x.2.1.2 ∧ G.Adj x.2.1.1 x.2.2 ∧ x.2.1.2 ≠ x.2.2 ∧
    (J → (¬ G.Adj x.1.1 x.2.1.1 ∧ ¬ G.Adj x.1.2 x.2.1.1) ∧ (¬ G.Adj x.1.1 x.2.1.2 ∧ ¬ G.Adj x.1.2 x.2.1.2) ∧
      (¬ G.Adj x.1.1 x.2.2 ∧ ¬ G.Adj x.1.2 x.2.2))

omit hG in
theorem mem_Zs {J : Prop} {x : (Σ _ : V, V) × (Σ _ : (Σ _ : V, V), V)} : x ∈ Zs G J ↔ G.Adj x.1.1 x.1.2 ∧ G.Adj x.2.1.1 x.2.1.2 ∧ G.Adj x.2.1.1 x.2.2 ∧ x.2.1.2 ≠ x.2.2 ∧
    (J → (¬ G.Adj x.1.1 x.2.1.1 ∧ ¬ G.Adj x.1.2 x.2.1.1) ∧ (¬ G.Adj x.1.1 x.2.1.2 ∧ ¬ G.Adj x.1.2 x.2.1.2) ∧
      (¬ G.Adj x.1.1 x.2.2 ∧ ¬ G.Adj x.1.2 x.2.2)) := by
  simp [Zs]

/-- All such pairs. -/
theorem card_Zs (J : Prop) : (Zs G J).card ≤ Fintype.card V * k * (Fintype.card V * k * k) := by
  classical
  let E : Finset (Σ _ : V, V) := Finset.univ.sigma fun a => G.neighborFinset a
  have cE : E.card = Fintype.card V * k := card_sigma_const _ _ _ fun a _ => hG.card_nb a
  have cF := card_sigma_const E (fun x => G.neighborFinset x.1) k fun _ _ => hG.card_nb _
  rw [← cE, ← cF, ← Finset.card_product]
  refine Finset.card_le_card fun x hx => ?_
  have h := mem_Zs.1 hx
  simp [E, h.1, h.2.1, h.2.2.1]

/-- The pairs with no edge between them in a Moore graph. -/
theorem card_Zs_moore (hk : 3 ≤ k) (hn : Fintype.card V = k ^ 2 + 1) (hl : ∀ p q, ¬ Lost G p q) :
    (Zs G True).card ≤ Fintype.card V * k * ((k - 1) * (k - 1)) * (k - 2) * (k - 3) := by
  classical
  let E : Finset (Σ _ : V, V) := Finset.univ.sigma fun a => G.neighborFinset a
  have cE : E.card = Fintype.card V * k := card_sigma_const _ _ _ fun a _ => hG.card_nb a
  let E1 := E.sigma fun x => Finset.univ \ (G.neighborFinset x.1 ∪ G.neighborFinset x.2)
  have c1 : E1.card = Fintype.card V * k * ((k - 1) * (k - 1)) := by
    rw [← cE]
    refine card_sigma_const _ _ _ fun x hx => ?_
    have hx : G.Adj x.1 x.2 := by simpa [E] using hx
    have hd : Disjoint (G.neighborFinset x.1) (G.neighborFinset x.2) := by
      rw [Finset.disjoint_left]; intro y h1 h2
      exact hG.tri hx ((G.mem_neighborFinset _ _).1 h2) ((G.mem_neighborFinset _ _).1 h1).symm
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_union_of_disjoint hd, hG.card_nb, hG.card_nb,
      Finset.card_univ, hn]
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hk
    rw [show 3 + m - 1 = 2 + m by omega]
    have : (3 + m) ^ 2 + 1 = (2 + m) * (2 + m) + (3 + m + (3 + m)) := by ring
    omega
  have near : ∀ x ∈ E1, (G.Adj x.1.1 x.1.2 ∧ x.2 ≠ x.1.1 ∧ x.2 ≠ x.1.2) ∧ (∃ w, G.Adj w x.1.1 ∧ G.Adj w x.2) ∧ (∃ w, G.Adj w x.1.2 ∧ G.Adj w x.2) := by
    intro x hx
    simp only [E1, E, Finset.mem_sigma, Finset.mem_univ, true_and, Finset.mem_sdiff, Finset.mem_union,
      SimpleGraph.mem_neighborFinset, not_or] at hx
    have n1 : x.2 ≠ x.1.1 := fun h => hx.2.2 (h ▸ hx.1.symm)
    have n2 : x.2 ≠ x.1.2 := fun h => hx.2.1 (h ▸ hx.1)
    refine ⟨⟨hx.1, n1, n2⟩, ?_, ?_⟩
    · by_contra h; exact hl _ _ ⟨n1.symm, hx.2.1, h⟩
    · by_contra h; exact hl _ _ ⟨n2.symm, hx.2.2, h⟩
  have two : ∀ x ∈ E1, G.Adj x.2 (com G x.1.1 x.2) ∧ G.Adj x.2 (com G x.1.2 x.2) ∧ com G x.1.1 x.2 ≠ com G x.1.2 x.2 := by
    intro x hx
    obtain ⟨⟨h0, -, -⟩, h1, h2⟩ := near x hx
    have g1 := com_spec h1
    have g2 := com_spec h2
    exact ⟨g1.2.symm, g2.2.symm, fun h => hG.tri h0 (h ▸ g2.1.symm) g1.1⟩
  let E2 := E1.sigma fun x => ((G.neighborFinset x.2).erase (com G x.1.1 x.2)).erase (com G x.1.2 x.2)
  have c2 : E2.card = Fintype.card V * k * ((k - 1) * (k - 1)) * (k - 2) := by
    rw [← c1]
    exact card_sigma_const _ _ _ fun x hx => hG.card_nb2 (two x hx).1 (two x hx).2.1 (two x hx).2.2
  let E3 := E2.sigma fun x => (((G.neighborFinset x.1.2).erase (com G x.1.1.1 x.1.2)).erase (com G x.1.1.2 x.1.2)).erase x.2
  have c3 : E3.card = Fintype.card V * k * ((k - 1) * (k - 1)) * (k - 2) * (k - 3) := by
    rw [← c2]
    refine card_sigma_const _ _ _ fun x hx => ?_
    obtain ⟨hx1, hx2⟩ := Finset.mem_sigma.1 hx
    rw [Finset.card_erase_of_mem hx2, hG.card_nb2 (two _ hx1).1 (two _ hx1).2.1 (two _ hx1).2.2]; omega
  rw [← c3]
  refine Finset.card_le_card_of_injOn (fun x => ⟨⟨⟨x.1, x.2.1.1⟩, x.2.1.2⟩, x.2.2⟩) ?_ ?_
  · intro x hx
    obtain ⟨h1, h2, h3, h4, h5⟩ := mem_Zs.1 (Finset.mem_coe.1 hx)
    obtain ⟨⟨a1, a2⟩, ⟨b1, b2⟩, c1, c2⟩ := h5 trivial
    have m1 : (⟨x.1, x.2.1.1⟩ : Σ _ : (Σ _ : V, V), V) ∈ E1 := by simp [E1, E, h1, a1, a2]
    obtain ⟨-, w1, w2⟩ := near _ m1
    have w1 := (com_spec w1).1
    have w2 := (com_spec w2).1
    have q1 : ∀ y, ¬ G.Adj x.1.1 y → y ≠ com G x.1.1 x.2.1.1 := fun y h e => h (e ▸ w1.symm)
    have q2 : ∀ y, ¬ G.Adj x.1.2 y → y ≠ com G x.1.2 x.2.1.1 := fun y h e => h (e ▸ w2.symm)
    refine Finset.mem_coe.2 (Finset.mem_sigma.2 ⟨Finset.mem_sigma.2 ⟨m1, ?_⟩, ?_⟩)
    · simp [q1 _ b1, q2 _ b2, h2]
    · simp [q1 _ c1, q2 _ c2, h3, h4.symm]
  · rintro ⟨x, ⟨⟨d, c⟩, e⟩⟩ _ ⟨x', ⟨⟨d', c'⟩, e'⟩⟩ _ h
    simp only [Sigma.mk.injEq, heq_eq_eq] at h
    obtain ⟨⟨⟨rfl, rfl⟩, rfl⟩, rfl⟩ := h
    rfl

/-- The crowding count, when two pentagons on the same five vertices overlap only in the last way.
With `J`, only pentagons for which `b c` and `a e` are not edges are used. -/
theorem crowding_gen (J : Prop) [Decidable J]
    (hS : ∀ {a b c d e p q r s t p' q' r' s' t' : V}, Pat G a b c d e p q r s t → (J → ¬ G.Adj b c ∧ ¬ G.Adj a e) →
      Pat G a b c d e p' q' r' s' t' → p ≠ p' ∧ q ≠ q' ∧ r ≠ r' ∧ s ≠ s' → False)
    (hO : ∀ {a b c d e p q r s t p' q' r' s' t' : V}, Pat G a b c d e p q r s t →
      Pat G a b e d c p' r' q' s' t' → p ≠ p' ∧ q ≠ q' ∧ r ≠ r' ∧ s ≠ s' → False)
    (hP : ∀ {a b c d e p q r s t p' q' r' s' t' : V}, Pat G a b c d e p q r s t →
      Pat G a b e d c p' r' q' s' t' → p = p' ∨ s = s' → False) :
    2 * (Fintype.card V * k * (k - 1) * (k - 1) * (k - 2) * (k - 2)) ≤
      (Zs G J).card + Fintype.card V * k * (k - 1) * (k - 2) * (k - 1) +
      2 * ((lost G).card * k * (k - 2) * (k - 2) + 3 * ((lost G).card * k * k * k)) +
      4 * (if J then Fintype.card V * k * (k - 1) * (k - 1) * (k - 2) else 0) := by
  classical
  let E : Finset (Σ _ : V, V) := Finset.univ.sigma fun a => G.neighborFinset a
  let T1 := E.sigma fun x => (G.neighborFinset x.1).erase x.2
  let T2 := T1.sigma fun x => (G.neighborFinset x.1.2).erase x.1.1
  let T2g := T2.filter fun x => ∃ w, G.Adj w x.1.2 ∧ G.Adj w x.2
  let T3 := T2g.sigma fun x => ((G.neighborFinset x.1.2).erase x.1.1.1).erase (com G x.1.2 x.2)
  let T4 := T3.sigma fun x => ((G.neighborFinset (com G x.1.1.2 x.1.2)).erase x.1.1.2).erase x.1.2
  have cE : E.card = Fintype.card V * k := card_sigma_const _ _ _ fun a _ => hG.card_nb a
  have f1 : ∀ x ∈ T2g, com G x.1.2 x.2 ≠ x.1.1.1 ∧ G.Adj (com G x.1.2 x.2) x.1.2 ∧ G.Adj (com G x.1.2 x.2) x.2 ∧ x.1.2 ≠ x.2 := by
    rintro ⟨⟨⟨a, b⟩, p⟩, s⟩ hx
    obtain ⟨hx, hw⟩ := Finset.mem_filter.1 hx
    simp only [T2, T1, E, Finset.mem_sigma, Finset.mem_univ, true_and, Finset.mem_erase, SimpleGraph.mem_neighborFinset] at hx hw ⊢
    obtain ⟨⟨ab, pb, ap⟩, sa, bs⟩ := hx
    have ps : p ≠ s := by rintro rfl; exact hG.tri ab bs ap.symm
    obtain ⟨tp, ts⟩ := com_spec hw
    exact ⟨fun h => hG.tri ab bs (h ▸ ts).symm, tp, ts, ps⟩
  have c1 : T1.card = Fintype.card V * k * (k - 1) := by
    rw [← cE]; exact card_sigma_const _ _ _ fun x hx => hG.card_nb1 (by simpa [E] using hx)
  have c2 : T2.card = Fintype.card V * k * (k - 1) * (k - 1) := by
    rw [← c1]; exact card_sigma_const _ _ _ fun x hx => hG.card_nb1 (by
      have : G.Adj x.1.1 x.1.2 := by simp only [T1, E, Finset.mem_sigma, Finset.mem_univ, true_and, SimpleGraph.mem_neighborFinset] at hx; exact hx.1
      exact this.symm)
  have L : ∀ x, x ∈ lost G ↔ Lost G x.1 x.2 := fun x => by simp [lost]
  have c2' : T2.card ≤ T2g.card + (lost G).card * k := by
    rw [← Finset.card_filter_add_card_filter_not (s := T2) fun x => ∃ w, G.Adj w x.1.2 ∧ G.Adj w x.2]
    refine Nat.add_le_add_left ?_ _
    rw [← card_sigma_const (lost G) (fun x => G.neighborFinset x.1) k fun _ _ => hG.card_nb _]
    refine Finset.card_le_card_of_injOn (fun x => ⟨⟨x.1.2, x.2⟩, x.1.1.1⟩) ?_ ?_
    · rintro ⟨⟨⟨a, b⟩, p⟩, s⟩ hx
      obtain ⟨hx, hw⟩ := Finset.mem_filter.1 hx
      simp only [T2, T1, E, Finset.mem_sigma, Finset.mem_univ, true_and, Finset.mem_erase, SimpleGraph.mem_neighborFinset] at hx hw
      obtain ⟨⟨ab, pb, ap⟩, sa, bs⟩ := hx
      refine Finset.mem_coe.2 (Finset.mem_sigma.2 ⟨(L _).2 ⟨?_, ?_, hw⟩, by simpa using ap.symm⟩)
      · intro e; have e : p = s := e; subst e; exact hG.tri ab bs ap.symm
      · exact fun h => pb (hG.uniq sa.symm ap.symm h ab.symm bs)
    · rintro ⟨⟨⟨a, b⟩, p⟩, s⟩ hx ⟨⟨⟨a', b'⟩, p'⟩, s'⟩ hx' he
      have hx := (Finset.mem_filter.1 hx).1
      have hx' := (Finset.mem_filter.1 hx').1
      simp only [T2, T1, E, Finset.mem_sigma, Finset.mem_univ, true_and, Finset.mem_erase, SimpleGraph.mem_neighborFinset] at hx hx'
      simp only [Sigma.mk.injEq, heq_eq_eq] at he
      obtain ⟨⟨rfl, rfl⟩, rfl⟩ := he
      obtain ⟨⟨ab, pb, ap⟩, sa, bs⟩ := hx
      obtain ⟨⟨ab', pb', ap'⟩, sa', bs'⟩ := hx'
      obtain rfl := hG.uniq sa.symm ab.symm bs ab'.symm bs'
      rfl
  have c3 : T3.card = T2g.card * (k - 2) := by
    refine card_sigma_const _ _ _ fun x hx => ?_
    have h := f1 x hx
    have : G.Adj x.1.1.1 x.1.2 := by
      have hx := (Finset.mem_filter.1 hx).1
      simp only [T2, T1, Finset.mem_sigma, Finset.mem_erase, SimpleGraph.mem_neighborFinset] at hx; exact hx.1.2.2
    exact hG.card_nb2 this.symm h.2.1.symm h.1.symm
  have c4 : T4.card = T2g.card * (k - 2) * (k - 2) := by
    rw [← c3]; refine card_sigma_const _ _ _ fun x hx => ?_
    have h := f1 x.1 (Finset.mem_sigma.1 hx).1
    exact hG.card_nb2 h.2.1 h.2.2.1 h.2.2.2
  let T5 := T4.filter fun x => ∃ c e r, Pat G x.1.1.1.1.1 x.1.1.1.1.2 c x.2 e x.1.1.1.2 x.1.2 r x.1.1.2 (com G x.1.1.1.2 x.1.1.2) ∧
      (J → ¬ G.Adj x.1.1.1.1.2 c ∧ ¬ G.Adj x.1.1.1.1.1 e)
  have g4 : ∀ x ∈ T4, G.Adj x.1.1.1.1.1 x.1.1.1.1.2 ∧ x.1.1.1.2 ≠ x.1.1.1.1.2 ∧ G.Adj x.1.1.1.1.1 x.1.1.1.2 ∧
      x.1.1.2 ≠ x.1.1.1.1.1 ∧ G.Adj x.1.1.1.1.2 x.1.1.2 ∧ x.1.2 ≠ com G x.1.1.1.2 x.1.1.2 ∧ x.1.2 ≠ x.1.1.1.1.1 ∧
      G.Adj x.1.1.1.2 x.1.2 ∧ x.2 ≠ x.1.1.2 ∧ x.2 ≠ x.1.1.1.2 ∧ G.Adj (com G x.1.1.1.2 x.1.1.2) x.2 ∧
      G.Adj (com G x.1.1.1.2 x.1.1.2) x.1.1.1.2 ∧ G.Adj (com G x.1.1.1.2 x.1.1.2) x.1.1.2 := by
    intro x hx
    have h := f1 x.1.1 (Finset.mem_sigma.1 (Finset.mem_sigma.1 hx).1).1
    simp only [T4, T3, T2g, T2, T1, E, Finset.mem_sigma, Finset.mem_univ, true_and, Finset.mem_erase, Finset.mem_filter, SimpleGraph.mem_neighborFinset] at hx
    obtain ⟨⟨⟨⟨⟨ab, pb, ap⟩, sa, bs⟩, -⟩, qt, qa, pq⟩, ds, dp, td⟩ := hx
    exact ⟨ab, pb, ap, sa, bs, qt, qa, pq, ds, dp, td, h.2.1, h.2.2.1⟩
  have bad : ∀ x ∈ T4, x ∉ T5 → Lost G x.1.2 x.1.1.2 ∨ Lost G x.1.2 x.2 ∨
      (∃ r, G.Adj r x.1.2 ∧ G.Adj r x.1.1.2 ∧ Lost G r x.2) ∨
      (J ∧ ∃ c e r, Pat G x.1.1.1.1.1 x.1.1.1.1.2 c x.2 e x.1.1.1.2 x.1.2 r x.1.1.2 (com G x.1.1.1.2 x.1.1.2) ∧ (G.Adj x.1.1.1.1.2 c ∨ G.Adj x.1.1.1.1.1 e)) := by
    intro x hx hn
    obtain ⟨ab, pb, ap, sa, bs, qt, qa, pq, ds, dp, td, tp, ts⟩ := g4 x hx
    rcases hG.exists_pat ab ap pb bs sa tp ts pq qa qt td dp ds with ⟨c, e, r, h⟩ | h | h | h
    · refine .inr (.inr (.inr ?_))
      by_contra h'
      refine hn (Finset.mem_filter.2 ⟨hx, c, e, r, h, fun hJ => ?_⟩)
      exact ⟨fun h1 => h' ⟨hJ, c, e, r, h, .inl h1⟩, fun h1 => h' ⟨hJ, c, e, r, h, .inr h1⟩⟩
    · exact .inl h
    · exact .inr (.inl h)
    · exact .inr (.inr (.inl h))
  have inj4 : ∀ x ∈ T4, ∀ y ∈ T4, x.1.1.1.1.1 = y.1.1.1.1.1 → x.1.1.1.2 = y.1.1.1.2 → x.1.1.2 = y.1.1.2 → x.1.2 = y.1.2 →
      x.2 = y.2 → x = y := by
    intro x hx y hy
    have h := g4 x hx
    have h' := g4 y hy
    obtain ⟨⟨⟨⟨⟨a, b⟩, p⟩, s⟩, q⟩, d⟩ := x
    obtain ⟨⟨⟨⟨⟨a', b'⟩, p'⟩, s'⟩, q'⟩, d'⟩ := y
    simp only at h h' ⊢
    rintro rfl rfl rfl rfl rfl
    obtain rfl := hG.uniq h.2.2.2.1.symm h.1.symm h.2.2.2.2.1 h'.1.symm h'.2.2.2.2.1
    rfl
  have l1 : (T4.filter fun x => Lost G x.1.2 x.1.1.2).card ≤ (lost G).card * k * k * k := by
    rw [← card_sigma_const (lost G) (fun x => G.neighborFinset x.1) k fun _ _ => hG.card_nb _,
      ← card_sigma_const _ (fun x => G.neighborFinset x.2) k fun _ _ => hG.card_nb _,
      ← card_sigma_const _ (fun x => G.neighborFinset (com G x.1.2 x.1.1.2)) k fun _ _ => hG.card_nb _]
    refine Finset.card_le_card_of_injOn (fun x => ⟨⟨⟨⟨x.1.2, x.1.1.2⟩, x.1.1.1.2⟩, x.1.1.1.1.1⟩, x.2⟩) ?_ ?_
    · intro x hx
      obtain ⟨hx, hl⟩ := Finset.mem_filter.1 hx
      obtain ⟨ab, pb, ap, sa, bs, qt, qa, pq, ds, dp, td, tp, ts⟩ := g4 x hx
      simp [L, hl, pq.symm, ap.symm, td]
    · intro x hx y hy he
      simp only [Sigma.mk.injEq, heq_eq_eq] at he
      obtain ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩ := he
      exact inj4 x (Finset.mem_filter.1 hx).1 y (Finset.mem_filter.1 hy).1 h4 h3 h2 h1 h5
  have l2 : (T4.filter fun x => Lost G x.1.2 x.2).card ≤ (lost G).card * k * k * k := by
    rw [← card_sigma_const (lost G) (fun x => G.neighborFinset x.1) k fun _ _ => hG.card_nb _,
      ← card_sigma_const _ (fun x => G.neighborFinset x.2) k fun _ _ => hG.card_nb _,
      ← card_sigma_const _ (fun x => G.neighborFinset (com G x.1.2 x.1.1.2)) k fun _ _ => hG.card_nb _]
    refine Finset.card_le_card_of_injOn (fun x => ⟨⟨⟨⟨x.1.2, x.2⟩, x.1.1.1.2⟩, x.1.1.1.1.1⟩, x.1.1.2⟩) ?_ ?_
    · intro x hx
      obtain ⟨hx, hl⟩ := Finset.mem_filter.1 hx
      obtain ⟨ab, pb, ap, sa, bs, qt, qa, pq, ds, dp, td, tp, ts⟩ := g4 x hx
      simp [L, hl, pq.symm, ap.symm, hG.com_eq dp.symm tp td, ts]
    · intro x hx y hy he
      simp only [Sigma.mk.injEq, heq_eq_eq] at he
      obtain ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩ := he
      exact inj4 x (Finset.mem_filter.1 hx).1 y (Finset.mem_filter.1 hy).1 h4 h3 h5 h1 h2
  have l3 : (T4.filter fun x => ∃ r, G.Adj r x.1.2 ∧ G.Adj r x.1.1.2 ∧ Lost G r x.2).card ≤ (lost G).card * k * k * k := by
    rw [← card_sigma_const (lost G) (fun x => G.neighborFinset x.1) k fun _ _ => hG.card_nb _,
      ← card_sigma_const _ (fun x => G.neighborFinset (com G x.2 x.1.2)) k fun _ _ => hG.card_nb _,
      ← card_sigma_const _ (fun x => G.neighborFinset x.2) k fun _ _ => hG.card_nb _]
    refine Finset.card_le_card_of_injOn (fun x => ⟨⟨⟨⟨com G x.1.2 x.1.1.2, x.2⟩, x.1.1.2⟩, x.1.1.1.2⟩, x.1.1.1.1.1⟩) ?_ ?_
    · intro x hx
      obtain ⟨hx, r, rq, rs, hl⟩ := Finset.mem_filter.1 hx
      obtain ⟨ab, pb, ap, sa, bs, qt, qa, pq, ds, dp, td, tp, ts⟩ := g4 x hx
      have qs : x.1.2 ≠ x.1.1.2 := by
        intro e; rw [e] at pq; exact pb (hG.uniq sa.symm ap.symm pq ab.symm bs)
      have e1 := hG.com_eq qs rq rs
      have e2 := hG.com_eq ds.symm ts td
      simp [L, e1, hl, rs, e2, tp, ap.symm]
    · intro x hx y hy he
      simp only [Sigma.mk.injEq, heq_eq_eq] at he
      obtain ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩ := he
      obtain ⟨hx, r, rq, rs, hl⟩ := Finset.mem_filter.1 hx
      obtain ⟨hy, r', rq', rs', hl'⟩ := Finset.mem_filter.1 hy
      have gx := g4 x hx
      have gy := g4 y hy
      refine inj4 x hx y hy h5 h4 h3 ?_ h2
      have qs : ∀ z ∈ T4, z.1.2 ≠ z.1.1.2 := by
        intro z hz e
        obtain ⟨ab, pb, ap, sa, bs, qt, qa, pq, ds, dp, td, tp, ts⟩ := g4 z hz
        rw [e] at pq; exact pb (hG.uniq sa.symm ap.symm pq ab.symm bs)
      rw [hG.com_eq (qs x hx) rq rs, hG.com_eq (qs y hy) rq' rs'] at h1
      subst h1
      have pr : x.1.1.1.2 ≠ r := by
        intro e
        obtain ⟨ab, pb, ap, sa, bs, qt, qa, pq, ds, dp, td, tp, ts⟩ := gx
        rw [← e] at rs; exact pb (hG.uniq sa.symm ap.symm rs ab.symm bs)
      exact hG.uniq pr gx.2.2.2.2.2.2.2.1.symm rq.symm (h4 ▸ gy.2.2.2.2.2.2.2.1.symm) rq'.symm
  have l4 : (T4.filter fun x => ∃ c e r, Pat G x.1.1.1.1.1 x.1.1.1.1.2 c x.2 e x.1.1.1.2 x.1.2 r x.1.1.2 (com G x.1.1.1.2 x.1.1.2) ∧
      G.Adj x.1.1.1.1.2 c).card ≤ T3.card := by
    refine Finset.card_le_card_of_injOn (fun x => x.1) (fun x hx => (Finset.mem_sigma.1 (Finset.mem_filter.1 hx).1).1) ?_
    rintro ⟨x, d⟩ hx ⟨y, d'⟩ hy (rfl : x = y)
    obtain ⟨-, c, e, r, h, h1⟩ := Finset.mem_filter.1 hx
    obtain ⟨-, c', e', r', h', h1'⟩ := Finset.mem_filter.1 hy
    have n : x.1.1.1.2 ≠ x.2 := by intro i; exact hG.tri h.ap (i ▸ h.pq) h.ab.symm
    obtain rfl := hG.uniq n h1.symm h.cq h1'.symm h'.cq
    obtain rfl := hG.uniq h.n1.2.2.2.2.2.1.symm h.cd.symm h.dt h'.cd.symm h'.dt
    rfl
  have l5 : (T4.filter fun x => ∃ c e r, Pat G x.1.1.1.1.1 x.1.1.1.1.2 c x.2 e x.1.1.1.2 x.1.2 r x.1.1.2 (com G x.1.1.1.2 x.1.1.2) ∧
      G.Adj x.1.1.1.1.1 e).card ≤ T3.card := by
    refine Finset.card_le_card_of_injOn (fun x => x.1) (fun x hx => (Finset.mem_sigma.1 (Finset.mem_filter.1 hx).1).1) ?_
    rintro ⟨x, d⟩ hx ⟨y, d'⟩ hy (rfl : x = y)
    obtain ⟨-, c, e, r, h, h1⟩ := Finset.mem_filter.1 hx
    obtain ⟨-, c', e', r', h', h1'⟩ := Finset.mem_filter.1 hy
    obtain rfl := hG.uniq (hG.pat_ne h).2.1 h.qr.symm h.rs h'.qr.symm h'.rs
    have n : x.1.1.1.1 ≠ r := by intro i; exact hG.tri h.ab h.bs (i ▸ h.rs.symm)
    obtain rfl := hG.uniq n h1.symm h.er h1'.symm h'.er
    obtain rfl := hG.uniq h.n1.2.2.2.2.2.2.symm h.de h.dt h'.de h'.dt
    rfl
  have c3' : T3.card ≤ Fintype.card V * k * (k - 1) * (k - 1) * (k - 2) := by
    rw [c3, ← c2]; exact Nat.mul_le_mul_right _ (Finset.card_filter_le _ _)
  have l6 : (T4.filter fun x => J ∧ ∃ c e r, Pat G x.1.1.1.1.1 x.1.1.1.1.2 c x.2 e x.1.1.1.2 x.1.2 r x.1.1.2 (com G x.1.1.1.2 x.1.1.2) ∧
      (G.Adj x.1.1.1.1.2 c ∨ G.Adj x.1.1.1.1.1 e)).card ≤
      2 * (if J then Fintype.card V * k * (k - 1) * (k - 1) * (k - 2) else 0) := by
    by_cases hJ : J
    · rw [ite_eq_left hJ]
      refine (Finset.card_le_card (t := (T4.filter fun x => ∃ c e r, Pat G x.1.1.1.1.1 x.1.1.1.1.2 c x.2 e x.1.1.1.2 x.1.2 r x.1.1.2 (com G x.1.1.1.2 x.1.1.2) ∧
        G.Adj x.1.1.1.1.2 c) ∪ (T4.filter fun x => ∃ c e r, Pat G x.1.1.1.1.1 x.1.1.1.1.2 c x.2 e x.1.1.1.2 x.1.2 r x.1.1.2 (com G x.1.1.1.2 x.1.1.2) ∧
        G.Adj x.1.1.1.1.1 e)) ?_).trans ((Finset.card_union_le _ _).trans (by omega))
      intro x hx
      obtain ⟨hx, -, c, e, r, h, h1 | h1⟩ := Finset.mem_filter.1 hx
      · exact Finset.mem_union_left _ (Finset.mem_filter.2 ⟨hx, c, e, r, h, h1⟩)
      · exact Finset.mem_union_right _ (Finset.mem_filter.2 ⟨hx, c, e, r, h, h1⟩)
    · simp [hJ]
  have c5 : T4.card ≤ T5.card + 3 * ((lost G).card * k * k * k) +
      2 * (if J then Fintype.card V * k * (k - 1) * (k - 1) * (k - 2) else 0) := by
    have : T4 ⊆ T5 ∪ ((T4.filter fun x => Lost G x.1.2 x.1.1.2) ∪ ((T4.filter fun x => Lost G x.1.2 x.2) ∪
        ((T4.filter fun x => ∃ r, G.Adj r x.1.2 ∧ G.Adj r x.1.1.2 ∧ Lost G r x.2) ∪
        (T4.filter fun x => J ∧ ∃ c e r, Pat G x.1.1.1.1.1 x.1.1.1.1.2 c x.2 e x.1.1.1.2 x.1.2 r x.1.1.2 (com G x.1.1.1.2 x.1.1.2) ∧
          (G.Adj x.1.1.1.1.2 c ∨ G.Adj x.1.1.1.1.1 e))))) := by
      intro x hx
      by_cases h : x ∈ T5
      · exact Finset.mem_union_left _ h
      · rcases bad x hx h with h | h | h | h
        · exact Finset.mem_union_right _ (Finset.mem_union_left _ (Finset.mem_filter.2 ⟨hx, h⟩))
        · exact Finset.mem_union_right _ (Finset.mem_union_right _ (Finset.mem_union_left _ (Finset.mem_filter.2 ⟨hx, h⟩)))
        · exact Finset.mem_union_right _ (Finset.mem_union_right _ (Finset.mem_union_right _ (Finset.mem_union_left _ (Finset.mem_filter.2 ⟨hx, h⟩))))
        · exact Finset.mem_union_right _ (Finset.mem_union_right _ (Finset.mem_union_right _ (Finset.mem_union_right _ (Finset.mem_filter.2 ⟨hx, h⟩))))
    have := (Finset.card_le_card this).trans ((Finset.card_union_le _ _).trans (Nat.add_le_add_left
      ((Finset.card_union_le _ _).trans (Nat.add_le_add_left ((Finset.card_union_le _ _).trans
        (Nat.add_le_add_left (Finset.card_union_le _ _) _)) _)) _))
    omega
  -- the pentagon of each tree
  have pat : ∀ x : {x // x ∈ T5}, ∃ c e r, Pat G x.1.1.1.1.1.1 x.1.1.1.1.1.2 c x.1.2 e x.1.1.1.1.2 x.1.1.2 r x.1.1.1.2
      (com G x.1.1.1.1.2 x.1.1.1.2) ∧
      (J → ¬ G.Adj x.1.1.1.1.1.2 c ∧ ¬ G.Adj x.1.1.1.1.1.1 e) := fun x => (Finset.mem_filter.1 x.2).2
  choose c e r hpp using pat
  have hp := fun x => (hpp x).1
  have ext : ∀ x y : {x // x ∈ T5}, x.1.1.1.1.1.1 = y.1.1.1.1.1.1 → x.1.1.1.1.1.2 = y.1.1.1.1.1.2 → x.1.2 = y.1.2 →
      x.1.1.1.1.2 = y.1.1.1.1.2 → x.1.1.2 = y.1.1.2 → x.1.1.1.2 = y.1.1.1.2 → x = y := by
    rintro ⟨⟨⟨⟨⟨⟨a, b⟩, p⟩, s⟩, q⟩, d⟩, hx⟩ ⟨⟨⟨⟨⟨⟨a', b'⟩, p'⟩, s'⟩, q'⟩, d'⟩, hy⟩
    simp only
    rintro rfl rfl rfl rfl rfl rfl; rfl
  let f : {x // x ∈ T5} × Bool → V × V × V × V × V := fun x =>
    (x.1.1.1.1.1.1.1, x.1.1.1.1.1.1.2, cond x.2 (e x.1) (c x.1), x.1.1.2, cond x.2 (c x.1) (e x.1))
  let K : Finset (Σ _ : (Σ _ : (Σ _ : (Σ _ : V, V), V), V), V) :=
    (T1.sigma fun x => ((G.neighborFinset x.1.1).erase x.1.2).erase x.2).sigma fun x => (G.neighborFinset x.1.1.2).erase x.1.1.1
  have mT1 : ∀ x, x ∈ T1 ↔ G.Adj x.1.1 x.1.2 ∧ x.2 ≠ x.1.2 ∧ G.Adj x.1.1 x.2 := fun x => by simp [T1, E]
  have cK : K.card = Fintype.card V * k * (k - 1) * (k - 2) * (k - 1) := by
    rw [← c1, ← card_sigma_const T1 (fun x => ((G.neighborFinset x.1.1).erase x.1.2).erase x.2) (k - 2) fun x hx =>
      hG.card_nb2 ((mT1 x).1 hx).1 ((mT1 x).1 hx).2.2 ((mT1 x).1 hx).2.1.symm]
    exact card_sigma_const _ _ _ fun x hx => hG.card_nb1 ((mT1 _).1 (Finset.mem_sigma.1 hx).1).1.symm
  -- both readings of a pentagon
  have hf : ∀ x y, f x = f y → x ≠ y → x.1.1.1.1.1.2 ≠ y.1.1.1.1.1.2 ∧ x.1.1.1.1.2 ≠ y.1.1.1.1.2 ∧ x.2 ≠ y.2 ∧
      ∃ q' r', Pat G x.1.1.1.1.1.1.1 x.1.1.1.1.1.1.2 (e x.1) x.1.1.2 (c x.1) y.1.1.1.1.1.2 r' q' y.1.1.1.1.2
        (com G y.1.1.1.1.1.2 y.1.1.1.1.2) ∧ (x.1.1.1.2 = q' ∨ r x.1 = r') := by
    rintro ⟨x, i⟩ ⟨y, j⟩ hxy hne
    have h1 := hp x
    have h2 := hp y
    simp only [f, Prod.mk.injEq] at hxy
    obtain ⟨e1, e2, e3, e4, e5⟩ := hxy
    by_cases hij : i = j
    · subst hij
      have e35 : c x = c y ∧ e x = e y := by cases i <;> exact ⟨by assumption, by assumption⟩
      rw [← e1, ← e2, ← e4, ← e35.1, ← e35.2] at h2
      exfalso
      by_cases hs : x.1.1.1.1.2 = y.1.1.1.1.2 ∨ x.1.1.2 = y.1.1.2 ∨ r x = r y ∨ x.1.1.1.2 = y.1.1.1.2
      · obtain ⟨g1, g2, -, g4, -⟩ := hG.pat_eq h1 h2 hs
        exact hne (by rw [ext x y e1 e2 e4 g1 g2 g4])
      · push Not at hs
        exact hS h1 (hpp x).2 h2 hs
    · have e35 : c x = e y ∧ e x = c y := by
        cases i <;> cases j <;> first | exact absurd rfl hij | exact ⟨by assumption, by assumption⟩
      rw [← e1, ← e2, ← e4, ← e35.1, ← e35.2] at h2
      have hps : ¬ (x.1.1.1.1.2 = y.1.1.1.1.2 ∨ x.1.1.1.2 = y.1.1.1.2) := fun h => hP h1 h2 h
      push Not at hps
      refine ⟨hps.1, hps.2, hij, r y, y.1.1.2, h2, ?_⟩
      by_contra h
      push Not at h
      exact hO h1 h2 ⟨hps.1, h.1, h.2, hps.2⟩
  let W : Finset ({x // x ∈ T5} × Bool) := Finset.univ.filter fun x => x.2 = false ∧ ∃ y, f x = f y ∧ x ≠ y
  have hW : ∀ x : {x // x ∈ W}, ∃ y, f x.1 = f y ∧ x.1 ≠ y := fun x => (Finset.mem_filter.1 x.2).2.2
  choose w hw1 hw2 using hW
  have b1 : Wᶜ.card ≤ (Zs G J).card := by
    refine Finset.card_le_card_of_injOn (fun x => (⟨(f x).1, (f x).2.1⟩, ⟨⟨(f x).2.2.2.1, (f x).2.2.1⟩, (f x).2.2.2.2⟩)) ?_ ?_
    · rintro ⟨x, i⟩ -
      have h := hp x
      have T : ∀ {x y z}, G.Adj x y → G.Adj y z → G.Adj z x → False := hG.tri
      have U : ∀ {p q w w'}, p ≠ q → G.Adj w p → G.Adj w q → G.Adj w' p → G.Adj w' q → w = w' := hG.uniq
      have n1 : ¬ G.Adj x.1.1.1.1.1.1 x.1.2 := fun i => h.n2.2.1 (U h.n2.2.2.2.2.2.2.2.2.2.symm h.ap i h.tp h.dt.symm)
      have n2 : ¬ G.Adj x.1.1.1.1.1.2 x.1.2 := fun i => h.n2.2.2.2.2.2.2.2.1 (U h.n2.2.2.2.2.2.2.2.2.1.symm h.bs i h.st.symm h.dt.symm)
      have n3 : ¬ G.Adj x.1.1.1.1.1.1 (c x) := fun i => h.n2.1 (U h.n2.2.2.1.symm h.ap i h.pq.symm h.cq.symm)
      have n4 : ¬ G.Adj x.1.1.1.1.1.2 (e x) := fun i => h.n2.2.2.2.2.2.2.1 (U h.n2.2.2.2.2.2.1.symm h.bs i h.rs h.er.symm)
      refine Finset.mem_coe.2 (mem_Zs.2 ?_)
      cases i
      · exact ⟨h.ab, h.cd.symm, h.de, h.n1.1, fun hJ => ⟨⟨n1, n2⟩, ⟨n3, ((hpp x).2 hJ).1⟩, ((hpp x).2 hJ).2, n4⟩⟩
      · exact ⟨h.ab, h.de, h.cd.symm, h.n1.1.symm, fun hJ => ⟨⟨n1, n2⟩, ⟨((hpp x).2 hJ).2, n4⟩, n3, ((hpp x).2 hJ).1⟩⟩
    · intro x hx y hy hxy
      by_contra hne
      have hx' : x ∈ Wᶜ := hx
      have hy' : y ∈ Wᶜ := hy
      simp only [Prod.mk.injEq, Sigma.mk.injEq, heq_eq_eq] at hxy
      obtain ⟨⟨a1, a2⟩, ⟨a3, a4⟩, a5⟩ := hxy
      have hfe : f x = f y := Prod.ext a1 (Prod.ext a2 (Prod.ext a4 (Prod.ext a3 a5)))
      obtain ⟨-, -, hb, -⟩ := hf x y hfe hne
      cases hx2 : x.2
      · exact (Finset.mem_compl.1 hx') (Finset.mem_filter.2 ⟨Finset.mem_univ _, hx2, y, hfe, hne⟩)
      · refine (Finset.mem_compl.1 hy') (Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_, x, hfe.symm, Ne.symm hne⟩)
        rw [hx2] at hb
        cases hy2 : y.2
        · rfl
        · exact absurd hy2.symm hb
  have b2 : W.card ≤ K.card := by
    rw [← Finset.card_attach]
    refine Finset.card_le_card_of_injOn (fun x => ⟨⟨⟨⟨x.1.1.1.1.1.1.1.1, x.1.1.1.1.1.1.1.2⟩, x.1.1.1.1.1.1.2⟩,
      (w x).1.1.1.1.1.2⟩, (w x).1.1.1.1.2⟩) ?_ ?_
    · intro x _
      obtain ⟨g1, -, -, q', r', g, -⟩ := hf _ _ (hw1 x) (hw2 x)
      have h := hp x.1.1
      simp [K, mT1, h.ab, h.ap, g.ap, g.bs, h.n1.2.1, g.n1.2.1, g.n1.2.2.1, Ne.symm g1]
    · intro x _ y _ hxy
      obtain ⟨-, -, -, q', r', g, gn⟩ := hf _ _ (hw1 x) (hw2 x)
      obtain ⟨-, -, -, q'', r'', g', gn'⟩ := hf _ _ (hw1 y) (hw2 y)
      have h := hp x.1.1
      have h' := hp y.1.1
      simp only [Sigma.mk.injEq, heq_eq_eq] at hxy
      obtain ⟨⟨⟨⟨a1, a2⟩, a3⟩, a4⟩, a5⟩ := hxy
      rw [← a1, ← a2, ← a4, ← a5] at g'
      rw [← a1, ← a2] at h'
      rw [← a3] at h'
      obtain ⟨-, g2, -, g4, -, g6, -⟩ := hG.weak_det h g gn h' g' gn'
      exact Subtype.ext (Prod.ext (ext _ _ a1 a2 g2 a3 g4 g6)
        ((Finset.mem_filter.1 x.2).2.1.trans (Finset.mem_filter.1 y.2).2.1.symm))
  have tot := Finset.card_add_card_compl W
  rw [Fintype.card_prod, Fintype.card_coe, Fintype.card_bool] at tot
  rw [cK] at b2
  have m := Nat.mul_le_mul_right (k - 2) (Nat.mul_le_mul_right (k - 2) c2')
  rw [Nat.add_mul, Nat.add_mul, ← c4, c2] at m
  omega

/-- The crowding count: without a dense piece on 15 vertices the numbers do not fit. -/
theorem crowding (hD : ¬ HasDense G 15) :
    2 * (Fintype.card V * k * (k - 1) * (k - 1) * (k - 2) * (k - 2)) ≤
      Fintype.card V * k * (Fintype.card V * k * k) + 2 * (Fintype.card V * k * k * k * k) +
      2 * ((lost G).card * k * (k - 2) * (k - 2) + 3 * ((lost G).card * k * k * k)) := by
  have h := hG.crowding_gen False (fun h _ h1 n => hD (hG.dense_disjoint h (Or.inl h1) n))
    (fun h h1 n => hD (hG.dense_disjoint h (Or.inr h1) n)) (fun h h1 n => hD (hG.dense_opposite h h1 n))
  have h1 := hG.card_Zs False
  have h2 : Fintype.card V * k * (k - 1) * (k - 2) * (k - 1) ≤ Fintype.card V * k * k * k * k := by gcongr <;> omega
  simp only [ite_false, Nat.mul_zero, Nat.add_zero] at h
  omega

/-- In a Moore graph of degree `k ≥ 7` some two pentagons on the same five vertices overlap in another way. -/
theorem crowding_moore (hk : 7 ≤ k) (hn : Fintype.card V = k ^ 2 + 1)
    (hS : ∀ {a b c d e p q r s t p' q' r' s' t' : V}, Pat G a b c d e p q r s t → ¬ G.Adj b c ∧ ¬ G.Adj a e →
      Pat G a b c d e p' q' r' s' t' → p ≠ p' ∧ q ≠ q' ∧ r ≠ r' ∧ s ≠ s' → False)
    (hO : ∀ {a b c d e p q r s t p' q' r' s' t' : V}, Pat G a b c d e p q r s t →
      Pat G a b e d c p' r' q' s' t' → p ≠ p' ∧ q ≠ q' ∧ r ≠ r' ∧ s ≠ s' → False)
    (hP : ∀ {a b c d e p q r s t p' q' r' s' t' : V}, Pat G a b c d e p q r s t →
      Pat G a b e d c p' r' q' s' t' → p = p' ∨ s = s' → False) : False := by
  have h := hG.crowding_gen True (fun h hz h' n => hS h (hz trivial) h' n) hO hP
  have h0 := hG.card_lost
  have hl : (lost G).card = 0 := by
    have : 1 + k + k * (k - 1) = Fintype.card V := by
      rw [hn]; obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hk
      have : 7 + m - 1 = 6 + m := by omega
      rw [this]; ring
    rw [this] at h0; omega
  have hl' : ∀ p q, ¬ Lost G p q := by
    intro p q hpq
    have : (⟨p, q⟩ : Σ _ : V, V) ∈ lost G := by simpa [lost] using hpq
    rw [Finset.card_eq_zero.1 hl] at this; simp at this
  have h1 := hG.card_Zs_moore (by omega) hn hl'
  rw [hl] at h
  simp only [Nat.zero_mul, Nat.mul_zero, Nat.add_zero, ite_true] at h
  have hN : 0 < Fintype.card V := by rw [hn]; omega
  generalize Fintype.card V = N at *
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hk
  rw [show 7 + m - 1 = 6 + m by omega, show 7 + m - 2 = 5 + m by omega] at h h1
  rw [show 7 + m - 3 = 4 + m by omega] at h1
  have h2 := h.trans (Nat.add_le_add_right (Nat.add_le_add_right h1 _) _)
  have hc : 0 < N * (7 + m) * (6 + m) * (6 + m) * (5 + m) := by positivity
  have h3 : (N * (7 + m) * (6 + m) * (6 + m) * (5 + m)) * (2 * (5 + m)) ≤
      (N * (7 + m) * (6 + m) * (6 + m) * (5 + m)) * (4 + m + 5) := by linarith
  have := Nat.le_of_mul_le_mul_left h3 hc
  omega
end Five
/-- **A gap above the Moore bound.** A `k`-regular graph of girth at least five in which no nonempty set of at most 15
vertices has three neighbours inside for each of its vertices has at least `(10 k² - 14 k) / 9` vertices. -/
theorem order_bound [Nonempty V] (G : SimpleGraph V) [DecidableRel G.Adj] (hreg : G.IsRegularOfDegree k)
    (hgirth : 5 ≤ G.egirth) (hD : ¬ HasDense G 15) : 10 * k ^ 2 ≤ 9 * Fintype.card V + 14 * k := by
  have hG := Five.of_girth hreg hgirth
  have h := hG.crowding hD
  have h1 := hG.card_lost
  have hn : 0 < Fintype.card V := Fintype.card_pos
  generalize Fintype.card V = n at *
  generalize (Five.lost G).card = l at *
  have h2 : 1 + k + k * (k - 1) ≤ n := Nat.le_of_mul_le_mul_left ((Nat.le_add_left _ _).trans h1) hn
  rcases Nat.lt_or_ge k 2 with hk | hk
  · interval_cases k <;> omega
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hk
  have e1 : 2 + m - 1 = 1 + m := by omega
  have e2 : 2 + m - 2 = m := by omega
  rw [e1] at h h1 h2; rw [e2] at h
  obtain ⟨M, rfl⟩ := Nat.exists_eq_add_of_le h2
  generalize hN : 1 + (2 + m) + (2 + m) * (1 + m) + M = N at *
  have hl : l ≤ N * M := by
    have : N * N = N * (1 + (2 + m) + (2 + m) * (1 + m)) + N * M := by rw [← Nat.mul_add, hN]
    omega
  have h3 : l * (2 + m) * m * m + 3 * (l * (2 + m) * (2 + m) * (2 + m)) ≤
      N * (4 * (M * (2 + m) * (2 + m) * (2 + m))) := by
    calc _ ≤ l * (2 + m) * (2 + m) * (2 + m) + 3 * (l * (2 + m) * (2 + m) * (2 + m)) := by gcongr <;> omega
      _ = l * (4 * ((2 + m) * (2 + m) * (2 + m))) := by ring
      _ ≤ N * M * (4 * ((2 + m) * (2 + m) * (2 + m))) := Nat.mul_le_mul_right _ hl
      _ = _ := by ring
  have h4 : (N * (2 + m)) * (2 * ((1 + m) * (1 + m) * m * m)) ≤
      (N * (2 + m)) * (N * (2 + m) * (2 + m) + 2 * ((2 + m) * (2 + m) * (2 + m)) + 8 * (M * (2 + m) * (2 + m))) := by
    nlinarith [h, h3]
  have h5 := Nat.le_of_mul_le_mul_left h4 (by positivity)
  have h6 : (2 + m) ^ 2 * (10 * (2 + m) ^ 2) ≤ (2 + m) ^ 2 * (9 * N + 14 * (2 + m)) := by
    subst hN; nlinarith [h5]
  exact Nat.le_of_mul_le_mul_left h6 (by positivity)

/-- **Dense pieces are forced.** A Moore graph of degree `k ≥ 7` has a nonempty set of at most 15 vertices in which
every vertex has at least three neighbours. -/
theorem dense_piece (G : SimpleGraph V) [DecidableRel G.Adj] (hk : 7 ≤ k)
    (hreg : G.IsRegularOfDegree k) (hcard : Fintype.card V = k ^ 2 + 1) (hgirth : 5 ≤ G.egirth) : HasDense G 15 := by
  by_contra hD
  have hG := Five.of_girth hreg hgirth
  exact hG.crowding_moore hk hcard (fun h _ h1 n => hD (hG.dense_disjoint h (Or.inl h1) n))
    (fun h h1 n => hD (hG.dense_disjoint h (Or.inr h1) n)) (fun h h1 n => hD (hG.dense_opposite h h1 n))

theorem dense_piece_57 (G : SimpleGraph V) [DecidableRel G.Adj]
    (hreg : G.IsRegularOfDegree 57) (hcard : Fintype.card V = 57 ^ 2 + 1) (hgirth : 5 ≤ G.egirth) : HasDense G 15 :=
  dense_piece G (by norm_num) hreg hcard hgirth
end DensePieces

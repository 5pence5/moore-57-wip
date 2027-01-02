import Graph400.Involution
import Graph400.FixedCount

/-!
# Symmetries of order two when unjoined vertices have one common neighbour

`G` is strongly regular with parameters `(n, k, l, 1)`, `l ≥ 2` even, and `T = k - l - 1` is not a square.
This file: the combinatorial part. No vertex is joined to its image, and the fixed points are a
vertex with all its neighbours or a regular graph of the same kind.
-/

open Finset

namespace MuOneGraph

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj] {τ : V → V}
  {k l : ℕ}

/-- the hypotheses on the graph, in counting form -/
structure Geo (G : SimpleGraph V) [DecidableRel G.Adj] (k l : ℕ) : Prop where
  mu : MuOne G
  deg : ∀ a, (univ.filter fun x => G.Adj a x).card = k
  lam : ∀ a b, G.Adj a b → (univ.filter fun x => G.Adj a x ∧ G.Adj b x).card = l

/-- fixed common neighbours -/
def cF (G : SimpleGraph V) [DecidableRel G.Adj] (τ : V → V) (a b : V) : ℕ :=
  ((Fix τ).filter fun x => G.Adj a x ∧ G.Adj b x).card

/-- fixed neighbours of `a` off the line `ab` -/
def oF (G : SimpleGraph V) [DecidableRel G.Adj] (τ : V → V) (a b : V) : ℕ :=
  ((Fix τ).filter fun x => x ∈ off G a b).card

theorem split_gen (S : Finset V) (a b : V) (hab : G.Adj a b) (hb : b ∈ S) :
    (S.filter fun x => G.Adj a x).card = (S.filter fun x => x ∈ off G a b).card + 1
      + (S.filter fun x => G.Adj a x ∧ G.Adj b x).card := by
  have e : (S.filter fun x => G.Adj a x) =
      (S.filter fun x => x ∈ off G a b) ∪ insert b (S.filter fun x => G.Adj a x ∧ G.Adj b x) := by
    ext x
    simp only [mem_filter, mem_union, mem_insert, mem_off]
    constructor
    · rintro ⟨h1, h2⟩
      by_cases h3 : x = b
      · exact Or.inr (Or.inl h3)
      by_cases h4 : G.Adj b x
      · exact Or.inr (Or.inr ⟨h1, h2, h4⟩)
      · exact Or.inl ⟨h1, h2, h3, h4⟩
    · rintro (h1 | rfl | h1)
      · exact ⟨h1.1, h1.2.1⟩
      · exact ⟨hb, hab⟩
      · exact ⟨h1.1, h1.2.1⟩
  rw [e, card_union_of_disjoint, card_insert_of_notMem]
  · ring
  · simp
  · rw [Finset.disjoint_left]
    intro x h1 h2
    simp only [mem_filter, mem_insert, mem_off] at h1 h2
    rcases h2 with h2 | h2
    · exact h1.2.2.1 h2
    · exact h1.2.2.2 h2.2.2

theorem gOff_card (h : Geo G k l) {a b : V} (hab : G.Adj a b) : (off G a b).card + 1 + l = k := by
  have := split_gen univ a b hab (mem_univ _)
  rw [h.deg, Finset.filter_mem_eq_inter, Finset.univ_inter, h.lam a b hab] at this
  omega

/-- `off a b` depends only on the line -/
theorem off_line (h : MuOne G) {a b c : V} (hab : G.Adj a b) (hac : G.Adj a c) (hbc : G.Adj b c) :
    off G a b = off G a c := by
  ext x; rw [mem_off, mem_off]
  constructor
  · rintro ⟨q1, q2, q3⟩
    exact ⟨q1, fun e => q3 (e ▸ hbc), fun e => q3 (h.clique hac hab hbc.symm q1 e q2.symm)⟩
  · rintro ⟨q1, q2, q3⟩
    exact ⟨q1, fun e => q3 (e ▸ hbc.symm), fun e => q3 (h.clique hab hac hbc q1 e q2.symm)⟩

/-- a moved line has exactly `T` fixed points in its grid -/
theorem gGrid_moved (h : Geo G k l) (t : Sym G τ) {u : V} (hu : G.Adj u (τ u)) :
    ((grid G u (τ u)).filter fun z => τ z = z).card + 1 + l = k := by
  suffices hs : ((grid G u (τ u)).filter fun z => τ z = z).card = (off G u (τ u)).card by
    rw [hs]; exact gOff_card h hu
  rw [Finset.card_filter]
  have hoff : ∀ x ∈ off G u (τ u), τ x ∈ off G (τ u) u := by
    intro x hx
    rw [mem_off] at hx ⊢
    refine ⟨t.adj _ _ hx.1, fun e => hx.2.1 ?_, fun e => hx.2.2 ?_⟩
    · rw [← t.inv x, e]
    · simpa [t.inv] using t.adj _ _ e
  have := sum_grid h.mu hu (fun x y => if y = τ x then 1 else 0)
  rw [Finset.sum_congr rfl (fun z hz => ?_), this]
  · rw [Finset.card_eq_sum_ones]
    refine Finset.sum_congr rfl fun x hx => ?_
    rw [Finset.sum_ite_eq' , ite_eq_left (hoff x hx)]
  · have h1 := mem_grid.1 hz u (Or.inl rfl)
    have h2 := grid_cn h.mu hz
    have h3 := grid_cn h.mu (grid_symm (G := G) u (τ u) ▸ hz)
    have : τ z = z ↔ cn G z (τ u) = τ (cn G z u) := by
      constructor
      · intro e; rw [← cn_map h.mu t.inv t.adj h1.1 h1.2, e]
      · intro e
        have hx := mem_off.1 h2.2
        have hy := mem_off.1 (hoff _ h2.2)
        have ne : cn G z u ≠ τ (cn G z u) := fun q => hx.2.2 (q ▸ hy.1)
        have na : ¬ G.Adj (cn G z u) (τ (cn G z u)) := fun q =>
          hx.2.1 (h.mu.uq hy.2.1.symm hy.2.2 hx.1 q.symm hu hy.1.symm)
        have k := t.adj _ _ h2.1
        have k' := t.adj _ _ (e ▸ h3.1)
        rw [t.inv] at k'
        exact h.mu.uq ne na k'.symm k.symm h2.1.symm (e ▸ h3.1).symm
    by_cases e : τ z = z
    · rw [ite_eq_left e, ite_eq_left (this.1 e)]
    · rw [ite_eq_right e, ite_eq_right (fun q => e (this.2 q))]

/-- two fixed points of a line: the fixed points of the grid form a rectangle -/
theorem gGrid_fixed (h : Geo G k l) (t : Sym G τ) {a b : V} (hab : G.Adj a b)
    (ha : τ a = a) (hb : τ b = b) :
    ((grid G a b).filter fun z => τ z = z).card = oF G τ a b * oF G τ b a := by
  unfold oF
  have conv : ∀ p q : V, ((Fix τ).filter fun x => x ∈ off G p q).card
      = ∑ x ∈ off G p q, if τ x = x then 1 else 0 := by
    intro p q
    rw [← Finset.card_filter]; congr 1; ext x; simp [mem_Fix, and_comm]
  rw [conv, conv, Finset.sum_mul_sum, ← sum_grid h.mu hab
    (fun x y => (if τ x = x then 1 else 0) * (if τ y = y then 1 else 0)), Finset.card_filter]
  refine Finset.sum_congr rfl fun z hz => ?_
  have h1 := mem_grid.1 hz a (Or.inl rfl)
  have h1' := mem_grid.1 hz b (Or.inr (Or.inl rfl))
  have h2 := grid_cn h.mu hz
  have h3 := grid_cn h.mu (grid_symm (G := G) a b ▸ hz)
  have m1 := cn_map h.mu t.inv t.adj h1.1 h1.2
  have m2 := cn_map h.mu t.inv t.adj h1'.1 h1'.2
  rw [ha] at m1
  rw [hb] at m2
  by_cases e : τ z = z
  · rw [e] at m1 m2
    simp [e, ← m1, ← m2]
  · by_cases e1 : τ (cn G z a) = cn G z a
    · by_cases e2 : τ (cn G z b) = cn G z b
      · exfalso
        have hx := mem_off.1 h2.2
        have hy := mem_off.1 h3.2
        have ne : cn G z a ≠ cn G z b := fun q => hx.2.2 (q ▸ hy.1)
        have na : ¬ G.Adj (cn G z a) (cn G z b) := fun q =>
          hx.2.1 (h.mu.uq hy.2.1.symm hy.2.2 hx.1 q.symm hab hy.1.symm)
        have k := t.adj _ _ h2.1
        have k' := t.adj _ _ h3.1
        rw [e1] at k
        rw [e2] at k'
        exact e (h.mu.uq ne na k.symm k'.symm h2.1.symm h3.1.symm)
      · simp [e, e2]
    · simp [e, e1]


/-- a moved common neighbour of two fixed points: the product of the two counts is `T` -/
theorem prod_T (h : Geo G k l) (t : Sym G τ) {a b u : V} (hab : G.Adj a b)
    (ha : τ a = a) (hb : τ b = b) (hau : G.Adj a u) (hbu : G.Adj b u) (hu : τ u ≠ u) :
    oF G τ a b * oF G τ b a + 1 + l = k := by
  have hau' : G.Adj a (τ u) := by simpa [ha] using t.adj _ _ hau
  have hbu' : G.Adj b (τ u) := by simpa [hb] using t.adj _ _ hbu
  have huu : G.Adj u (τ u) := h.mu.clique hab hau hbu hau' hbu' (Ne.symm hu)
  have e : grid G u (τ u) = grid G a b := by
    rw [grid_line h.mu huu hau.symm hau'.symm, grid_symm, grid_line h.mu hau hab hbu.symm]
  rw [← gGrid_fixed h t hab ha hb, ← e]
  exact gGrid_moved h t huu

/-- three fixed points of a line -/
theorem three_eq (h : Geo G k l) (t : Sym G τ) {a b c : V} (hab : G.Adj a b) (hac : G.Adj a c)
    (hbc : G.Adj b c) (ha : τ a = a) (hb : τ b = b) (hc : τ c = c)
    (h0 : oF G τ a b * oF G τ b a ≠ 0) : oF G τ a b = oF G τ b a := by
  have e1 := gGrid_fixed h t hab ha hb
  have e2 := gGrid_fixed h t hac ha hc
  have e3 := gGrid_fixed h t hbc hb hc
  rw [← grid_line h.mu hab hac hbc] at e2
  rw [← grid_line h.mu hab.symm hbc hac, grid_symm] at e3
  have f1 : oF G τ a c = oF G τ a b := by unfold oF; rw [off_line h.mu hab hac hbc]
  have f2 : oF G τ b c = oF G τ b a := by unfold oF; rw [off_line h.mu hab.symm hbc hac]
  have f3 : oF G τ c b = oF G τ c a := by unfold oF; rw [off_line h.mu hac.symm hbc.symm hab]
  rw [f1] at e2
  rw [f2, f3] at e3
  have h4 : oF G τ c a ≠ 0 := by
    intro q; rw [q] at e2; rw [e1] at e2; exact h0 (by rw [e2]; ring)
  exact Nat.eq_of_mul_eq_mul_right (Nat.pos_of_ne_zero h4) (e2.symm.trans e3)

theorem gcn_fix (h : Geo G k l) (t : Sym G τ) {p q : V} (hn : p ≠ q) (ha : ¬ G.Adj p q)
    (hp : τ p = p) (hq : τ q = q) : τ (cn G p q) = cn G p q := by
  rw [← cn_map h.mu t.inv t.adj hn ha, hp, hq]

/-- unjoined fixed points with common neighbour `w` -/
theorem oF_eq (h : Geo G k l) (t : Sym G τ) {p q : V} (hn : p ≠ q) (ha : ¬ G.Adj p q)
    (hp : τ p = p) (hq : τ q = q) {w : V} (h1 : G.Adj p w) (h2 : G.Adj q w) :
    oF G τ p w = oF G τ q w := by
  have step : ∀ {p q : V}, p ≠ q → ¬ G.Adj p q → τ p = p → τ q = q → ∀ w, G.Adj p w → G.Adj q w →
      ∀ x ∈ (Fix τ).filter (fun x => x ∈ off G p w), x ≠ q ∧ ¬ G.Adj x q ∧
        cn G x q ∈ (Fix τ).filter (fun x => x ∈ off G q w) := by
    intro p q hn ha hp hq w h1 h2 x hx
    obtain ⟨hx0, hx⟩ := mem_filter.1 hx
    rw [mem_off] at hx
    have n1 : x ≠ q := fun e => ha (e ▸ hx.1)
    have n2 : ¬ G.Adj x q := fun e => hx.2.1 (h.mu.uq hn ha hx.1 e.symm h1 h2)
    have hs := cn_spec h.mu n1 n2
    refine ⟨n1, n2, mem_filter.2 ⟨mem_Fix.2 (gcn_fix h t n1 n2 (mem_Fix.1 hx0) hq), mem_off.2
      ⟨hs.2, fun e => hx.2.2 (e ▸ hs.1).symm, fun e => ?_⟩⟩⟩
    have : p = cn G x q :=
      h.mu.uq hx.2.1 (fun e => hx.2.2 e.symm) hx.1.symm h1.symm hs.1 e
    exact ha (this ▸ hs.2).symm
  unfold oF
  refine Finset.card_bij' (fun x _ => cn G x q) (fun y _ => cn G y p)
    (fun x hx => (step hn ha hp hq w h1 h2 x hx).2.2)
    (fun y hy => (step hn.symm (fun e => ha e.symm) hq hp w h2 h1 y hy).2.2) ?_ ?_
  · intro x hx
    have s := step hn ha hp hq w h1 h2 x hx
    have s' := step hn.symm (fun e => ha e.symm) hq hp w h2 h1 _ s.2.2
    exact cn_eq h.mu s'.1 s'.2.1 (cn_spec h.mu s.1 s.2.1).1.symm
      (mem_off.1 (mem_filter.1 hx).2).1
  · intro y hy
    have s := step hn.symm (fun e => ha e.symm) hq hp w h2 h1 y hy
    have s' := step hn ha hp hq w h1 h2 _ s.2.2
    exact cn_eq h.mu s'.1 s'.2.1 (cn_spec h.mu s.1 s.2.1).1.symm
      (mem_off.1 (mem_filter.1 hy).2).1


/-- the standing assumptions on the numbers -/
structure Nums (k l : ℕ) : Prop where
  two : 2 ≤ l
  ev : Even l
  sq : ∀ g, g * g + 1 + l ≠ k
  mix : ∀ g, g * (g + l) + 1 + l ≠ k

theorem line_two (h : Geo G k l) (t : Sym G τ) (N : Nums k l) {a b u c : V} (hab : G.Adj a b)
    (ha : τ a = a) (hb : τ b = b) (hau : G.Adj a u) (hbu : G.Adj b u) (hu : τ u ≠ u)
    (hac : G.Adj a c) (hbc : G.Adj b c) : τ c ≠ c := by
  intro hc
  have e := prod_T h t hab ha hb hau hbu hu
  have h0 : oF G τ a b * oF G τ b a ≠ 0 := fun q => N.sq 0 (by rw [q] at e; simpa using e)
  rw [three_eq h t hab hac hbc ha hb hc h0] at e
  exact N.sq _ e

theorem dF_eq_oF (a b : V) (hab : G.Adj a b) (hb : τ b = b) :
    dF G τ a = oF G τ a b + 1 + cF G τ a b :=
  split_gen _ a b hab (mem_Fix.2 hb)

theorem cF_zero {a b : V} (hc : ∀ c, G.Adj a c → G.Adj b c → τ c ≠ c) : cF G τ a b = 0 := by
  unfold cF
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro x hx h
  exact hc x h.1 h.2 (mem_Fix.1 hx)

/-- if one line through a fixed point `a` has just two fixed points, so has every other line
through `a` and a fixed point -/
theorem spread (h : Geo G k l) (t : Sym G τ) (N : Nums k l) {a b u z : V} (hab : G.Adj a b)
    (ha : τ a = a) (hb : τ b = b) (hau : G.Adj a u) (hbu : G.Adj b u) (hu : τ u ≠ u)
    (haz : G.Adj a z) (hz : τ z = z) : ∀ c, G.Adj a c → G.Adj z c → τ c ≠ c := by
  by_cases hzb : z = b
  · subst hzb; intro c h1 h2; exact line_two h t N hab ha hb hau hbu hu h1 h2
  intro c hac hzc hc
  have no := fun c h1 h2 => line_two h t N hab ha hb hau hbu hu (c := c) h1 h2
  have nz : ¬ G.Adj b z := fun q => no z haz q hz
  have nc : ¬ G.Adj b c := fun q => no c hac q hc
  have hcb : c ≠ b := fun q => nz (q ▸ hzc.symm)
  have e := prod_T h t hab ha hb hau hbu hu
  have h0 : oF G τ b a ≠ 0 := fun q => N.sq 0 (by rw [q] at e; simpa using e)
  have e1 : oF G τ z a = oF G τ b a :=
    oF_eq h t hzb (fun q => nz q.symm) hz hb haz.symm hab.symm
  have e2 : oF G τ c a = oF G τ b a :=
    oF_eq h t hcb (fun q => nc q.symm) hc hb hac.symm hab.symm
  have f1 : oF G τ z c = oF G τ z a := by unfold oF; rw [off_line h.mu hzc haz.symm hac.symm]
  have f2 : oF G τ c z = oF G τ c a := by unfold oF; rw [off_line h.mu hzc.symm hac.symm haz.symm]
  have g1 := gGrid_fixed h t hzc hz hc
  have g2 := gGrid_fixed h t haz.symm hz ha
  rw [← grid_line h.mu hzc haz.symm hac.symm, g1, f1, f2, e1, e2] at g2
  have g3 : oF G τ a z = oF G τ b a := (Nat.eq_of_mul_eq_mul_left (Nat.pos_of_ne_zero h0) g2).symm
  have full : cF G τ a z = l := by
    rw [← h.lam a z haz]; unfold cF; congr 1; ext x
    simp only [mem_filter, mem_Fix, mem_univ, true_and, and_iff_right_iff_imp]
    rintro ⟨x1, x2⟩
    by_contra hx
    exact line_two h t N haz ha hz x1 x2 hx hac hzc hc
  have d1 := dF_eq_oF (τ := τ) a b hab hb
  have d2 := dF_eq_oF (τ := τ) a z haz hz
  rw [cF_zero no] at d1
  rw [full, g3] at d2
  have : oF G τ a b = oF G τ b a + l := by omega
  rw [this, mul_comm] at e
  exact N.mix _ e

/-- **A line with two fixed points has all its points fixed.** -/
theorem gline_full (h : Geo G k l) (t : Sym G τ) (N : Nums k l) {a b u : V} (hab : G.Adj a b)
    (ha : τ a = a) (hb : τ b = b) (hau : G.Adj a u) (hbu : G.Adj b u) : τ u = u := by
  by_contra hu
  have e := prod_T h t hab ha hb hau hbu hu
  have moved : ∀ {x y}, G.Adj x y → (∀ c, G.Adj x c → G.Adj y c → τ c ≠ c) →
      ∃ c, G.Adj x c ∧ G.Adj y c ∧ τ c ≠ c := by
    intro x y hxy hc
    have : (univ.filter fun z => G.Adj x z ∧ G.Adj y z).Nonempty := by
      rw [← Finset.card_pos, h.lam x y hxy]; have := N.two; omega
    obtain ⟨c, hc'⟩ := this
    have := (mem_filter.1 hc').2
    exact ⟨c, this.1, this.2, hc c this.1 this.2⟩
  have a0 : 0 < oF G τ a b := Nat.pos_of_ne_zero fun q => N.sq 0 (by rw [q] at e; simpa using e)
  have b0 : 0 < oF G τ b a := Nat.pos_of_ne_zero fun q => N.sq 0 (by rw [q] at e; simpa using e)
  obtain ⟨z, hz⟩ := Finset.card_pos.1 a0
  obtain ⟨y, hy⟩ := Finset.card_pos.1 b0
  obtain ⟨hzf, hz⟩ := mem_filter.1 hz
  obtain ⟨hyf, hy⟩ := mem_filter.1 hy
  rw [mem_Fix] at hzf hyf
  rw [mem_off] at hz hy
  have sz := spread h t N hab ha hb hau hbu hu hz.1 hzf
  have sy := spread h t N hab.symm hb ha hbu hau hu hy.1 hyf
  have e1 : oF G τ z a = oF G τ b a :=
    oF_eq h t hz.2.1 (fun q => hz.2.2 q.symm) hzf hb hz.1.symm hab.symm
  have e2 : oF G τ y b = oF G τ a b :=
    oF_eq h t hy.2.1 (fun q => hy.2.2 q.symm) hyf ha hy.1.symm hab
  have nzy : z ≠ y := fun q => hz.2.2 (q ▸ hy.1)
  have azy : ¬ G.Adj z y := fun q =>
    hz.2.1 (h.mu.uq hy.2.1.symm hy.2.2 hz.1 q.symm hab hy.1.symm)
  have hc := cn_spec h.mu nzy azy
  have cf := gcn_fix h t nzy azy hzf hyf
  obtain ⟨c1, p1, p2, p3⟩ := moved hz.1 sz
  obtain ⟨c2, q1, q2, q3⟩ := moved hy.1 sy
  have tz := spread h t N hz.1.symm hzf ha p2 p1 p3 hc.1 cf
  have ty := spread h t N hy.1.symm hyf hb q2 q1 q3 hc.2 cf
  have d1 := dF_eq_oF (τ := τ) z a hz.1.symm ha
  have d2 := dF_eq_oF (τ := τ) z _ hc.1 cf
  have d3 := dF_eq_oF (τ := τ) y b hy.1.symm hb
  have d4 := dF_eq_oF (τ := τ) y _ hc.2 cf
  rw [cF_zero (fun c i j => sz c j i)] at d1
  rw [cF_zero tz] at d2
  rw [cF_zero (fun c i j => sy c j i)] at d3
  rw [cF_zero ty] at d4
  have e3 := oF_eq h t nzy azy hzf hyf hc.1 hc.2
  have : oF G τ a b = oF G τ b a := by omega
  rw [this] at e
  exact N.sq _ e

namespace Gen

theorem line_full (h : Geo G k l) (t : Sym G τ) (N : Nums k l) {a b u : V} (hab : G.Adj a b)
    (ha : τ a = a) (hb : τ b = b) (hau : G.Adj a u) (hbu : G.Adj b u) : τ u = u :=
  gline_full h t N hab ha hb hau hbu

theorem cn_fix (h : Geo G k l) (t : Sym G τ) (_ : Nums k l) {p q : V} (hn : p ≠ q)
    (ha : ¬ G.Adj p q) (hp : τ p = p) (hq : τ q = q) : τ (cn G p q) = cn G p q :=
  gcn_fix h t hn ha hp hq

theorem dF_split (h : Geo G k l) (t : Sym G τ) (N : Nums k l) {p w : V} (hpw : G.Adj p w)
    (hp : τ p = p) (hw : τ w = w) :
    dF G τ p = ((Fix τ).filter fun x => x ∈ off G p w).card + (1 + l) := by
  have full : cF G τ p w = l := by
    rw [← h.lam p w hpw]; unfold cF; congr 1; ext x
    simp only [mem_filter, mem_Fix, mem_univ, true_and, and_iff_right_iff_imp]
    rintro ⟨x1, x2⟩
    exact line_full h t N hpw hp hw x1 x2
  rw [dF_eq_oF p w hpw hw, full]; unfold oF; ring

/-- unjoined fixed points have equally many fixed neighbours -/
theorem dF_eq (h : Geo G k l) (t : Sym G τ) (N : Nums k l) {p q : V} (hn : p ≠ q)
    (ha : ¬ G.Adj p q) (hp : τ p = p) (hq : τ q = q) : dF G τ p = dF G τ q := by
  have hc := cn_spec h.mu hn ha
  have hf := cn_fix h t N hn ha hp hq
  have := oF_eq h t hn ha hp hq hc.1 hc.2
  unfold oF at this
  rw [dF_split h t N hc.1 hp hf, dF_split h t N hc.2 hq hf, this]

/-- counting the fixed points from one of them -/
theorem fix_count (h : Geo G k l) (t : Sym G τ) (N : Nums k l) {p : V} (hp : τ p = p) :
    (Fix τ).card + l * dF G τ p = 1 + ∑ w ∈ (Fix τ).filter (fun x => G.Adj p x), dF G τ w := by
  have e1 : ∀ w ∈ (Fix τ).filter (fun x => G.Adj p x),
      dF G τ w = ((Fix τ).filter fun x => x ∈ off G w p).card + (1 + l) := fun w hw =>
    dF_split h t N (mem_filter.1 hw).2.symm (mem_Fix.1 (mem_filter.1 hw).1) hp
  rw [Finset.sum_congr rfl e1, Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul]
  have e2 : ((Fix τ).filter fun x => x ≠ p ∧ ¬ G.Adj p x).card =
      ∑ w ∈ (Fix τ).filter (fun x => G.Adj p x), ((Fix τ).filter fun x => x ∈ off G w p).card := by
    rw [Finset.card_eq_sum_card_fiberwise (f := fun x => cn G p x)
      (t := (Fix τ).filter (fun x => G.Adj p x))]
    · refine Finset.sum_congr rfl fun w hw => ?_
      congr 1; ext x
      simp only [mem_filter, mem_off]
      have hw' := (mem_filter.1 hw).2
      constructor
      · rintro ⟨⟨h1, h2, h3⟩, rfl⟩
        exact ⟨h1, (cn_spec h.mu h2.symm h3).2.symm, h2, h3⟩
      · rintro ⟨h1, h2, h3, h4⟩
        exact ⟨⟨h1, h3, h4⟩, cn_eq h.mu h3.symm h4 hw' h2.symm⟩
    · intro x hx
      obtain ⟨h1, h2, h3⟩ := mem_filter.1 hx
      exact mem_filter.2 ⟨mem_Fix.2 (cn_fix h t N h2.symm h3 hp (mem_Fix.1 h1)),
        (cn_spec h.mu h2.symm h3).1⟩
  rw [← e2]
  have e3 : Fix τ = insert p (((Fix τ).filter fun x => G.Adj p x) ∪
      ((Fix τ).filter fun x => x ≠ p ∧ ¬ G.Adj p x)) := by
    ext x
    simp only [mem_insert, mem_union, mem_filter]
    constructor
    · intro hx; tauto
    · rintro (rfl | hx | hx)
      · exact mem_Fix.2 hp
      · exact hx.1
      · exact hx.1
  have e4 : (Fix τ).card = dF G τ p + ((Fix τ).filter fun x => x ≠ p ∧ ¬ G.Adj p x).card + 1 := by
    conv_lhs => rw [e3]
    rw [card_insert_of_notMem, card_union_of_disjoint, dF]
    · rw [Finset.disjoint_left]; intro x h1 h2
      exact (mem_filter.1 h2).2.2 (mem_filter.1 h1).2
    · simp
  rw [e4, ← dF]; ring

/-- the fixed neighbours of a fixed point come in groups of `l + 1` -/
theorem three_dvd (h : Geo G k l) (t : Sym G τ) (N : Nums k l) {p : V} (hp : τ p = p) : (1 + l) ∣ dF G τ p := by
  set S := (Fix τ).filter fun x => G.Adj p x with hS
  let L : V → Finset V := fun x => S.filter fun y => y = x ∨ G.Adj x y
  have hL : ∀ x ∈ S, ∀ y ∈ S, L x = L y ↔ x ∈ L y := by
    intro x hx y hy
    have px := (mem_filter.1 hx).2
    have py := (mem_filter.1 hy).2
    constructor
    · intro e; rw [← e]; exact mem_filter.2 ⟨hx, Or.inl rfl⟩
    · intro e
      rcases (mem_filter.1 e).2 with e | e
      · rw [e]
      · ext z
        simp only [L, mem_filter]
        refine and_congr_right fun hz => ?_
        have pz := (mem_filter.1 hz).2
        constructor
        · rintro (rfl | q)
          · exact Or.inr e
          · by_cases r : z = y
            · exact Or.inl r
            · exact Or.inr (h.mu.clique px py e.symm pz q (Ne.symm r))
        · rintro (rfl | q)
          · exact Or.inr e.symm
          · by_cases r : z = x
            · exact Or.inl r
            · exact Or.inr (h.mu.clique py px e pz q (Ne.symm r))
  have hc : ∀ y ∈ S, (L y).card = 1 + l := by
    intro y hy
    obtain ⟨y1, y2⟩ := mem_filter.1 hy
    have : L y = insert y (univ.filter fun x => G.Adj p x ∧ G.Adj y x) := by
      ext z
      simp only [L, hS, mem_filter, mem_insert, mem_univ, true_and]
      constructor
      · rintro ⟨⟨_, q2⟩, q3 | q3⟩
        · exact Or.inl q3
        · exact Or.inr ⟨q2, q3⟩
      · rintro (rfl | q)
        · exact ⟨⟨y1, y2⟩, Or.inl rfl⟩
        · exact ⟨⟨mem_Fix.2 (line_full h t N y2 hp (mem_Fix.1 y1) q.1 q.2), q.1⟩, Or.inr q.2⟩
    rw [this, card_insert_of_notMem (by simp), h.lam p y y2, add_comm]
  change (1 + l) ∣ S.card
  rw [Finset.card_eq_sum_card_image L S]
  refine Finset.dvd_sum fun b hb => ?_
  obtain ⟨y, hy, rfl⟩ := Finset.mem_image.1 hb
  have : (S.filter fun x => L x = L y) = L y := by
    ext x
    rw [mem_filter]
    constructor
    · rintro ⟨q1, q2⟩; exact (hL x q1 y hy).1 q2
    · intro q; have q1 := (mem_filter.1 q).1; exact ⟨q1, (hL x q1 y hy).2 q⟩
  rw [this, hc y hy]

/-- either all fixed points have equally many fixed neighbours, or one is joined to all others -/
theorem regular_or_star (h : Geo G k l) (t : Sym G τ) (N : Nums k l) :
    (∀ p q, τ p = p → τ q = q → dF G τ p = dF G τ q) ∨
    ∃ w, τ w = w ∧ ∀ x, τ x = x → x ≠ w → G.Adj w x := by
  by_contra hn
  push Not at hn
  obtain ⟨⟨p, q, hp, hq, hpq⟩, hs⟩ := hn
  obtain ⟨r, hr, r1, r2⟩ := hs p hp
  obtain ⟨r', hr', r1', r2'⟩ := hs q hq
  have e := dF_eq h t N (Ne.symm r1) r2 hp hr
  have e' := dF_eq h t N (Ne.symm r1') r2' hq hr'
  have adj : ∀ {x y}, τ x = x → τ y = y → dF G τ x ≠ dF G τ y → G.Adj x y := by
    intro x y hx hy hxy
    by_contra q
    exact hxy (dF_eq h t N (fun e => hxy (e ▸ rfl)) q hx hy)
  have a1 := adj hp hq hpq
  have a2 := adj hr hq (by rw [← e]; exact hpq)
  have a3 := adj hp hr' (by rw [← e']; exact hpq)
  have a4 := adj hr hr' (by rw [← e, ← e']; exact hpq)
  exact r1' (h.mu.uq (Ne.symm r1) r2 a1 a2 a3 a4).symm

theorem fix_sq (h : Geo G k l) (t : Sym G τ) (N : Nums k l) {p : V} (hp : τ p = p)
    (hr : ∀ p q, τ p = p → τ q = q → dF G τ p = dF G τ q) :
    (Fix τ).card + l * dF G τ p = 1 + dF G τ p * dF G τ p := by
  rw [fix_count h t N hp, Finset.sum_congr rfl
    (fun w hw => hr w p (mem_Fix.1 (mem_filter.1 hw).1) hp), Finset.sum_const, smul_eq_mul, ← dF]

theorem star_deg {w : V} (hw : τ w = w) (hs : ∀ x, τ x = x → x ≠ w → G.Adj w x) :
    (Fix τ).card = dF G τ w + 1 := by
  have : Fix τ = insert w ((Fix τ).filter fun x => G.Adj w x) := by
    ext x
    simp only [mem_insert, mem_filter, mem_Fix]
    constructor
    · intro hx
      by_cases e : x = w
      · exact Or.inl e
      · exact Or.inr ⟨hx, hs x hx e⟩
    · rintro (rfl | hx)
      · exact hw
      · exact hx.1
  conv_lhs => rw [this]
  rw [card_insert_of_notMem (by simp), dF]

theorem dF_le (h : Geo G k l) (p : V) : dF G τ p ≤ k := by
  rw [← h.deg p]; exact Finset.card_le_card (Finset.filter_subset_filter _ (subset_univ _))

/-- the degree is a multiple of `l + 1` -/
theorem dvd_deg (h : Geo G k l) (N : Nums k l) [Nonempty V] : (1 + l) ∣ k := by
  have t : Sym G (id : V → V) := ⟨fun _ => rfl, fun _ _ e => e⟩
  have := three_dvd h t N (p := Classical.arbitrary V) rfl
  have e : dF G (id : V → V) (Classical.arbitrary V) = k := by
    rw [← h.deg (Classical.arbitrary V)]; unfold dF Fix; simp
  rwa [e] at this

/-- **No vertex is joined to its image.** -/
theorem not_adj (h : Geo G k l) (t : Sym G τ) (N : Nums k l) (u : V) : ¬ G.Adj u (τ u) := by
  intro hu
  have : Nonempty V := ⟨u⟩
  have hne : τ u ≠ u := hu.ne'
  -- the line of `u` has no fixed point
  have nofix : ∀ p, G.Adj u p → G.Adj (τ u) p → τ p ≠ p := by
    intro p h1 h2 hp
    set C := univ.filter fun x => G.Adj u x ∧ G.Adj (τ u) x with hC
    have hCτ : ∀ x ∈ C, τ x ∈ C := by
      intro x hx
      obtain ⟨x1, x2⟩ := (mem_filter.1 hx).2
      refine mem_filter.2 ⟨mem_univ _, ?_, t.adj _ _ x1⟩
      have := t.adj _ _ x2; rwa [t.inv] at this
    have only : ∀ x ∈ C, τ x = x → x = p := by
      intro x hx hxf
      by_contra hxp
      obtain ⟨x1, x2⟩ := (mem_filter.1 hx).2
      exact hne (line_full h t N (h.mu.clique hu x1 x2 h1 h2 hxp) hxf hp x1.symm h1.symm)
    have hpC : p ∈ C := mem_filter.2 ⟨mem_univ _, h1, h2⟩
    have hs : ∑ v ∈ C.erase p, (1 : ZMod 2) = 0 := by
      refine Finset.sum_involution (fun v _ => τ v) ?_ ?_ ?_ (fun v _ => t.inv v)
      · intro v _; decide
      · intro v hv _ e
        exact (Finset.mem_erase.1 hv).1 (only v (Finset.mem_erase.1 hv).2 e)
      · intro v hv
        refine Finset.mem_erase.2 ⟨fun e => (Finset.mem_erase.1 hv).1 ?_,
          hCτ v (Finset.mem_erase.1 hv).2⟩
        rw [← t.inv v, e, hp]
    rw [Finset.sum_const, nsmul_eq_mul, mul_one, ZMod.natCast_eq_zero_iff,
      Finset.card_erase_of_mem hpC, h.lam _ _ hu] at hs
    obtain ⟨c, hc⟩ := N.ev
    have := N.two
    omega
  have hf : (Fix τ).card + 1 + l = k := by
    rw [← gGrid_moved h t hu]
    congr 3
    ext z
    rw [mem_Fix, mem_filter]
    refine ⟨fun hz => ⟨mem_grid.2 ?_, hz⟩, fun hz => hz.2⟩
    have zu : ¬ G.Adj z u := fun q => by
      have := t.adj _ _ q; rw [hz] at this
      exact nofix z q.symm this.symm hz
    rintro p (rfl | rfl | ⟨h1, h2⟩)
    · exact ⟨fun e => hne (e ▸ hz), zu⟩
    · refine ⟨fun e => hne ?_, fun q => zu ?_⟩
      · have k := hz
        rw [e, t.inv] at k; exact k.symm
      · have := t.adj _ _ q; rwa [hz, t.inv] at this
    · refine ⟨fun e => nofix p h1 h2 (e ▸ hz), fun q => ?_⟩
      have q' := t.adj _ _ q
      rw [hz] at q'
      have k1 := t.adj _ _ h1
      have k2 := t.adj _ _ h2
      rw [t.inv] at k2
      have hpp := h.mu.clique hu h1 h2 k2 k1 (Ne.symm (nofix p h1 h2))
      refine zu (h.mu.clique hpp q.symm q'.symm h1.symm k2.symm ?_)
      exact fun e => hne (e ▸ hz)
  obtain ⟨p, hp⟩ : (Fix τ).Nonempty := by
    rw [← Finset.card_pos]; by_contra q
    exact N.sq 0 (by have : (Fix τ).card = 0 := by omega
                     rw [this] at hf; simpa using hf)
  rw [mem_Fix] at hp
  have hk := dvd_deg h N
  have hfd : (1 + l) ∣ (Fix τ).card := by
    have : (1 + l) ∣ (Fix τ).card + (1 + l) := by rw [← add_assoc, hf]; exact hk
    exact (Nat.dvd_add_left (dvd_refl _)).1 this
  have one : ¬ (1 + l) ∣ 1 := by
    intro q; have := Nat.le_of_dvd one_pos q; have := N.two; omega
  rcases regular_or_star h t N with hr | ⟨w, hw, hs⟩
  · have e := fix_sq h t N hp hr
    have hd := three_dvd h t N hp
    refine one ((Nat.dvd_add_left (hd.mul_left (dF G τ p))).1 (e ▸ ?_))
    exact hfd.add (hd.mul_left l)
  · have e := star_deg hw hs
    exact one ((Nat.dvd_add_right (three_dvd h t N hw)).1 (e ▸ hfd))

/-- each moved vertex has exactly one fixed neighbour -/
theorem moved_count (h : Geo G k l) (t : Sym G τ) (N : Nums k l) :
    ∑ v ∈ Fix τ, (k - dF G τ v) + (Fix τ).card = Fintype.card V := by
  have e1 : ∀ v ∈ Fix τ, k - dF G τ v =
      (Finset.bipartiteAbove (fun v x => G.Adj v x) (univ.filter fun x => ¬ τ x = x) v).card := by
    intro v _
    have := Finset.card_filter_add_card_filter_not
      (s := univ.filter fun x => G.Adj v x) (fun x => τ x = x)
    rw [h.deg v, Finset.filter_filter, Finset.filter_filter] at this
    have a1 : dF G τ v = (univ.filter fun x => G.Adj v x ∧ τ x = x).card := by
      rw [dF, Fix, Finset.filter_filter]; congr 1; ext x; simp [and_comm]
    have a2 : (Finset.bipartiteAbove (fun v x => G.Adj v x) (univ.filter fun x => ¬ τ x = x) v)
        = univ.filter fun x => G.Adj v x ∧ ¬ τ x = x := by
      rw [Finset.bipartiteAbove, Finset.filter_filter]; ext x; simp [and_comm]
    rw [a1, a2]; omega
  rw [Finset.sum_congr rfl e1, Finset.sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow]
  have e2 : ∀ x ∈ univ.filter (fun x => ¬ τ x = x),
      (Finset.bipartiteBelow (fun v x => G.Adj v x) (Fix τ) x).card = 1 := by
    intro x hx
    have hx' : τ x ≠ x := (mem_filter.1 hx).2
    obtain ⟨c, ⟨h1, h2⟩, h3⟩ := h.mu x (τ x) (Ne.symm hx') (not_adj h t N x)
    rw [Finset.card_eq_one]
    refine ⟨c, ?_⟩
    ext y
    simp only [Finset.bipartiteBelow, mem_filter, mem_Fix, mem_singleton]
    constructor
    · rintro ⟨y1, y2⟩
      refine h3 y ⟨y2.symm, ?_⟩
      have := t.adj _ _ y2; rw [y1] at this; exact this.symm
    · rintro rfl
      refine ⟨?_, h1.symm⟩
      have k1 := t.adj _ _ h1
      have k2 := t.adj _ _ h2
      rw [t.inv] at k2
      exact h3 _ ⟨k2, k1⟩
  rw [Finset.sum_congr rfl e2, ← Finset.card_eq_sum_ones]
  have := Finset.card_filter_add_card_filter_not (s := (univ : Finset V)) (fun x => τ x = x)
  rw [card_univ] at this
  rw [Fix]; omega

/-- **The fixed points** of a symmetry of order two: a vertex with all its neighbours, or a regular graph. -/
theorem shape (h : Geo G k l) (t : Sym G τ) (N : Nums k l)
    (hn : Fintype.card V = 1 + k + k * (k - l - 1)) (hnt : ∃ u, τ u ≠ u) :
    (∃ w, τ w = w ∧ ∀ x, τ x = x ↔ x = w ∨ G.Adj w x) ∨
    ∃ d, (∀ p, τ p = p → dF G τ p = d) ∧ (1 + l) ∣ d ∧ (Fix τ).card + l * d = 1 + d * d ∧
      (Fix τ).card * (k - d) + (Fix τ).card = Fintype.card V ∧ d ≤ k ∧
      (Fix τ).card < Fintype.card V ∧ (Fix τ).Nonempty := by
  obtain ⟨u, hu⟩ := hnt
  have hlt : (Fix τ).card < Fintype.card V := by
    rw [← card_univ]
    exact Finset.card_lt_card ⟨subset_univ _, fun q => hu (mem_Fix.1 (q (mem_univ u)))⟩
  have hm := moved_count h t N
  have hne : (Fix τ).Nonempty := by
    by_contra e; rw [Finset.not_nonempty_iff_eq_empty] at e; rw [e] at hm
    simp only [sum_empty, card_empty] at hm; rw [e, card_empty] at hlt; omega
  obtain ⟨p, hp⟩ := id hne
  rw [mem_Fix] at hp
  rcases regular_or_star h t N with hr | ⟨w, hw, hs⟩
  · right
    refine ⟨dF G τ p, fun q hq => hr q p hq hp, three_dvd h t N hp, fix_sq h t N hp hr, ?_,
      dF_le h p, hlt, hne⟩
    rw [Finset.sum_congr rfl (fun v hv => by rw [hr v p (mem_Fix.1 hv) hp]), Finset.sum_const,
      smul_eq_mul] at hm
    exact hm
  · left
    refine ⟨w, hw, ?_⟩
    have e := star_deg hw hs
    have hle := dF_le (τ := τ) h w
    have h3 : ∀ q ∈ (Fix τ).erase w, k - dF G τ q = k - (1 + l) := by
      intro q hq
      obtain ⟨q1, q2⟩ := Finset.mem_erase.1 hq
      rw [mem_Fix] at q2
      have hwq := hs q q2 q1
      rw [dF_split h t N hwq.symm q2 hw]
      have : ((Fix τ).filter fun x => x ∈ off G q w) = ∅ := by
        ext x
        simp only [mem_filter, mem_Fix, mem_off, Finset.notMem_empty, iff_false]
        rintro ⟨x1, _, x3, x4⟩
        exact x4 (hs x x1 x3)
      rw [this]; simp
    rw [← Finset.add_sum_erase _ _ (mem_Fix.2 hw), Finset.sum_congr rfl h3, Finset.sum_const,
      smul_eq_mul, Finset.card_erase_of_mem (mem_Fix.2 hw), hn] at hm
    have hd : dF G τ w = k := by
      have : Nonempty V := ⟨w⟩
      have hk0 : 0 < k := by
        by_contra q
        have : k = 0 := by omega
        subst this; simp at hn; omega
      have hk1 := Nat.le_of_dvd hk0 (dvd_deg h N)
      have hT : 0 < k - (1 + l) := by
        by_contra q; exact N.sq 0 (by omega)
      have e1 : (Fix τ).card - 1 = dF G τ w := by omega
      rw [e1, e] at hm
      have e2 : k - l - 1 = k - (1 + l) := by omega
      rw [e2] at hm
      have : dF G τ w * (k - (1 + l)) = k * (k - (1 + l)) := by omega
      exact Nat.eq_of_mul_eq_mul_right hT this
    have full : ((Fix τ).filter fun x => G.Adj w x) = univ.filter fun x => G.Adj w x :=
      Finset.eq_of_subset_of_card_le (Finset.filter_subset_filter _ (subset_univ _))
        (by rw [h.deg w]; exact hd.ge)
    intro x
    constructor
    · intro hx
      by_cases q : x = w
      · exact Or.inl q
      · exact Or.inr (hs x hx q)
    · rintro (rfl | hx)
      · exact hw
      · have q : x ∈ univ.filter fun x => G.Adj w x := by simp [hx]
        rw [← full] at q
        exact mem_Fix.1 (mem_filter.1 q).1

end Gen

end MuOneGraph

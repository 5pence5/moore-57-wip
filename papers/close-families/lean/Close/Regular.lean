import Close.Light

/-!
# Quadrangles with regular points and lines

`W(q)` with `q` even has this property. In it, lost points on the lines of a grid are collinear.
-/

namespace Close

open Finset

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- equal, or two points on a line, or two lines through a point -/
def Col (G : SimpleGraph V) (x y : V) : Prop := ∃ t, G.Adj x t ∧ G.Adj t y

/-- All pairs of points and all pairs of lines are regular: if `u`, `v`, `g` are collinear with both
`x` and `y`, which are not collinear, then whatever is collinear with `u` and `v` is collinear with `g`. -/
def Regular (G : SimpleGraph V) : Prop := ∀ x y u v g k, ¬ Col G x y → u ≠ v → Col G x u → Col G y u → Col G x v →
  Col G y v → Col G x g → Col G y g → Col G k u → Col G k v → Col G k g

variable {G : SimpleGraph V} [DecidableRel G.Adj] {s : V → Bool} {q : ℕ}

omit [Fintype V] [DecidableEq V] [DecidableRel G.Adj] in
theorem Col.symm {x y : V} (h : Col G x y) : Col G y x := let ⟨t, a, b⟩ := h; ⟨t, b.symm, a.symm⟩

namespace Quad

/-- there are no triangles -/
theorem tri (h : Quad G s q) {x y z L M N : V} (hyz : y ≠ z) (h1 : G.Adj x L) (h2 : G.Adj L y)
    (h3 : G.Adj y M) (h4 : G.Adj M z) (h5 : G.Adj x N) (h6 : G.Adj N z) : G.Adj x M := by
  by_contra e
  exact hyz (h.uniq x M L y N z e h1 h2 h3 h5 h6 h4.symm).2

/-- two lines meeting two lines that do not meet do not meet -/
theorem skew (h : Quad G s q) {t m u v : V} (huv : ¬ Col G u v) (htm : t ≠ m) (h1 : Col G t u) (h2 : Col G m u)
    (h3 : Col G t v) (h4 : Col G m v) : ¬ Col G t m := by
  rintro ⟨p, p1, p2⟩
  have k : ∀ u, Col G t u → Col G m u → G.Adj p u := by
    rintro u ⟨a, a1, a2⟩ ⟨b, b1, b2⟩
    exact (h.tri htm a2.symm a1.symm p1 p2 b2.symm b1.symm).symm
  exact huv ⟨p, (k u h1 h2).symm, k v h3 h4⟩

theorem triple (h : Quad G s q) (hr : Regular G) {t m k u v x y z a b : V} (huv : ¬ Col G u v)
    (htm : t ≠ m) (htk : t ≠ k) (hmk : m ≠ k) (t1 : Col G t u) (t2 : Col G t v) (m1 : Col G m u) (m2 : Col G m v)
    (k1 : Col G k u) (k2 : Col G k v) (hx : G.Adj x t) (hy : G.Adj y m) (hz : G.Adj z k) (hab : a ≠ b)
    (xa : Col G x a) (xb : Col G x b) (ya : Col G y a) (yb : Col G y b) (za : Col G z a) (zb : Col G z b) :
    Col G x y := by
  by_contra hxy
  have stm := h.skew huv htm t1 m1 t2 m2
  have stk := h.skew huv htk t1 k1 t2 k2
  have smk := h.skew huv hmk m1 k1 m2 k2
  have hxm : ¬ G.Adj x m := fun e => hxy ⟨m, e, hy.symm⟩
  have sd : s x ≠ s m := by
    obtain ⟨c, c1, c2⟩ := t1; obtain ⟨d, d1, d2⟩ := m1
    have := h.side hx; have := h.side c1; have := h.side c2; have := h.side d1; have := h.side d2
    cases e : s x <;> cases e' : s m <;> simp_all
  obtain ⟨n, r, r1, r2, r3⟩ := h.path x m sd hxm
  have zr : Col G z r := hr x y a b r z hxy hab xa ya xb yb ⟨n, r1, r2⟩ ⟨m, hy, r3.symm⟩ za zb
  have huv' : u ≠ v := fun e => by
    obtain ⟨c, c1, c2⟩ := t1; exact huv ⟨c, c2.symm, e ▸ c2⟩
  have kn : Col G k n := hr t m u v n k stm huv' t1 m1 t2 m2 ⟨x, hx.symm, r1⟩ ⟨r, r3.symm, r2.symm⟩ k1 k2
  obtain ⟨r', r1', r2'⟩ := kn
  obtain ⟨g, g1, g2⟩ := zr
  by_cases hzn : G.Adj z n
  · have hxz : x ≠ z := fun e => stk ⟨x, hx.symm, e ▸ hz⟩
    have on : ∀ a, Col G x a → Col G z a → G.Adj a n := by
      rintro a ⟨c, c1, c2⟩ ⟨d, d1, d2⟩
      exact h.tri hxz c2.symm c1.symm r1 hzn.symm d2.symm d1.symm
    obtain ⟨c, c1, c2⟩ := ya; obtain ⟨d, d1, d2⟩ := yb
    exact hxy ⟨n, r1, (h.tri hab c1 c2 (on a xa za) (on b xb zb).symm d1 d2).symm⟩
  · have := (h.uniq z n g r k r' hzn g1 g2 r2.symm hz r1' r2').1
    exact smk ⟨r, r3.symm, this ▸ g2.symm⟩

end Quad
end Close

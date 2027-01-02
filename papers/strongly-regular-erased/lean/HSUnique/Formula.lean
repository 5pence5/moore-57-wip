import HSUnique.Petals
/-! # Sums over the far neighbours of `p` -/
set_option linter.unusedSectionVars false
namespace HSUnique
variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj] {k : ℕ}
namespace Moore
variable (hG : Moore G k)
include hG

/-- Petals at `c1` and `c3`: for each `f` exactly one `f'`. -/
theorem s13 {c0 c1 c2 c3 c4 p : V} (hc : Pent G c0 c1 c2 c3 c4) (hp : G.Adj p c0)
    (p1 : p ≠ c1) (p4 : p ≠ c4) {f : V} (hfS : f ∈ hG.S c0 c1 c2 c3 c4 p) :
    ∑ f' ∈ hG.S c0 c1 c2 c3 c4 p, (if G.Adj (hG.cn f c1) (hG.cn f' c3) then 1 else 0) = 1 := by
  obtain ⟨pf, hf⟩ := hG.mem_S.1 hfS
  have T : ∀ {x y z}, G.Adj x y → G.Adj y z → G.Adj z x → False := hG.tri
  have U : ∀ {p q w w'}, p ≠ q → G.Adj w p → G.Adj w q → G.Adj w' p → G.Adj w' q → w = w' :=
    hG.uniq
  have S := @SimpleGraph.Adj.symm _ G
  obtain ⟨a1, b1⟩ := hG.petal hc hf
  obtain ⟨h01, h12, h23, h34, h40⟩ := hc
  obtain ⟨u0, u1, u2, u3, u4⟩ := hf
  set q := hG.cn f c1
  have c13 : c1 ≠ c3 := by rintro rfl; exact T h34 h40 h01
  have q2 : q ≠ c2 := by intro e; rw [e] at a1; exact u2 (S a1)
  have q3 : q ≠ c3 := by intro e; rw [e] at a1; exact u3 (S a1)
  have qc3 : ¬ G.Adj q c3 := fun h => q2 (U c13 b1 h (S h12) h23)
  obtain ⟨g1, g2⟩ := hG.cn_spec q3 qc3
  set y := hG.cn q c3
  have yp : y ≠ p := by
    intro e; rw [e] at g2; exact p4 (U (by rintro rfl; exact T h01 h12 h23) hp g2 h40 (S h34))
  have y1 : y ≠ c1 := by intro e; rw [e] at g2; exact T h12 h23 (S g2)
  have y2 : y ≠ c2 := by intro e; rw [e] at g1; exact T b1 h12 g1
  have yp' : ¬ G.Adj y p := fun h => by
    have : f = y := U (by intro e; rw [e] at b1; exact T b1 (S h01) (S hp)) a1.symm (S pf) g1 h
    rw [this] at u3; exact u3 g2
  obtain ⟨r1, r2⟩ := hG.cn_spec yp yp'
  set f0 := hG.cn y p
  have f3 : f0 ≠ c3 := by
    intro e; rw [e] at r2
    exact p4 (U (by rintro rfl; exact T h01 h12 h23) hp (S r2) h40 (S h34))
  have hf0 : f0 ∈ hG.S c0 c1 c2 c3 c4 p := by
    rw [hG.mem_S]
    refine ⟨S r2, ?_, ?_, ?_, ?_, ?_⟩
    · intro h; exact T h (S hp) (S r2)
    · intro h
      have : f0 = c0 := U p1.symm h r2 h01 (S hp)
      rw [this] at r1
      exact y1 (U (by rintro rfl; exact T h01 h12 h23) (S r1) g2 (S h01) (by
        exfalso
        have : y = c4 := U (by rintro rfl; exact T h01 h12 h23) (S r1) g2 h40 (S h34)
        have h5 : G.Adj c4 q := this ▸ g1
        have : c0 = q := U (by rintro rfl; exact T h12 h23 h34) h01 (S h40) b1 (S h5)
        rw [← this] at a1; exact u0 (S a1)))
    · intro h
      exact hG.nadj h23 h g2 f3 y2 r1
    · intro h; exact T h (S g2) (S r1)
    · intro h
      have : f0 = c0 := U p4.symm h r2 (S h40) (S hp)
      rw [this] at r1
      have : y = c4 := U (by rintro rfl; exact T h01 h12 h23) (S r1) g2 h40 (S h34)
      have h5 : G.Adj c4 q := this ▸ g1
      have : c0 = q := U (by rintro rfl; exact T h12 h23 h34) h01 (S h40) b1 (S h5)
      rw [← this] at a1; exact u0 (S a1)
  rw [Finset.sum_eq_single_of_mem f0 hf0, ite_eq_left]
  · rw [hG.cn_eq f3 (S r1) g2]; exact S g1
  · intro f' hf' ne
    obtain ⟨pf', hf'⟩ := hG.mem_S.1 hf'
    rw [ite_eq_right]
    intro h
    obtain ⟨a3, b3⟩ := hG.cn_spec (p := f') (q := c3)
      (by rintro rfl; exact hf'.2.2.1 (S h23)) hf'.2.2.2.1
    have e : hG.cn f' c3 = y := U q3 (S h) b3 g1 g2
    rw [e] at a3
    exact ne (U yp (S a3) (S pf') r1 r2)

/-- Petals at `c1` and `c4`: for each `f` exactly one `f'`, except for the far neighbour `f` whose
petal at `c1` is adjacent to the vertex `x4` of the pentagram. -/
theorem s14 {c0 c1 c2 c3 c4 p x2 x4 : V} (hc : Pent G c0 c1 c2 c3 c4) (hp : G.Adj p c0)
    (p1 : p ≠ c1) (p4 : p ≠ c4) (g2 : G.Adj x2 c2) (hx2 : G.Adj p x2) (g4 : G.Adj x4 c4)
    (hx4 : G.Adj x2 x4) {f : V} (hfS : f ∈ hG.S c0 c1 c2 c3 c4 p) :
    ∑ f' ∈ hG.S c0 c1 c2 c3 c4 p, (if G.Adj (hG.cn f c1) (hG.cn f' c4) then 1 else 0) +
      (if G.Adj (hG.cn f c1) x4 then 1 else 0) = 1 := by
  obtain ⟨pf, hf⟩ := hG.mem_S.1 hfS
  have T : ∀ {x y z}, G.Adj x y → G.Adj y z → G.Adj z x → False := hG.tri
  have U : ∀ {p q w w'}, p ≠ q → G.Adj w p → G.Adj w q → G.Adj w' p → G.Adj w' q → w = w' :=
    hG.uniq
  have S := @SimpleGraph.Adj.symm _ G
  obtain ⟨a1, b1⟩ := hG.petal hc hf
  obtain ⟨h01, h12, h23, h34, h40⟩ := hc
  obtain ⟨u0, u1, u2, u3, u4⟩ := hf
  set q := hG.cn f c1
  have c14 : c1 ≠ c4 := by rintro rfl; exact T h12 h23 h34
  have q0 : q ≠ c0 := by intro e; rw [e] at a1; exact u0 (S a1)
  have q4 : q ≠ c4 := by intro e; rw [e] at a1; exact u4 (S a1)
  have qp : q ≠ p := by intro e; rw [e] at b1; exact T b1 (S h01) (S hp)
  have qc4 : ¬ G.Adj q c4 := fun h => q0 (U c14 b1 h h01 (S h40))
  obtain ⟨g1, gy⟩ := hG.cn_spec q4 qc4
  set y := hG.cn q c4
  have y0 : y ≠ c0 := by
    intro e; rw [e] at g1; exact T b1 (S h01) g1
  have yp : y ≠ p := by intro e; rw [e] at gy; exact T gy h40 (S hp)
  have yp' : ¬ G.Adj y p := fun h => by
    have : f = y := U qp a1.symm (S pf) g1 h
    rw [this] at u4; exact u4 gy
  obtain ⟨r1, r2⟩ := hG.cn_spec yp yp'
  set f0 := hG.cn y p
  have uq : ∀ f' ∈ hG.S c0 c1 c2 c3 c4 p, G.Adj q (hG.cn f' c4) → f' = f0 := by
    intro f' hf' h
    obtain ⟨pf', hf'⟩ := hG.mem_S.1 hf'
    obtain ⟨a3, b3⟩ := hG.cn_spec (p := f') (q := c4)
      (by rintro rfl; exact hf'.2.2.2.1 (S h34)) hf'.2.2.2.2
    have e : hG.cn f' c4 = y := U q4 (S h) b3 g1 gy
    rw [e] at a3
    exact U yp (S a3) (S pf') r1 r2
  by_cases hq : G.Adj q x4
  · rw [ite_eq_left hq, Finset.sum_eq_zero]
    intro f' hf'
    rw [ite_eq_right]
    intro h
    have := uq f' hf' h
    have e : x4 = y := U q4 (S hq) g4 g1 gy
    have e2 : x2 = f0 := U yp (e ▸ hx4) (S hx2) r1 r2
    rw [this, ← e2] at hf'
    exact (hG.mem_S.1 hf').2.2.2.1 g2
  · rw [ite_eq_right hq]
    have f4 : f0 ≠ c4 := by intro e; rw [e] at r2; exact T r2 hp (S h40)
    have hf0 : f0 ∈ hG.S c0 c1 c2 c3 c4 p := by
      rw [hG.mem_S]
      refine ⟨S r2, ?_, ?_, ?_, ?_, ?_⟩
      · intro h; exact T h (S hp) (S r2)
      · intro h
        have : f0 = c0 := U p1.symm h r2 h01 (S hp)
        rw [this] at r1
        exact T r1 gy h40
      · intro h
        have pc2 : p ≠ c2 := by
          rintro rfl
          exact T h01 h12 hp
        have e : f0 = x2 := U pc2 r2 h (S hx2) g2
        rw [e] at r1
        have yx4 : y = x4 := U (by rintro rfl; exact T h23 h34 g2) (S r1) gy (S hx4) g4
        rw [yx4] at g1; exact hq (S g1)
      · intro h
        exact hG.nadj h34 h gy f4 (by
          intro e; rw [e] at g1
          exact u2 (by
            have : q = c2 := U (by rintro rfl; exact T h34 h40 h01) b1 (S g1) (S h12) h23
            exact this ▸ S a1)) r1
      · intro h; exact T h (S gy) (S r1)
    rw [Finset.sum_eq_single_of_mem f0 hf0, ite_eq_left]
    · rw [hG.cn_eq f4 (S r1) gy]; exact S g1
    · intro f' hf' ne
      rw [ite_eq_right]
      exact fun h => ne (uq f' hf' h)

/-- The exceptional far neighbour exists exactly when the pentagram through `p` does not close. -/
theorem exc {c0 c1 c2 c3 c4 p x2 x4 : V} (hc : Pent G c0 c1 c2 c3 c4) (hp : G.Adj p c0)
    (_ : p ≠ c1) (p4 : p ≠ c4) (g2 : G.Adj x2 c2) (hx2 : G.Adj p x2) (g4 : G.Adj x4 c4)
    (hx4 : G.Adj x2 x4) :
    ∑ f ∈ hG.S c0 c1 c2 c3 c4 p, (if G.Adj (hG.cn f c1) x4 then 1 else 0) +
      (if Closed G c1 c2 c3 c4 p then 1 else 0) = 1 := by
  have T : ∀ {x y z}, G.Adj x y → G.Adj y z → G.Adj z x → False := hG.tri
  have U : ∀ {p q w w'}, p ≠ q → G.Adj w p → G.Adj w q → G.Adj w' p → G.Adj w' q → w = w' :=
    hG.uniq
  have S := @SimpleGraph.Adj.symm _ G
  have hc' := hc
  obtain ⟨h01, h12, h23, h34, h40⟩ := hc
  have c24 : c2 ≠ c4 := by rintro rfl; exact T h40 h01 h12
  have c13 : c1 ≠ c3 := by rintro rfl; exact T h34 h40 h01
  have c14 : c1 ≠ c4 := by rintro rfl; exact T h12 h23 h34
  have pc2 : p ≠ c2 := by rintro rfl; exact T h01 h12 hp
  have x23 : x2 ≠ c3 := by
    intro e; rw [e] at hx2; exact p4 (U (by rintro rfl; exact T h01 h12 h23) hp hx2 h40 (S h34))
  have x43 : x4 ≠ c3 := by
    intro e; rw [e] at hx4; exact T hx4 (S h23) (S g2)
  have x40 : x4 ≠ c0 := by
    intro e; rw [e] at hx4; exact T hx2 hx4 (S hp)
  have x41 : x4 ≠ c1 := by
    intro e; rw [e] at g4; exact T g4 h40 h01
  have x41' : ¬ G.Adj x4 c1 := fun h => x40 (U c14 h g4 h01 (S h40))
  obtain ⟨y4, y1⟩ := hG.cn_spec x41 x41'
  set y := hG.cn x4 c1
  have yp : y ≠ p := by intro e; rw [e] at y1; exact T y1 (S h01) (S hp)
  have x4p : x4 ≠ p := by intro e; rw [e] at g4; exact T g4 h40 (S hp)
  have x2c4 : x2 ≠ c4 := by intro e; rw [e] at g2; exact T h23 h34 g2
  have yp' : ¬ G.Adj y p := fun h => by
    have : y = x2 := U x4p y4 h hx4 (S hx2)
    rw [this] at y1; exact T y1 h12 (S g2)
  obtain ⟨r1, r2⟩ := hG.cn_spec yp yp'
  set f0 := hG.cn y p
  have uq : ∀ f ∈ hG.S c0 c1 c2 c3 c4 p, G.Adj (hG.cn f c1) x4 → f = f0 := by
    intro f hf h
    obtain ⟨pf, hf⟩ := hG.mem_S.1 hf
    obtain ⟨a1, b1⟩ := hG.petal hc' hf
    rw [U x41 h b1 y4 y1] at a1
    exact U yp (S a1) (S pf) r1 r2
  by_cases h3 : G.Adj f0 c3
  · rw [ite_eq_left ⟨y, x2, f0, x4, y1, g2, h3, g4, hx2, hx4, S y4, S r1, r2⟩, Finset.sum_eq_zero]
    intro f hf
    rw [ite_eq_right]
    intro h
    rw [uq f hf h] at hf
    exact (hG.mem_S.1 hf).2.2.2.2.1 h3
  · have f1 : f0 ≠ c1 := by intro e; rw [e] at r2; exact T r2 hp h01
    have hf0 : f0 ∈ hG.S c0 c1 c2 c3 c4 p := by
      rw [hG.mem_S]
      refine ⟨S r2, ?_, ?_, ?_, h3, ?_⟩
      · intro h; exact T h (S hp) (S r2)
      · intro h; exact T h (S y1) (S r1)
      · intro h
        rw [U pc2 r2 h (S hx2) g2] at r1
        exact T r1 y4 (S hx4)
      · intro h
        rw [U p4.symm h r2 (S h40) (S hp)] at r1
        exact T r1 y1 (S h01)
    have nc : ¬ Closed G c1 c2 c3 c4 p := by
      rintro ⟨z1, z2, z3, z4, e1, e2, e3, e4, e5, e6, e7, e8, e9⟩
      have i2 : z2 = x2 := U pc2 (S e5) e2 (S hx2) g2
      subst i2
      have i4 : z4 = x4 := U x2c4 (S e6) e4 (S hx4) g4
      subst i4
      have i1 : z1 = y := U x41 (S e7) e1 y4 y1
      subst i1
      rw [U yp (S e8) e9 r1 r2] at e3
      exact h3 e3
    rw [ite_eq_right nc, Finset.sum_eq_single_of_mem f0 hf0, ite_eq_left]
    · rw [hG.cn_eq f1 (S r1) y1]; exact y4
    · intro f hf ne
      rw [ite_eq_right]
      exact fun h => ne (uq f hf h)

/-- All far walks `p f₁ f₂ f₃ f₄ p`. Each is a pentagon joined to the pentagon `c` by the edge
`p c0` only, and each such pentagon gives two walks. -/
def walks (G : SimpleGraph V) [DecidableRel G.Adj] (c0 c1 c2 c3 c4 p : V) :
    Finset (V × V × V × V) :=
  {w | (G.Adj p w.1 ∧ G.Adj w.1 w.2.1 ∧ G.Adj w.2.1 w.2.2.1 ∧ G.Adj w.2.2.1 w.2.2.2 ∧
    G.Adj w.2.2.2 p) ∧ Far G c0 c1 c2 c3 c4 w.1 ∧ Far G c0 c1 c2 c3 c4 w.2.1 ∧
    Far G c0 c1 c2 c3 c4 w.2.2.1 ∧ Far G c0 c1 c2 c3 c4 w.2.2.2}

/-- `p` has `k - 3` far neighbours. -/
theorem card_S {c0 c1 c2 c3 c4 p : V} (hc : Pent G c0 c1 c2 c3 c4) (hp : G.Adj p c0)
    (p1 : p ≠ c1) (p4 : p ≠ c4) : (hG.S c0 c1 c2 c3 c4 p).card + 3 = k := by
  have T : ∀ {x y z}, G.Adj x y → G.Adj y z → G.Adj z x → False := hG.tri
  have U : ∀ {p q w w'}, p ≠ q → G.Adj w p → G.Adj w q → G.Adj w' p → G.Adj w' q → w = w' :=
    hG.uniq
  have S := @SimpleGraph.Adj.symm _ G
  obtain ⟨h01, h12, h23, h34, h40⟩ := hc
  have pc2 : p ≠ c2 := by rintro rfl; exact T h01 h12 hp
  have pc3 : p ≠ c3 := by rintro rfl; exact T h34 h40 (S hp)
  have c13 : c1 ≠ c3 := by rintro rfl; exact T h34 h40 h01
  have c20 : c2 ≠ c0 := by rintro rfl; exact T h23 h34 h40
  have c30 : c3 ≠ c0 := by rintro rfl; exact T h01 h12 h23
  have pc2' : ¬ G.Adj p c2 := fun h => p1 (U c20 h hp h12 (S h01))
  have pc3' : ¬ G.Adj p c3 := fun h => p4 (U c30 h hp (S h34) h40)
  obtain ⟨a2, b2⟩ := hG.cn_spec pc2 pc2'
  obtain ⟨a3, b3⟩ := hG.cn_spec pc3 pc3'
  set x2 := hG.cn p c2
  set x3 := hG.cn p c3
  have d2 : x2 ≠ c0 := by intro e; rw [e] at b2; exact T h01 h12 (S b2)
  have d3 : x3 ≠ c0 := by intro e; rw [e] at b3; exact T h34 h40 b3
  have d23 : x2 ≠ x3 := by intro e; rw [← e] at b3; exact T b2 h23 (S b3)
  have e : G.neighborFinset p = insert c0 (insert x2 (insert x3 (hG.S c0 c1 c2 c3 c4 p))) := by
    ext x
    simp only [SimpleGraph.mem_neighborFinset, Finset.mem_insert, hG.mem_S]
    constructor
    · intro h
      by_cases h0 : x = c0
      · exact .inl h0
      by_cases h2 : G.Adj x c2
      · exact .inr (.inl (U pc2 (S h) h2 a2 b2))
      by_cases h3 : G.Adj x c3
      · exact .inr (.inr (.inl (U pc3 (S h) h3 a3 b3)))
      refine .inr (.inr (.inr ⟨h, ?_, ?_, h2, h3, ?_⟩))
      · intro h'; exact T h h' (S hp)
      · intro h'; exact h0 (U p1 (S h) h' (S hp) h01)
      · intro h'; exact h0 (U p4 (S h) h' (S hp) (S h40))
    · rintro (rfl | rfl | rfl | h)
      exacts [hp, S a2, S a3, h.1]
  have hk := hG.regular p
  rw [← SimpleGraph.card_neighborFinset_eq_degree, e, Finset.card_insert_of_notMem,
    Finset.card_insert_of_notMem, Finset.card_insert_of_notMem] at hk
  · exact hk
  · rw [hG.mem_S]; exact fun h => h.2.2.2.2.1 b3
  · rw [Finset.mem_insert, hG.mem_S]; rintro (h | h)
    exacts [d23 h, h.2.2.2.1 b2]
  · rw [Finset.mem_insert, Finset.mem_insert, hG.mem_S]; rintro (h | h | h)
    exacts [d2 h.symm, d3 h.symm, h.2.2.1 h01]

/-- The far walks, grouped by their ends. -/
theorem card_walks {c0 c1 c2 c3 c4 p : V} :
    (walks G c0 c1 c2 c3 c4 p).card = ∑ e ∈ (hG.S c0 c1 c2 c3 c4 p).offDiag,
      Finset.card {x | (G.Adj e.1 x ∧ x ≠ p) ∧ Far G c0 c1 c2 c3 c4 x ∧
        Far G c0 c1 c2 c3 c4 (hG.cn x e.2)} := by
  have S := @SimpleGraph.Adj.symm _ G
  rw [Finset.card_eq_sum_card_fiberwise (f := fun w => (w.1, w.2.2.2))
    (t := (hG.S c0 c1 c2 c3 c4 p).offDiag)]
  · refine Finset.sum_congr rfl ?_
    rintro ⟨f, f'⟩ he
    rw [Finset.mem_offDiag, hG.mem_S, hG.mem_S] at he
    obtain ⟨⟨pf, hf⟩, ⟨pf', hf'⟩, ne⟩ := he
    have nf : ∀ x, G.Adj f x → x ≠ p → x ≠ f' ∧ ¬ G.Adj x f' := fun x fx xp =>
      ⟨by rintro rfl; exact hG.tri pf fx pf'.symm, fun h => xp (hG.uniq ne fx.symm h pf pf')⟩
    refine Finset.card_bij' (fun w _ => w.2.1) (fun x _ => (f, x, hG.cn x f', f')) ?_ ?_ ?_ ?_
    · rintro ⟨a, x, y, b⟩ hw
      simp only [walks, Finset.mem_filter, Finset.mem_univ, true_and, Prod.mk.injEq] at hw ⊢
      obtain ⟨⟨⟨h1, h2, h3, h4, h5⟩, h6, h7, h8, h9⟩, rfl, rfl⟩ := hw
      have xp : x ≠ p := by rintro rfl; exact hG.tri h3 h4 h5
      refine ⟨⟨h2, xp⟩, h7, ?_⟩
      rw [hG.cn_eq (nf x h2 xp).1 (S h3) h4]; exact h8
    · intro x hx
      simp only [walks, Finset.mem_filter, Finset.mem_univ, true_and, Prod.mk.injEq] at hx ⊢
      obtain ⟨⟨h1, h2⟩, h3, h4⟩ := hx
      obtain ⟨g1, g2⟩ := hG.cn_spec (nf x h1 h2).1 (nf x h1 h2).2
      exact ⟨⟨⟨pf, h1, S g1, g2, S pf'⟩, hf, h3, h4, hf'⟩, trivial⟩
    · rintro ⟨a, x, y, b⟩ hw
      simp only [walks, Finset.mem_filter, Finset.mem_univ, true_and, Prod.mk.injEq] at hw ⊢
      obtain ⟨⟨⟨h1, h2, h3, h4, h5⟩, h6, h7, h8, h9⟩, rfl, rfl⟩ := hw
      have xp : x ≠ p := by rintro rfl; exact hG.tri h3 h4 h5
      rw [hG.cn_eq (nf x h2 xp).1 (S h3) h4]; exact ⟨rfl, rfl, rfl⟩
    · intro x _; rfl
  · rintro ⟨a, x, y, b⟩ hw
    simp only [walks, Finset.coe_filter, Set.mem_ofPred_eq, Finset.mem_univ, true_and] at hw
    rw [Finset.mem_coe, Finset.mem_offDiag, hG.mem_S, hG.mem_S]
    obtain ⟨⟨h1, h2, h3, h4, h5⟩, h6, h7, h8, h9⟩ := hw
    exact ⟨⟨h1, h6⟩, ⟨S h5, h9⟩, fun e => hG.tri h2 h3 (by
      have e : a = b := e
      rw [e]; exact h4)⟩

end Moore
end HSUnique

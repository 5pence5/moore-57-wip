import QuadResolving.Ident

/-!
# Six lines give an identifying code of the point graph

Strengthens Theorem 4.5 of A. Beke, arXiv:2612.06483, for the Hermitian quadrangle `H(4, q²)`, of
order `(q², q³)`: `6q²` points in place of `(13q² + 13)/2`. Beke counts pairs of points that six random
lines fail to tell apart. If two noncollinear points are not told apart, neither are the other points
of the hyperbolic line through them, so one counts hyperbolic lines, and expects fewer than one.
-/

namespace QuadResolving

variable {P L : Type*}

namespace GQ

open Finset

variable (G : GQ P L)

/-- The collinearity graph. -/
def pointGraph : SimpleGraph P where
  Adj x y := x ≠ y ∧ G.Col x y
  symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.symm⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

/-- `C` is an identifying code of the graph `H`. -/
def IsIdentifying {V : Type*} (H : SimpleGraph V) (C : Set V) : Prop :=
  (∀ v, ∃ c ∈ C, c = v ∨ H.Adj v c) ∧
  ∀ u v, (∀ c ∈ C, (c = u ∨ H.Adj u c) ↔ (c = v ∨ H.Adj v c)) → u = v

/-- The span of `x, y`: the points collinear with every common neighbour of `x` and `y`. -/
def span (x y : P) : Set P := {w | ∀ u, G.Col u x → G.Col u y → G.Col u w}

/-- The lines through a common neighbour of `x` and `y`. -/
def W (x y : P) : Set L := {l | ∃ u, G.Inc u l ∧ G.Col u x ∧ G.Col u y}

variable {G} {s t q : ℕ}

lemma Order.refl (o : G.Order s t) (x : P) : G.Col x x := by
  obtain ⟨l, hl, -⟩ := o.dual.pick x ∅ (by simp)
  exact ⟨l, hl, hl⟩

lemma span_sub {x y w w' : P} (h : w ∈ G.span x y) (h' : w' ∈ G.span x y) :
    G.W x y ⊆ G.W w w' := by
  rintro l ⟨u, a, b, c⟩
  exact ⟨u, a, h u b c, h' u b c⟩

/-- Two points of a span are noncollinear. -/
lemma span_noncol (o : G.Order s t) (ht : 1 ≤ t) {x y w w' : P} (n : ¬ G.Col x y)
    (h : w ∈ G.span x y) (h' : w' ∈ G.span x y) (ne : w ≠ w') : ¬ G.Col w w' := by
  rintro ⟨m, wm, wm'⟩
  obtain ⟨l₁, h1, -⟩ := o.dual.pick x ∅ (by simp)
  obtain ⟨l₂, h2, n2⟩ := o.dual.pick x {l₁} (by simpa using ht)
  have h1 : G.Inc x l₁ := h1
  have h2 : G.Inc x l₂ := h2
  have hy : ∀ l, G.Inc x l → ¬ G.Inc y l := fun l a b => n ⟨l, a, b⟩
  obtain ⟨u₁, a1, b1⟩ := G.exists_foot (hy l₁ h1)
  obtain ⟨u₂, a2, b2⟩ := G.exists_foot (hy l₂ h2)
  have hu : u₁ ≠ u₂ := by
    rintro rfl
    rcases G.eq_or a1 h1 a2 h2 with e | e
    · exact n (e ▸ b1.symm)
    · exact n2 (by simp [e])
  have c1 : G.Col u₁ x := ⟨l₁, a1, h1⟩
  have c2 : G.Col u₂ x := ⟨l₂, a2, h2⟩
  have on : ∀ u, G.Col u x → G.Col u y → G.Inc u m := fun u a b => by
    by_contra c
    exact ne (G.foot c wm wm' (h u a b) (h' u a b))
  have m1 := on u₁ c1 b1.symm
  have m2 := on u₂ c2 b2.symm
  by_cases c : G.Inc x m
  · exact hu (G.foot (hy m c) m1 m2 b1 b2)
  · exact hu (G.foot c m1 m2 c1.symm c2.symm)

lemma ncard_W [Finite P] [Finite L] (o : G.Order s t) (x y : P) :
    (G.W x y).ncard ≤ {u | G.Col u x ∧ G.Col u y}.ncard * (t + 1) := by
  classical
  have := Fintype.ofFinite P
  have := Fintype.ofFinite L
  have e : G.W x y = (({u | G.Col u x ∧ G.Col u y} : Finset P).biUnion
      fun u => ({l | G.Inc u l} : Finset L) : Finset L) := by
    ext l; simp only [W, Set.mem_ofPred_eq, coe_biUnion, mem_coe, mem_filter, mem_univ, true_and,
      Set.mem_iUnion, exists_prop]
    constructor
    · rintro ⟨u, a, b⟩; exact ⟨u, b, a⟩
    · rintro ⟨u, b, a⟩; exact ⟨u, a, b⟩
  rw [e, Set.ncard_coe_finset]
  refine (card_biUnion_le_card_mul _ _ (t + 1) fun u _ => ?_).trans (le_of_eq ?_)
  · rw [← o.point u, ← Set.ncard_coe_finset]; simp
  · rw [← Set.ncard_coe_finset]; simp

lemma W_noncol [Finite P] [Finite L] (o : G.Order s t) {x y : P} (n : ¬ G.Col x y) :
    (G.W x y).ncard ≤ (t + 1) * (t + 1) := by
  refine (ncard_W o x y).trans (Nat.mul_le_mul_right _ ?_)
  rw [← o.point x]
  have : ∀ u ∈ {u | G.Col u x ∧ G.Col u y}, ∃ l, G.Inc u l ∧ G.Inc x l := fun u h => h.1
  have hL : Nonempty L := by
    obtain ⟨l, -, -⟩ := o.dual.pick x ∅ (by simp)
    exact ⟨l⟩
  choose! f hf using this
  refine Set.ncard_le_ncard_of_injOn f (fun u hu => (hf u hu).2) ?_ (Set.toFinite _)
  intro u hu v hv e
  have hy : ¬ G.Inc y (f u) := fun c => n ⟨_, (hf u hu).2, c⟩
  exact G.foot hy (hf u hu).1 (e ▸ (hf v hv).1) hu.2.symm hv.2.symm

lemma W_col [Finite P] [Finite L] (o : G.Order s t) {x y : P} (ne : x ≠ y) (c : G.Col x y) :
    (G.W x y).ncard ≤ (s + 1) * (t + 1) := by
  refine (ncard_W o x y).trans (Nat.mul_le_mul_right _ ?_)
  obtain ⟨m, xm, ym⟩ := c
  rw [← o.line m]
  refine Set.ncard_le_ncard (fun u hu => ?_) (Set.toFinite _)
  by_contra h
  exact ne (G.foot h xm ym hu.1 hu.2)

lemma card_points [Finite P] [Finite L] [Nonempty L] (o : G.Order s t) :
    Nat.card P = (s + 1) * (s * t + 1) := by
  have : G.Exactly Set.univ (s + 1) := fun l => by simpa using o.line l
  rw [← this.ncard o, Set.ncard_univ]

/-- The count behind the theorem. -/
lemma count_lt (hq : 4 ≤ q) :
    ((q ^ 2 + 1) * (q ^ 2 * q ^ 3 + 1)) ^ 2 * ((q ^ 3 + 1) * (q ^ 3 + 1)) ^ 6
      + q * (q + 1) * (((q ^ 2 + 1) * (q ^ 2 * q ^ 3 + 1)) ^ 2 * ((q ^ 2 + 1) * (q ^ 3 + 1)) ^ 6)
    < q * (q + 1) * ((q ^ 3 + 1) * (q ^ 3 * q ^ 2 + 1)) ^ 6 := by
  have key : (q ^ 2 + 1) ^ 2 * ((q ^ 3 + 1) ^ 6 + q * (q + 1) * (q ^ 2 + 1) ^ 6)
      < q * (q + 1) * (q ^ 5 + 1) ^ 4 := by
    obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le' hq
    zify
    rw [← sub_pos]
    ring_nf
    positivity
  have h := Nat.mul_lt_mul_of_pos_right key
    (show 0 < (q ^ 3 + 1) ^ 6 * (q ^ 5 + 1) ^ 2 by positivity)
  convert h using 1 <;> ring

/-- Some six lines tell all points apart, even through the weak test `W`. -/
theorem exists_six [Finite P] [Finite L] [Nonempty L] (hq : 4 ≤ q) (o : G.Order (q ^ 2) (q ^ 3))
    (hs : ∀ x y, ¬ G.Col x y → q + 1 ≤ (G.span x y).ncard) :
    ∃ f : Fin 6 → L, ∀ x y, (∀ i, f i ∈ G.W x y) → x = y := by
  classical
  have := Fintype.ofFinite P
  have := Fintype.ofFinite L
  have ht : 1 ≤ q ^ 3 := Nat.one_le_pow _ _ (by omega)
  by_contra hc
  push Not at hc
  let R : (P × P) → (Fin 6 → L) → Prop := fun p f => ∀ i, f i ∈ G.W p.1 p.2
  let S₁ : Finset (P × P) := {p | ¬ G.Col p.1 p.2}
  let S₂ : Finset (P × P) := {p | p.1 ≠ p.2 ∧ G.Col p.1 p.2}
  have hP : Fintype.card P = (q ^ 2 + 1) * (q ^ 2 * q ^ 3 + 1) := by
    rw [← Nat.card_eq_fintype_card, card_points o]
  have hL : Fintype.card L = (q ^ 3 + 1) * (q ^ 3 * q ^ 2 + 1) := by
    obtain ⟨l⟩ := ‹Nonempty L›
    obtain ⟨p, -, -⟩ := o.pick l ∅ (by simp)
    have : Nonempty P := ⟨p⟩
    rw [← Nat.card_eq_fintype_card, card_points o.dual]
  have big : ∀ f, q * (q + 1) ≤ #{p ∈ S₁ | R p f} + q * (q + 1) * #{p ∈ S₂ | R p f} := by
    intro f
    obtain ⟨x, y, h, ne⟩ := hc f
    by_cases c : G.Col x y
    · have : 1 ≤ #{p ∈ S₂ | R p f} := card_pos.2 ⟨(x, y), by simp [S₂, R, ne, c]; exact h⟩
      exact (Nat.le_mul_of_pos_right _ this).trans (Nat.le_add_left _ _)
    · refine le_trans ?_ (Nat.le_add_right _ _)
      have h1 := hs x y c
      rw [Set.ncard_eq_toFinset_card'] at h1
      have h2 : (G.span x y).toFinset.offDiag ⊆ {p ∈ S₁ | R p f} := by
        rintro ⟨w, w'⟩ hw
        simp only [mem_offDiag, Set.mem_toFinset] at hw
        simp only [S₁, R, mem_filter, mem_univ, true_and]
        exact ⟨span_noncol o ht c hw.1 hw.2.1 hw.2.2, fun i => span_sub hw.1 hw.2.1 (h i)⟩
      refine le_trans ?_ (card_le_card h2)
      rw [offDiag_card, ← Nat.mul_sub_one, mul_comm]
      exact Nat.mul_le_mul h1 (by omega)
  have each : ∀ (S : Finset (P × P)) (b : ℕ), (∀ p ∈ S, (G.W p.1 p.2).ncard ≤ b) →
      ∑ f, #{p ∈ S | R p f} ≤ (Fintype.card P) ^ 2 * b ^ 6 := by
    intro S b hb
    have e := sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow (s := S)
      (t := (univ : Finset (Fin 6 → L))) R
    simp only [bipartiteAbove, bipartiteBelow] at e
    rw [← e]
    refine (sum_le_card_nsmul _ _ (b ^ 6) fun p hp => ?_).trans ?_
    · have : ({f | R p f} : Finset (Fin 6 → L))
          = Fintype.piFinset fun _ => (G.W p.1 p.2).toFinset := by
        ext f; simp [R]
      rw [this, Fintype.card_piFinset_const, ← Set.ncard_eq_toFinset_card']
      exact Nat.pow_le_pow_left (hb p hp) 6
    · rw [smul_eq_mul]
      refine Nat.mul_le_mul_right _ ((card_le_univ _).trans (le_of_eq ?_))
      rw [Fintype.card_prod, sq]
  have e1 := each S₁ _ fun p hp => W_noncol o (by simpa [S₁] using hp)
  have e2 := each S₂ _ fun p hp => by
    have hp : p.1 ≠ p.2 ∧ G.Col p.1 p.2 := by simpa [S₂] using hp
    exact W_col o hp.1 hp.2
  have tot := sum_le_sum fun f (_ : f ∈ (univ : Finset (Fin 6 → L))) => big f
  rw [sum_const, card_univ, Fintype.card_fun, Fintype.card_fin, smul_eq_mul, sum_add_distrib,
    ← mul_sum, hL] at tot
  rw [hP] at e1 e2
  have := count_lt hq
  have e3 := Nat.mul_le_mul_left (q * (q + 1)) e2
  rw [mul_comm] at tot
  omega

/-- **Six lines.** A generalised quadrangle of order `(q², q³)`, `q ≥ 4`, in which the span of two
noncollinear points always has at least `q + 1` points, has an identifying code of its point graph
with at most `6q²` points. The Hermitian quadrangle `H(4, q²)` is one. -/
theorem six_lines [Finite P] [Finite L] [Nonempty L] (hq : 4 ≤ q) (o : G.Order (q ^ 2) (q ^ 3))
    (hs : ∀ x y, ¬ G.Col x y → q + 1 ≤ (G.span x y).ncard) :
    ∃ C : Set P, IsIdentifying G.pointGraph C ∧ C.ncard ≤ 6 * q ^ 2 := by
  classical
  have := Fintype.ofFinite P
  have := Fintype.ofFinite L
  obtain ⟨f, hf⟩ := exists_six hq o hs
  have q2 : 16 ≤ q ^ 2 := by nlinarith
  -- one point can be dropped from each line without losing domination
  obtain ⟨z, zf, hz⟩ : ∃ z : Fin 6 → P, (∀ i, G.Inc (z i) (f i)) ∧
      ∀ x, (∀ i, ¬ G.Inc x (f i)) → ∃ i, ¬ G.Col x (z i) := by
    by_contra hc
    push Not at hc
    have : ∀ z : (i : Fin 6) → {p // G.Inc p (f i)}, ∃ x, (∀ i, ¬ G.Inc x (f i)) ∧
        ∀ i, G.Col x (z i).1 := fun z => hc (fun i => (z i).1) fun i => (z i).2
    choose g g1 g2 using this
    have inj : Function.Injective g := fun z z' e => by
      funext i
      exact Subtype.ext (G.foot (g1 z i) (z i).2 (z' i).2 (g2 z i) (e ▸ g2 z' i))
    have h := Fintype.card_le_of_injective g inj
    have h1 : ∀ i, Fintype.card {p // G.Inc p (f i)} = q ^ 2 + 1 := fun i => by
      rw [← o.line (f i), ← Nat.card_eq_fintype_card]; rfl
    rw [Fintype.card_pi, prod_congr rfl fun i _ => h1 i, prod_const, card_univ, Fintype.card_fin,
      ← Nat.card_eq_fintype_card (α := P), card_points o] at h
    have h2 : q ^ 2 * q ^ 3 + 1 < (q ^ 2 + 1) ^ 5 := by
      have : q ^ 3 ≤ (q ^ 2) ^ 2 := by
        rw [← pow_mul]; exact Nat.pow_le_pow_right (by omega) (by omega)
      have a : q ^ 2 * q ^ 3 ≤ (q ^ 2) ^ 3 := by nlinarith
      have b : (q ^ 2) ^ 3 + 1 < (q ^ 2 + 1) ^ 5 := by
        have e : ∀ n : ℕ, (n + 1) ^ 5 = n ^ 3 + 1
            + (n ^ 5 + 5 * n ^ 4 + 9 * n ^ 3 + 10 * n ^ 2 + 5 * n) := fun n => by ring
        rw [e]
        exact Nat.lt_add_of_pos_right (by positivity)
      omega
    have h3 := Nat.mul_lt_mul_of_pos_left h2 (show 0 < q ^ 2 + 1 by omega)
    have h4 : (q ^ 2 + 1) ^ 6 = (q ^ 2 + 1) * (q ^ 2 + 1) ^ 5 := by ring
    omega
  let C : Finset P := univ.biUnion fun i => {p | G.Inc p (f i) ∧ p ≠ z i}
  have mem : ∀ c, c ∈ C ↔ ∃ i, G.Inc c (f i) ∧ c ≠ z i := fun c => by simp [C]
  have nb : ∀ x c, (c = x ∨ G.pointGraph.Adj x c) ↔ G.Col x c := fun x c => by
    constructor
    · rintro (rfl | h)
      · exact o.refl _
      · exact h.2
    · intro h
      by_cases e : c = x
      · exact .inl e
      · exact .inr ⟨fun a => e a.symm, h⟩
  have other : ∀ i, ∃ c, G.Inc c (f i) ∧ c ≠ z i := fun i => by
    obtain ⟨c, a, b⟩ := o.pick (f i) {z i} (by simp; omega)
    exact ⟨c, a, by simpa using b⟩
  refine ⟨C, ⟨fun x => ?_, fun x y h => hf x y fun i => ?_⟩, ?_⟩
  · simp only [nb, mem_coe, mem]
    by_cases c : ∃ i, G.Inc x (f i)
    · obtain ⟨i, xi⟩ := c
      obtain ⟨c, a, b⟩ := other i
      exact ⟨c, ⟨i, a, b⟩, f i, xi, a⟩
    · push Not at c
      obtain ⟨i, hi⟩ := hz x c
      obtain ⟨u, a, b⟩ := G.exists_foot (c i)
      exact ⟨u, ⟨i, a, fun e => hi (e ▸ b)⟩, b⟩
  · simp only [nb, mem_coe, mem] at h
    have h' : ∀ c, G.Inc c (f i) → c ≠ z i → (G.Col x c ↔ G.Col y c) := fun c a b => h c ⟨i, a, b⟩
    by_cases e : ∃ c, G.Inc c (f i) ∧ c ≠ z i ∧ G.Col x c
    · obtain ⟨c, a, b, d⟩ := e
      exact ⟨c, a, d.symm, ((h' c a b).1 d).symm⟩
    · push Not at e
      have foot : ∀ w, (∀ c, G.Inc c (f i) → c ≠ z i → ¬ G.Col w c) → G.Col (z i) w := by
        intro w hw
        have n : ¬ G.Inc w (f i) := fun d => by
          obtain ⟨c, a, b⟩ := other i
          exact hw c a b ⟨f i, d, a⟩
        obtain ⟨u, a, b⟩ := G.exists_foot n
        by_cases d : u = z i
        · exact d ▸ b.symm
        · exact (hw u a d b).elim
      exact ⟨z i, zf i, foot x e, foot y fun c a b d => e c a b ((h' c a b).2 d)⟩
  · rw [Set.ncard_coe_finset]
    refine (card_biUnion_le_card_mul _ _ (q ^ 2) fun i _ => ?_).trans (by simp)
    have h1 := Set.ncard_sdiff_singleton_add_one (s := {p | G.Inc p (f i)}) (a := z i) (zf i)
      (Set.toFinite _)
    rw [o.line] at h1
    have h2 : (({p | G.Inc p (f i) ∧ p ≠ z i} : Finset P) : Set P) = {p | G.Inc p (f i)} \ {z i} := by
      ext; simp
    rw [← Set.ncard_coe_finset, h2]
    omega

end GQ
end QuadResolving

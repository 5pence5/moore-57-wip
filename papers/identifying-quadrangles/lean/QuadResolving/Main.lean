import QuadResolving.Basic

/-!
# Resolving sets of generalised quadrangles of order `(q, q)`

`six`: with a regular point and a regular line, `q ≥ 3`: a resolving set of size `6q - 6`.
`seven`: with a regular point on an antiregular line, `q ≥ 4`: one of size `7q - 7`.
-/

namespace QuadResolving

variable {P L : Type*}

namespace GQ

variable (G : GQ P L)

/-- The incidence graph. -/
def graph : SimpleGraph (P ⊕ L) where
  Adj
    | .inl p, .inr l => G.Inc p l
    | .inr l, .inl p => G.Inc p l
    | _, _ => False
  symm := ⟨by rintro (p | l) (q | m) h <;> exact h⟩
  loopless := ⟨by rintro (p | l) h <;> exact h⟩

/-- Every vertex is determined by its distances to `S` in the incidence graph. -/
def Resolving (S : Set (P ⊕ L)) : Prop :=
  ∀ u v, (∀ s ∈ S, G.graph.dist u s = G.graph.dist v s) → u = v

/-- Order `(s, t)`. -/
structure Order (s t : ℕ) : Prop where
  line : ∀ l, {p | G.Inc p l}.ncard = s + 1
  point : ∀ p, {l | G.Inc p l}.ncard = t + 1

variable {G} {s t q : ℕ}

lemma Order.dual (h : G.Order s t) : G.dual.Order t s := ⟨h.point, h.line⟩

lemma Order.pick (h : G.Order s t) (l : L) (E : Finset P) (hE : E.card ≤ s) :
    ∃ u, G.Inc u l ∧ u ∉ E := by
  by_contra c
  push Not at c
  have h1 : {p | G.Inc p l} ⊆ (E : Set P) := fun u hu => c u hu
  have h2 := Set.ncard_le_ncard h1 E.finite_toSet
  rw [h.line, Set.ncard_coe_finset] at h2
  omega

lemma Order.two (h : G.Order s t) (hs : 3 ≤ s) (l : L) (x y : P) :
    ∃ u v, u ≠ v ∧ G.Inc u l ∧ G.Inc v l ∧ u ≠ x ∧ u ≠ y ∧ v ≠ x ∧ v ≠ y := by
  classical
  obtain ⟨u, hu, nu⟩ := h.pick l {x, y} (Finset.card_le_two.trans (by omega))
  obtain ⟨v, hv, nv⟩ := h.pick l {x, y, u} (Finset.card_le_three.trans (by omega))
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at nu nv
  exact ⟨u, v, fun e => nv.2.2 e.symm, hu, hv, nu.1, nu.2, nv.1, nv.2.1⟩

/-! ### Distances -/

lemma reach_pp (h : G.Order s t) (x y : P) : G.graph.Reachable (.inl x) (.inl y) := by
  obtain ⟨l, hl, -⟩ := h.dual.pick y ∅ (by simp)
  have a : G.graph.Adj (.inr l) (.inl y) := hl
  by_cases c : G.Inc x l
  · have b : G.graph.Adj (.inl x) (.inr l) := c
    exact b.reachable.trans a.reachable
  · obtain ⟨u, ul, m, xm, um⟩ := G.exists_foot c
    have b1 : G.graph.Adj (.inl x) (.inr m) := xm
    have b2 : G.graph.Adj (.inr m) (.inl u) := um
    have b3 : G.graph.Adj (.inl u) (.inr l) := ul
    exact b1.reachable.trans (b2.reachable.trans (b3.reachable.trans a.reachable))

lemma reach_ll (h : G.Order s t) (l m : L) : G.graph.Reachable (.inr l) (.inr m) := by
  obtain ⟨x, hx, -⟩ := h.pick l ∅ (by simp)
  obtain ⟨y, hy, -⟩ := h.pick m ∅ (by simp)
  have a : G.graph.Adj (.inr l) (.inl x) := hx
  have b : G.graph.Adj (.inl y) (.inr m) := hy
  exact a.reachable.trans ((reach_pp h x y).trans b.reachable)

lemma dist_pp (h : G.Order s t) (x y : P) :
    G.graph.dist (.inl x) (.inl y) ≤ 2 ↔ G.Col x y := by
  constructor
  · intro d
    obtain ⟨w, hw⟩ := (reach_pp h x y).exists_walk_length_eq_dist
    rw [← hw] at d
    match w, d with
    | .nil, _ =>
      obtain ⟨l, hl, -⟩ := h.dual.pick x ∅ (by simp)
      exact ⟨l, hl, hl⟩
    | .cons (v := .inr l) a (.cons b .nil), _ => exact ⟨l, a, b⟩
  · rintro ⟨l, a, b⟩
    have a' : G.graph.Adj (.inl x) (.inr l) := a
    have b' : G.graph.Adj (.inr l) (.inl y) := b
    exact SimpleGraph.dist_le (.cons a' (.cons b' .nil))

lemma dist_ll (h : G.Order s t) (l m : L) :
    G.graph.dist (.inr l) (.inr m) ≤ 2 ↔ G.dual.Col l m := by
  constructor
  · intro d
    obtain ⟨w, hw⟩ := (reach_ll h l m).exists_walk_length_eq_dist
    rw [← hw] at d
    match w, d with
    | .nil, _ =>
      obtain ⟨x, hx, -⟩ := h.pick l ∅ (by simp)
      exact ⟨x, hx, hx⟩
    | .cons (v := .inl x) a (.cons b .nil), _ => exact ⟨x, a, b⟩
  · rintro ⟨x, a, b⟩
    have a' : G.graph.Adj (.inr l) (.inl x) := a
    have b' : G.graph.Adj (.inl x) (.inr m) := b
    exact SimpleGraph.dist_le (.cons a' (.cons b' .nil))

/-- The two sides of the incidence graph. -/
def sides : G.graph.Coloring Bool :=
  SimpleGraph.Coloring.mk (fun v => v.isLeft) (by rintro (p | l) (q | m) h <;> simp_all [graph])

lemma dist_even_pp (h : G.Order s t) (x y : P) : Even (G.graph.dist (.inl x) (.inl y)) := by
  obtain ⟨w, hw⟩ := (reach_pp h x y).exists_walk_length_eq_dist
  rw [← hw, (sides (G := G)).even_length_iff_congr w]; rfl

lemma dist_even_ll (h : G.Order s t) (x y : L) : Even (G.graph.dist (.inr x) (.inr y)) := by
  obtain ⟨w, hw⟩ := (reach_ll h x y).exists_walk_length_eq_dist
  rw [← hw, (sides (G := G)).even_length_iff_congr w]; rfl

lemma reach_lp (h : G.Order s t) (l : L) (y : P) : G.graph.Reachable (.inr l) (.inl y) := by
  obtain ⟨x, hx, -⟩ := h.pick l ∅ (by simp)
  have a : G.graph.Adj (.inr l) (.inl x) := hx
  exact a.reachable.trans (reach_pp h x y)

lemma dist_odd_lp (h : G.Order s t) (l : L) (y : P) : ¬ Even (G.graph.dist (.inr l) (.inl y)) := by
  obtain ⟨w, hw⟩ := (reach_lp h l y).exists_walk_length_eq_dist
  rw [← hw, (sides (G := G)).even_length_iff_congr w]
  change ¬ (false = true ↔ true = true)
  decide

/-- From collinearity and incidence to distances. -/
theorem resolving_of (h : G.Order s t) {SP : Set P} {SL : Set L} (ne : SP.Nonempty)
    (hp : ∀ T T', T ∉ SP → T' ∉ SP → (∀ x ∈ SP, G.Col T x ↔ G.Col T' x) →
      (∀ l ∈ SL, G.Inc T l ↔ G.Inc T' l) → T = T')
    (hl : ∀ l l', l ∉ SL → l' ∉ SL → (∀ x ∈ SL, G.dual.Col l x ↔ G.dual.Col l' x) →
      (∀ p ∈ SP, G.Inc p l ↔ G.Inc p l') → l = l') :
    G.Resolving (Sum.inl '' SP ∪ Sum.inr '' SL) := by
  have self : ∀ {u v : P ⊕ L}, v ∈ (Sum.inl '' SP ∪ Sum.inr '' SL) → G.graph.Reachable u v →
      (∀ s ∈ (Sum.inl '' SP ∪ Sum.inr '' SL), G.graph.dist u s = G.graph.dist v s) → u = v := by
    intro u v hv r e
    have := e v hv
    rw [SimpleGraph.dist_self] at this
    exact (r.dist_eq_zero_iff).1 this
  have mp : ∀ {x}, x ∈ SP → (Sum.inl x : P ⊕ L) ∈ (Sum.inl '' SP ∪ Sum.inr '' SL) :=
    fun h => Or.inl ⟨_, h, rfl⟩
  have ml : ∀ {x}, x ∈ SL → (Sum.inr x : P ⊕ L) ∈ (Sum.inl '' SP ∪ Sum.inr '' SL) :=
    fun h => Or.inr ⟨_, h, rfl⟩
  have inc : ∀ p l, G.graph.dist (.inl p) (.inr l) = 1 ↔ G.Inc p l :=
    fun p l => SimpleGraph.dist_eq_one_iff_adj
  obtain ⟨z, hz⟩ := ne
  rintro (T | l) (T' | l') e
  · by_cases a : T' ∈ SP
    · exact self (mp a) (reach_pp h _ _) e
    by_cases b : T ∈ SP
    · exact (self (mp b) (reach_pp h _ _) (fun s hs => (e s hs).symm)).symm
    refine congrArg _ (hp T T' b a (fun x hx => ?_) (fun l hl => ?_))
    · rw [← dist_pp h, ← dist_pp h, e _ (mp hx)]
    · rw [← inc, ← inc, e _ (ml hl)]
  · have := dist_even_pp h T z
    rw [e _ (mp hz)] at this
    exact absurd this (dist_odd_lp h _ _)
  · have := dist_even_pp h T' z
    rw [← e _ (mp hz)] at this
    exact absurd this (dist_odd_lp h _ _)
  · by_cases a : l' ∈ SL
    · exact self (ml a) (reach_ll h _ _) e
    by_cases b : l ∈ SL
    · exact (self (ml b) (reach_ll h _ _) (fun s hs => (e s hs).symm)).symm
    refine congrArg _ (hl l l' b a (fun x hx => ?_) (fun p hp => ?_))
    · rw [← dist_ll h, ← dist_ll h, e _ (ml hx)]
    · have := e _ (mp hp)
      rw [G.graph.dist_comm, G.graph.dist_comm (u := Sum.inr l')] at this
      rw [← inc, ← inc, this]

/-! ### Standard forms of regularity -/

variable (G) in
/-- All points collinear with every point of `X`. -/
def perp (X : Set P) : Set P := {z | ∀ x ∈ X, G.Col z x}

variable (G) in
/-- Payne and Thas: `O` is regular if `{O, T}^⊥⊥` has `t + 1` points for all `T` not
collinear with `O`. -/
def Regular (t : ℕ) (O : P) : Prop :=
  ∀ T, ¬ G.Col O T → (G.perp (G.perp {O, T})).ncard = t + 1

variable (G) in
/-- Payne and Thas: `U` is antiregular if at most two points are collinear with all of `U`,
`T`, `T'`, for any three pairwise noncollinear points `U, T, T'`. -/
def Antiregular (U : P) : Prop :=
  ∀ T T', ¬ G.Col U T → ¬ G.Col U T' → ¬ G.Col T T' → (G.perp {U, T, T'}).ncard ≤ 2

lemma perp_pair (h : G.Order s t) {x y : P} (n : ¬ G.Col x y) : (G.perp {x, y}).ncard = t + 1 := by
  rw [← h.point x]
  symm
  have ny : ∀ l, G.Inc x l → ¬ G.Inc y l := fun l hl hy => n ⟨l, hl, hy⟩
  have : Nonempty P := ⟨x⟩
  choose! f hf using fun l (hl : G.Inc x l) => G.exists_foot (ny l hl)
  refine Set.ncard_congr (fun l _ => f l) ?_ ?_ ?_
  · intro l hl z hz
    rcases hz with rfl | rfl
    · exact ⟨l, (hf l hl).1, hl⟩
    · exact (hf l hl).2.symm
  · intro l m hl hm e
    rcases G.eq_or hl (hf l hl).1 hm (e ▸ (hf m hm).1) with a | a
    · exact absurd ((hf l hl).2.symm) (a ▸ n)
    · exact a
  · intro z hz
    obtain ⟨l, zl, xl⟩ := hz x (by simp)
    exact ⟨l, xl, G.foot (ny l xl) (hf l xl).1 zl (hf l xl).2 (hz y (by simp)).symm⟩

lemma no_tri {T T' x y : P} (ne : T ≠ T') (n : ¬ G.Col x y) (a : G.Col x T) (b : G.Col x T')
    (c : G.Col y T) (d : G.Col y T') : ¬ G.Col T T' := by
  rintro ⟨l, h, h'⟩
  have on : ∀ z, G.Col z T → G.Col z T' → G.Inc z l := fun z u v => by
    by_contra k; exact ne (G.foot k h h' u v)
  exact n ⟨l, on x a b, on y c d⟩

theorem Regular.span (h : G.Order s t) {O : P} (R : G.Regular t O) : G.Span O := by
  intro T T' x y ne nT nT' nxy xO xT xT' yO yT yT' z zT zT'
  have pos : ∀ {a b : P}, ¬ G.Col a b → (G.perp {a, b}).Finite := fun n =>
    Set.finite_of_ncard_ne_zero (by rw [perp_pair h n]; omega)
  have TT' := no_tri ne nxy xT xT' yT yT'
  have mx : x ∈ G.perp {O, T} := by rintro w (rfl | rfl) <;> assumption
  have my : y ∈ G.perp {O, T} := by rintro w (rfl | rfl) <;> assumption
  have s1 : G.perp (G.perp {O, T}) ⊆ G.perp {x, y} := by
    rintro w hw v (rfl | rfl)
    · exact hw _ mx
    · exact hw _ my
  have e1 := Set.eq_of_subset_of_ncard_le s1 (by rw [R T nT, perp_pair h nxy]) (pos nxy)
  have mT' : T' ∈ G.perp (G.perp {O, T}) := by
    rw [e1]; rintro w (rfl | rfl)
    · exact xT'.symm
    · exact yT'.symm
  have s2 : G.perp {O, T} ⊆ G.perp {T, T'} := by
    rintro w hw v (rfl | rfl)
    · exact hw _ (by simp)
    · exact (mT' w hw).symm
  have e2 := Set.eq_of_subset_of_ncard_le s2 (by rw [perp_pair h nT, perp_pair h TT']) (pos TT')
  have mz : z ∈ G.perp {T, T'} := by rintro w (rfl | rfl) <;> assumption
  rw [← e2] at mz
  exact mz O (by simp)

theorem Antiregular.anti (h : G.Order s t) {U : P} (R : G.Antiregular U) : G.Anti U := by
  classical
  intro T T' x y z ne nT nT' nxy nxz nyz xU xT xT' yU yT yT' zU zT zT'
  have TT' := no_tri ne nxy xT xT' yT yT'
  have refl : ∀ a : P, G.Col a a := fun a => by
    obtain ⟨l, hl, -⟩ := h.dual.pick a ∅ (by simp); exact ⟨l, hl, hl⟩
  have b := R T T' nT nT' TT'
  have fin : (G.perp {U, T, T'}).Finite :=
    (Set.finite_of_ncard_ne_zero (by rw [perp_pair h nT]; omega : (G.perp {U, T}).ncard ≠ 0)).subset
      (fun w hw v hv => hw v (by rcases hv with rfl | rfl <;> simp))
  have sub : (({x, y, z} : Finset P) : Set P) ⊆ G.perp {U, T, T'} := by
    intro w hw v hv
    simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
      Set.mem_singleton_iff] at hw hv
    rcases hw with rfl | rfl | rfl <;> rcases hv with rfl | rfl | rfl <;> assumption
  have c := Set.ncard_le_ncard sub fin
  rw [Set.ncard_coe_finset, Finset.card_eq_three.2 ⟨x, y, z, fun e => nxy (e ▸ refl x),
    fun e => nxz (e ▸ refl x), fun e => nyz (e ▸ refl y), rfl⟩] at c
  omega

/-! ### Sizes -/

lemma Order.card_sdiff (h : G.Order s t) (l : L) (E : Finset P) (hE : ∀ x ∈ E, G.Inc x l) :
    ({p | G.Inc p l} \ (E : Set P)).ncard = s + 1 - E.card := by
  rw [Set.ncard_sdiff (fun x hx => hE x hx) E.finite_toSet, h.line, Set.ncard_coe_finset]

lemma size (A : Set P) (B : Set L) :
    (Sum.inl '' A ∪ Sum.inr '' B : Set (P ⊕ L)).ncard ≤ A.ncard + B.ncard := by
  refine (Set.ncard_union_le _ _).trans ?_
  rw [Set.ncard_image_of_injective _ Sum.inl_injective,
    Set.ncard_image_of_injective _ Sum.inr_injective]

/-- **The chain set, regular case.** -/
theorem chain_six (h : G.Order q q) (hq : 3 ≤ q) {b a m : L} {O A B : P} (C : G.Chain b O a A m)
    (Bm : G.Inc B m) (BA : B ≠ A) (reg : G.Span O ∨ G.Span A)
    (reg' : G.dual.Span m ∨ G.dual.Span a) :
    ∃ S : Set (P ⊕ L), S.ncard ≤ 6 * q - 6 ∧ G.Resolving S := by
  classical
  have D := h.dual
  obtain ⟨b1, b1b, nb1⟩ := h.pick b {O} (by simp; omega)
  obtain ⟨m1, m1m, nm1⟩ := h.pick m {A} (by simp; omega)
  obtain ⟨o1, Oo1, no1⟩ := D.pick O {a} (by simp; omega)
  obtain ⟨k1, Bk1, nk1⟩ := D.pick B {m} (by simp; omega)
  simp only [Finset.mem_singleton] at nb1 nm1 no1 nk1
  replace Oo1 : G.Inc O o1 := Oo1
  replace Bk1 : G.Inc B k1 := Bk1
  set SP : Set P := ({p | G.Inc p b} \ (({O, b1} : Finset P) : Set P)) ∪
    (({p | G.Inc p a} \ (({O, A} : Finset P) : Set P)) ∪
      ({p | G.Inc p m} \ (({A, m1} : Finset P) : Set P))) with hSP
  set SL : Set L := ({l | G.Inc B l} \ (({m, k1} : Finset L) : Set L)) ∪
    (({l | G.Inc A l} \ (({m, a} : Finset L) : Set L)) ∪
      ({l | G.Inc O l} \ (({a, o1} : Finset L) : Set L))) with hSL
  have cP : SP.ncard ≤ 3 * (q - 1) := by
    have e1 := h.card_sdiff b {O, b1} (by simp [C.Ob, b1b])
    have e2 := h.card_sdiff a {O, A} (by simp [C.Oa, C.Aa])
    have e3 := h.card_sdiff m {A, m1} (by simp [C.Am, m1m])
    rw [Finset.card_pair (Ne.symm nb1)] at e1
    rw [Finset.card_pair C.OA] at e2
    rw [Finset.card_pair (Ne.symm nm1)] at e3
    have u1 := Set.ncard_union_le ({p | G.Inc p b} \ (({O, b1} : Finset P) : Set P))
      (({p | G.Inc p a} \ (({O, A} : Finset P) : Set P)) ∪
      ({p | G.Inc p m} \ (({A, m1} : Finset P) : Set P)))
    have u2 := Set.ncard_union_le ({p | G.Inc p a} \ (({O, A} : Finset P) : Set P))
      ({p | G.Inc p m} \ (({A, m1} : Finset P) : Set P))
    rw [← hSP] at u1
    omega
  have cL : SL.ncard ≤ 3 * (q - 1) := by
    have e1 := D.card_sdiff B {m, k1} (by simp [dual, Bm, Bk1])
    have e2 := D.card_sdiff A {m, a} (by simp [dual, C.Am, C.Aa])
    have e3 := D.card_sdiff O {a, o1} (by simp [dual, C.Oa, Oo1])
    rw [Finset.card_pair (Ne.symm nk1)] at e1
    rw [Finset.card_pair C.am.symm] at e2
    rw [Finset.card_pair (Ne.symm no1)] at e3
    change ({l | G.Inc B l} \ (({m, k1} : Finset L) : Set L)).ncard = _ at e1
    change ({l | G.Inc A l} \ (({m, a} : Finset L) : Set L)).ncard = _ at e2
    change ({l | G.Inc O l} \ (({a, o1} : Finset L) : Set L)).ncard = _ at e3
    have u1 := Set.ncard_union_le ({l | G.Inc B l} \ (({m, k1} : Finset L) : Set L))
      (({l | G.Inc A l} \ (({m, a} : Finset L) : Set L)) ∪
      ({l | G.Inc O l} \ (({a, o1} : Finset L) : Set L)))
    have u2 := Set.ncard_union_le ({l | G.Inc A l} \ (({m, a} : Finset L) : Set L))
      ({l | G.Inc O l} \ (({a, o1} : Finset L) : Set L))
    rw [← hSL] at u1
    omega
  refine ⟨Sum.inl '' SP ∪ Sum.inr '' SL, (size _ _).trans (by omega), resolving_of h ?_ ?_ ?_⟩
  · obtain ⟨u, hu, nu⟩ := h.pick a {O, A} (Finset.card_le_two.trans (by omega))
    exact ⟨u, Or.inr (Or.inl ⟨hu, nu⟩)⟩
  · intro T T' nT nT' eP eL
    obtain ⟨u, v, uv, ua, va, h1, h2, h3, h4⟩ := h.two hq a O A
    refine G.points_resolved (a2 := O) C (h.two hq) ⟨u, v, uv, ua, va, ⟨h1, h2, h1⟩, h3, h4, h3⟩
      (Or.inl rfl) reg b1b m1m Oo1 (SP := SP) (SL := SL) ?_ ?_ ?_ ?_ ?_ nT nT' eP eL
    · intro x hx n1 n2; exact Or.inl ⟨hx, by simp [n1, n2]⟩
    · intro x hx n1 n2 _; exact Or.inr (Or.inl ⟨hx, by simp [n1, n2]⟩)
    · intro x hx n1 n2; exact Or.inr (Or.inr ⟨hx, by simp [n1, n2]⟩)
    · intro x hx n1 n2; exact Or.inr (Or.inr ⟨hx, by simp [n1, n2]⟩)
    · intro x hx n1 n2; exact Or.inr (Or.inl ⟨hx, by simp [n1, n2]⟩)
  · intro l l' nl nl' eL eP
    have C' : G.dual.Chain B m A a O := ⟨Bm, C.Am, C.Aa, C.Oa, BA, C.OA.symm, C.am.symm⟩
    obtain ⟨u, v, uv, ua, va, h1, h2, h3, h4⟩ := D.two hq A m a
    refine G.dual.points_resolved (a2 := m) C' (D.two hq)
      ⟨u, v, uv, ua, va, ⟨h1, h2, h1⟩, h3, h4, h3⟩
      (Or.inl rfl) reg' (b1 := k1) (m1 := o1) (o1 := m1) Bk1 Oo1 m1m (SP := SL) (SL := SP)
      ?_ ?_ ?_ ?_ ?_ nl nl' eL eP
    · intro x hx n1 n2; exact Or.inl ⟨hx, by simp [n1, n2]⟩
    · intro x hx n1 n2 _; exact Or.inr (Or.inl ⟨hx, by simp [n1, n2]⟩)
    · intro x hx n1 n2; exact Or.inr (Or.inr ⟨hx, by simp [n1, n2]⟩)
    · intro x hx n1 n2; exact Or.inr (Or.inr ⟨hx, by simp [n1, n2]⟩)
    · intro x hx n1 n2; exact Or.inr (Or.inl ⟨hx, by simp [n1, n2]⟩)

/-- **Main theorem, regular case.** A generalised quadrangle of order `(q, q)`, `q ≥ 3`, with a
regular point and a regular line has a resolving set of at most `6q - 6` vertices. -/
theorem six (h : G.Order q q) (hq : 3 ≤ q) {O : P} {m : L} (hO : G.Regular q O)
    (hm : G.dual.Regular q m) :
    ∃ S : Set (P ⊕ L), S.ncard ≤ 6 * q - 6 ∧ G.Resolving S := by
  classical
  have D := h.dual
  have R := hO.span h
  have R' := hm.span D
  by_cases c : G.Inc O m
  · obtain ⟨a, ha, na⟩ := D.pick O {m} (by simp; omega)
    obtain ⟨O', hO', nO'⟩ := h.pick a {O} (by simp; omega)
    obtain ⟨b, hb, nb⟩ := D.pick O' {a} (by simp; omega)
    obtain ⟨B, hB, nB⟩ := h.pick m {O} (by simp; omega)
    simp only [Finset.mem_singleton] at na nO' nb nB
    exact chain_six h hq ⟨hb, hO', ha, c, nb, na, nO'⟩ hB nB (Or.inr R) (Or.inl R')
  · obtain ⟨A, hA, a, Oa, Aa⟩ := G.exists_foot c
    obtain ⟨b, hb, nb⟩ := D.pick O {a} (by simp; omega)
    obtain ⟨B, hB, nB⟩ := h.pick m {A} (by simp; omega)
    simp only [Finset.mem_singleton] at nb nB
    exact chain_six h hq ⟨hb, Oa, Aa, hA, nb, fun e => c (e ▸ Oa), fun e => c (e ▸ hA)⟩ hB nB
      (Or.inl R) (Or.inl R')

/-- **Main theorem, antiregular case.** With a regular point on an antiregular line, `q ≥ 4`,
there is a resolving set of at most `7q - 7` vertices. -/
theorem seven (h : G.Order q q) (hq : 4 ≤ q) {O : P} {a : L} (Oa : G.Inc O a)
    (hO : G.Regular q O) (ha : G.dual.Antiregular a) :
    ∃ S : Set (P ⊕ L), S.ncard ≤ 7 * q - 7 ∧ G.Resolving S := by
  classical
  have D := h.dual
  have R := hO.span h
  have R' := ha.anti D
  obtain ⟨A, Aa, nA⟩ := h.pick a {O} (by simp; omega)
  obtain ⟨X, Xa, nX⟩ := h.pick a {O, A} (Finset.card_le_two.trans (by omega))
  obtain ⟨b, Ob, nb⟩ := D.pick O {a} (by simp; omega)
  obtain ⟨m, Am, nm⟩ := D.pick A {a} (by simp; omega)
  obtain ⟨B, Bm, nB⟩ := h.pick m {A} (by simp; omega)
  obtain ⟨o1, Oo1, no1⟩ := D.pick O {a} (by simp; omega)
  obtain ⟨x1, Xx1, nx1⟩ := D.pick X {a} (by simp; omega)
  obtain ⟨k1, Bk1, nk1⟩ := D.pick B {m} (by simp; omega)
  simp only [Finset.mem_singleton, Finset.mem_insert, not_or] at nA nX nb nm nB no1 nx1 nk1
  replace Ob : G.Inc O b := Ob
  replace Am : G.Inc A m := Am
  replace Oo1 : G.Inc O o1 := Oo1
  replace Xx1 : G.Inc X x1 := Xx1
  replace Bk1 : G.Inc B k1 := Bk1
  have C : G.Chain b O a A m := ⟨Ob, Oa, Aa, Am, nb, Ne.symm nm, Ne.symm nA⟩
  -- a point of `m` on no second common neighbour of `o1, m, x1`
  have nc : ∀ {x y : P} {k n : L}, G.Inc x a → G.Inc y a → x ≠ y → G.Inc x k → G.Inc y n →
      k ≠ a → n ≠ a → ¬ G.dual.Col k n := by
    rintro x y k n xa ya xy xk yn ka na ⟨z, zk, zn⟩
    have hz : ¬ G.Inc z a := fun za => by
      rcases G.eq_or za xa zk xk with e | e
      · rcases G.eq_or za ya zn yn with e' | e'
        · exact xy (e.symm.trans e')
        · exact na e'.symm
      · exact ka e.symm
    exact xy (G.foot hz xa ya ⟨k, zk, xk⟩ ⟨n, zn, yn⟩)
  have hm1 : ∃ m1, G.Inc m1 m ∧ m1 ≠ A ∧
      ∀ t, G.Inc m1 t → G.dual.Col t o1 → G.dual.Col t x1 → G.dual.Col t a := by
    obtain ⟨u, v, uv, um, vm, uA, -, vA, -⟩ := h.two (by omega) m A A
    by_contra c
    push Not at c
    obtain ⟨n, un, n1, n2, n3⟩ := c u um uA
    obtain ⟨n', vn, n1', n2', n3'⟩ := c v vm vA
    have e : n = n' := by
      by_contra e
      exact R' n n' o1 m x1 e (fun k => n3 k.symm) (fun k => n3' k.symm)
        (nc Oa Aa (Ne.symm nA) Oo1 Am no1 nm) (nc Oa Xa (Ne.symm nX.1) Oo1 Xx1 no1 nx1)
        (nc Aa Xa (Ne.symm nX.2) Am Xx1 nm nx1) ⟨O, Oo1, Oa⟩ n1.symm n1'.symm ⟨A, Am, Aa⟩
        ⟨u, um, un⟩ ⟨v, vm, vn⟩ ⟨X, Xx1, Xa⟩ n2.symm n2'.symm
    subst e
    rcases G.eq_or un vn um vm with e | e
    · exact uv e
    · exact n3 ⟨A, e ▸ Am, Aa⟩
  obtain ⟨m1, m1m, nm1, good⟩ := hm1
  set SP : Set P := ({p | G.Inc p b} \ (({O} : Finset P) : Set P)) ∪
    (({p | G.Inc p a} \ (({O, A, X} : Finset P) : Set P)) ∪
      ({p | G.Inc p m} \ (({A, m1} : Finset P) : Set P))) with hSP
  set SL : Set L := ({l | G.Inc B l} \ (({m, k1} : Finset L) : Set L)) ∪
    (({l | G.Inc A l} \ (({a, m} : Finset L) : Set L)) ∪
      (({l | G.Inc O l} \ (({a, o1} : Finset L) : Set L)) ∪
        ({l | G.Inc X l} \ (({a, x1} : Finset L) : Set L)))) with hSL
  have cP : SP.ncard ≤ 3 * q - 3 := by
    have e1 := h.card_sdiff b {O} (by simp [Ob])
    have e2 := h.card_sdiff a {O, A, X} (by simp [Oa, Aa, Xa])
    have e3 := h.card_sdiff m {A, m1} (by simp [Am, m1m])
    rw [Finset.card_singleton] at e1
    rw [Finset.card_eq_three.2 ⟨O, A, X, Ne.symm nA, Ne.symm nX.1, Ne.symm nX.2, rfl⟩] at e2
    rw [Finset.card_pair (Ne.symm nm1)] at e3
    have u1 := Set.ncard_union_le ({p | G.Inc p b} \ (({O} : Finset P) : Set P))
      (({p | G.Inc p a} \ (({O, A, X} : Finset P) : Set P)) ∪
      ({p | G.Inc p m} \ (({A, m1} : Finset P) : Set P)))
    have u2 := Set.ncard_union_le ({p | G.Inc p a} \ (({O, A, X} : Finset P) : Set P))
      ({p | G.Inc p m} \ (({A, m1} : Finset P) : Set P))
    rw [← hSP] at u1
    omega
  have cL : SL.ncard ≤ 4 * (q - 1) := by
    have e1 := D.card_sdiff B {m, k1} (by simp [dual, Bm, Bk1])
    have e2 := D.card_sdiff A {a, m} (by simp [dual, Am, Aa])
    have e3 := D.card_sdiff O {a, o1} (by simp [dual, Oa, Oo1])
    have e4 := D.card_sdiff X {a, x1} (by simp [dual, Xa, Xx1])
    rw [Finset.card_pair (Ne.symm nk1)] at e1
    rw [Finset.card_pair (Ne.symm nm)] at e2
    rw [Finset.card_pair (Ne.symm no1)] at e3
    rw [Finset.card_pair (Ne.symm nx1)] at e4
    change ({l | G.Inc B l} \ (({m, k1} : Finset L) : Set L)).ncard = _ at e1
    change ({l | G.Inc A l} \ (({a, m} : Finset L) : Set L)).ncard = _ at e2
    change ({l | G.Inc O l} \ (({a, o1} : Finset L) : Set L)).ncard = _ at e3
    change ({l | G.Inc X l} \ (({a, x1} : Finset L) : Set L)).ncard = _ at e4
    have u1 := Set.ncard_union_le ({l | G.Inc B l} \ (({m, k1} : Finset L) : Set L))
      (({l | G.Inc A l} \ (({a, m} : Finset L) : Set L)) ∪
      (({l | G.Inc O l} \ (({a, o1} : Finset L) : Set L)) ∪
        ({l | G.Inc X l} \ (({a, x1} : Finset L) : Set L))))
    have u2 := Set.ncard_union_le ({l | G.Inc A l} \ (({a, m} : Finset L) : Set L))
      (({l | G.Inc O l} \ (({a, o1} : Finset L) : Set L)) ∪
        ({l | G.Inc X l} \ (({a, x1} : Finset L) : Set L)))
    have u3 := Set.ncard_union_le ({l | G.Inc O l} \ (({a, o1} : Finset L) : Set L))
        ({l | G.Inc X l} \ (({a, x1} : Finset L) : Set L))
    rw [← hSL] at u1
    omega
  refine ⟨Sum.inl '' SP ∪ Sum.inr '' SL, (size _ _).trans (by omega), resolving_of h ?_ ?_ ?_⟩
  · obtain ⟨u, hu, nu⟩ := h.pick b {O} (by simp; omega)
    exact ⟨u, Or.inl ⟨hu, nu⟩⟩
  · intro T T' nT nT' eP eL
    obtain ⟨u, ua, nu⟩ := h.pick a {O, A, X} (Finset.card_le_three.trans (by omega))
    obtain ⟨v, va, nv⟩ := h.pick a {O, A, X, u} (Finset.card_le_four.trans (by omega))
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at nu nv
    refine G.points_resolved (a2 := X) (b1 := O) C (h.two (by omega))
      ⟨u, v, fun e => nv.2.2.2 e.symm, ua, va, nu, nv.1, nv.2.1, nv.2.2.1⟩
      (Or.inr rfl) (Or.inl R) Ob m1m Oo1 (SP := SP) (SL := SL) ?_ ?_ ?_ ?_ ?_ nT nT' eP eL
    · intro x hx n1 _; exact Or.inl ⟨hx, by simp [n1]⟩
    · intro x hx n1 n2 n3; exact Or.inr (Or.inl ⟨hx, by simp [n1, n2, n3]⟩)
    · intro x hx n1 n2; exact Or.inr (Or.inr ⟨hx, by simp [n1, n2]⟩)
    · intro x hx n1 n2; exact Or.inr (Or.inr (Or.inl ⟨hx, by simp [n1, n2]⟩))
    · intro x hx n1 n2; exact Or.inr (Or.inl ⟨hx, by simp [n1, n2]⟩)
  · intro l l' nl nl' eL eP
    refine G.dual.points_resolved' (U := a) (p1 := O) (p2 := A) (p3 := X) (r := B) (W := m)
      (o1 := o1) (x1 := x1) (r1 := k1) (g := X) (w1 := m1) Oa Aa Xa (Ne.symm nA) (Ne.symm nX.1)
      (Ne.symm nX.2) Am Bm (Ne.symm nm) nB (D.two (by omega)) R' (SP := SL) (SL := SP)
      ?_ ?_ ?_ ?_ ?_ ?_ good nl nl' eL eP
    · intro x hx n1 n2; exact Or.inr (Or.inr (Or.inl ⟨hx, by simp [n1, n2]⟩))
    · intro x hx n1 n2; exact Or.inr (Or.inl ⟨hx, by simp [n1, n2]⟩)
    · intro x hx n1 n2; exact Or.inr (Or.inr (Or.inr ⟨hx, by simp [n1, n2]⟩))
    · intro x hx n1 n2; exact Or.inl ⟨hx, by simp [n1, n2]⟩
    · intro x hx n1 n2 n3 _; exact Or.inr (Or.inl ⟨hx, by simp [n1, n2, n3]⟩)
    · intro x hx n1 n2; exact Or.inr (Or.inr ⟨hx, by simp [n1, n2]⟩)

end GQ
end QuadResolving

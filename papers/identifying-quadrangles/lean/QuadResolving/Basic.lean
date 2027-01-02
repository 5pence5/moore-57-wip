import Mathlib

/-!
# Generalised quadrangles: telling points apart from a short chain

Strengthens the upper bounds of Bartoli, Héger, Kiss and Takáts (Australas. J. Combin. 72, 2018).
-/

namespace QuadResolving

/-- A generalised quadrangle, as an incidence structure. -/
structure GQ (P L : Type*) where
  Inc : P → L → Prop
  eq_or : ∀ {p q l m}, Inc p l → Inc q l → Inc p m → Inc q m → p = q ∨ l = m
  proj : ∀ {p l}, ¬ Inc p l → ∃! x : P × L, Inc p x.2 ∧ Inc x.1 x.2 ∧ Inc x.1 l

variable {P L : Type*}

namespace GQ

/-- Two points on a common line. -/
def Col (G : GQ P L) (x y : P) : Prop := ∃ l, G.Inc x l ∧ G.Inc y l

/-- Points and lines exchanged. -/
def dual (G : GQ P L) : GQ L P where
  Inc l p := G.Inc p l
  eq_or h1 h2 h3 h4 := (G.eq_or h1 h3 h2 h4).symm
  proj {l p} h := by
    obtain ⟨⟨q, m⟩, ⟨h1, h2, h3⟩, u⟩ := G.proj h
    refine ⟨(m, q), ⟨h3, h2, h1⟩, ?_⟩
    rintro ⟨m', q'⟩ ⟨k1, k2, k3⟩
    have := u (q', m') ⟨k3, k2, k1⟩
    simp only [Prod.mk.injEq] at this ⊢
    exact ⟨this.2, this.1⟩

variable (G : GQ P L)

lemma Col.symm {G : GQ P L} {x y : P} (h : G.Col x y) : G.Col y x :=
  let ⟨l, a, b⟩ := h; ⟨l, b, a⟩

/-- The point of `l` collinear with an outside point is unique. -/
lemma foot {T u v : P} {l : L} (hT : ¬ G.Inc T l) (hu : G.Inc u l) (hv : G.Inc v l)
    (h1 : G.Col T u) (h2 : G.Col T v) : u = v := by
  obtain ⟨m, a, b⟩ := h1
  obtain ⟨n, c, d⟩ := h2
  have := (G.proj hT).unique (y₁ := (u, m)) (y₂ := (v, n)) ⟨a, b, hu⟩ ⟨c, d, hv⟩
  exact congrArg Prod.fst this

lemma exists_foot {T : P} {l : L} (hT : ¬ G.Inc T l) : ∃ u, G.Inc u l ∧ G.Col T u := by
  obtain ⟨⟨u, m⟩, ⟨a, b, c⟩, -⟩ := G.proj hT
  exact ⟨u, c, m, a, b⟩

/-- What is used about a regular point `O`: if two points `T, T'` and `O` share two
noncollinear neighbours, every common neighbour of `T, T'` is a neighbour of `O`. -/
def Span (O : P) : Prop := ∀ T T' x y : P, T ≠ T' → ¬ G.Col O T → ¬ G.Col O T' → ¬ G.Col x y →
  G.Col x O → G.Col x T → G.Col x T' → G.Col y O → G.Col y T → G.Col y T' →
  ∀ z, G.Col z T → G.Col z T' → G.Col z O

/-- A chain `b - O - a - A - m` of lines and points. -/
structure Chain (b : L) (O : P) (a : L) (A : P) (m : L) : Prop where
  Ob : G.Inc O b
  Oa : G.Inc O a
  Aa : G.Inc A a
  Am : G.Inc A m
  ba : b ≠ a
  am : a ≠ m
  OA : O ≠ A

/-- **Points.** The three lines of a chain with two points removed from each, and the lines
through its two middle points with two removed from each, tell all points apart. -/
theorem points_resolved {b a m : L} {O A b1 m1 a2 : P} {o1 : L} (C : G.Chain b O a A m)
    (two : ∀ l : L, ∀ x y : P, ∃ u v, u ≠ v ∧ G.Inc u l ∧ G.Inc v l ∧ u ≠ x ∧ u ≠ y ∧ v ≠ x ∧ v ≠ y)
    (twoa : ∃ u v, u ≠ v ∧ G.Inc u a ∧ G.Inc v a ∧ (u ≠ O ∧ u ≠ A ∧ u ≠ a2) ∧
      (v ≠ O ∧ v ≠ A ∧ v ≠ a2)) (spare : a2 = O ∨ b1 = O)
    (reg : G.Span O ∨ G.Span A) (b1b : G.Inc b1 b) (m1m : G.Inc m1 m)
    (o1O : G.Inc O o1)
    {SP : Set P} {SL : Set L}
    (hb : ∀ x, G.Inc x b → x ≠ O → x ≠ b1 → x ∈ SP)
    (ha : ∀ x, G.Inc x a → x ≠ O → x ≠ A → x ≠ a2 → x ∈ SP)
    (hm : ∀ x, G.Inc x m → x ≠ A → x ≠ m1 → x ∈ SP)
    (hO : ∀ l, G.Inc O l → l ≠ a → l ≠ o1 → l ∈ SL)
    (hA : ∀ l, G.Inc A l → l ≠ a → l ≠ m → l ∈ SL)
    {T T' : P} (nT : T ∉ SP) (nT' : T' ∉ SP)
    (eP : ∀ x ∈ SP, G.Col T x ↔ G.Col T' x) (eL : ∀ l ∈ SL, G.Inc T l ↔ G.Inc T' l) :
    T = T' := by
  obtain ⟨Ob, Oa, Aa, Am, ba, am, OA⟩ := C
  have Om : ¬ G.Inc O m := fun h => (G.eq_or h Am Oa Aa).elim OA (fun h => am h.symm)
  have Ab : ¬ G.Inc A b := fun h => (G.eq_or h Ob Aa Oa).elim (fun h => OA h.symm) ba
  have AO : G.Col A O := ⟨a, Aa, Oa⟩
  -- a line with two listed points is recognised
  have on' : ∀ l u v, u ≠ v → G.Inc u l → G.Inc v l → u ∈ SP → v ∈ SP →
      (G.Inc T l ↔ G.Inc T' l) := by
    intro l u v uv ul vl hu hv
    replace hu := eP u hu
    replace hv := eP v hv
    constructor
    · intro t; by_contra n
      exact uv (G.foot n ul vl (hu.1 ⟨l, t, ul⟩) (hv.1 ⟨l, t, vl⟩))
    · intro t; by_contra n
      exact uv (G.foot n ul vl (hu.2 ⟨l, t, ul⟩) (hv.2 ⟨l, t, vl⟩))
  have on : ∀ l x y, (∀ z, G.Inc z l → z ≠ x → z ≠ y → z ∈ SP) → (G.Inc T l ↔ G.Inc T' l) := by
    intro l x y h
    obtain ⟨u, v, uv, ul, vl, ux, uy, vx, vy⟩ := two l x y
    exact on' l u v uv ul vl (h u ul ux uy) (h v vl vx vy)
  have onb := on b O b1 hb
  have ona : G.Inc T a ↔ G.Inc T' a := by
    obtain ⟨u, v, uv, ul, vl, ⟨h1, h2, h3⟩, h4, h5, h6⟩ := twoa
    exact on' a u v uv ul vl (ha u ul h1 h2 h3) (ha v vl h4 h5 h6)
  have onm := on m A m1 hm
  have exb : ∀ t, t ∉ SP → G.Inc t b → t = O ∨ t = b1 := by
    intro t n h; by_contra c; push Not at c; exact n (hb t h c.1 c.2)
  have exa : ∀ t, t ∉ SP → G.Inc t a → t = O ∨ t = A ∨ t = a2 := by
    intro t n h; by_contra c; push Not at c; exact n (ha t h c.1 c.2.1 c.2.2)
  have isO : ∀ t, G.Inc t a → G.Inc t b → t = O := fun t h h' =>
    (G.eq_or h Oa h' Ob).elim id (fun e => absurd e.symm ba)
  have isA : ∀ t, G.Inc t a → G.Inc t m → t = A := fun t h h' =>
    (G.eq_or h Aa h' Am).elim id (fun e => absurd e am)
  have exm : ∀ t, t ∉ SP → G.Inc t m → t = A ∨ t = m1 := by
    intro t n h; by_contra c; push Not at c; exact n (hm t h c.1 c.2)
  by_cases Ta : G.Inc T a
  · have Ta' := ona.1 Ta
    by_cases h : G.Inc T b
    · rw [isO T Ta h, isO T' Ta' (onb.1 h)]
    by_cases k : G.Inc T m
    · rw [isA T Ta k, isA T' Ta' (onm.1 k)]
    have h' : ¬ G.Inc T' b := fun c => h (onb.2 c)
    have k' : ¬ G.Inc T' m := fun c => k (onm.2 c)
    rcases exa T nT Ta with e | e | e
    · exact absurd (e ▸ Ob) h
    · exact absurd (e ▸ Am) k
    rcases exa T' nT' Ta' with e' | e' | e'
    · exact absurd (e' ▸ Ob) h'
    · exact absurd (e' ▸ Am) k'
    exact e.trans e'.symm
  have Ta' : ¬ G.Inc T' a := fun h => Ta (ona.2 h)
  by_cases Tb : G.Inc T b
  · rcases exb T nT Tb with rfl | rfl
    · exact absurd Oa Ta
    · rcases exb T' nT' (onb.1 Tb) with rfl | rfl
      · exact absurd Oa Ta'
      · rfl
  have Tb' : ¬ G.Inc T' b := fun h => Tb (onb.2 h)
  by_cases Tm : G.Inc T m
  · rcases exm T nT Tm with rfl | rfl
    · exact absurd Aa Ta
    · rcases exm T' nT' (onm.1 Tm) with rfl | rfl
      · exact absurd Aa Ta'
      · rfl
  have Tm' : ¬ G.Inc T' m := fun h => Tm (onm.2 h)
  -- feet on the three lines
  have feet : ∀ l r s, (∀ z, G.Inc z l → z ≠ r → z ≠ s → z ∈ SP) → ¬ G.Inc T l → ¬ G.Inc T' l →
      ∀ x x', G.Inc x l → G.Inc x' l → G.Col T x → G.Col T' x' →
      x = x' ∨ ((x = r ∨ x = s) ∧ (x' = r ∨ x' = s)) := by
    intro l r s h n n' x x' xl xl' c c'
    by_cases hx : x ∈ SP
    · exact Or.inl (G.foot n' xl xl' ((eP x hx).1 c) c')
    by_cases hx' : x' ∈ SP
    · exact Or.inl (G.foot n xl xl' c ((eP x' hx').2 c'))
    right
    constructor
    · by_contra k; push Not at k; exact hx (h x xl k.1 k.2)
    · by_contra k; push Not at k; exact hx' (h x' xl' k.1 k.2)
  obtain ⟨x, xb, cx⟩ := G.exists_foot Tb
  obtain ⟨x', xb', cx'⟩ := G.exists_foot Tb'
  obtain ⟨y, ya, cy⟩ := G.exists_foot Ta
  obtain ⟨y', ya', cy'⟩ := G.exists_foot Ta'
  obtain ⟨z, zm, cz⟩ := G.exists_foot Tm
  obtain ⟨z', zm', cz'⟩ := G.exists_foot Tm'
  have fx := feet b O b1 hb Tb Tb' x x' xb xb' cx cx'
  have fy : y = y' ∨ ((y = O ∨ y = A ∨ y = a2) ∧ (y' = O ∨ y' = A ∨ y' = a2)) := by
    by_cases hx : y ∈ SP
    · exact Or.inl (G.foot Ta' ya ya' ((eP y hx).1 cy) cy')
    by_cases hx' : y' ∈ SP
    · exact Or.inl (G.foot Ta ya ya' cy ((eP y' hx').2 cy'))
    exact Or.inr ⟨exa y hx ya, exa y' hx' ya'⟩
  have fz := feet m A m1 hm Tm Tm' z z' zm zm' cz cz'
  have notboth : ∀ t, ¬ G.Inc t a → G.Col t O → G.Col t A → False :=
    fun t n h1 h2 => OA (G.foot n Oa Aa h1 h2)
  -- two points on one line with the same foot elsewhere are equal
  have same : ∀ l k w, G.Inc T l → G.Inc T' l → ¬ G.Inc w l → G.Inc w k → G.Col T w →
      G.Col T' w → T = T' := fun l k w h h' n _ c c' => G.foot n h h' c.symm c'.symm
  -- x determined when neither point sees O
  have xeq : ¬ G.Col T O → ¬ G.Col T' O → x = x' := by
    intro n n'
    rcases fx with h | ⟨h | h, h' | h'⟩
    · exact h
    · exact h.trans h'.symm
    · exact absurd (h ▸ cx) n
    · exact absurd (h' ▸ cx') n'
    · exact h.trans h'.symm
  have zeq : ¬ G.Col T A → ¬ G.Col T' A → z = z' := by
    intro n n'
    rcases fz with h | ⟨h | h, h' | h'⟩
    · exact h
    · exact h.trans h'.symm
    · exact absurd (h ▸ cz) n
    · exact absurd (h' ▸ cz') n'
    · exact h.trans h'.symm
  -- seeing A
  have viaA : ∀ {t : P}, ¬ G.Inc t a → ¬ G.Inc t m → G.Col t A →
      ∃ l, G.Inc t l ∧ G.Inc A l ∧ l ∈ SL := by
    rintro t n1 n2 ⟨l, h1, h2⟩
    exact ⟨l, h1, h2, hA l h2 (fun e => n1 (e ▸ h1)) (fun e => n2 (e ▸ h1))⟩
  have finA : ∀ l, G.Inc T l → G.Inc T' l → G.Inc A l → T = T' := by
    intro l h h' k
    have cA : G.Col T A := ⟨l, h, k⟩
    have cA' : G.Col T' A := ⟨l, h', k⟩
    have nO := fun c => notboth T Ta c cA
    have nO' := fun c => notboth T' Ta' c cA'
    have e := xeq nO nO'
    subst e
    refine same l b x h h' (fun xl => ?_) xb cx cx'
    have : x = O := G.foot Ab xb Ob ⟨l, k, xl⟩ AO
    exact nO (this ▸ cx)
  by_cases cA : G.Col T A
  · obtain ⟨l, h, k, s⟩ := viaA Ta Tm cA
    exact finA l h ((eL l s).1 h) k
  by_cases cA' : G.Col T' A
  · obtain ⟨l, h, k, s⟩ := viaA Ta' Tm' cA'
    exact finA l ((eL l s).2 h) h k
  have ez := zeq cA cA'
  subst ez
  have finO : ∀ l, G.Inc T l → G.Inc T' l → G.Inc O l → T = T' := by
    intro l h h' k
    refine same l m z h h' (fun zl => ?_) zm cz cz'
    have : z = A := G.foot Om zm Am ⟨l, k, zl⟩ AO.symm
    exact cA (this ▸ cz)
  have yA : y ≠ A := fun e => cA (e ▸ cy)
  have yA' : y' ≠ A := fun e => cA' (e ▸ cy')
  have ey : y = y' := by
    rcases fy with h | ⟨h | h | h, h' | h' | h'⟩
    · exact h
    · exact h.trans h'.symm
    · exact absurd h' yA'
    · rcases spare with e | e
      · exact h.trans (e.symm.trans h'.symm)
      · have xO : x = O := G.foot Tb xb Ob cx (h ▸ cy)
        have x'O : x' = O := by
          rcases fx with k | ⟨-, k | k⟩
          · exact k.symm.trans xO
          · exact k
          · exact k.trans e
        exact h.trans (G.foot Ta' ya' Oa cy' (x'O ▸ cx')).symm
    · exact absurd h yA
    · exact absurd h yA
    · exact absurd h yA
    · rcases spare with e | e
      · exact h.trans (e.trans h'.symm)
      · have x'O : x' = O := G.foot Tb' xb' Ob cx' (h' ▸ cy')
        have xO : x = O := by
          rcases fx with k | ⟨k | k, -⟩
          · exact k.trans x'O
          · exact k
          · exact k.trans e
        exact (G.foot Ta ya Oa cy (xO ▸ cx)).trans h'.symm
    · exact absurd h' yA'
    · exact h.trans h'.symm
  subst ey
  by_cases cO : G.Col T O
  · have yO : y = O := G.foot Ta ya Oa cy cO
    subst yO
    obtain ⟨l, h, k⟩ := cO
    obtain ⟨l', h', k'⟩ := cy'
    by_cases s : l ∈ SL
    · exact finO l h ((eL l s).1 h) k
    by_cases s' : l' ∈ SL
    · exact finO l' ((eL l' s').2 h') h' k'
    have q : l = o1 := by
      by_contra c; exact s (hO l k (fun e => Ta (e ▸ h)) c)
    have q' : l' = o1 := by
      by_contra c; exact s' (hO l' k' (fun e => Ta' (e ▸ h')) c)
    subst q; subst q'
    exact finO _ h h' k
  have yO : y ≠ O := fun e => cO (e ▸ cy)
  have cO' : ¬ G.Col T' O := fun c => yO (G.foot Ta' ya Oa cy' c)
  have ex := xeq cO cO'
  subst ex
  by_contra ne
  have xO : x ≠ O := fun e => cO (e ▸ cx)
  have zA : z ≠ A := fun e => cA (e ▸ cz)
  have yb : ¬ G.Inc y b := fun h => (G.eq_or h Ob ya Oa).elim yO ba
  have ym : ¬ G.Inc y m := fun h => (G.eq_or h Am ya Aa).elim yA (fun e => am e.symm)
  rcases reg with R | R
  · have := R T T' x y ne (fun c => cO c.symm) (fun c => cO' c.symm)
      (fun c => xO (G.foot yb xb Ob c.symm ⟨a, ya, Oa⟩))
      ⟨b, xb, Ob⟩ cx.symm cx'.symm ⟨a, ya, Oa⟩ cy.symm cy'.symm z cz.symm cz'.symm
    exact zA (G.foot Om zm Am this.symm AO.symm)
  · have := R T T' y z ne (fun c => cA c.symm) (fun c => cA' c.symm)
      (fun c => zA (G.foot ym zm Am c ⟨a, ya, Aa⟩))
      ⟨a, ya, Aa⟩ cy.symm cy'.symm ⟨m, zm, Am⟩ cz.symm cz'.symm x cx.symm cx'.symm
    exact xO (G.foot Ab xb Ob this.symm AO)

/-- At most two points see `U`, `T` and `T'`; stated through three lines on `U`. -/
def Anti (U : P) : Prop := ∀ T T' x y z : P, T ≠ T' → ¬ G.Col U T → ¬ G.Col U T' →
  ¬ G.Col x y → ¬ G.Col x z → ¬ G.Col y z → G.Col x U → G.Col x T → G.Col x T' →
  G.Col y U → G.Col y T → G.Col y T' → G.Col z U → G.Col z T → G.Col z T' → False

/-- **Points, second kind.** Three lines on `U`, a fourth line `r` meeting the second one
in `W`, and the other lines on `U` except one. -/
theorem points_resolved' {p1 p2 p3 r g w1 : L} {U W o1 x1 r1 : P}
    (U1 : G.Inc U p1) (U2 : G.Inc U p2) (U3 : G.Inc U p3) (h12 : p1 ≠ p2) (h13 : p1 ≠ p3)
    (h23 : p2 ≠ p3) (W2 : G.Inc W p2) (Wr : G.Inc W r) (UW : U ≠ W) (r2 : r ≠ p2)
    (two : ∀ l : L, ∀ x y : P, ∃ u v, u ≠ v ∧ G.Inc u l ∧ G.Inc v l ∧ u ≠ x ∧ u ≠ y ∧ v ≠ x ∧ v ≠ y)
    (anti : G.Anti U) {SP : Set P} {SL : Set L}
    (s1 : ∀ x, G.Inc x p1 → x ≠ U → x ≠ o1 → x ∈ SP)
    (s2 : ∀ x, G.Inc x p2 → x ≠ U → x ≠ W → x ∈ SP)
    (s3 : ∀ x, G.Inc x p3 → x ≠ U → x ≠ x1 → x ∈ SP)
    (sr : ∀ x, G.Inc x r → x ≠ W → x ≠ r1 → x ∈ SP)
    (sU : ∀ l, G.Inc U l → l ≠ p1 → l ≠ p2 → l ≠ p3 → l ≠ g → l ∈ SL)
    (sW : ∀ l, G.Inc W l → l ≠ p2 → l ≠ w1 → l ∈ SL)
    (good : ∀ t, G.Inc t w1 → G.Col t o1 → G.Col t x1 → G.Col t U)
    {T T' : P} (nT : T ∉ SP) (nT' : T' ∉ SP)
    (eP : ∀ x ∈ SP, G.Col T x ↔ G.Col T' x) (eL : ∀ l ∈ SL, G.Inc T l ↔ G.Inc T' l) :
    T = T' := by
  have on : ∀ l x y, (∀ z, G.Inc z l → z ≠ x → z ≠ y → z ∈ SP) → (G.Inc T l ↔ G.Inc T' l) := by
    intro l x y h
    obtain ⟨u, v, uv, ul, vl, ux, uy, vx, vy⟩ := two l x y
    have hu := eP u (h u ul ux uy)
    have hv := eP v (h v vl vx vy)
    constructor
    · intro t; by_contra n
      exact uv (G.foot n ul vl (hu.1 ⟨l, t, ul⟩) (hv.1 ⟨l, t, vl⟩))
    · intro t; by_contra n
      exact uv (G.foot n ul vl (hu.2 ⟨l, t, ul⟩) (hv.2 ⟨l, t, vl⟩))
  have on1 := on _ _ _ s1
  have on2 := on _ _ _ s2
  have on3 := on _ _ _ s3
  have onr := on _ _ _ sr
  have meet : ∀ {l k : L}, G.Inc U l → G.Inc U k → l ≠ k → ∀ t, G.Inc t l → G.Inc t k → t = U :=
    fun h h' n t k k' => (G.eq_or k h k' h').elim id (fun e => absurd e n)
  have ex : ∀ {l : L} {x y : P}, (∀ z, G.Inc z l → z ≠ x → z ≠ y → z ∈ SP) → ∀ t, t ∉ SP →
      G.Inc t l → t = x ∨ t = y := by
    intro l x y s t n h; by_contra c; push Not at c; exact n (s t h c.1 c.2)
  have Ur : ¬ G.Inc U r := fun h => (G.eq_or h Wr U2 W2).elim UW r2
  by_cases T1 : G.Inc T p1
  · by_cases T2 : G.Inc T p2
    · rw [meet U1 U2 h12 T T1 T2, meet U1 U2 h12 T' (on1.1 T1) (on2.1 T2)]
    have T2' : ¬ G.Inc T' p2 := fun h => T2 (on2.2 h)
    rcases ex s1 T nT T1 with e | e
    · exact absurd (e ▸ U2) T2
    rcases ex s1 T' nT' (on1.1 T1) with e' | e'
    · exact absurd (e' ▸ U2) T2'
    exact e.trans e'.symm
  have T1' : ¬ G.Inc T' p1 := fun h => T1 (on1.2 h)
  by_cases T2 : G.Inc T p2
  · rcases ex s2 T nT T2 with e | e
    · exact absurd (e ▸ U1) T1
    rcases ex s2 T' nT' (on2.1 T2) with e' | e'
    · exact absurd (e' ▸ U1) T1'
    exact e.trans e'.symm
  have T2' : ¬ G.Inc T' p2 := fun h => T2 (on2.2 h)
  by_cases T3 : G.Inc T p3
  · rcases ex s3 T nT T3 with e | e
    · exact absurd (e ▸ U1) T1
    rcases ex s3 T' nT' (on3.1 T3) with e' | e'
    · exact absurd (e' ▸ U1) T1'
    exact e.trans e'.symm
  have T3' : ¬ G.Inc T' p3 := fun h => T3 (on3.2 h)
  by_cases Tr : G.Inc T r
  · rcases ex sr T nT Tr with e | e
    · exact absurd (e ▸ W2) T2
    rcases ex sr T' nT' (onr.1 Tr) with e' | e'
    · exact absurd (e' ▸ W2) T2'
    exact e.trans e'.symm
  have Tr' : ¬ G.Inc T' r := fun h => Tr (onr.2 h)
  have feet : ∀ {l r s}, (∀ z, G.Inc z l → z ≠ r → z ≠ s → z ∈ SP) → ¬ G.Inc T l → ¬ G.Inc T' l →
      ∀ {x x'}, G.Inc x l → G.Inc x' l → G.Col T x → G.Col T' x' →
      x = x' ∨ ((x = r ∨ x = s) ∧ (x' = r ∨ x' = s)) := by
    intro l r s h n n' x x' xl xl' c c'
    by_cases hx : x ∈ SP
    · exact Or.inl (G.foot n' xl xl' ((eP x hx).1 c) c')
    by_cases hx' : x' ∈ SP
    · exact Or.inl (G.foot n xl xl' c ((eP x' hx').2 c'))
    exact Or.inr ⟨ex h x hx xl, ex h x' hx' xl'⟩
  have nW : ∀ {t}, ¬ G.Inc t p2 → G.Col t U → ¬ G.Col t W :=
    fun n c c' => UW (G.foot n U2 W2 c c')
  -- both on one line through `U`
  have fin : ∀ l, G.Inc T l → G.Inc T' l → G.Inc U l → T = T' := by
    intro l h h' k
    obtain ⟨z, zr, cz⟩ := G.exists_foot Tr
    obtain ⟨z', zr', cz'⟩ := G.exists_foot Tr'
    have a := nW T2 ⟨l, h, k⟩
    have a' := nW T2' ⟨l, h', k⟩
    have e : z = z' := by
      rcases feet sr Tr Tr' zr zr' cz cz' with e | ⟨e | e, e' | e'⟩
      · exact e
      · exact absurd (e ▸ cz) a
      · exact absurd (e ▸ cz) a
      · exact absurd (e' ▸ cz') a'
      · exact e.trans e'.symm
    subst e
    by_cases zl : G.Inc z l
    · -- then `z` sees `U` and `W`, so lies on the second line
      exfalso
      have z2 : G.Inc z p2 := by
        by_contra n; exact nW n ⟨l, zl, k⟩ ⟨r, zr, Wr⟩
      rcases G.eq_or z2 W2 zr Wr with e | e
      · exact a (e ▸ cz)
      · exact r2 e.symm
    · exact G.foot zl h h' cz.symm cz'.symm
  -- one point sees `U`, the other does not
  have mixed : ∀ t t' : P, t ∉ SP → t' ∉ SP → (∀ x ∈ SP, G.Col t x ↔ G.Col t' x) →
      (∀ l ∈ SL, G.Inc t l ↔ G.Inc t' l) → ¬ G.Inc t p1 → ¬ G.Inc t p2 → ¬ G.Inc t p3 →
      ¬ G.Inc t' p1 → ¬ G.Inc t' p2 → ¬ G.Inc t' p3 → G.Col t U → G.Col t' U := by
    intro t t' _ _ hP hL n1 n2 n3 n1' n2' n3' c
    by_contra c'
    have key : ∀ {l : L} {y : P}, (∀ z, G.Inc z l → z ≠ U → z ≠ y → z ∈ SP) → G.Inc U l →
        ¬ G.Inc t l → ¬ G.Inc t' l → G.Col t' y := by
      intro l y s u n n'
      obtain ⟨x, xl, cx⟩ := G.exists_foot n'
      have xU : x ≠ U := fun e => c' (e ▸ cx)
      have hx : x ∉ SP := fun h => xU (G.foot n xl u ((hP x h).2 cx) c)
      rcases ex s x hx xl with e | e
      · exact absurd e xU
      · exact e ▸ cx
    have k1 := key s1 U1 n1 n1'
    have k2 := key s2 U2 n2 n2'
    have k3 := key s3 U3 n3 n3'
    obtain ⟨l, a, b⟩ := k2
    by_cases hl : l ∈ SL
    · exact nW n2 c ⟨l, (hL l hl).2 a, b⟩
    have lw : l = w1 := by
      by_contra e; exact hl (sW l b (fun e => n2' (e ▸ a)) e)
    exact c' (good t' (lw ▸ a) k1 k3)
  by_cases c : G.Col T U
  · obtain ⟨l, h, k⟩ := c
    obtain ⟨l', h', k'⟩ := mixed T T' nT nT' eP eL T1 T2 T3 T1' T2' T3' ⟨l, h, k⟩
    by_cases s : l ∈ SL
    · exact fin l h ((eL l s).1 h) k
    by_cases s' : l' ∈ SL
    · exact fin l' ((eL l' s').2 h') h' k'
    have q : l = g := by
      by_contra e
      exact s (sU l k (fun e => T1 (e ▸ h)) (fun e => T2 (e ▸ h)) (fun e => T3 (e ▸ h)) e)
    have q' : l' = g := by
      by_contra e
      exact s' (sU l' k' (fun e => T1' (e ▸ h')) (fun e => T2' (e ▸ h')) (fun e => T3' (e ▸ h')) e)
    subst q; subst q'
    exact fin _ h h' k
  have c' : ¬ G.Col T' U := fun k =>
    c (mixed T' T nT' nT (fun x h => (eP x h).symm) (fun l h => (eL l h).symm)
      T1' T2' T3' T1 T2 T3 k)
  by_contra ne
  have third : ∀ {l : L} {y : P}, (∀ z, G.Inc z l → z ≠ U → z ≠ y → z ∈ SP) → G.Inc U l →
      ¬ G.Inc T l → ¬ G.Inc T' l → ∃ x, G.Inc x l ∧ x ≠ U ∧ G.Col x T ∧ G.Col x T' := by
    intro l y s u n n'
    obtain ⟨x, xl, cx⟩ := G.exists_foot n
    obtain ⟨x', xl', cx'⟩ := G.exists_foot n'
    have a : x ≠ U := fun e => c (e ▸ cx)
    have a' : x' ≠ U := fun e => c' (e ▸ cx')
    have e : x = x' := by
      rcases feet s n n' xl xl' cx cx' with e | ⟨e | e, e' | e'⟩
      · exact e
      · exact absurd e a
      · exact absurd e a
      · exact absurd e' a'
      · exact e.trans e'.symm
    exact ⟨x, xl, a, cx.symm, e ▸ cx'.symm⟩
  obtain ⟨x, xl, xU, a1, a2⟩ := third s1 U1 T1 T1'
  obtain ⟨y, yl, yU, b1, b2⟩ := third s2 U2 T2 T2'
  obtain ⟨z, zl, zU, d1, d2⟩ := third s3 U3 T3 T3'
  have nc : ∀ {l k : L}, G.Inc U l → G.Inc U k → l ≠ k → ∀ {x y}, G.Inc x l → G.Inc y k →
      x ≠ U → y ≠ U → ¬ G.Col x y := by
    intro l k h h' n x y hx hy x0 y0 e
    exact y0 (G.foot (fun q => x0 (meet h h' n x hx q)) hy h' e ⟨l, hx, h⟩)
  exact anti T T' x y z ne (fun k => c k.symm) (fun k => c' k.symm)
    (nc U1 U2 h12 xl yl xU yU) (nc U1 U3 h13 xl zl xU zU) (nc U2 U3 h23 yl zl yU zU)
    ⟨p1, xl, U1⟩ a1 a2 ⟨p2, yl, U2⟩ b1 b2 ⟨p3, zl, U3⟩ d1 d2

end GQ
end QuadResolving

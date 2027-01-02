import Spread

/-!
# The field: `G` is a vector space over a field of `q` elements
-/

open Finset Pointwise

namespace NearProjective

universe u

variable {G : Type u} [AddCommGroup G] [Fintype G] [DecidableEq G] {X : Type*} [DecidableEq X]
variable {A : X → Finset G} {q : ℕ}

/-- `b'` is the image of `b` under the map that should send `a` to `a'` -/
def Phi (A : X → Finset G) (q : ℕ) (x : X) (a a' b b' : G) : Prop :=
  ∃ l y s, Ln A q l ∧ x ∈ l ∧ y ∈ l ∧ s ∈ l ∧ x ≠ y ∧ x ≠ s ∧ s ≠ y ∧ b ∈ A y ∧ b ≠ 0 ∧
    a + b ∈ A s ∧ b' ∈ A y ∧ a' + b' ∈ A s

omit [Fintype G] in
lemma ne_zero_of (P : Pts A q) {l : Finset X} (hl : Ln A q l) {x y : X} (hx : x ∈ l) (hy : y ∈ l)
    (hxy : x ≠ y) {a b : G} (ha : a ∈ A x) (hb : b ∈ A y) (h0 : a ≠ 0) : a + b ≠ 0 := fun h =>
  h0 (hl.inj P hx hy hxy ha (P.zero x) hb (P.zero y) (by rw [h, add_zero])).1

variable (H : Core A q)
include H

lemma Phi.unique {x : X} {a a' b b' b'' : G} (ha : a ∈ A x) (h0 : a ≠ 0)
    (h1 : Phi A q x a a' b b') (h2 : Phi A q x a a' b b'') : b' = b'' := by
  have P := H.pts
  obtain ⟨l, y, s, hl, xl, yl, sl, xy, xs, sy, hb, b0, hs, hb', hs'⟩ := h1
  obtain ⟨m, z, t, hm, xm, zm, tm, xz, xt, tz, hc, -, ht, hc', ht'⟩ := h2
  have := P.disj hb hc b0; subst this
  have := P.disj hs ht (ne_zero_of P hl xl yl xy ha hb h0); subst this
  refine (hl.inj P yl sl sy.symm hb' hc' ht' hs' ?_).1
  abel

lemma Phi.exists {x : X} {a a' b : G} (ha : a ∈ A x) (h0 : a ≠ 0) (ha' : a' ∈ A x)
    (hE : Ex A q x b) (hT : Tm A q b) : ∃ b', Phi A q x a a' b b' := by
  have P := H.pts
  obtain ⟨l, y, hl, xl, yl, xy, hb, b0⟩ := hE
  obtain ⟨-, y', hy, hb'⟩ := hT
  have := P.disj hb' hb b0; subst this
  obtain ⟨s, sl, hs⟩ := hl.add_mem P xl yl xy ha hb
  have xs : x ≠ s := by
    rintro rfl
    exact b0 (hl.inj P xl yl xy ha hs hb (P.zero _) (by rw [add_zero])).2
  have sy : s ≠ y' := by
    rintro rfl
    exact h0 (hl.inj P xl yl xy ha (P.zero _) hb hs (by rw [zero_add])).1
  have : a' ∈ A s + A y' := by
    rw [hl.sum_eq P sl yl sy]; exact mem_biUnion.2 ⟨x, xl, ha'⟩
  obtain ⟨c, hc, d, hd, e⟩ := mem_add.1 this
  exact ⟨-d, l, y', s, hl, xl, yl, sl, xy, xs, sy, hb, b0, hs, hy.neg H hd, by
    rw [← e, add_neg_cancel_right]; exact hc⟩

omit [Fintype G] H in
/-- membership in the union of a line -/
lemma Ln.mem_sub (P : Pts A q) {l : Finset X} (hl : Ln A q l) {s t : X} (hs : s ∈ l) (ht : t ∈ l)
    (hst : s ≠ t) {a b : G} (ha : a ∈ A s) (hb : -b ∈ A t) : ∃ r ∈ l, a - b ∈ A r := by
  rw [sub_eq_add_neg]; exact hl.add_mem P hs ht hst ha hb

lemma Phi.add {x : X} (hx : Nice A q x) {a a' b₁ b₁' b₂ b₂' : G} (ha : a ∈ A x) (h0 : a ≠ 0)
    (ha' : a' ∈ A x) (h1 : Phi A q x a a' b₁ b₁') (h2 : Phi A q x a a' b₂ b₂')
    (e1 : Eg A q b₁ b₂) (e2 : Eg A q (a + b₁) b₂) (e3 : Eg A q (a + b₂) b₁)
    (e4 : Ex A q x (a + b₁ + b₂))
    (e5 : ∀ l, Ln A q l → x ∈ l → (∃ y ∈ l, b₁ ∈ A y) → ∀ s ∈ l, b₂ ∉ A s) :
    Phi A q x a a' (b₁ + b₂) (b₁' + b₂') := by
  have P := H.pts
  obtain ⟨l₁, y₁, s₁, hl₁, x1, y1, s1, xy1, xs1, sy1, hb1, b10, hs1, hb1', hs1'⟩ := h1
  obtain ⟨l₂, y₂, s₂, hl₂, x2, y2, s2, xy2, xs2, sy2, hb2, b20, hs2, hb2', hs2'⟩ := h2
  have n5 := e5 l₁ hl₁ x1 ⟨y₁, y1, hb1⟩
  -- the line of y₁ and y₂
  obtain ⟨m, z, hm, ym, zm, yz, hz, -⟩ := e1.ex P hb1
  have := P.disj hz hb2 b20; subst this
  -- the line of s₁ and y₂
  obtain ⟨m₁, z, hm1, sm1, zm1, sz1, hz, -⟩ := e2.ex P hs1
  have := P.disj hz hb2 b20; subst this
  obtain ⟨m₂, z', hm2, sm2, zm2, sz2, hz', -⟩ := e3.ex P hs2
  have := P.disj hz' hb1 b10; subst this
  obtain ⟨n, r, hn, xn, rn, xr, hr, r0⟩ := e4
  have hm12 : m₁ ≠ m₂ := by
    rintro rfl
    have := hm1.eq P hl₁ sy1 sm1 zm2 s1 y1
    subst this
    exact n5 _ zm1 hb2
  -- r is the common point of m₁ and m₂
  have r1 : r ∈ m₁ := by
    obtain ⟨r', h, h'⟩ := hm1.add_mem P sm1 zm1 sz1 hs1 hb2
    rwa [P.disj hr h' r0]
  have r2 : r ∈ m₂ := by
    obtain ⟨r', h, h'⟩ := hm2.add_mem P sm2 zm2 sz2 hs2 hb1
    rw [add_right_comm] at h'
    rwa [P.disj hr h' r0]
  have hc : a' + b₁' + b₂' ∈ A r := by
    refine hm1.meet P hm2 hm12 r1 r2 (hm1.add_mem P sm1 zm1 sz1 hs1' hb2') ?_
    rw [add_right_comm]
    exact hm2.add_mem P sm2 zm2 sz2 hs2' hb1'
  obtain ⟨y, hym, hy⟩ := hm.add_mem P ym zm yz hb1 hb2
  have y0 := ne_zero_of P hm ym zm yz hb1 hb2 b10
  have hyn : y ∈ n := by
    obtain ⟨y', h, h'⟩ := hn.add_mem P rn xn xr.symm hr (hx.neg H ha)
    have : a + b₁ + b₂ + -a = b₁ + b₂ := by abel
    rw [this] at h'
    rwa [P.disj hy h' y0]
  have xm : x ∉ m := by
    intro h
    have := hm.eq P hl₁ xy1 h ym x1 y1
    subst this
    exact n5 _ zm hb2
  have hnm : n ≠ m := by rintro rfl; exact xm xn
  have xy : x ≠ y := by rintro rfl; exact xm hym
  have ry : r ≠ y := by
    rintro rfl
    rw [add_assoc] at hr
    exact h0 (hn.inj P xn rn xr ha (P.zero x) hy hr (by rw [zero_add])).1
  refine ⟨n, y, r, hn, xn, hyn, rn, xy, xr, ry, hy, y0, by rwa [← add_assoc], ?_, by
    rwa [← add_assoc]⟩
  refine hn.meet P hm hnm hyn hym ?_ (hm.add_mem P ym zm yz hb1' hb2')
  obtain ⟨y', h, h'⟩ := hn.add_mem P rn xn xr.symm hc (hx.neg H ha')
  have : a' + b₁' + b₂' + -a' = b₁' + b₂' := by abel
  rw [this] at h'
  exact ⟨y', h, h'⟩

/-- the ring of maps that respect all nice points -/
def KK : Subring (AddMonoid.End G) where
  carrier := {l | ∀ y, Nice A q y → ∀ b ∈ A y, l b ∈ A y}
  mul_mem' := fun h1 h2 y hy b hb => h1 y hy _ (h2 y hy b hb)
  one_mem' := fun _ _ _ hb => hb
  add_mem' := fun h1 h2 y hy b hb => hy.add H (h1 y hy b hb) (h2 y hy b hb)
  zero_mem' := fun y _ _ _ => H.pts.zero y
  neg_mem' := fun h1 y hy b hb => hy.neg H (h1 y hy b hb)

open Classical in
/-- two elements that are generic over `y`: helper for intersections -/
lemma two_lines {y : X} (hy : Nice A q y) {b : G} (B : Finset G)
    (hB : 4 * #B ≤ Fintype.card G) (h : ∀ h ∉ B, Ex A q y h →
      ∀ l, Ln A q l → y ∈ l → (∃ z ∈ l, h ∈ A z) → ∃ s ∈ l, b ∈ A s) : b ∈ A y := by
  have P := H.pts
  have hp := pos H
  have h1 := hy.few H
  obtain ⟨h₁, hh⟩ := pick_out H (B ∪ ({h | ¬ Ex A q y h} : Finset G)) (by
    have := card_union_le B ({h | ¬ Ex A q y h} : Finset G); omega)
  simp only [mem_union, mem_filter, mem_univ, true_and, not_or, not_not] at hh
  obtain ⟨b1, E1⟩ := hh
  have E1' := E1
  obtain ⟨l, z, hl, yl, zl, yz, hz, -⟩ := E1
  have hU : 10000 * #(l.biUnion A) ≤ Fintype.card G := by
    rw [hl.card_union P, ← pow_two]; exact H.big
  obtain ⟨h₂, hh⟩ := pick_out H (B ∪ ({h | ¬ Ex A q y h} : Finset G) ∪ l.biUnion A) (by
    have := card_union_le B ({h | ¬ Ex A q y h} : Finset G)
    have := card_union_le (B ∪ ({h | ¬ Ex A q y h} : Finset G)) (l.biUnion A); omega)
  simp only [mem_union, mem_filter, mem_univ, true_and, not_or, not_not] at hh
  obtain ⟨⟨b2, E2⟩, b3⟩ := hh
  have E2' := E2
  obtain ⟨m, w, hm, ym, wm, yw, hw, -⟩ := E2
  have hlm : l ≠ m := by rintro rfl; exact b3 (mem_biUnion.2 ⟨w, wm, hw⟩)
  exact hl.meet P hm hlm yl ym (h h₁ b1 E1' l hl yl ⟨z, zl, hz⟩)
    (h h₂ b2 E2' m hm ym ⟨w, wm, hw⟩)

lemma exists_hom {x : X} (hx : Nice A q x) {a a' : G} (ha : a ∈ A x) (h0 : a ≠ 0)
    (ha' : a' ∈ A x) : ∃ l ∈ KK H, l a = a' := by
  classical
  have P := H.pts
  set n := Fintype.card G with hn
  have hp : 0 < n := pos H
  let F : G → G := fun b => if h : ∃ b', Phi A q x a a' b b' then h.choose else 0
  have hF : ∀ {b b'}, Phi A q x a a' b b' → F b = b' := fun {b b'} h => by
    have hex : ∃ b', Phi A q x a a' b b' := ⟨b', h⟩
    have : F b = hex.choose := dif_pos hex
    rw [this]; exact Phi.unique H ha h0 hex.choose_spec h
  have hF' : ∀ {b}, Ex A q x b → Tm A q b → Phi A q x a a' b (F b) := fun {b} h1 h2 => by
    obtain ⟨b', h⟩ := Phi.exists H ha h0 ha' h1 h2
    rw [hF h]; exact h
  let NT : Finset G := {h | ¬ Tm A q h}
  let NE : Finset G := {h | ¬ Ex A q x h}
  have cT : 1000 * #NT ≤ n := few_not_Tm H
  have cE : 1000 * #NE ≤ n := hx.few H
  let N2 : Finset (G × G) := {p | ¬ Eg A q p.1 p.2}
  have c2 : 1000000 * #N2 ≤ n ^ 2 := by
    have h1 := H.pairs
    have h2 : 1 ≤ q ^ 2 := Nat.one_le_pow _ _ (by have := P.two; omega)
    have h3 : 1000000 * #N2 ≤ 1000000 * q ^ 2 * #N2 := Nat.mul_le_mul_right _ (by omega)
    exact h3.trans h1
  -- exceptional second elements
  let W : G → Finset G := fun b₁ => {b₂ | ∃ l, Ln A q l ∧ x ∈ l ∧ (∃ y ∈ l, b₁ ∈ A y) ∧
    ∃ s ∈ l, b₂ ∈ A s}
  have cW : ∀ b₁, Ex A q x b₁ → 10000 * #(W b₁) ≤ n := by
    rintro b₁ ⟨l, y, hl, xl, yl, xy, hy, h1⟩
    have : W b₁ ⊆ l.biUnion A := by
      intro b₂ hb
      obtain ⟨m, hm, xm, ⟨z, zm, hz⟩, s, sm, hs⟩ := (mem_filter.1 hb).2
      have := P.disj hz hy h1; subst this
      rw [hl.eq P hm xy xl yl xm zm]
      exact mem_biUnion.2 ⟨s, sm, hs⟩
    have h2 := card_le_card this
    rw [hl.card_union P, ← pow_two] at h2
    have := H.big
    rw [← hn] at this; nlinarith
  have hadd : ∀ b₁ b₂, b₁ ∉ NT → b₁ ∉ NE → b₂ ∉ NT → b₂ ∉ NE → (b₁, b₂) ∉ N2 →
      (a + b₁, b₂) ∉ N2 → (a + b₂, b₁) ∉ N2 → a + b₁ + b₂ ∉ NE → b₂ ∉ W b₁ →
      F (b₁ + b₂) = F b₁ + F b₂ := by
    intro b₁ b₂ u1 u2 u3 u4 u5 u6 u7 u8 u9
    simp only [NT, NE, N2, W, mem_filter, mem_univ, true_and, not_not] at u1 u2 u3 u4 u5 u6 u7 u8 u9
    exact hF (Phi.add H hx ha h0 ha' (hF' u2 u1) (hF' u4 u3) u5 u6 u7 u8
      fun l hl xl hy s sl hs => u9 ⟨l, hl, xl, hy, s, sl, hs⟩)
  have hcount : 100 * #{p : G × G | F (p.1 + p.2) ≠ F p.1 + F p.2} ≤ n ^ 2 := by
    let U : Finset (G × G) := ((NT ∪ NE) ×ˢ univ) ∪ (univ ×ˢ (NT ∪ NE)) ∪ N2 ∪
      ({p | (a + p.1, p.2) ∈ N2} : Finset _) ∪ ({p | (a + p.2, p.1) ∈ N2} : Finset _) ∪
      ({p | a + p.1 + p.2 ∈ NE} : Finset _) ∪ ({p | p.1 ∉ NE ∧ p.2 ∈ W p.1} : Finset _)
    have hs : ({p : G × G | F (p.1 + p.2) ≠ F p.1 + F p.2} : Finset _) ⊆ U := by
      rintro ⟨b₁, b₂⟩ hp
      by_contra hc
      simp only [U, mem_union, mem_product, mem_univ, and_true, true_and, not_or,
        mem_filter, not_and] at hc
      obtain ⟨⟨⟨⟨⟨⟨⟨u1, u2⟩, u3, u4⟩, u5⟩, u6⟩, u7⟩, u8⟩, u9⟩ := hc
      exact (mem_filter.1 hp).2 (hadd b₁ b₂ u1 u2 u3 u4 u5 u6 u7 u8 (u9 u2))
    have v1 : #((NT ∪ NE) ×ˢ (univ : Finset G)) ≤ (#NT + #NE) * n := by
      rw [card_product, card_univ]; exact Nat.mul_le_mul_right _ (card_union_le _ _)
    have v2 : #((univ : Finset G) ×ˢ (NT ∪ NE)) ≤ (#NT + #NE) * n := by
      rw [card_product, card_univ, mul_comm]; exact Nat.mul_le_mul_right _ (card_union_le _ _)
    have v3 : #({p | (a + p.1, p.2) ∈ N2} : Finset (G × G)) ≤ #N2 :=
      card_le_card_of_injOn (fun p => (a + p.1, p.2)) (fun p hp => by simpa using hp)
        (fun p _ r _ hh => by simpa [Prod.ext_iff] using hh)
    have v4 : #({p | (a + p.2, p.1) ∈ N2} : Finset (G × G)) ≤ #N2 :=
      card_le_card_of_injOn (fun p => (a + p.2, p.1)) (fun p hp => by simpa using hp)
        (fun p _ r _ hh => by
          simp only [Prod.mk.injEq, add_right_inj] at hh
          exact Prod.ext hh.2 hh.1)
    have v5 : #({p | a + p.1 + p.2 ∈ NE} : Finset (G × G)) ≤ n * #NE := by
      rw [hn, ← card_univ, ← card_product]
      exact card_le_card_of_injOn (fun p => (p.1, a + p.1 + p.2)) (fun p hp => by simpa using hp)
        (fun p _ r _ hh => by
          simp only [Prod.mk.injEq] at hh
          have h1 := hh.1
          have h2 := hh.2
          rw [h1] at h2
          exact Prod.ext h1 (add_left_cancel h2))
    have v6 : 10000 * #({p | p.1 ∉ NE ∧ p.2 ∈ W p.1} : Finset (G × G)) ≤ n * n := by
      have h1 : #({p | p.1 ∉ NE ∧ p.2 ∈ W p.1} : Finset (G × G)) ≤
          ∑ b₁ ∈ NEᶜ, #(W b₁) := by
        rw [← card_sigma]
        exact card_le_card_of_injOn (fun p => ⟨p.1, p.2⟩) (fun p hp => by simpa using hp)
          (fun p _ r _ hh => by simpa [Prod.ext_iff] using hh)
      have h2 : ∑ b₁ ∈ NEᶜ, 10000 * #(W b₁) ≤ ∑ b₁ ∈ NEᶜ, n := sum_le_sum fun b hb => cW b (by
        have := mem_compl.1 hb
        simpa [NE] using this)
      rw [← mul_sum, sum_const, smul_eq_mul] at h2
      have h3 : #NEᶜ ≤ n := card_le_univ _
      nlinarith
    have v7 := card_le_card hs
    have v8 : #U ≤ _ := (card_union_le _ _).trans (add_le_add_left ((card_union_le _ _).trans
      (add_le_add_left ((card_union_le _ _).trans (add_le_add_left ((card_union_le _ _).trans
      (add_le_add_left ((card_union_le _ _).trans (add_le_add_left (card_union_le _ _) _)) _)) _))
        _)) _)
    nlinarith
  obtain ⟨l, hl⟩ : ∃ l : AddMonoid.End G, 10 * #{b | l b ≠ F b} ≤ n := hom99 F hcount
  let NL : Finset G := {b | l b ≠ F b}
  have cL : 10 * #NL ≤ n := hl
  have sh : ∀ (b : G) (B : Finset G), #({h | b + h ∈ B} : Finset G) = #B := fun b B => by
    rw [card_shift b (fun h => h ∈ B)]; congr 1; ext; simp
  refine ⟨l, ?_, ?_⟩
  · intro y hy b hb
    by_cases b0 : b = 0
    · rw [b0, map_zero]; exact P.zero y
    let B : Finset G := NL ∪ ({h | b + h ∈ NL} : Finset G) ∪ NT ∪ NE ∪
      ({h | b + h ∈ NT} : Finset G) ∪ ({h | b + h ∈ NE} : Finset G)
    have hB : #B ≤ #NL + #NL + #NT + #NE + #NT + #NE := by
      refine (card_union_le _ _).trans ?_
      rw [sh]; refine Nat.add_le_add_right ((card_union_le _ _).trans ?_) _
      rw [sh]; refine Nat.add_le_add_right ((card_union_le _ _).trans ?_) _
      refine Nat.add_le_add_right ((card_union_le _ _).trans ?_) _
      refine Nat.add_le_add_right ((card_union_le _ _).trans ?_) _
      rw [sh]
    refine two_lines H hy B (by omega) ?_
    intro h hh hE m hm ym hz
    obtain ⟨z, zm, hz⟩ := hz
    simp only [B, mem_union, not_or, mem_filter, mem_univ, true_and] at hh
    obtain ⟨⟨⟨⟨⟨u1, u2⟩, u3⟩, u4⟩, u5⟩, u6⟩ := hh
    simp only [NL, NT, NE, mem_filter, mem_univ, true_and, not_not] at u1 u2 u3 u4 u5 u6
    have h00 : h ≠ 0 := u3.1
    have yz : y ≠ z := by
      rintro rfl
      obtain ⟨_, y', _, _, _, hne, h2, _⟩ := hE
      exact hne (P.disj hz h2 h00)
    obtain ⟨s, sm, hs⟩ := hm.add_mem P ym zm yz hb hz
    have sz : s ≠ z := by
      rintro rfl
      exact b0 (hm.inj P ym zm yz hb (P.zero y) hz hs (by rw [zero_add])).1
    obtain ⟨_, y₁, _, _, _, _, _, _, _, _, w1, _, _, w2, _⟩ := hF' u4 u3
    have := P.disj w1 hz h00; subst this
    obtain ⟨_, y₂, _, _, _, _, _, _, _, _, w3, w30, _, w4, _⟩ := hF' u6 u5
    have := P.disj w3 hs w30; subst this
    obtain ⟨-, t, ht, ht'⟩ := u3
    have := P.disj ht' hz h00; subst this
    have e : l b = F (b + h) + -(F h) := by rw [← u1, ← u2, map_add]; abel
    rw [e]
    exact hm.add_mem P sm zm sz w4 (ht.neg H w2)
  · -- the value at `a`
    let B : Finset G := NL ∪ ({h | a + h ∈ NL} : Finset G) ∪ NT ∪ NE ∪
      ({h | a + h ∈ NT} : Finset G) ∪ ({h | a + h ∈ NE} : Finset G)
    have hB : #B ≤ #NL + #NL + #NT + #NE + #NT + #NE := by
      refine (card_union_le _ _).trans ?_
      rw [sh]; refine Nat.add_le_add_right ((card_union_le _ _).trans ?_) _
      rw [sh]; refine Nat.add_le_add_right ((card_union_le _ _).trans ?_) _
      refine Nat.add_le_add_right ((card_union_le _ _).trans ?_) _
      refine Nat.add_le_add_right ((card_union_le _ _).trans ?_) _
      rw [sh]
    have key : ∀ h ∉ B, ∃ s, a + h ∈ A s ∧ a + h ≠ 0 ∧ l a - a' ∈ A s := by
      intro h hh
      simp only [B, mem_union, not_or, mem_filter, mem_univ, true_and] at hh
      obtain ⟨⟨⟨⟨⟨u1, u2⟩, u3⟩, u4⟩, u5⟩, u6⟩ := hh
      simp only [NL, NT, NE, mem_filter, mem_univ, true_and, not_not] at u1 u2 u3 u4 u5 u6
      obtain ⟨_, y₁, s, _, _, _, _, _, _, _, _, _, w1, _, w2⟩ := hF' u4 u3
      obtain ⟨_, y₂, _, _, _, _, _, _, _, _, w3, w30, _, w4, _⟩ := hF' u6 u5
      have := P.disj w3 w1 w30; subst this
      obtain ⟨a0, t, ht, ht'⟩ := u5
      have := P.disj ht' w1 a0; subst this
      refine ⟨t, w1, a0, ?_⟩
      have e : l a - a' = F (a + h) - (a' + F h) := by rw [← u1, ← u2, map_add]; abel
      rw [e]; exact ht.sub H w4 w2
    obtain ⟨h₁, hh1⟩ := pick_out H B (by omega)
    obtain ⟨s, k1, k2, k3⟩ := key h₁ hh1
    have cA : 1000 * #({h | a + h ∈ A s} : Finset G) ≤ n := by
      rw [sh, P.card]
      have := H.big; have := P.two
      rw [← hn] at *; nlinarith
    obtain ⟨h₂, hh2⟩ := pick_out H (B ∪ ({h | a + h ∈ A s} : Finset G)) (by
      have := card_union_le B ({h | a + h ∈ A s} : Finset G); omega)
    simp only [mem_union, not_or, mem_filter, mem_univ, true_and] at hh2
    obtain ⟨t, k4, k5, k6⟩ := key h₂ hh2.1
    by_contra hne
    have := P.disj k3 k6 (fun h => hne (sub_eq_zero.1 h))
    subst this
    exact hh2.2 k4

lemma KK_inj {l : AddMonoid.End G} (hl : l ∈ KK H) {y : X} (hy : Nice A q y) {a : G}
    (ha : a ∈ A y) (h0 : a ≠ 0) (hla : l a = 0) : l = 0 := by
  classical
  have P := H.pts
  have hp := pos H
  have cT := few_not_Tm H
  have cE := hy.few H
  have cT' := card_shift a (fun h => ¬ Tm A q h)
  let B : Finset G := ({h | ¬ Tm A q h} : Finset G) ∪ ({h | ¬ Ex A q y h} : Finset G) ∪
    ({h | ¬ Tm A q (a + h)} : Finset G)
  have hB : 4 * #B ≤ Fintype.card G := by
    have h1 := card_union_le (({h | ¬ Tm A q h} : Finset G) ∪ ({h | ¬ Ex A q y h} : Finset G))
      ({h | ¬ Tm A q (a + h)} : Finset G)
    have h2 := card_union_le ({h | ¬ Tm A q h} : Finset G) ({h | ¬ Ex A q y h} : Finset G)
    change 4 * #(_ ∪ _) ≤ _
    omega
  have key : ∀ h ∉ B, l h = 0 := by
    intro h hh
    simp only [B, mem_union, not_or, mem_filter, mem_univ, true_and, not_not] at hh
    obtain ⟨⟨⟨-, z', hz', hzz'⟩, m, z, hm, ym, zm, yz, hz, h00⟩, a0, s, hs, has⟩ := hh
    have := P.disj hzz' hz h00; subst this
    have e : l (a + h) = l h := by rw [map_add, hla, zero_add]
    by_contra hne
    have := P.disj (show l h ∈ A s from e ▸ hl s hs _ has) (hl z' hz' _ hz) hne
    subst this
    exact h0 (hm.inj P ym zm yz ha (P.zero y) hz has (by rw [zero_add])).1
  -- every element is a difference of two elements outside B
  ext g
  have hs := card_shift g (fun h => h ∈ B)
  obtain ⟨h₁, hh⟩ := pick_out H (B ∪ ({h | g + h ∈ B} : Finset G)) (by
    have := card_union_le B ({h | g + h ∈ B} : Finset G)
    have e : #({h | h ∈ B} : Finset G) = #B := by congr 1; ext; simp
    omega)
  simp only [mem_union, not_or, mem_filter, mem_univ, true_and] at hh
  have h1 := key _ hh.1
  have h2 := key _ hh.2
  rw [map_add, h1, add_zero] at h2
  exact h2

/-- **The field.** `G` is a vector space over a field of `q` elements, and the nice points are
subspaces of dimension one. -/
theorem exists_field : ∃ (K : Type u) (_ : Field K) (_ : Fintype K) (_ : Module K G),
    Fintype.card K = q ∧ ∀ y, Nice A q y → ∀ (k : K), ∀ b ∈ A y, k • b ∈ A y := by
  classical
  have P := H.pts
  obtain ⟨x, hx⟩ := exists_nice H
  obtain ⟨a, ha, h0⟩ := exists_ne P x
  have : Finite (AddMonoid.End G) := Finite.of_injective (fun l : AddMonoid.End G => (l : G → G))
    DFunLike.coe_injective
  let K := KK H
  have : Finite K := inferInstance
  have : Nontrivial K := ⟨0, 1, fun h => h0 (by
    have := congrArg (fun l : K => (l : AddMonoid.End G) a) h
    exact this.symm)⟩
  have : NoZeroDivisors K := ⟨by
    intro l l' h
    by_cases h' : l' = 0
    · exact Or.inr h'
    left
    have h1 : (l' : AddMonoid.End G) a ≠ 0 := fun h2 =>
      h' (Subtype.ext (KK_inj H l'.2 hx ha h0 h2))
    refine Subtype.ext (KK_inj H l.2 hx (l'.2 x hx a ha) h1 ?_)
    exact congrArg (fun l : K => (l : AddMonoid.End G) a) h⟩
  have : IsDomain K := NoZeroDivisors.to_isDomain K
  let _ : Fintype K := Fintype.ofFinite K
  let _ : DivisionRing K := Fintype.divisionRingOfIsDomain K
  let fK : Field K := littleWedderburn K
  have hcard : Fintype.card K = q := by
    rw [← P.card x, ← Fintype.card_coe]
    refine Fintype.card_of_bijective (f := fun l : K => (⟨(l : AddMonoid.End G) a, l.2 x hx a ha⟩ :
      {g // g ∈ A x})) ⟨?_, ?_⟩
    · intro l l' h
      have h1 : ((l : AddMonoid.End G) - l') a = 0 := by
        have := congrArg Subtype.val h
        exact sub_eq_zero.2 this
      exact Subtype.ext (sub_eq_zero.1 (KK_inj H (sub_mem l.2 l'.2) hx ha h0 h1))
    · rintro ⟨a', ha'⟩
      obtain ⟨l, hl, e⟩ := exists_hom H hx ha h0 ha'
      exact ⟨⟨l, hl⟩, Subtype.ext e⟩
  let mK : @Module K G (fK.toDivisionRing.toRing.toSemiring) _ :=
    { smul := fun l g => (l : AddMonoid.End G) g
      one_smul := fun _ => rfl
      mul_smul := fun _ _ _ => rfl
      smul_zero := fun l => map_zero (l : AddMonoid.End G)
      smul_add := fun l => map_add (l : AddMonoid.End G)
      add_smul := fun _ _ _ => rfl
      zero_smul := fun g => show ((0 : K) : AddMonoid.End G) g = 0 from rfl }
  exact ⟨K, fK, inferInstance, mK, hcard, fun y hy k b hb => k.2 y hy b hb⟩

/-- **The size of the group is a power of `q`.** -/
theorem card_eq_pow : ∃ n, Fintype.card G = q ^ n := by
  obtain ⟨K, _, _, _, h, -⟩ := exists_field H
  exact ⟨_, by rw [← h]; exact Module.card_eq_pow_finrank⟩

end NearProjective

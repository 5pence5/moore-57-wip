import Planes.Field
import Planes.Small

/-!
# Seven planar graphs recognise the planes in which Desargues' theorem holds
-/

open Configuration Function
open scoped Classical

namespace Planes
universe u

/-- The incidence graph: a point and a line are joined if the point lies on the line. -/
def inc (P L : Type*) [Membership P L] : SimpleGraph (P ⊕ L) where
  Adj x y := match x, y with
    | .inl p, .inr l => p ∈ l
    | .inr l, .inl p => p ∈ l
    | _, _ => False
  symm := ⟨by rintro (p | l) (q | k) h <;> exact h⟩
  loopless := ⟨by rintro (p | l) h <;> exact h⟩

/-- The graph of a pattern. -/
def patG (E : Pattern) : SimpleGraph (Fin 16 ⊕ Fin 16) where
  Adj x y := match x, y with
    | .inl i, .inr j => ((i : ℕ), (j : ℕ)) ∈ E
    | .inr j, .inl i => ((i : ℕ), (j : ℕ)) ∈ E
    | _, _ => False
  symm := ⟨by rintro (p | l) (q | k) h <;> exact h⟩
  loopless := ⟨by rintro (p | l) h <;> exact h⟩

/-- The chamfered cube as a graph. -/
abbrev cubeG : SimpleGraph (Fin 16 ⊕ Fin 16) := patG cube

section
variable {P L : Type u} [Membership P L] [ProjectivePlane P L] [Fintype P] [Fintype L]

theorem cn_inl (p q : P) : cn (inc P L) (.inl p) (.inl q) = 1 + ProjectivePlane.order P L * if p = q then 1 else 0 := by
  rw [← lines_two (L := L) p q, cn, Fintype.sum_sum_type]
  have h1 : ∀ r : P, adj (inc P L) (.inl p) (.inl r) = 0 := fun r => ite_eq_right id
  simp only [h1, zero_mul, Finset.sum_const_zero, zero_add]
  refine Finset.sum_congr rfl fun l _ => ?_
  have h2 : (inc P L).Adj (.inl p) (.inr l) ↔ p ∈ l := Iff.rfl
  have h3 : (inc P L).Adj (.inr l) (.inl q) ↔ q ∈ l := Iff.rfl
  by_cases h4 : p ∈ l <;> by_cases h5 : q ∈ l <;> simp [adj, h2, h3, h4, h5]

theorem cn_inr (l k : L) : cn (inc P L) (.inr l) (.inr k) = 1 + ProjectivePlane.order P L * if l = k then 1 else 0 := by
  have h := lines_two (P := Dual L) (L := Dual P) l k
  rw [ProjectivePlane.Dual.order] at h
  refine Eq.trans ?_ h
  rw [cn, Fintype.sum_sum_type]
  have h1 : ∀ r : L, adj (inc P L) (.inr l) (.inr r) = 0 := fun r => ite_eq_right id
  simp only [h1, zero_mul, Finset.sum_const_zero, add_zero]
  refine Finset.sum_congr rfl fun p _ => ?_
  have h2 : (inc P L).Adj (.inr l) (.inl p) ↔ p ∈ l := Iff.rfl
  have h3 : (inc P L).Adj (.inl p) (.inr k) ↔ p ∈ k := Iff.rfl
  have h6 : ((show Dual L from l) ∈ (show Dual P from p)) ↔ p ∈ l := Iff.rfl
  have h7 : ((show Dual L from k) ∈ (show Dual P from p)) ↔ p ∈ k := Iff.rfl
  by_cases h4 : p ∈ l <;> by_cases h5 : p ∈ k
  · exact Eq.trans (by simp [adj, h2, h3, h4, h5]) (ite_eq_left ⟨h6.2 h4, h7.2 h5⟩).symm
  · exact Eq.trans (by simp [adj, h2, h3, h4, h5]) (ite_eq_right fun h => h5 (h7.1 h.2)).symm
  · exact Eq.trans (by simp [adj, h2, h3, h4, h5]) (ite_eq_right fun h => h4 (h6.1 h.1)).symm
  · exact Eq.trans (by simp [adj, h2, h3, h4, h5]) (ite_eq_right fun h => h4 (h6.1 h.1)).symm

omit [ProjectivePlane P L] in
theorem cn_mixed (p : P) (l : L) : cn (inc P L) (.inl p) (.inr l) = 0 := by
  refine not_not.1 (mt cn_ne_zero.1 ?_)
  rintro ⟨q | k, h1, h2⟩
  exacts [h1, h2]

omit [ProjectivePlane P L] in
theorem cn_mixed' (p : P) (l : L) : cn (inc P L) (.inr l) (.inl p) = 0 := by rw [cn_symm, cn_mixed]

/-- The incidence graph of a plane satisfies the conditions. -/
theorem planeLike_inc : PlaneLike (inc P L) (ProjectivePlane.order P L) where
  deg x := by
    rw [← cn_self]
    rcases x with p | l
    · rw [cn_inl]; simp; ring
    · rw [cn_inr]; simp; ring
  one x y hxy := by
    rcases x with p | l <;> rcases y with q | k
    · rw [cn_inl, ite_eq_right fun h => hxy (congrArg _ h)]; ring
    · rw [cn_mixed]; ring
    · rw [cn_mixed']; ring
    · rw [cn_inr, ite_eq_right fun h => hxy (congrArg _ h)]; ring
  tri x y := by
    rcases x with p | l <;> rcases y with q | k
    · rw [show adj (inc P L) (.inl p) (.inl q) = 0 from ite_eq_right id, zero_mul]
    · rw [cn_mixed', mul_zero]
    · rw [cn_mixed, mul_zero]
    · rw [show adj (inc P L) (.inr l) (.inr k) = 0 from ite_eq_right id, zero_mul]
  trans x y z := by
    rcases x with p | l <;> rcases y with q | k <;> rcases z with r | m <;>
      simp only [cn_mixed, cn_mixed', cn_inl, cn_inr, mul_zero, zero_mul, Sum.inl.injEq, Sum.inr.injEq] <;>
      split_ifs <;> ring
end

/-! ### From the conditions to a plane -/

section
variable {V : Type u} [Fintype V] {X : SimpleGraph V} {n : ℕ}

/-- Two vertices are on the same side if they have a common neighbour. -/
def Same (X : SimpleGraph V) (x y : V) : Prop := cn X x y ≠ 0

variable (h : PlaneLike X n)
include h

theorem same_refl (x : V) : Same X x x := by
  unfold Same; rw [cn_self, h.deg]; positivity

omit h in
theorem same_symm {x y : V} (hxy : Same X x y) : Same X y x := by
  unfold Same; rwa [cn_symm]

theorem same_trans {x y z : V} (h1 : Same X x y) (h2 : Same X y z) : Same X x z := by
  have h3 := (mul_eq_zero.1 (h.trans x y z)).resolve_left (mul_ne_zero h1 h2)
  unfold Same
  rw [cn_symm]
  intro h4
  rw [h4] at h3
  split_ifs at h3 <;> omega

theorem cn_eq (x y : V) : cn X x y = (if Same X x y then 1 else 0) + if x = y then (n : ℤ) else 0 := by
  by_cases hxy : x = y
  · subst hxy; rw [ite_eq_left (same_refl h x), cn_self, h.deg]; simp; ring
  · rw [ite_eq_right hxy]
    by_cases hs : Same X x y
    · rw [ite_eq_left hs]
      have := (mul_eq_zero.1 (h.one x y hxy)).resolve_left hs
      omega
    · rw [ite_eq_right hs, not_not.1 hs]; rfl

/-- The number of vertices on one side. -/
theorem card_same (x : V) : (∑ y, if Same X x y then (1 : ℤ) else 0) = n ^ 2 + n + 1 := by
  have h1 : ∑ y, cn X x y = (n + 1) * (n + 1) := by
    unfold cn; rw [Finset.sum_comm]; simp only [← Finset.mul_sum]
    have : ∀ w, ∑ z, adj X w z = n + 1 := h.deg
    simp only [this, ← Finset.sum_mul]
  simp only [cn_eq h, Finset.sum_add_distrib, Finset.sum_ite_eq, Finset.mem_univ, ite_true] at h1
  linear_combination h1

theorem not_same_of_adj {x y : V} (hxy : X.Adj x y) : ¬ Same X x y := by
  have := (mul_eq_zero.1 (h.tri x y)).resolve_left (by simp [adj, hxy])
  exact fun hs => same_symm hs this

theorem eq_of_two {p q l k : V} (hpq : p ≠ q) (hlk : l ≠ k) (h1 : X.Adj p l) (h2 : X.Adj q l) (h3 : X.Adj p k)
    (h4 : X.Adj q k) : False := by
  have h5 := h.le_one hpq
  have h6 : (2 : ℤ) ≤ cn X p q := by
    unfold cn
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ l),
      ← Finset.add_sum_erase _ _ (Finset.mem_erase.2 ⟨hlk.symm, Finset.mem_univ k⟩)]
    have : 0 ≤ ∑ z ∈ (Finset.univ.erase l).erase k, adj X p z * adj X z q :=
      Finset.sum_nonneg fun _ _ => mul_nonneg (adj_nonneg _ _) (adj_nonneg _ _)
    simp only [adj, h1, h3, h2.symm, h4.symm, ite_true] at this ⊢
    omega
  omega

variable (hV : (Fintype.card V : ℤ) = 2 * (n ^ 2 + n + 1))
include hV

/-- There are two sides. -/
theorem same_of_not {x y z : V} (h1 : ¬ Same X x y) (h2 : ¬ Same X x z) : Same X y z := by
  by_contra h3
  have hle : (∑ w, if Same X x w then (1 : ℤ) else 0) + (∑ w, if Same X y w then (1 : ℤ) else 0) +
      (∑ w, if Same X z w then (1 : ℤ) else 0) ≤ ∑ _w : V, 1 := by
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun w _ => ?_
    have a1 : Same X x w → ¬ Same X y w := fun a b => h1 (same_trans h a (same_symm b))
    have a2 : Same X x w → ¬ Same X z w := fun a b => h2 (same_trans h a (same_symm b))
    have a3 : Same X y w → ¬ Same X z w := fun a b => h3 (same_trans h a (same_symm b))
    by_cases b1 : Same X x w <;> by_cases b2 : Same X y w <;> by_cases b3 : Same X z w <;> simp_all
  rw [card_same h, card_same h, card_same h, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one, hV] at hle
  nlinarith [sq_nonneg (n : ℤ)]
end

/-- The points: one side of the graph. -/
def Pt {V : Type u} [Fintype V] (X : SimpleGraph V) (o : V) : Type u := {x : V // Same X o x}
/-- The lines: the other side of the graph. -/
def Ln {V : Type u} [Fintype V] (X : SimpleGraph V) (o : V) : Type u := {x : V // ¬ Same X o x}

section
variable {V : Type u} [Fintype V] {X : SimpleGraph V} {o : V}

noncomputable instance : Fintype (Pt X o) := inferInstanceAs (Fintype {x : V // Same X o x})
noncomputable instance : Fintype (Ln X o) := inferInstanceAs (Fintype {x : V // ¬ Same X o x})
instance : Membership (Pt X o) (Ln X o) := ⟨fun l p => X.Adj p.1 l.1⟩

theorem mem_pt {p : Pt X o} {l : Ln X o} : p ∈ l ↔ X.Adj p.1 l.1 := Iff.rfl

variable {n : ℕ} (h : PlaneLike X n) (hV : (Fintype.card V : ℤ) = 2 * (n ^ 2 + n + 1))
include h

theorem exists_ln {p q : Pt X o} : ∃ l : Ln X o, p ∈ l ∧ q ∈ l := by
  obtain ⟨z, h1, h2⟩ := cn_ne_zero.1 (same_trans h (same_symm p.2) q.2)
  exact ⟨⟨z, fun hz => not_same_of_adj h h1 (same_trans h (same_symm p.2) hz)⟩, h1, h2.symm⟩

include hV in
theorem exists_pt {l k : Ln X o} : ∃ p : Pt X o, p ∈ l ∧ p ∈ k := by
  obtain ⟨z, h1, h2⟩ := cn_ne_zero.1 (same_of_not h hV l.2 k.2)
  exact ⟨⟨z, by_contra fun hz => not_same_of_adj h h1 (same_of_not h hV l.2 hz)⟩, h1.symm, h2⟩

omit h in
theorem sum_pt (f : V → ℤ) : ∑ p : Pt X o, f p.1 = ∑ x, if Same X o x then f x else 0 := by
  rw [← Finset.sum_filter]
  exact (Finset.sum_subtype _ (by simp) f).symm

omit h in
theorem sum_ln (f : V → ℤ) : ∑ l : Ln X o, f l.1 = ∑ x, if Same X o x then 0 else f x := by
  have : ∀ x, (if Same X o x then 0 else f x) = if ¬ Same X o x then f x else 0 := fun x => by split_ifs <;> simp_all
  simp only [this]
  rw [← Finset.sum_filter]
  exact (Finset.sum_subtype _ (by simp) f).symm

theorem ln_through (p : Pt X o) : (∑ l : Ln X o, if p ∈ l then (1 : ℤ) else 0) = n + 1 := by
  rw [← h.deg p.1, dg]
  refine (sum_ln fun x => adj X p.1 x).trans (Finset.sum_congr rfl fun x _ => ?_)
  split_ifs with hx
  · refine (ite_eq_right fun ha => not_same_of_adj h ha (same_trans h (same_symm p.2) hx)).symm
  · rfl

include hV in
theorem pt_on (l : Ln X o) : (∑ p : Pt X o, if p ∈ l then (1 : ℤ) else 0) = n + 1 := by
  rw [← h.deg l.1, dg]
  refine Eq.trans (Finset.sum_congr rfl fun p _ => ?_) ((sum_pt fun x => adj X l.1 x).trans
    (Finset.sum_congr rfl fun x _ => ?_))
  · rw [adj_symm]; rfl
  · split_ifs with hx
    · rfl
    · exact (ite_eq_right fun ha => not_same_of_adj h ha (same_of_not h hV l.2 hx)).symm

theorem card_pt : (∑ _p : Pt X o, (1 : ℤ)) = n ^ 2 + n + 1 := by
  rw [← card_same h o]; exact sum_pt fun _ => 1

include hV in
theorem card_ln : (∑ _l : Ln X o, (1 : ℤ)) = n ^ 2 + n + 1 := by
  have h1 := sum_ln (X := X) (o := o) fun _ => 1
  have h2 := card_same h o
  have h3 : (∑ x, if Same X o x then (1 : ℤ) else 0) + (∑ x, if Same X o x then (0 : ℤ) else 1) = ∑ _x : V, 1 := by
    rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun x _ => by split_ifs <;> rfl
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one, hV] at h3
  linear_combination h1 + h3 - h2

omit h in
/-- Two points do not meet all lines. -/
theorem avoid {A B : Type*} [Fintype A] (r : B → A → Prop) (N : ℤ) (b c : B) (hb : ∀ b, (∑ a, if r b a then (1 : ℤ) else 0) = N)
    (hA : 2 * N < ∑ _a : A, 1) : ∃ a, ¬ r b a ∧ ¬ r c a := by
  by_contra hn
  push Not at hn
  have : ∑ _a : A, (1 : ℤ) ≤ (∑ a, if r b a then 1 else 0) + ∑ a, if r c a then 1 else 0 := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun a _ => ?_
    have := hn a
    by_cases h1 : r b a <;> by_cases h2 : r c a <;> simp_all
  rw [hb, hb] at this; omega

/-- **A graph that satisfies the conditions is the incidence graph of a plane.** -/
@[implicit_reducible] noncomputable def planeOf (hn : 1 < n) : ProjectivePlane (Pt X o) (Ln X o) where
  exists_point l := by
    exact (avoid (fun (k : Ln X o) (p : Pt X o) => p ∈ k) (n + 1) l l (fun k => pt_on h hV k) (by
      rw [card_pt h]; have : (2 : ℤ) ≤ n := by exact_mod_cast hn
      nlinarith)).imp fun _ hp => hp.1
  exists_line p := by
    exact (avoid (fun (q : Pt X o) (l : Ln X o) => q ∈ l) (n + 1) p p (fun q => ln_through h q) (by
      rw [card_ln h hV]; have : (2 : ℤ) ≤ n := by exact_mod_cast hn
      nlinarith)).imp fun _ hp => hp.1
  eq_or_eq {p q l k} h1 h2 h3 h4 := by
    by_contra hc
    push Not at hc
    exact eq_of_two h (fun e => hc.1 (Subtype.ext e)) (fun e => hc.2 (Subtype.ext e)) h1 h2 h3 h4
  mkPoint {l k} _ := (exists_pt h hV (l := l) (k := k)).choose
  mkPoint_ax {l k} _ := (exists_pt h hV (l := l) (k := k)).choose_spec
  mkLine {p q} _ := (exists_ln h (p := p) (q := q)).choose
  mkLine_ax {p q} _ := (exists_ln h (p := p) (q := q)).choose_spec
  exists_config := by
    have h2 : (2 : ℤ) ≤ n := by exact_mod_cast hn
    have offL := fun l k => avoid (fun (k : Ln X o) (p : Pt X o) => p ∈ k) (n + 1) l k (fun k => pt_on h hV k)
      (by rw [card_pt h]; nlinarith)
    have offP := fun p q => avoid (fun (q : Pt X o) (l : Ln X o) => q ∈ l) (n + 1) p q (fun q => ln_through h q)
      (by rw [card_ln h hV]; nlinarith)
    let p2 : Pt X o := ⟨o, same_refl h o⟩
    obtain ⟨l2, h22, -⟩ := exists_ln h (p := p2) (q := p2)
    obtain ⟨q, hq, -⟩ := offL l2 l2
    obtain ⟨l3, h23, hq3⟩ := exists_ln h (p := p2) (q := q)
    obtain ⟨p1, h12, h13⟩ := offL l2 l3
    obtain ⟨m, hm, -⟩ := offP p2 p2
    obtain ⟨p3, h32, h3m⟩ := exists_pt h hV (l := l2) (k := m)
    obtain ⟨l1, h21, h31⟩ := offP p2 p3
    refine ⟨p1, p2, p3, l1, l2, l3, h12, h13, h21, h22, h23, h31, h32, fun h33 => ?_⟩
    refine eq_of_two h (p := p2.1) (q := p3.1) (l := l2.1) (k := l3.1) (fun e => hm ?_) (fun e => hq ?_) h22 h32 h23 h33
    · rw [show p2 = p3 from Subtype.ext e]; exact h3m
    · rw [show l2 = l3 from Subtype.ext e]; exact hq3
end

/-- The graph is the incidence graph of its plane. -/
noncomputable def isoInc {V : Type u} [Fintype V] {X : SimpleGraph V} {n : ℕ} (h : PlaneLike X n)
    (hV : (Fintype.card V : ℤ) = 2 * (n ^ 2 + n + 1)) (o : V) : inc (Pt X o) (Ln X o) ≃g X where
  toEquiv := Equiv.sumCompl fun x => Same X o x
  map_rel_iff' := by
    rintro (p | l) (q | k)
    · exact ⟨fun ha => not_same_of_adj h ha (same_trans h (same_symm p.2) q.2), False.elim⟩
    · exact Iff.rfl
    · exact X.adj_comm _ _
    · exact ⟨fun ha => not_same_of_adj h ha (same_of_not h hV l.2 k.2), False.elim⟩

/-! ### Homomorphisms of the chamfered cube -/

theorem homs_iso {W V V' : Type*} (F : SimpleGraph W) {X : SimpleGraph V} {Y : SimpleGraph V'} (e : X ≃g Y) :
    homs F X = homs F Y :=
  Nat.card_congr ⟨fun f => e.toHom.comp f, fun f => e.symm.toHom.comp f, fun f => by ext; simp, fun f => by ext; simp⟩

theorem cube_side (b c : Fin 16 → Bool) (h : ∀ i j : Fin 16, ((i : ℕ), (j : ℕ)) ∈ cube → c j = !b i) :
    (∀ i, b i = b 0) ∧ ∀ j, c j = !b 0 := by
  have l4 : c 4 = !b 0 := h 0 4 (by decide)
  have l8 : c 8 = !b 0 := h 0 8 (by decide)
  have l12 : c 12 = !b 0 := h 0 12 (by decide)
  have p4 : b 4 = b 0 := by have e := h 4 4 (by decide); rw [l4] at e; simpa using e.symm
  have p5 : b 5 = b 0 := by have e := h 5 4 (by decide); rw [l4] at e; simpa using e.symm
  have p8 : b 8 = b 0 := by have e := h 8 8 (by decide); rw [l8] at e; simpa using e.symm
  have p9 : b 9 = b 0 := by have e := h 9 8 (by decide); rw [l8] at e; simpa using e.symm
  have p12 : b 12 = b 0 := by have e := h 12 12 (by decide); rw [l12] at e; simpa using e.symm
  have p13 : b 13 = b 0 := by have e := h 13 12 (by decide); rw [l12] at e; simpa using e.symm
  have l0 : c 0 = !b 0 := by rw [h 4 0 (by decide), p4]
  have l5 : c 5 = !b 0 := by rw [h 4 5 (by decide), p4]
  have l1 : c 1 = !b 0 := by rw [h 5 1 (by decide), p5]
  have l9 : c 9 = !b 0 := by rw [h 8 9 (by decide), p8]
  have l2 : c 2 = !b 0 := by rw [h 9 2 (by decide), p9]
  have l13 : c 13 = !b 0 := by rw [h 12 13 (by decide), p12]
  have p14 : b 14 = b 0 := by have e := h 14 0 (by decide); rw [l0] at e; simpa using e.symm
  have p1 : b 1 = b 0 := by have e := h 1 5 (by decide); rw [l5] at e; simpa using e.symm
  have p10 : b 10 = b 0 := by have e := h 10 1 (by decide); rw [l1] at e; simpa using e.symm
  have p2 : b 2 = b 0 := by have e := h 2 9 (by decide); rw [l9] at e; simpa using e.symm
  have p6 : b 6 = b 0 := by have e := h 6 2 (by decide); rw [l2] at e; simpa using e.symm
  have p3 : b 3 = b 0 := by have e := h 3 13 (by decide); rw [l13] at e; simpa using e.symm
  have l14 : c 14 = !b 0 := by rw [h 14 14 (by decide), p14]
  have l15 : c 15 = !b 0 := by rw [h 14 15 (by decide), p14]
  have l10 : c 10 = !b 0 := by rw [h 1 10 (by decide), p1]
  have l11 : c 11 = !b 0 := by rw [h 10 11 (by decide), p10]
  have l6 : c 6 = !b 0 := by rw [h 2 6 (by decide), p2]
  have l7 : c 7 = !b 0 := by rw [h 6 7 (by decide), p6]
  have p15 : b 15 = b 0 := by have e := h 15 14 (by decide); rw [l14] at e; simpa using e.symm
  have p11 : b 11 = b 0 := by have e := h 11 10 (by decide); rw [l10] at e; simpa using e.symm
  have p7 : b 7 = b 0 := by have e := h 7 6 (by decide); rw [l6] at e; simpa using e.symm
  have l3 : c 3 = !b 0 := by rw [h 15 3 (by decide), p15]
  constructor
  · intro i; fin_cases i
    exacts [rfl, p1, p2, p3, p4, p5, p6, p7, p8, p9, p10, p11, p12, p13, p14, p15]
  · intro j; fin_cases j
    exacts [l0, l1, l2, l3, l4, l5, l6, l7, l8, l9, l10, l11, l12, l13, l14, l15]

section
variable {P L : Type u} [Membership P L] [Fintype P] [Fintype L]

omit [Membership P L] in
theorem cnt_eq_card (Q : Asg P L → Prop) : cnt P L Q = Nat.card {s : Asg P L // Q s} := by
  rw [cnt, Finset.sum_boole, Nat.card_eq_fintype_card, Fintype.card_subtype]

/-- Every homomorphism of a connected pattern keeps the colours or swaps them. -/
theorem homs_pat {E : Pattern} (side : ∀ b c : Fin 16 → Bool, (∀ i j : Fin 16, ((i : ℕ), (j : ℕ)) ∈ E → c j = !b i) →
    (∀ i, b i = b 0) ∧ ∀ j, c j = !b 0) :
    (homs (patG E) (inc P L) : ℤ) = count P L E + count (Dual L) (Dual P) E := by
  rw [count, count, cnt_eq_card, cnt_eq_card, ← Nat.cast_add, ← Nat.card_sum, homs]
  refine congrArg _ (Nat.card_congr (Equiv.ofBijective (Sum.elim
    (fun s => (⟨Sum.elim (fun i => .inl (s.1.1 i)) (fun j => .inr (s.1.2 j)), ?_⟩ : patG E →g inc P L))
    (fun s => (⟨Sum.elim (fun i => .inr (s.1.1 i)) (fun j => .inl (s.1.2 j)), ?_⟩ : patG E →g inc P L))) ?_)).symm
  · rintro (i | j) (i' | j') hij
    · exact hij.elim
    · exact s.2 _ _ hij
    · exact s.2 _ _ hij
    · exact hij.elim
  · rintro (i | j) (i' | j') hij
    · exact hij.elim
    · exact s.2 _ _ hij
    · exact s.2 _ _ hij
    · exact hij.elim
  constructor
  · rintro (s | s) (t | t) hst
    · refine congrArg _ (Subtype.ext (Prod.ext (funext fun i => ?_) (funext fun j => ?_)))
      · exact Sum.inl.inj (DFunLike.congr_fun hst (.inl i))
      · exact Sum.inr.inj (DFunLike.congr_fun hst (.inr j))
    · exact absurd (DFunLike.congr_fun hst (.inl 0)) Sum.inl_ne_inr
    · exact absurd (DFunLike.congr_fun hst (.inl 0)) Sum.inr_ne_inl
    · refine congrArg _ (Subtype.ext (Prod.ext (funext fun i => ?_) (funext fun j => ?_)))
      · exact Sum.inr.inj (DFunLike.congr_fun hst (.inl i))
      · exact Sum.inl.inj (DFunLike.congr_fun hst (.inr j))
  · intro f
    have flip : ∀ x y, (inc P L).Adj x y → y.isLeft = !x.isLeft := by
      rintro (p | l) (q | k) h
      exacts [h.elim, rfl, rfl, h.elim]
    obtain ⟨h1, h2⟩ := side (fun i => (f (.inl i)).isLeft) (fun j => (f (.inr j)).isLeft)
      fun i j hij => flip _ _ (f.map_rel (a := .inl i) (b := .inr j) hij)
    have hadj : ∀ i j : Fin 16, ((i : ℕ), (j : ℕ)) ∈ E → (inc P L).Adj (f (.inl i)) (f (.inr j)) :=
      fun i j hij => f.map_rel (a := .inl i) (b := .inr j) hij
    rcases h0 : (f (.inl 0)).isLeft with _ | _
    · simp only [h0] at h1 h2
      have e1 : ∀ i, ∃ l, f (.inl i) = .inr l := fun i => Sum.isRight_iff.1 (by simpa using h1 i)
      have e2 : ∀ j, ∃ p, f (.inr j) = .inl p := fun j => Sum.isLeft_iff.1 (by simpa using h2 j)
      choose a ha using e1
      choose b hb using e2
      refine ⟨.inr ⟨(a, b), fun i j hij => ?_⟩, ?_⟩
      · have := hadj i j hij; rw [ha, hb] at this; exact this
      · ext x; rcases x with i | j
        exacts [(ha i).symm, (hb j).symm]
    · simp only [h0] at h1 h2
      have e1 : ∀ i, ∃ p, f (.inl i) = .inl p := fun i => Sum.isLeft_iff.1 (by simpa using h1 i)
      have e2 : ∀ j, ∃ l, f (.inr j) = .inr l := fun j => Sum.isRight_iff.1 (by simpa using h2 j)
      choose a ha using e1
      choose b hb using e2
      refine ⟨.inl ⟨(a, b), fun i j hij => ?_⟩, ?_⟩
      · have := hadj i j hij; rw [ha, hb] at this; exact this
      · ext x; rcases x with i | j
        exacts [(ha i).symm, (hb j).symm]

theorem homs_cube : (homs cubeG (inc P L) : ℤ) = count P L cube + count (Dual L) (Dual P) cube := homs_pat cube_side
end

/-- **The main formula for graphs.** For two planes of one order, the number of homomorphisms from the chamfered
cube to the incidence graph, plus twice the number of failures of Desargues' theorem, is the same. -/
theorem homs_cube_add {P L P' L' : Type u} [Membership P L] [ProjectivePlane P L] [Fintype P] [Fintype L]
    [Membership P' L'] [ProjectivePlane P' L'] [Fintype P'] [Fintype L']
    (ho : ProjectivePlane.order P L = ProjectivePlane.order P' L') :
    homs cubeG (inc P L) + 2 * failures P L = homs cubeG (inc P' L') + 2 * failures P' L' := by
  have h := cube_add_failures ho
  have h1 := homs_cube (P := P) (L := L)
  have h2 := homs_cube (P := P') (L := L')
  rw [cube_dual] at h1 h2
  zify; rw [h1, h2]; linear_combination 2 * h

/-- The seven graphs give the same numbers of homomorphisms to `X` and to `Y`: one vertex, one edge, the path on
three vertices, the cycles of lengths 3, 4 and 6, and the chamfered cube. All seven are planar. -/
structure SameCounts {V W : Type*} (X : SimpleGraph V) (Y : SimpleGraph W) : Prop where
  vertex : homs vertexG X = homs vertexG Y
  edge : homs edgeG X = homs edgeG Y
  path : homs pathG X = homs pathG Y
  c3 : homs (SimpleGraph.cycleGraph 3) X = homs (SimpleGraph.cycleGraph 3) Y
  c4 : homs (SimpleGraph.cycleGraph 4) X = homs (SimpleGraph.cycleGraph 4) Y
  c6 : homs (SimpleGraph.cycleGraph 6) X = homs (SimpleGraph.cycleGraph 6) Y
  cube : homs cubeG X = homs cubeG Y

/-- **Recognition.** A finite graph with the same seven counts as the incidence graph of a projective plane is itself
the incidence graph of a projective plane, of the same order and with the same number of failures of Desargues'
theorem. -/
theorem recognise {P L V : Type u} [Membership P L] [ProjectivePlane P L] [Fintype P] [Fintype L] [Fintype V]
    {X : SimpleGraph V} (h : SameCounts X (inc P L)) :
    ∃ (P' L' : Type u) (_ : Membership P' L') (_ : ProjectivePlane P' L') (_ : Fintype P') (_ : Fintype L'),
      Nonempty (inc P' L' ≃g X) ∧ ProjectivePlane.order P' L' = ProjectivePlane.order P L ∧
      failures P' L' = failures P L := by
  have hX : PlaneLike X (ProjectivePlane.order P L : ℤ) := planeLike_inc.transfer (Int.natCast_nonneg _)
    h.vertex h.edge h.path h.c3 h.c4 h.c6
  have hV : (Fintype.card V : ℤ) = 2 * ((ProjectivePlane.order P L : ℤ) ^ 2 + ProjectivePlane.order P L + 1) := by
    have := congrArg (Nat.cast (R := ℤ)) h.vertex
    rw [homs_vertex, homs_vertex] at this
    simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one, Fintype.card_sum, Nat.cast_add] at this
    rw [this, card_P (P := P) (L := L), card_L (P := P) (L := L)]; ring
  obtain ⟨o⟩ : Nonempty V := by
    rw [← Fintype.card_pos_iff]; zify; rw [hV]; positivity
  let _ := planeOf (o := o) hX hV (ProjectivePlane.one_lt_order P L)
  have ho : ProjectivePlane.order (Pt X o) (Ln X o) = ProjectivePlane.order P L := by
    have h1 := card_P (P := Pt X o) (L := Ln X o)
    have h2 := card_pt (o := o) hX
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one, h1] at h2
    zify; nlinarith
  refine ⟨Pt X o, Ln X o, inferInstance, inferInstance, inferInstance, inferInstance, ⟨isoInc hX hV o⟩, ho, ?_⟩
  have h1 := homs_cube_add ho
  have h2 := homs_iso cubeG (isoInc hX hV o)
  have h3 := h.cube
  omega

/-- **Seven planar graphs recognise the planes in which Desargues' theorem holds.** -/
theorem recognise_desarguesian {P L V : Type u} [Membership P L] [ProjectivePlane P L] [Fintype P] [Fintype L]
    [Fintype V] {X : SimpleGraph V} (hD : Desarguesian P L) (h : SameCounts X (inc P L)) :
    ∃ (P' L' : Type u) (_ : Membership P' L') (_ : ProjectivePlane P' L') (_ : Fintype P') (_ : Fintype L'),
      Nonempty (inc P' L' ≃g X) ∧ ProjectivePlane.order P' L' = ProjectivePlane.order P L ∧ Desarguesian P' L' := by
  obtain ⟨P', L', i1, i2, i3, i4, e, ho, hf⟩ := recognise h
  exact ⟨P', L', i1, i2, i3, i4, e, ho, failures_eq_zero.1 (hf.trans (failures_eq_zero.2 hD))⟩

/-- The case of the plane over a finite field. -/
theorem recognise_field {K V : Type u} [Field K] [DecidableEq K] [Fintype (Projectivization K (Fin 3 → K))] [Fintype V]
    {X : SimpleGraph V}
    (h : SameCounts X (inc (Projectivization K (Fin 3 → K)) (Projectivization K (Fin 3 → K)))) :
    ∃ (P' L' : Type u) (_ : Membership P' L') (_ : ProjectivePlane P' L') (_ : Fintype P') (_ : Fintype L'),
      Nonempty (inc P' L' ≃g X) ∧
      ProjectivePlane.order P' L' = ProjectivePlane.order (Projectivization K (Fin 3 → K)) (Projectivization K (Fin 3 → K)) ∧
      Desarguesian P' L' := recognise_desarguesian desarguesian_field h

end Planes

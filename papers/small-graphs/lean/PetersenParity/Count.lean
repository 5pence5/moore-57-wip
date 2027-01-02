import PetersenParity.Rotation
import PetersenParity.Colouring
/-! # `F₂` minus an edge occurs at degree 57: counting (Proposition 3.2 of the paper) -/
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
namespace PetersenParity
variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj] {k : ℕ}

theorem five_of_free {α : Type*} [Finite α] (f : Equiv.Perm α) (h : f ^ 5 = 1) (hf : ∀ x, f x ≠ x) :
    5 ∣ Nat.card α := by
  classical
  have := Fintype.ofFinite α
  have : Fact (Nat.Prime 5) := ⟨by norm_num⟩
  have h1 := Equiv.Perm.card_fixedPoints_modEq (f := (f : α → α)) (p := 5) (n := 1) (by
    rw [pow_one, Equiv.Perm.iterate_eq_pow, h]; rfl)
  have h2 : IsEmpty (Function.fixedPoints (f : α → α)) := ⟨fun x => hf _ x.2⟩
  rw [Fintype.card_eq_zero (α := Function.fixedPoints (f : α → α))] at h1
  rw [Nat.card_eq_fintype_card]
  exact (Nat.modEq_zero_iff_dvd).1 h1

namespace Moore
variable (hG : Moore G k)
include hG

/-- The round `a, x, y, a` as a permutation of the leaves of `a` that lie in even pentagons. -/
noncomputable def perm (hF : ¬ Occurs G F2_0A) (hF' : ¬ Occurs G F2_04) {r a b c d e x y u v : V}
    (H : Hubs G r a x y u v) (tw : ∀ t, W G r a b c d e t → W G r a x y u v t)
    (fro : ∀ t, W G r a x y u v t → W G r a b c d e t) : Equiv.Perm {t // W G r a b c d e t} where
  toFun t := ⟨hG.F a x y t.1, fro _ (hG.F_spec hF hF' H (tw _ t.2)).1⟩
  invFun t := ⟨hG.F a y x t.1, fro _ (by
    have H' : Hubs G r a y x v u := by
      obtain ⟨h1, h2, h3, h4, h5, nd⟩ := H
      exact ⟨h1, h3, h2, h5, h4, by simp at nd ⊢; grind⟩
    exact (hG.W_orders hF hF' H' (hG.F_spec hF hF' H' (hG.W_orders hF hF' H (tw _ t.2)).2.2.2.1).1).2.2.2.1)⟩
  left_inv t := Subtype.ext (hG.F_spec hF hF' H (tw _ t.2)).2
  right_inv t := Subtype.ext (by
    have H' : Hubs G r a y x v u := by
      obtain ⟨h1, h2, h3, h4, h5, nd⟩ := H
      exact ⟨h1, h3, h2, h5, h4, by simp at nd ⊢; grind⟩
    exact (hG.F_spec hF hF' H' (hG.W_orders hF hF' H (tw _ t.2)).2.2.2.1).2)

/-- The number of leaves of `a` in even pentagons is a multiple of five. -/
theorem five_dvd (hF : ¬ Occurs G F2_0A) (hF' : ¬ Occurs G F2_04) {r a b c d e : V}
    (H : Hubs G r a b c d e) : 5 ∣ Nat.card {t // W G r a b c d e t} := by
  classical
  have O := fun {a b c d e t : V} => hG.W_orders hF hF' (r := r) (a := a) (b := b) (c := c) (d := d) (e := e) (t := t)
  have mk : ∀ {x y u v}, [a, x, y, u, v].Nodup → G.Adj r x → G.Adj r y → G.Adj r u → G.Adj r v →
      Hubs G r a x y u v := fun h h1 h2 h3 h4 => ⟨H.ra, h1, h2, h3, h4, h⟩
  have nd := H.nd
  have H1 : Hubs G r a c d b e := mk (by simp at nd ⊢; grind) H.rc H.rd H.rb H.re
  have H2 : Hubs G r a d b c e := mk (by simp at nd ⊢; grind) H.rd H.rb H.rc H.re
  have H3 : Hubs G r a d e b c := mk (by simp at nd ⊢; grind) H.rd H.re H.rb H.rc
  have H4 : Hubs G r a b e c d := mk (by simp at nd ⊢; grind) H.rb H.re H.rc H.rd
  have H5 : Hubs G r a c e d b := mk (by simp at nd ⊢; grind) H.rc H.re H.rd H.rb
  have H6 : Hubs G r a b d e c := mk (by simp at nd ⊢; grind) H.rb H.rd H.re H.rc
  let f12 := hG.perm hF hF' H (fun _ h => h) (fun _ h => h)
  let f23 := hG.perm (b := b) (c := c) (d := d) (e := e) hF hF' H1 (fun _ h => (O H h).1) (fun _ h => (O H1 h).2.1)
  let f31 := hG.perm (b := b) (c := c) (d := d) (e := e) hF hF' H2 (fun _ h => (O H h).2.1) (fun _ h => (O H2 h).1)
  let f34 := hG.perm (b := b) (c := c) (d := d) (e := e) hF hF' H3 (fun _ h => (O H h).2.2.1) (fun _ h => (O H3 h).2.2.1)
  let f14 := hG.perm (b := b) (c := c) (d := d) (e := e) hF hF' H4 (fun _ h => (O H h).2.2.2.2.2)
    (fun _ h => (O H4 h).2.2.2.2.1)
  let f24 := hG.perm (b := b) (c := c) (d := d) (e := e) hF hF' H5 (fun _ h => (O H1 (O H h).1).2.2.2.2.2)
    (fun _ h => (O H1 (O H5 h).2.2.2.2.1).2.1)
  have r1 : f34 * f23 * f12 = 1 := Equiv.ext fun t => Subtype.ext (hG.F_rel hF hF' H t.2)
  have r2 : f14 * f31 * f23 = 1 := Equiv.ext fun t => Subtype.ext (hG.F_rel hF hF' H1 (O H t.2).1)
  have r3 : f24 * f12 * f31 = 1 := Equiv.ext fun t => Subtype.ext (hG.F_rel hF hF' H2 (O H t.2).2.1)
  have r4 : f24⁻¹ * f34 * f31⁻¹ = 1 := Equiv.ext fun t => Subtype.ext (hG.F_rel hF hF' H6 (O H t.2).2.2.2.2.1)
  have r5 : f23 * f24⁻¹ * f14 = 1 := Equiv.ext fun t => Subtype.ext (hG.F_rel hF hF' H4 (O H t.2).2.2.2.2.2)
  have r6 : f12 * f14⁻¹ * f34 = 1 := Equiv.ext fun t => Subtype.ext (hG.F_rel hF hF' H3 (O H t.2).2.2.1)
  have e34 : f34 = (f23 * f12)⁻¹ := eq_inv_of_mul_eq_one_left (by rw [← mul_assoc]; exact r1)
  have e14 : f14 = (f31 * f23)⁻¹ := eq_inv_of_mul_eq_one_left (by rw [← mul_assoc]; exact r2)
  have e24 : f24 = (f12 * f31)⁻¹ := eq_inv_of_mul_eq_one_left (by rw [← mul_assoc]; exact r3)
  rw [e24, e34, inv_inv, mul_inv_eq_one, mul_inv_eq_iff_eq_mul] at r4
  rw [e24, e14, inv_inv, mul_inv_eq_one] at r5
  rw [e14, e34, inv_inv, mul_inv_eq_one] at r6
  have h10 : f12 ^ 10 = 1 := pow_ten (a := f12) (b := f31) (c := f23) (by rw [← r6]; group)
    (by rw [← r5]; group) (by rw [r4]; group)
  have hfix : ∀ t, (f12 ^ 2) t ≠ t := fun t h => hG.F_twice hF hF' H t.2 (by
    have := congrArg Subtype.val h
    rw [sq] at this; exact this)
  exact five_of_free (f12 ^ 2) (by rw [← pow_mul]; exact h10) hfix

theorem W_cyc {r a b c d e t : V} (H : Hubs G r a b c d e) (h : W G r b c d e a t) :
    ∃ t0, G.Adj a t0 ∧ G.Adj t t0 ∧ W G r a b c d e t0 := by
  have H' : Hubs G r b a e d c := by
    obtain ⟨h1, h2, h3, h4, h5, nd⟩ := H
    exact ⟨h2, h1, h5, h4, h3, by simp at nd ⊢; grind⟩
  obtain ⟨t0, h1, h2, h3⟩ := hG.W_shift H' h.rev
  exact ⟨t0, h1, h2, h3.rev⟩

theorem card_shift {r a b c d e : V} (H : Hubs G r a b c d e) :
    Nat.card {t // W G r b c d e a t} = Nat.card {t // W G r a b c d e t} := by
  have nd := H.nd
  have ab : a ≠ b := by simp at nd; tauto
  have p1 : ∀ t : {t // W G r a b c d e t}, W G r b c d e a (hG.cn t.1 b) := fun t => by
    obtain ⟨t1, h1, h2, h3⟩ := hG.W_shift H t.2
    rwa [hG.cn_leaf H.ra H.rb ab t.2.1 t.2.2.1 h1 h2]
  have p2 : ∀ t : {t // W G r b c d e a t}, W G r a b c d e (hG.cn t.1 a) := fun t => by
    obtain ⟨t1, h1, h2, h3⟩ := hG.W_cyc H t.2
    rwa [hG.cn_leaf H.rb H.ra ab.symm t.2.1 t.2.2.1 h1 h2]
  refine (Nat.card_congr ⟨fun t => ⟨hG.cn t.1 b, p1 t⟩, fun t => ⟨hG.cn t.1 a, p2 t⟩, ?_, ?_⟩).symm
  · rintro ⟨t, ht⟩
    obtain ⟨t1, h1, h2, h3⟩ := hG.W_shift H ht
    refine Subtype.ext ?_
    simp only
    rw [hG.cn_leaf H.ra H.rb ab ht.1 ht.2.1 h1 h2, hG.cn_leaf H.rb H.ra ab.symm h3.1 h1 ht.2.1 h2.symm]
  · rintro ⟨t, ht⟩
    obtain ⟨t1, h1, h2, h3⟩ := hG.W_cyc H ht
    refine Subtype.ext ?_
    simp only
    rw [hG.cn_leaf H.rb H.ra ab.symm ht.1 ht.2.1 h1 h2, hG.cn_leaf H.ra H.rb ab h3.1 h1 ht.2.1 h2.symm]

/-- Every walk from a leaf of `a` through `b`, `c`, `d` closes through exactly one further branch. -/
theorem W_close {r a b c d t : V} (ra : G.Adj r a) (rb : G.Adj r b) (rc : G.Adj r c) (rd : G.Adj r d)
    (nd : [a, b, c, d].Nodup) (h0 : t ≠ r) (h1 : G.Adj a t) :
    ∃ e, Hubs G r a b c d e ∧ W G r a b c d e t := by
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, not_or, or_false, List.nodup_nil,
    and_true, not_false_eq_true] at nd
  obtain ⟨⟨n1, n2, n3⟩, ⟨n5, n6⟩, n8⟩ := nd
  have S : ∀ {a b}, G.Adj a b → G.Adj b a := fun h => h.symm
  have T : ∀ {x y z}, G.Adj x y → G.Adj y z → G.Adj z x → False := hG.tri
  have U : ∀ {p q w w'}, p ≠ q → G.Adj w p → G.Adj w q → G.Adj w' p → G.Adj w' q → w = w' := hG.uniq
  have ex : ∀ {p q u}, G.Adj r p → G.Adj r q → p ≠ q → u ≠ r → G.Adj p u → ∃ s, G.Adj q s ∧ G.Adj u s ∧ s ≠ r := by
    intro p q u rp rq pq ur pu
    obtain ⟨s, s1, s2⟩ := hG.ex (p := u) (q := q) (by rintro rfl; exact T rp pu rq.symm)
      (fun h => pq (U ur pu rp.symm h.symm rq.symm))
    exact ⟨s, s2.symm, s1.symm, by rintro rfl; exact T rp pu s1.symm⟩
  obtain ⟨t1, b1, x1, l1⟩ := ex ra rb n1 h0 h1
  obtain ⟨t2, c2, x2, l2⟩ := ex rb rc n5 l1 b1
  obtain ⟨t3, d3, x3, l3⟩ := ex rc rd n8 l2 c2
  have y1 : t3 ≠ t := by rintro rfl; exact T x1 x2 x3
  have y2 : ¬ G.Adj t3 t := fun h => by
    have : t3 = t1 := U (show t ≠ t2 by rintro rfl; exact n2 (U h0 h1 ra.symm c2 rc.symm)) h x3.symm x1.symm x2
    subst this; exact n6 (U l3 b1 rb.symm d3 rd.symm)
  obtain ⟨t4, z1, z2⟩ := hG.ex y1 y2
  have m1 : t4 ≠ r := by rintro rfl; exact T ra h1 z2.symm
  have m2 : ¬ G.Adj t4 r := fun h => by
    have : a = t4 := U h0 h1 ra.symm z2 h
    subst this; exact n3 (U l3 z1 ra.symm d3 rd.symm)
  obtain ⟨e, e1, e2⟩ := hG.ex m1 m2
  have k1 : a ≠ e := by rintro rfl; exact T h1 z2.symm e1.symm
  have k2 : b ≠ e := by
    rintro rfl
    have : t4 = t1 := U (show b ≠ t by rintro rfl; exact T ra h1 rb.symm) e1.symm z2 b1.symm x1.symm
    subst this; exact T x2 x3 z1.symm
  have k3 : c ≠ e := by
    rintro rfl
    have : t4 = t2 := U (show c ≠ t3 by rintro rfl; exact T rc d3.symm rd.symm) e1.symm z1 c2.symm x3
    subst this; exact T x1 x2 z2
  have k4 : d ≠ e := by rintro rfl; exact T d3 z1.symm e1.symm
  exact ⟨e, ⟨ra, rb, rc, rd, e2.symm, by simp; tauto⟩, h0, h1, t1, t2, t3, t4, b1, c2, d3, e1, x1, x2, x3,
    z1.symm, z2⟩

theorem W_uniq {r a b c d e e' t : V} (H : Hubs G r a b c d e) (H' : Hubs G r a b c d e')
    (h : W G r a b c d e t) (h' : W G r a b c d e' t) : e = e' := by
  have nd := H.nd
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, not_or, or_false, List.nodup_nil,
    and_true, not_false_eq_true] at nd
  obtain ⟨⟨n1, n2, n3, n4⟩, ⟨n5, n6, n7⟩, ⟨n8, n9⟩, n10⟩ := nd
  obtain ⟨h0, h1, t1, t2, t3, t4, b1, c2, d3, e4, x1, x2, x3, x4, x5⟩ := h
  obtain ⟨-, -, s1, s2, s3, s4, b1', c2', d3', e4', y1, y2, y3, y4, y5⟩ := h'
  have l1 := hG.leaf_shift (b := b) H.ra h1 x1
  have l2 := hG.leaf_shift (b := c) H.rb b1 x2
  have l3 := hG.leaf_shift (b := d) H.rc c2 x3
  have l4 := hG.leaf_shift (b := e) H.rd d3 x4
  have g1 : t1 = s1 := (hG.cn_leaf H.ra H.rb n1 h0 h1 b1 x1).symm.trans (hG.cn_leaf H.ra H.rb n1 h0 h1 b1' y1)
  subst g1
  have g2 : t2 = s2 := (hG.cn_leaf H.rb H.rc n5 l1 b1 c2 x2).symm.trans (hG.cn_leaf H.rb H.rc n5 l1 b1 c2' y2)
  subst g2
  have g3 : t3 = s3 := (hG.cn_leaf H.rc H.rd n8 l2 c2 d3 x3).symm.trans (hG.cn_leaf H.rc H.rd n8 l2 c2 d3' y3)
  subst g3
  have g4 : t4 = s4 := hG.uniq (show t3 ≠ t by rintro rfl; exact hG.tri x1 x2 x3) x4.symm x5 y4.symm y5
  subst g4
  exact hG.uniq l4 e4 H.re.symm e4' H'.re.symm

theorem hubs_of (r : V) (h : Fin 5 ↪ Nb G r) : Hubs G r (h 0) (h 1) (h 2) (h 3) (h 4) := by
  refine ⟨(h 0).2, (h 1).2, (h 2).2, (h 3).2, (h 4).2, ?_⟩
  have : ∀ i j : Fin 5, i ≠ j → (h i : V) ≠ h j := fun i j hij e => hij (h.injective (Subtype.ext e))
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, not_or, or_false, List.nodup_nil,
    and_true, not_false_eq_true]
  refine ⟨⟨?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩, ⟨?_, ?_⟩, ?_⟩ <;> exact this _ _ (by decide)

/-- The leaves of the first branch that lie in a pentagon with the given five branches. -/
noncomputable def m (G : SimpleGraph V) (r : V) (h : Fin 5 ↪ Nb G r) : ℕ :=
  Nat.card {t // W G r (h 0) (h 1) (h 2) (h 3) (h 4) t}

/-- Counting all pentagons of leaves. -/
theorem sum_m (r : V) : ∑ h : Fin 5 ↪ Nb G r, m G r h = k.descFactorial 4 * (k - 1) := by
  classical
  let X := {p : (Fin 5 ↪ Nb G r) × V // W G r (p.1 0) (p.1 1) (p.1 2) (p.1 3) (p.1 4) p.2}
  let Y := {p : (Fin 4 ↪ Nb G r) × V // p.2 ≠ r ∧ G.Adj (p.1 0) p.2}
  have hk : Fintype.card (Nb G r) = k := by rw [Fintype.card_subtype, hG.nbr_card]
  have cX : Fintype.card X = ∑ h : Fin 5 ↪ Nb G r, m G r h := by
    rw [Fintype.card_congr (Equiv.subtypeProdEquivSigmaSubtype
      (fun (h : Fin 5 ↪ Nb G r) t => W G r (h 0) (h 1) (h 2) (h 3) (h 4) t)), Fintype.card_sigma]
    exact Finset.sum_congr rfl fun h _ => by rw [m, Nat.card_eq_fintype_card]
  have cY : Fintype.card Y = k.descFactorial 4 * (k - 1) := by
    rw [Fintype.card_congr (Equiv.subtypeProdEquivSigmaSubtype
      (fun (h : Fin 4 ↪ Nb G r) t => t ≠ r ∧ G.Adj (h 0) t)), Fintype.card_sigma]
    have : ∀ h : Fin 4 ↪ Nb G r, Fintype.card {t // t ≠ r ∧ G.Adj (h 0) t} = k - 1 := by
      intro h
      rw [Fintype.card_subtype]
      have e : (Finset.univ.filter fun t => t ≠ r ∧ G.Adj (h 0) t) =
          (Finset.univ.filter fun t => G.Adj (h 0) t).erase r := by ext t; simp
      rw [e, Finset.card_erase_of_mem (by simpa using (h 0).2.symm), hG.nbr_card]
    simp only [this, Finset.sum_const, Finset.card_univ, Fintype.card_embedding_eq, hk, Fintype.card_fin,
      smul_eq_mul]
  rw [← cX, ← cY]
  have hW : ∀ p : X, p.1.2 ≠ r ∧ G.Adj (p.1.1 0) p.1.2 := fun p => ⟨p.2.1, p.2.2.1⟩
  refine Fintype.card_of_bijective (f := fun p : X =>
    (⟨((Fin.castSuccEmb (n := 4)).trans p.1.1, p.1.2), hW p⟩ : Y)) ⟨?_, ?_⟩
  · rintro ⟨⟨h, t⟩, w⟩ ⟨⟨h', t'⟩, w'⟩ e
    have e1 := congrArg (fun y : Y => y.1) e
    simp only [Prod.mk.injEq] at e1
    obtain ⟨e1, rfl⟩ := e1
    have g : ∀ i : Fin 4, h i.castSucc = h' i.castSucc := fun i => DFunLike.congr_fun e1 i
    have g0 : h 0 = h' 0 := g 0
    have g1 : h 1 = h' 1 := g 1
    have g2 : h 2 = h' 2 := g 2
    have g3 : h 3 = h' 3 := g 3
    have H := hG.hubs_of r h
    have H' := hG.hubs_of r h'
    simp only at w w'
    rw [← g0, ← g1, ← g2, ← g3] at w' H'
    have g4 : h 4 = h' 4 := Subtype.ext (hG.W_uniq H H' w w')
    have : h = h' := by ext i; fin_cases i <;> simp_all
    subst this; rfl
  · rintro ⟨⟨h, t⟩, h0, h1⟩
    have ne : ∀ i j : Fin 4, i ≠ j → (h i : V) ≠ h j := fun i j hij e => hij (h.injective (Subtype.ext e))
    obtain ⟨e, H, w⟩ := hG.W_close (h 0).2 (h 1).2 (h 2).2 (h 3).2 (by
      simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, not_or, or_false, List.nodup_nil,
        and_true, not_false_eq_true]
      refine ⟨⟨?_, ?_, ?_⟩, ⟨?_, ?_⟩, ?_⟩ <;> exact ne _ _ (by decide)) h0 h1
    have nd := H.nd
    let g : Fin 5 → Nb G r := ![h 0, h 1, h 2, h 3, ⟨e, H.re⟩]
    have hg : Function.Injective g := by
      have h5 : ∀ i, (g i : V) = ![(h 0 : V), h 1, h 2, h 3, e] i := by intro i; fin_cases i <;> rfl
      have h6 : Function.Injective ![(h 0 : V), h 1, h 2, h 3, e] :=
        List.nodup_ofFn.1 (by simpa [List.ofFn_succ] using nd)
      intro i j hij
      exact h6 (by rw [← h5, ← h5, hij])
    refine ⟨⟨(⟨g, hg⟩, t), w⟩, ?_⟩
    refine Subtype.ext (Prod.ext ?_ rfl)
    ext i; fin_cases i <;> rfl

/-- If no `F₂` minus an edge occurs, 25 divides the number of pentagons of leaves with a starting point
and a direction. -/
theorem twentyfive_dvd (hF : ¬ Occurs G F2_0A) (hF' : ¬ Occurs G F2_04) (r : V) :
    25 ∣ ∑ h : Fin 5 ↪ Nb G r, m G r h := by
  classical
  have h1 : ∀ h, 5 ∣ m G r h := fun h => hG.five_dvd hF hF' (hG.hubs_of r h)
  let ρ : Equiv.Perm (Fin 5 ↪ Nb G r) := ⟨fun h => (finRotate 5).toEmbedding.trans h,
    fun h => (finRotate 5).symm.toEmbedding.trans h, fun h => by ext i; simp, fun h => by ext i; simp⟩
  have h2 : ∀ h, m G r (ρ h) = m G r h := fun h => hG.card_shift (hG.hubs_of r h)
  have h3 : ρ ^ 5 = 1 := by
    ext h i; fin_cases i <;> rfl
  have h4 : ∀ h, ρ h ≠ h := fun h e => by
    have : h 1 = h 0 := DFunLike.congr_fun e 0
    exact absurd (h.injective this) (by decide)
  rw [show ∑ h, m G r h = ∑ h, id (m G r h) from rfl, Finset.sum_comp id (m G r)]
  refine Finset.dvd_sum fun b hb => ?_
  obtain ⟨h, -, rfl⟩ := Finset.mem_image.1 hb
  rw [smul_eq_mul, show 25 = 5 * 5 from rfl]
  refine Nat.mul_dvd_mul ?_ (h1 h)
  rw [← Fintype.card_subtype, ← Nat.card_eq_fintype_card]
  refine five_of_free (ρ.subtypePerm (p := fun x => m G r x = m G r h) fun x => by rw [h2]) ?_ ?_
  · rw [Equiv.Perm.subtypePerm_pow]; ext x; simp [h3]
  · rintro ⟨x, hx⟩ e
    exact h4 x (congrArg Subtype.val e)

/-- **Proposition 3.2 of the paper.** If 25 does not divide `k(k-1)²(k-2)(k-3)`, both kinds of `F₂` minus an edge
are induced subgraphs. -/
theorem occurs_F2 [Nonempty V] (hk : ¬ 25 ∣ k.descFactorial 4 * (k - 1)) :
    Occurs G F2_0A ∧ Occurs G F2_04 := by
  have a1 : Occurs G F2_0A → Occurs G F2_04 := hG.transfer (v := 0) (p := 10) (q := 7) (s := 4)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have a2 : Occurs G F2_04 → Occurs G F2_0A := hG.transfer (v := 0) (p := 4) (q := 7) (s := 10)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  by_contra h
  have h1 : ¬ Occurs G F2_0A := fun x => h ⟨x, a1 x⟩
  have h2 : ¬ Occurs G F2_04 := fun x => h ⟨a2 x, x⟩
  obtain ⟨r⟩ := ‹Nonempty V›
  exact hk (hG.sum_m r ▸ hG.twentyfive_dvd h1 h2 r)
end Moore

/-- **Forced 12-point subgraphs at degree 57.** Every graph obtained from one of the two cubic graphs of
girth five on 12 vertices by deleting an edge is an induced subgraph. There are five of them up to
isomorphism. -/
theorem forced_57 (G : SimpleGraph V) [DecidableRel G.Adj]
    (hreg : G.IsRegularOfDegree 57) (hcard : Fintype.card V = 57 ^ 2 + 1) (hgirth : 5 ≤ G.egirth) :
    (Occurs G F1_07 ∧ Occurs G F1_05 ∧ Occurs G F1_17) ∧ Occurs G F2_0A ∧ Occurs G F2_04 := by
  have hG := Moore.of_girth hreg hcard hgirth
  have : Nonempty V := Fintype.card_pos_iff.1 (by omega)
  exact ⟨hG.occurs_F1 fun hI => absurd (hG.mod_four hI (by decide) (by decide)) (by decide),
    hG.occurs_F2 (by decide)⟩
end PetersenParity

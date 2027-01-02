import One.Greedy
import Kept.Free48

/-!
# 657 vertices

Erase nine whole branches of a Moore graph of degree 57, and from each of the other 48 branches the
three neighbours of three chosen leaves of one erased branch. The other 2,593 vertices determine the graph.
-/

namespace One

open Finset Kept
open scoped Classical

universe u
variable {V : Type u} [Fintype V] {G : SimpleGraph V} {k : ℕ} {r : V} {E : Finset V}

/-- the kept part when the branches of `E` are erased -/
noncomputable def kept (G : SimpleGraph V) (r : V) (E : Finset V) : Finset V := {v | IsKept G r E v}

theorem mem_kept {v : V} : v ∈ kept G r E ↔ IsKept G r E v := by simp [kept]

/-- all neighbours of a kept neighbour of the root are kept -/
theorem parent_full (hG : Moore G k) (hE : ∀ e ∈ E, G.Adj r e) {a z : V} (ha : G.Adj r a) (haE : a ∉ E)
    (h : G.Adj a z) : z ∈ kept G r E := by
  rw [mem_kept]
  by_cases hz : z = r
  · exact .inl hz
  refine .inr ⟨fun c => hG.tri r a z ha h (hE z c), fun e he c => ?_⟩
  exact (hG.quad r z a e ha h (hE e he) c).elim (fun e => hz e.symm) fun e' => haE (e' ▸ he)

theorem out_root (hG : Moore G k) (hE : ∀ e ∈ E, G.Adj r e) : out G (kept G r E) r = E := by
  ext v
  rw [mem_out, mem_kept]
  constructor
  · rintro ⟨h1, h2⟩
    by_contra c
    exact h2 (.inr ⟨c, fun e he h => hG.tri r e v (hE e he) h h1⟩)
  · intro h
    exact ⟨hE v h, fun c => c.elim (fun e => G.loopless.irrefl r (e ▸ hE v h)) fun c => c.1 h⟩

/-- The public theorem on 48 kept branches, in the language of this folder. -/
theorem rebuilds_kept (hG : Moore G 57) (hE : ∀ e ∈ E, G.Adj r e) (h9 : #E ≤ 9) :
    Rebuilds G 57 (kept G r E) := by
  intro W _ H hH f h
  have hr : r ∈ kept G r E := mem_kept.2 (.inl rfl)
  set E' := out H ((kept G r E).image f) (f r) with hE'
  have hc : #E' = #E := by rw [hE', h.card_out hG hH hr, out_root hG hE]
  have tk : ∀ v ∈ kept G r E, IsKept H (f r) E' (f v) := by
    intro v hv
    by_cases e : v = r
    · exact .inl (by rw [e])
    refine .inr ⟨fun c => (mem_out.1 c).2 (mem_image_of_mem f hv), fun y hy c => ?_⟩
    obtain ⟨x, hx, hx'⟩ := h.share' hG hH hr hv (Ne.symm e) (mem_out.1 hy).2 (mem_out.1 hy).1 c.symm
    rw [out_root hG hE] at hx
    exact (mem_kept.1 hv).elim e fun c => c.2 x hx hx'.symm
  have sur : ∀ w, IsKept H (f r) E' w → ∃ v ∈ kept G r E, f v = w := by
    intro w hw
    by_contra n
    have nw : w ∉ (kept G r E).image f := fun c => n (by simpa using c)
    rcases hw with rfl | ⟨w1, w2⟩
    · exact n ⟨r, hr, rfl⟩
    have w3 : ¬ H.Adj (f r) w := fun c => w1 (mem_out.2 ⟨c, nw⟩)
    obtain ⟨z, z1, z2⟩ := hH.diam (f r) w (fun e => n ⟨r, hr, e⟩) w3
    have z3 : z ∈ (kept G r E).image f := by
      by_contra c; exact w2 z (mem_out.2 ⟨z1, c⟩) z2
    obtain ⟨a, ha, rfl⟩ := mem_image.1 z3
    have a1 : G.Adj r a := (h.adj r hr a ha).2 z1
    have a2 : a ∉ E := fun c => by
      rw [← out_root hG hE] at c; exact (mem_out.1 c).2 ha
    have c := h.card_out hG hH ha
    have e : out G (kept G r E) a = ∅ := by
      ext z; rw [mem_out]
      exact iff_of_false (fun c => c.2 (parent_full hG hE a1 a2 c.1)) (by simp)
    rw [e, card_empty, card_eq_zero] at c
    have : w ∈ out H ((kept G r E).image f) (f a) := mem_out.2 ⟨z2, nw⟩
    rw [c] at this; simp at this
  let φ : G.induce {v | IsKept G r E v} ≃g H.induce {v | IsKept H (f r) E' v} :=
    { toEquiv := Equiv.ofBijective (fun v => ⟨f v.1, tk v.1 (mem_kept.2 v.2)⟩)
        ⟨fun x y e => Subtype.ext (h.inj _ (mem_kept.2 x.2) _ (mem_kept.2 y.2) (Subtype.ext_iff.1 e)),
         fun w => by
          obtain ⟨v, hv, e⟩ := sur w.1 w.2
          exact ⟨⟨v, mem_kept.1 hv⟩, Subtype.ext e⟩⟩
      map_rel_iff' := fun {x y} => (h.adj _ (mem_kept.2 x.2) _ (mem_kept.2 y.2)).symm }
  obtain ⟨ψ, hψ⟩ := extends_free48 hG hH hE (fun e he => (mem_out.1 he).1) hc.symm h9 φ
  exact ⟨ψ, fun x hx => hψ ⟨x, mem_kept.1 hx⟩⟩

theorem common_le (hG : Moore G k) {v w : V} (h : v ≠ w) : #{z | G.Adj v z ∧ G.Adj w z} ≤ 1 := by
  refine card_le_one.2 fun x hx y hy => ?_
  simp only [mem_filter, mem_univ, true_and] at hx hy
  exact (hG.quad v w x y hx.1 hx.2.symm hy.1 hy.2.symm).resolve_left h

/-- The kept part without the neighbours of `Y` in the branches of `P`. -/
noncomputable def part (G : SimpleGraph V) (r : V) (E Y P : Finset V) : Finset V :=
  {v ∈ kept G r E | ¬ ((∃ y ∈ Y, G.Adj y v) ∧ ∃ a ∈ P, G.Adj a v)}

theorem mem_part {Y P : Finset V} {v : V} : v ∈ part G r E Y P ↔
    IsKept G r E v ∧ ¬ ((∃ y ∈ Y, G.Adj y v) ∧ ∃ a ∈ P, G.Adj a v) := by
  simp [part, mem_kept]

/-- a kept leaf has at most `|E| + |Y|` erased neighbours -/
theorem leaf_out (hG : Moore G k) {Y P : Finset V} (hY : ∀ y ∈ Y, ¬ IsKept G r E y)
    {v : V} (hv : IsKept G r E v) (hvr : v ≠ r) : #(out G (part G r E Y P) v) ≤ #E + #Y ∨ G.Adj r v := by
  by_cases har : G.Adj r v
  · exact .inr har
  left
  have hv' := hv.resolve_left hvr
  have : out G (part G r E Y P) v ⊆ (E.biUnion fun e => {z | G.Adj v z ∧ G.Adj e z}) ∪
      Y.biUnion fun y => {z | G.Adj v z ∧ G.Adj y z} := by
    intro z hz
    obtain ⟨z1, z2⟩ := mem_out.1 hz
    rw [mem_part] at z2
    by_cases c : IsKept G r E z
    · have : (∃ y ∈ Y, G.Adj y z) ∧ ∃ a ∈ P, G.Adj a z := by by_contra d; exact z2 ⟨c, d⟩
      obtain ⟨⟨y, y1, y2⟩, -⟩ := this
      exact mem_union_right _ (mem_biUnion.2 ⟨y, y1, by simp [z1, y2]⟩)
    · unfold IsKept at c; push Not at c
      obtain ⟨-, c⟩ := c
      obtain ⟨e, e1, e2⟩ := c fun d => hv'.2 z d z1.symm
      exact mem_union_left _ (mem_biUnion.2 ⟨e, e1, by simp [z1, e2]⟩)
  refine (card_le_card this).trans ((card_union_le _ _).trans (add_le_add ?_ ?_))
  · refine (card_biUnion_le_card_mul _ _ 1 fun e he => common_le hG ?_).trans (by simp)
    rintro rfl; exact hv'.1 he
  · refine (card_biUnion_le_card_mul _ _ 1 fun y hy => common_le hG ?_).trans (by simp)
    rintro rfl; exact hY _ hy hv

theorem rebuilds_part (hG : Moore G 57) (hE : ∀ e ∈ E, G.Adj r e) (h9 : #E ≤ 9) {Y : Finset V}
    (hY3 : #Y ≤ 3) (hY : ∀ y ∈ Y, ¬ IsKept G r E y) (hYr : ∀ y ∈ Y, ¬ G.Adj r y) (P : Finset V) (hP : ∀ a ∈ P, G.Adj r a ∧ a ∉ E) :
    Rebuilds G 57 (part G r E Y P) := by
  induction P using Finset.induction_on with
  | empty =>
    have : part G r E Y ∅ = kept G r E := by ext v; simp [mem_part, mem_kept]
    rw [this]; exact rebuilds_kept hG hE h9
  | @insert a P ha ih =>
    obtain ⟨a1, a2⟩ := hP a (mem_insert_self _ _)
    have ih := ih fun b hb => hP b (mem_insert_of_mem hb)
    have hPr : ∀ b ∈ insert a P, G.Adj r b := fun b hb => (hP b hb).1
    have aS : a ∈ part G r E Y (insert a P) := by
      refine mem_part.2 ⟨.inr ⟨a2, fun e he c => hG.tri r e a (hE e he) c a1⟩, fun c => ?_⟩
      obtain ⟨b, b1, b2⟩ := c.2
      exact hG.tri r b a (hPr b b1) b2 a1
    have oa : ∀ x, x ∈ out G (part G r E Y (insert a P)) a ↔ G.Adj a x ∧ ∃ y ∈ Y, G.Adj y x := by
      intro x
      rw [mem_out, mem_part]
      constructor
      · rintro ⟨b1, b2⟩
        refine ⟨b1, ?_⟩
        by_contra c
        exact b2 ⟨mem_kept.1 (parent_full hG hE a1 a2 b1), fun d => c d.1⟩
      · rintro ⟨b1, b2⟩
        exact ⟨b1, fun c => c.2 ⟨b2, a, mem_insert_self _ _, b1⟩⟩
    have kx : ∀ x ∈ out G (part G r E Y (insert a P)) a, IsKept G r E x ∧ x ≠ r ∧ ¬ G.Adj r x := by
      intro x hx
      obtain ⟨b1, y, y1, y2⟩ := (oa x).1 hx
      refine ⟨mem_kept.1 (parent_full hG hE a1 a2 b1), ?_, fun c => hG.tri r a x a1 b1 c⟩
      rintro rfl
      exact hYr y y1 y2.symm
    have few : ∀ v, IsKept G r E v → v ≠ r → ¬ G.Adj r v →
        #(out G (part G r E Y (insert a P)) v) ≤ 12 := fun v h1 h2 h3 =>
      ((leaf_out hG hY (P := insert a P) h1 h2).resolve_right h3).trans (by omega)
    have three : #(out G (part G r E Y (insert a P)) a) ≤ 3 := by
      have : out G (part G r E Y (insert a P)) a ⊆ Y.biUnion fun y => {z | G.Adj a z ∧ G.Adj y z} := by
        intro x hx
        obtain ⟨b1, y, y1, y2⟩ := (oa x).1 hx
        exact mem_biUnion.2 ⟨y, y1, by simp [b1, y2]⟩
      refine (card_le_card this).trans ((card_biUnion_le_card_mul _ _ 1 fun y hy => common_le hG ?_).trans
        (by omega))
      rintro rfl; exact hY _ hy (mem_part.1 aS).1
    refine Rebuilds.split hG 11 aS ?_ ?_ ?_
    · intro x hx w hw hwa hwx
      obtain ⟨x1, x2, x3⟩ := kx x hx
      have ax := ((oa x).1 hx).1
      refine few w (mem_part.1 hw).1 (fun e => x3 (e ▸ hwx)) fun c => ?_
      exact (hG.quad r x a w a1 ax c hwx).elim (fun e => x2 e.symm) fun e => hwa e.symm
    · intro x hx
      obtain ⟨x1, x2, x3⟩ := kx x hx
      have c1 := few x x1 x2 x3
      have c2 := card_out hG (part G r E Y (insert a P)) x
      have c3 : #{w ∈ part G r E Y (insert a P) | G.Adj x w} ≤
          #{w ∈ part G r E Y (insert a P) | w ≠ a ∧ G.Adj w x} + 1 := by
        refine (card_le_card fun w hw => ?_).trans (card_insert_le a _)
        have := mem_filter.1 hw
        by_cases e : w = a
        · simp [e]
        · exact mem_insert_of_mem (mem_filter.2 ⟨this.1, e, this.2.symm⟩)
      omega
    · convert ih using 1
      ext v
      rw [mem_union, oa, mem_part, mem_part]
      constructor
      · rintro (⟨b1, b2⟩ | ⟨b1, b2⟩)
        · exact ⟨b1, fun c => b2 ⟨c.1, c.2.imp fun b hb => ⟨mem_insert_of_mem hb.1, hb.2⟩⟩⟩
        · have hv := kx v ((oa v).2 ⟨b1, b2⟩)
          refine ⟨hv.1, fun c => ?_⟩
          obtain ⟨-, b, c1, c2⟩ := c
          exact (hG.quad r v a b a1 b1 (hPr b (mem_insert_of_mem c1)) c2).elim
            (fun e => hv.2.1 e.symm) fun e => ha (e ▸ c1)
      · rintro ⟨b1, b2⟩
        by_cases c : G.Adj a v ∧ ∃ y ∈ Y, G.Adj y v
        · exact .inr c
        · refine .inl ⟨b1, ?_⟩
          rintro ⟨c1, b, c2, c3⟩
          rcases mem_insert.1 c2 with rfl | c2
          · exact c ⟨c3, c1⟩
          · exact b2 ⟨c1, b, c2, c3⟩

/-- at least `56 |E| + |E| + |P| |Y|` vertices are erased -/
theorem erased_ge (hG : Moore G k) (hE : ∀ e ∈ E, G.Adj r e) {Y P : Finset V} {e₀ : V} (he : e₀ ∈ E)
    (hY : ∀ y ∈ Y, G.Adj e₀ y ∧ y ≠ r) (hP : ∀ a ∈ P, G.Adj r a ∧ a ∉ E) :
    #E * (k - 1) + #E + #P * #Y ≤ #(part G r E Y P)ᶜ := by
  let L : V → Finset V := fun q => ({v | G.Adj q v} : Finset V).erase r
  have hL : ∀ q ∈ E, #(L q) = k - 1 := fun q hq => by
    rw [card_erase_of_mem (by simpa using (hE q hq).symm), hG.deg]
  have l1 : #(E.biUnion L) = #E * (k - 1) := by
    rw [card_biUnion, sum_congr rfl hL, sum_const, smul_eq_mul]
    intro q hq q' hq' hne
    rw [Function.onFun, Finset.disjoint_left]
    intro v hv hv'
    simp only [L, mem_filter, mem_univ, true_and, mem_erase] at hv hv'
    exact (hG.quad r v q q' (hE q hq) hv.2 (hE q' hq') hv'.2).elim (fun e => hv.1 e.symm) hne
  have yr : ∀ y ∈ Y, ¬ G.Adj r y := fun y hy c => hG.tri r e₀ y (hE _ he) (hY y hy).1 c
  have z0 : ∀ p : V × V, ∃ z, p ∈ P ×ˢ Y → G.Adj p.1 z ∧ G.Adj z p.2 := by
    rintro ⟨a, y⟩
    by_cases h : a ∈ P ∧ y ∈ Y
    · have n1 : a ≠ y := by rintro rfl; exact yr _ h.2 (hP _ h.1).1
      have n2 : ¬ G.Adj a y := fun c =>
        (hG.quad r y a e₀ (hP a h.1).1 c (hE _ he) (hY y h.2).1).elim (fun e => (hY y h.2).2 e.symm)
          fun e => (hP a h.1).2 (e ▸ he)
      obtain ⟨z, hz⟩ := hG.diam a y n1 n2
      exact ⟨z, fun _ => hz⟩
    · exact ⟨a, fun c => (h (mem_product.1 c)).elim⟩
  choose z hz using z0
  have zr : ∀ p ∈ P ×ˢ Y, z p ≠ r := fun p hp e =>
    yr p.2 (mem_product.1 hp).2 (e ▸ (hz p hp).2)
  have zk : ∀ p ∈ P ×ˢ Y, IsKept G r E (z p) := fun p hp =>
    mem_kept.1 (parent_full hG hE (hP _ (mem_product.1 hp).1).1 (hP _ (mem_product.1 hp).1).2 (hz p hp).1)
  have l2 : #((P ×ˢ Y).image z) = #P * #Y := by
    rw [card_image_of_injOn, card_product]
    intro p hp q hq e
    rw [mem_coe] at hp hq
    have e1 : p.1 = q.1 := (hG.quad r (z p) p.1 q.1 (hP _ (mem_product.1 hp).1).1 (hz p hp).1
      (hP _ (mem_product.1 hq).1).1 (e ▸ (hz q hq).1)).resolve_left (zr p hp).symm
    have e2 : p.2 = q.2 := by
      refine (hG.quad e₀ (z p) p.2 q.2 (hY _ (mem_product.1 hp).2).1 (hz p hp).2.symm
        (hY _ (mem_product.1 hq).2).1 (e ▸ (hz q hq).2.symm)).resolve_left fun c => ?_
      exact ((zk p hp).resolve_left (zr p hp)).1 (c ▸ he)
    exact Prod.ext e1 e2
  have d1 : Disjoint (E.biUnion L) E := by
    rw [Finset.disjoint_left]
    intro v hv hv'
    obtain ⟨q, q1, q2⟩ := mem_biUnion.1 hv
    exact hG.tri r q v (hE q q1) (by simpa [L] using (mem_erase.1 q2).2) (hE v hv')
  have d2 : Disjoint (E.biUnion L ∪ E) ((P ×ˢ Y).image z) := by
    rw [Finset.disjoint_left]
    intro v hv hv'
    obtain ⟨p, hp, rfl⟩ := mem_image.1 hv'
    have hk := (zk p hp).resolve_left (zr p hp)
    rcases mem_union.1 hv with c | c
    · obtain ⟨q, q1, q2⟩ := mem_biUnion.1 c
      exact hk.2 q q1 (by simpa [L] using (mem_erase.1 q2).2)
    · exact hk.1 c
  rw [← l1, ← l2, ← card_union_of_disjoint d1, ← card_union_of_disjoint d2]
  refine card_le_card fun v hv => ?_
  rw [mem_compl, mem_part]
  rintro ⟨c1, c2⟩
  rcases mem_union.1 hv with c | c
  · rcases mem_union.1 c with c | c
    · obtain ⟨q, q1, q2⟩ := mem_biUnion.1 c
      have := mem_erase.1 q2
      exact (c1.resolve_left this.1).2 q q1 (by simpa using this.2)
    · exact (c1.elim (fun e => G.loopless.irrefl r (by simpa [e] using hE v c)) fun d => d.1 c)
  · obtain ⟨p, hp, rfl⟩ := mem_image.1 c
    exact c2 ⟨⟨p.2, (mem_product.1 hp).2, (hz p hp).2.symm⟩, p.1, (mem_product.1 hp).1, (hz p hp).1⟩

/-- **657 vertices.** In every Moore graph of degree 57 some set of at least 657 vertices can be erased so
that the induced graph on the rest determines the whole graph. -/
theorem erase657 [Nonempty V] (hG : Moore G 57) :
    ∃ S : Finset V, 657 ≤ #Sᶜ ∧ #S ≤ 2593 ∧ Rebuilds G 57 S := by
  obtain ⟨r⟩ := ‹Nonempty V›
  let N : Finset V := {q | G.Adj r q}
  have hN : #N = 57 := hG.deg r
  have mN : ∀ q, q ∈ N ↔ G.Adj r q := fun q => by simp [N]
  obtain ⟨E, hEN, hE9⟩ := exists_subset_card_eq (s := N) (n := 9) (by omega)
  have hE : ∀ e ∈ E, G.Adj r e := fun e he => (mN e).1 (hEN he)
  obtain ⟨e₀, he⟩ := card_pos.1 (by omega : 0 < #E)
  have hL : #(({v | G.Adj e₀ v} : Finset V).erase r) = 56 := by
    rw [card_erase_of_mem (by simpa using (hE e₀ he).symm), hG.deg]
  obtain ⟨Y, hYL, hY3⟩ := exists_subset_card_eq (s := ({v | G.Adj e₀ v} : Finset V).erase r) (n := 3)
    (by omega)
  have hY : ∀ y ∈ Y, G.Adj e₀ y ∧ y ≠ r := fun y hy => by
    have := mem_erase.1 (hYL hy); exact ⟨by simpa using this.2, this.1⟩
  have hP : ∀ a ∈ N \ E, G.Adj r a ∧ a ∉ E := fun a ha => by
    have := mem_sdiff.1 ha; exact ⟨(mN a).1 this.1, this.2⟩
  have c := erased_ge hG hE he hY hP
  rw [card_sdiff_of_subset hEN, hN, hE9, hY3] at c
  have c' := card_add_card_compl (part G r E Y (N \ E))
  rw [card_moore hG] at c'
  refine ⟨part G r E Y (N \ E), by omega, by omega, rebuilds_part hG hE hE9.le hY3.le
    (fun y hy c => ?_) (fun y hy c => hG.tri r e₀ y (hE _ he) (hY y hy).1 c) _ hP⟩
  exact (c.resolve_left (hY y hy).2).2 e₀ he (hY y hy).1

end One

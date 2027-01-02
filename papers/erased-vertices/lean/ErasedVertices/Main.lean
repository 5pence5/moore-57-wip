import ErasedVertices.Traces

/-! # Step 2: the edges inside `S` agree, and the main theorems -/

namespace ErasedVertices

open Finset
open scoped Classical

variable {V : Type*} [Fintype V] {A B : SimpleGraph V} {S : Finset V} {k : ℕ}

/-- If all traces agree and `x` loses the neighbour `y`, then every point of `y` is adjacent to a
vertex that `x` gains. -/
theorem trade_point (hA : Moore A k) (hB : Moore B k) (h : Agree A B S)
    (hT : ∀ z ∈ S, C A S z = C B S z) {x y : V} (hx : x ∈ S) (hy : y ∈ I A S x \ I B S x) :
    ∀ p ∈ C A S y, ∃ u ∈ I B S x \ I A S x, A.Adj u p := by
  obtain ⟨hy1, hy2⟩ := mem_sdiff.1 hy
  obtain ⟨hyS, hxy⟩ := mem_I.1 hy1
  · intro p hp
    obtain ⟨hpS, hyp⟩ := mem_C.1 hp
    have hxp : ¬ B.Adj x p := fun h1 => by
      have : p ∈ C A S x := by rw [hT x hx]; exact mem_C.2 ⟨hpS, h1⟩
      exact hA.tri x y p hxy hyp (mem_C.1 this).2
    obtain ⟨u, hu1, hu2⟩ := hB.diam x p (by rintro rfl; exact hpS hx) hxp
    have hxpne : x ≠ p := by rintro rfl; exact hpS hx
    by_cases huS : u ∈ S
    · have hup : A.Adj u p := by
        have : p ∈ C A S u := by rw [hT u huS]; exact mem_C.2 ⟨hpS, hu2⟩
        exact (mem_C.1 this).2
      refine ⟨u, mem_sdiff.2 ⟨mem_I.2 ⟨huS, hu1⟩, fun h1 => ?_⟩, hup⟩
      rcases hA.quad x p u y (mem_I.1 h1).2 hup hxy hyp with h2 | h2
      · exact hxpne h2
      · subst h2; exact hy2 (mem_I.2 ⟨huS, hu1⟩)
    · have h1 : u ∈ C A S x := by rw [hT x hx]; exact mem_C.2 ⟨huS, hu1⟩
      rcases hA.quad x p u y (mem_C.1 h1).2 ((h u p huS hpS).2 hu2) hxy hyp with h2 | h2
      · exact absurd h2 hxpne
      · exact absurd (h2 ▸ hyS) huS

/-- So `x` gains at least as many neighbours as `y` has points. -/
theorem trade (hA : Moore A k) (hB : Moore B k) (h : Agree A B S)
    (hT : ∀ z ∈ S, C A S z = C B S z) {x y : V} (hx : x ∈ S) (hy : y ∈ I A S x \ I B S x) :
    #(C A S y) ≤ #(I B S x \ I A S x) := by
  have hy1 := (mem_sdiff.1 hy).1
  have ex := trade_point hA hB h hT hx hy
  choose! u hu hu1 using ex
  refine card_le_card_of_injOn u hu fun p hp p' hp' e => ?_
  by_contra hne
  have h1 := hu1 p' hp'
  rw [← e] at h1
  have := eq_of_two hA hne (mem_C.1 hp).2 (mem_C.1 hp').2 (hu1 p hp) h1
  exact (mem_sdiff.1 (hu p hp)).2 (this ▸ hy1)

theorem card_I_eq' (hA : Moore A k) (hB : Moore B k) (hT : ∀ z ∈ S, C A S z = C B S z) {x : V}
    (hx : x ∈ S) : #(I A S x) = #(I B S x) := by
  have h1 := card_C_add (S := S) hA x
  have h2 := card_C_add (S := S) hB x
  rw [hT x hx] at h1; omega

theorem inter_le (hA : Moore A k) {x y : V} (hne : x ≠ y) : #(I A S x ∩ I A S y) ≤ 1 := by
  rw [card_le_one]; intro p hp q hq
  simp only [mem_inter, mem_I] at hp hq
  exact (hA.quad x y p q hp.1.2 hp.2.2.symm hq.1.2 hq.2.2.symm).resolve_left hne

/-- If all traces agree, the graphs are equal. -/
theorem eq_of_traces (hA : Moore A k) (hB : Moore B k) (h : Agree A B S) (hk : 7 ≤ k)
    (hS : #S + 2 ≤ 2 * k) (hT : ∀ z ∈ S, C A S z = C B S z) :
    ∀ x ∈ S, I A S x = I B S x := by
  by_contra hcon
  push Not at hcon
  set f : V → ℕ := fun x => #(I A S x \ I B S x) with hf
  have hf' : ∀ x ∈ S, #(I B S x \ I A S x) = f x := fun x hx =>
    (card_sdiff_comm (card_I_eq' hA hB hT hx)).symm
  have pos : ∀ x ∈ S, I A S x ≠ I B S x → 0 < f x := by
    intro x hx hne
    by_contra h0
    have h1 : f x = 0 := by omega
    exact hne (eq_of_subset_of_card_le (sdiff_eq_empty_iff_subset.1 (card_eq_zero.1 h1))
      (card_I_eq' hA hB hT hx).ge)
  obtain ⟨x0, hx0, hne0⟩ := hcon
  obtain ⟨x, hx, hmin⟩ := exists_min_image ({x ∈ S | 0 < f x} : Finset V) f
    ⟨x0, by simp [hx0, pos x0 hx0 hne0]⟩
  obtain ⟨hxS, hx1⟩ := mem_filter.1 hx
  have degA : ∀ y ∈ I A S x \ I B S x, k ≤ #(I A S y) + f x := fun y hy => by
    have h1 := trade hA hB h hT hxS hy
    rw [hf' x hxS] at h1
    have := card_C_add (S := S) hA y; omega
  have degB : ∀ y ∈ I B S x \ I A S x, k ≤ #(I A S y) + f x := fun y hy => by
    have h1 := trade hB hA h.symm (fun z hz => (hT z hz).symm) hxS hy
    have h2 := card_C_add (S := S) hB y
    have h3 := card_I_eq' hA hB hT (mem_I.1 (mem_sdiff.1 hy).1).1
    change _ ≤ f x at h1
    omega
  have degf : ∀ y ∈ I A S x \ I B S x, f x ≤ #(I A S y) := fun y hy => by
    obtain ⟨h1, h2⟩ := mem_sdiff.1 hy
    obtain ⟨hyS, hxy⟩ := mem_I.1 h1
    have h3 : x ∈ I A S y \ I B S y := mem_sdiff.2 ⟨mem_I.2 ⟨hxS, hxy.symm⟩, fun h4 =>
      h2 (mem_I.2 ⟨hyS, (mem_I.1 h4).2.symm⟩)⟩
    exact (hmin y (by simp only [mem_filter]; exact ⟨hyS, card_pos.2 ⟨x, h3⟩⟩)).trans
      (card_le_card sdiff_subset)
  have inS : ∀ y, I A S y ⊆ S := fun y z hz => (mem_I.1 hz).1
  have hgpos : 0 < #(I B S x \ I A S x) := by rw [hf' x hxS]; exact hx1
  obtain ⟨z, hz⟩ := card_pos.1 hgpos
  have hzS := (mem_I.1 (mem_sdiff.1 hz).1).1
  have hzA := (mem_sdiff.1 hz).2
  rcases (show f x = 1 ∨ f x = 2 ∨ 3 ≤ f x by omega) with h1 | h2 | h3
  · obtain ⟨y, hy⟩ := card_pos.1 hx1
    have hyA := (mem_sdiff.1 hy).1
    have a1 := degA y hy
    have a2 := degB z hz
    have hyz : y ≠ z := fun e => hzA (e ▸ hyA)
    obtain ⟨b1, b2⟩ := two_deg hA hS (mem_I.1 hyA).1 hzS hyz (by omega) (by omega)
    have hdy := card_C_add (S := S) hA y
    obtain ⟨p, hp⟩ := card_pos.1 (show 0 < #(C A S y) by omega)
    obtain ⟨u, hu, hu1⟩ := trade_point hA hB h hT hxS hy p hp
    have : u = z := card_le_one.1 (by rw [hf' x hxS]; omega) u hu z hz
    subst this
    exact hA.tri y u p b1 hu1 (mem_C.1 hp).2
  · obtain ⟨y, hy, y', hy', hyy⟩ := one_lt_card.1 (show 1 < #(I A S x \ I B S x) by
      change 1 < f x; omega)
    obtain ⟨z, hz, z', hz', hzz⟩ := one_lt_card.1 (show 1 < #(I B S x \ I A S x) by
      rw [hf' x hxS]; omega)
    have a1 := degA y hy
    have a2 := degA y' hy'
    have a3 := degB z hz
    have a4 := degB z' hz'
    have ne : ∀ u ∈ I A S x \ I B S x, ∀ v ∈ I B S x \ I A S x, u ≠ v := fun u hu v hv e =>
      (mem_sdiff.1 hv).2 (e ▸ (mem_sdiff.1 hu).1)
    have b1 := inter_le (S := S) hA hyy
    have b2 := inter_le (S := S) hA (ne y hy z hz)
    have b3 := inter_le (S := S) hA (ne y' hy' z hz)
    have b4 := inter_le (S := S) hA (ne y hy z' hz')
    have b5 := inter_le (S := S) hA (ne y' hy' z' hz')
    have b6 := inter_le (S := S) hA hzz
    have c1 := card_union_add_card_inter (I A S y) (I A S y')
    have c2 := card_union_add_card_inter (I A S y ∪ I A S y') (I A S z)
    have c3 : #((I A S y ∪ I A S y') ∩ I A S z) ≤ 2 := by
      rw [union_inter_distrib_right]; exact (card_union_le _ _).trans (by omega)
    have c4 := card_union_add_card_inter (I A S y ∪ I A S y' ∪ I A S z) (I A S z')
    have c5 : #((I A S y ∪ I A S y' ∪ I A S z) ∩ I A S z') ≤ 3 := by
      rw [union_inter_distrib_right, union_inter_distrib_right]
      have := card_union_le (I A S y ∩ I A S z') (I A S y' ∩ I A S z')
      exact (card_union_le _ _).trans (by omega)
    have c6 := card_le_card (union_subset (union_subset (union_subset (inS y) (inS y')) (inS z))
      (inS z'))
    omega
  · set L := I A S x \ I B S x with hL
    have hLx : ∀ y ∈ L, A.Adj x y := fun y hy => (mem_I.1 (mem_sdiff.1 hy).1).2
    have hdis : ∀ y ∈ L, ∀ y' ∈ L, y ≠ y' →
        Disjoint ((I A S y).erase x) ((I A S y').erase x) := by
      intro y hy y' hy' hne
      rw [disjoint_left]; intro w hw hw'
      obtain ⟨w1, w2⟩ := mem_erase.1 hw
      have w3 := (mem_I.1 (mem_erase.1 hw').2).2
      exact hne ((hA.quad x w y y' (hLx y hy) (mem_I.1 w2).2 (hLx y' hy') w3).resolve_left
        (Ne.symm w1))
    have hdis2 : Disjoint L (L.biUnion fun y => (I A S y).erase x) := by
      rw [disjoint_left]; intro w hw hw'
      obtain ⟨y, hy, h4⟩ := mem_biUnion.1 hw'
      exact hA.tri x y w (hLx y hy) (mem_I.1 (mem_erase.1 h4).2).2 (hLx w hw)
    have hxn : x ∉ L ∪ L.biUnion fun y => (I A S y).erase x := by
      simp only [mem_union, mem_biUnion, mem_erase, ne_eq, not_true_eq_false, false_and, and_false,
        exists_false, or_false]
      exact fun h4 => A.loopless.irrefl x (hLx x h4)
    have hsub : insert x (L ∪ L.biUnion fun y => (I A S y).erase x) ⊆ S := by
      intro w hw
      rcases mem_insert.1 hw with rfl | hw
      · exact hxS
      · rcases mem_union.1 hw with hw | hw
        · exact (mem_I.1 (mem_sdiff.1 hw).1).1
        · obtain ⟨y, _, h4⟩ := mem_biUnion.1 hw
          exact inS y (mem_erase.1 h4).2
    have hc := card_le_card hsub
    have hLc : #L = f x := rfl
    have hM : ∀ M, (∀ y ∈ L, M + 1 ≤ #(I A S y)) →
        #L * M ≤ #(L.biUnion fun y => (I A S y).erase x) := by
      intro M hM
      rw [card_biUnion hdis]
      refine card_nsmul_le_sum _ _ _ fun y hy => ?_
      rw [card_erase_of_mem (mem_I.2 ⟨hxS, (hLx y hy).symm⟩)]
      have := hM y hy; omega
    rw [card_insert_of_notMem hxn, card_union_of_disjoint hdis2] at hc
    obtain ⟨f', hf'⟩ := Nat.exists_eq_add_of_le h3
    have m1 := hM (f x - 1) fun y hy => by have := degf y hy; omega
    have m2 := hM (k - f x - 1) fun y hy => by
      have := degA y hy; have := degf y hy; omega
    rw [hLc, hf'] at m1 m2 hc
    by_cases hlarge : 3 + f' + 3 ≤ k
    · obtain ⟨g, hg⟩ := Nat.exists_eq_add_of_le hlarge
      rw [show k - (3 + f') - 1 = g + 2 by omega] at m2
      nlinarith [Nat.zero_le (f' * g)]
    · rw [show 3 + f' - 1 = f' + 2 by omega] at m1
      nlinarith

/-- A graph with renamed vertices is again a Moore graph. -/
theorem Moore.comap (hB : Moore B k) (s : Equiv.Perm V) : Moore (B.comap s) k where
  tri u v w h1 h2 h3 := hB.tri _ _ _ h1 h2 h3
  quad u v p q h1 h2 h3 h4 := by
    rcases hB.quad _ _ _ _ h1 h2 h3 h4 with h | h
    · exact .inl (s.injective h)
    · exact .inr (s.injective h)
  deg v := by
    rw [← hB.deg (s v)]
    exact card_bij (fun u _ => s u) (by simp) (fun _ _ _ _ h => s.injective h)
      fun u hu => ⟨s.symm u, by simpa using hu, by simp⟩
  diam u v huv h := by
    obtain ⟨w, h1, h2⟩ := hB.diam (s u) (s v) (s.injective.ne huv) h
    exact ⟨s.symm w, by simpa using h1, by simpa using h2⟩

/-- Two families with the same number of members of each kind correspond. -/
theorem exists_match {α β : Type*} [Fintype α] (f g : α → β)
    (h : ∀ c, #{x | f x = c} = #{x | g x = c}) : ∃ e : Equiv.Perm α, ∀ x, g (e x) = f x := by
  have e1 : ∀ c, Nonempty ({x // f x = c} ≃ {x // g x = c}) := fun c =>
    ⟨Fintype.equivOfCardEq (by rw [Fintype.card_subtype, Fintype.card_subtype]; exact h c)⟩
  refine ⟨(Equiv.sigmaFiberEquiv f).symm.trans ((Equiv.sigmaCongrRight fun c => (e1 c).some).trans
    (Equiv.sigmaFiberEquiv g)), fun x => ?_⟩
  exact ((e1 (f x)).some ⟨x, rfl⟩).2

/-- If all traces with two points correspond, then all traces correspond. -/
theorem match_traces (hA : Moore A k) (hB : Moore B k) (h : Agree A B S)
    (h1 : ∀ x ∈ S, 2 ≤ #(C A S x) → ∃ y ∈ S, C B S y = C A S x)
    (h2 : ∀ x ∈ S, 2 ≤ #(C B S x) → ∃ y ∈ S, C A S y = C B S x) :
    ∃ e : Equiv.Perm S, ∀ x, C B S (e x) = C A S x := by
  have one : ∀ (G : SimpleGraph V), Moore G k → ∀ c : Finset V, 2 ≤ #c →
      #{x : S | C G S x = c} ≤ 1 := by
    intro G hG c hc
    rw [card_le_one]; intro x hx y hy
    simp only [mem_filter, mem_univ, true_and] at hx hy
    obtain ⟨p, hp, q, hq, hpq⟩ := one_lt_card.1 (show 1 < #c from hc)
    have a1 := hp; have a2 := hq
    rw [← hx] at hp hq; rw [← hy] at a1 a2
    exact Subtype.ext (eq_of_two hG hpq (mem_C.1 hp).2 (mem_C.1 hq).2 (mem_C.1 a1).2 (mem_C.1 a2).2)
  have big : ∀ c : Finset V, 2 ≤ #c → #{x : S | C A S x = c} = #{x : S | C B S x = c} := by
    intro c hc
    have a1 := one A hA c hc
    have a2 := one B hB c hc
    have a3 : 0 < #{x : S | C A S x = c} ↔ 0 < #{x : S | C B S x = c} := by
      rw [card_pos, card_pos]
      constructor
      · rintro ⟨x, hx⟩
        have hx : C A S x = c := by simpa using hx
        obtain ⟨y, hy, hy1⟩ := h1 x x.2 (by rw [hx]; exact hc)
        exact ⟨⟨y, hy⟩, by simp [hy1, hx]⟩
      · rintro ⟨x, hx⟩
        have hx : C B S x = c := by simpa using hx
        obtain ⟨y, hy, hy1⟩ := h2 x x.2 (by rw [hx]; exact hc)
        exact ⟨⟨y, hy⟩, by simp [hy1, hx]⟩
    omega
  have tot : ∀ (G : SimpleGraph V) (P : Finset V → Prop),
      #{x : S | P (C G S x)} = ∑ c : Finset V with P c, #{x : S | C G S x = c} := by
    intro G P
    rw [card_eq_sum_card_fiberwise (f := fun x : S => C G S x) (t := {c | P c}) (by
      intro x hx; simpa using hx)]
    refine sum_congr rfl fun c hc => ?_
    congr 1; ext x
    simp only [mem_filter, mem_univ, true_and] at hc ⊢
    exact ⟨fun h => h.2, fun h => ⟨h ▸ hc, h⟩⟩
  have rest : ∀ (P : Finset V → Prop) (c : Finset V), P c → (∀ c', P c' → c' ≠ c →
      #{x : S | C A S x = c'} = #{x : S | C B S x = c'}) →
      #{x : S | P (C A S x)} = #{x : S | P (C B S x)} →
      #{x : S | C A S x = c} = #{x : S | C B S x = c} := by
    intro P c hc ho he
    have hm : c ∈ ({c | P c} : Finset (Finset V)) := by simpa using hc
    rw [tot, tot, ← add_sum_erase _ _ hm, ← add_sum_erase _ _ hm] at he
    rw [sum_congr rfl fun c' hc' => ho c' (by simpa using (mem_erase.1 hc').2)
      (mem_erase.1 hc').1] at he
    exact Nat.add_right_cancel he
  have single : ∀ p, #{x : S | C A S x = {p}} = #{x : S | C B S x = {p}} := by
    intro p
    by_cases hp : p ∈ S
    · have : ∀ G : SimpleGraph V, #{x : S | C G S x = {p}} = 0 := fun G => by
        rw [card_eq_zero, filter_eq_empty_iff]
        intro x _ e
        exact (mem_C.1 (e ▸ mem_singleton_self p : p ∈ C G S x)).1 hp
      rw [this, this]
    · refine rest (fun c => p ∈ c) {p} (by simp) (fun c hc hne => big c ?_) ?_
      · by_contra hlt
        have h3 : #c = 1 := by have := card_pos.2 ⟨p, hc⟩; omega
        obtain ⟨q, rfl⟩ := card_eq_one.1 h3
        exact hne (by rw [mem_singleton.1 hc])
      · have cnt : ∀ G : SimpleGraph V, #{x : S | p ∈ C G S x} = #(I G S p) := by
          intro G
          rw [I, card_filter, card_filter, ← sum_coe_sort S]
          exact sum_congr rfl fun y _ => by simp [hp, G.adj_comm]
        convert (cnt A).trans ((card_I_eq hA hB h hp).trans (cnt B).symm)
  have empty : #{x : S | C A S x = ∅} = #{x : S | C B S x = ∅} := by
    refine rest (fun _ => True) ∅ trivial (fun c _ hne => ?_) (by simp)
    by_cases hc : 2 ≤ #c
    · exact big c hc
    · have h3 : #c = 1 := by have := card_pos.2 (nonempty_iff_ne_empty.2 hne); omega
      obtain ⟨q, rfl⟩ := card_eq_one.1 h3
      exact single q
  refine exists_match (fun x : S => C A S x) (fun x : S => C B S x) fun c => ?_
  by_cases hc : 2 ≤ #c
  · convert big c hc
  · rcases (show #c = 0 ∨ #c = 1 by omega) with h3 | h3
    · rw [card_eq_zero.1 h3]; convert empty
    · obtain ⟨q, rfl⟩ := card_eq_one.1 h3
      convert single q

/-- Let `A` and `B` be Moore graphs of degree `k ≥ 7` with the same edges outside a set `S` of at
most `2k-2` vertices. Then renaming the vertices of `S` turns `A` into `B`, unless there are two
vertices outside `S` with `k-1` neighbours each in `S`, all different. -/
theorem restore (hA : Moore A k) (hB : Moore B k) (hk : 7 ≤ k) (hS' : #S + 2 ≤ 2 * k)
    (h : ∀ u v, u ∉ S → v ∉ S → (A.Adj u v ↔ B.Adj u v)) (hP : ¬ Pair A S k) :
    ∃ s : Equiv.Perm V, (∀ v ∉ S, s v = v) ∧ ∀ u v, A.Adj u v ↔ B.Adj (s u) (s v) := by
  have hAB : Agree A B S := h
  obtain ⟨e, hall⟩ := match_traces hA hB hAB
    (fun x hx h2 => traces hB hA hAB.symm hk hS' (fun h3 => hP (h3.symm hA hB hAB)) hx h2)
    (fun x hx h2 => traces hA hB hAB hk hS' hP hx h2)
  let s : Equiv.Perm V := Equiv.Perm.ofSubtype e
  have s1 : ∀ v ∉ S, s v = v := fun v hv => Equiv.Perm.ofSubtype_apply_of_not_mem e hv
  have s2 : ∀ v (hv : v ∈ S), s v = e ⟨v, hv⟩ := fun v hv => Equiv.Perm.ofSubtype_apply_of_mem e hv
  have sS : ∀ v, s v ∈ S ↔ v ∈ S := fun v => by
    by_cases hv : v ∈ S
    · rw [s2 v hv]; simp [hv]
    · rw [s1 v hv]
  have hB' := hB.comap s
  have hT : ∀ z ∈ S, C A S z = C (B.comap s) S z := by
    intro z hz
    rw [← hall ⟨z, hz⟩]
    ext p; simp only [mem_C, SimpleGraph.comap_adj]
    refine and_congr_right fun hp => ?_
    rw [s1 p hp, s2 z hz]
  have hAB' : Agree A (B.comap s) S := fun u v hu hv => by
    rw [SimpleGraph.comap_adj, s1 u hu, s1 v hv]; exact h u v hu hv
  have hI := eq_of_traces hA hB' hAB' hk hS' hT
  refine ⟨s, s1, fun u v => ?_⟩
  change _ ↔ (B.comap s).Adj u v
  have half : ∀ u ∈ S, ∀ v, A.Adj u v ↔ (B.comap s).Adj u v := by
    intro u hu v
    by_cases hv : v ∈ S
    · have := Finset.ext_iff.1 (hI u hu) v; simpa [hv] using this
    · have := Finset.ext_iff.1 (hT u hu) v; simpa [hv] using this
  by_cases hu : u ∈ S
  · exact half u hu v
  · by_cases hv : v ∈ S
    · exact (A.adj_comm u v).trans ((half v hv u).trans ((B.comap s).adj_comm v u))
    · exact hAB' u v hu hv

/-- The pair set of `p` and `q`: the vertices other than `p` and `q` adjacent to exactly one of
them. -/
noncomputable def pairSet (G : SimpleGraph V) (p q : V) : Finset V :=
  {x | x ≠ p ∧ x ≠ q ∧ ¬ (G.Adj p x ↔ G.Adj q x)}

theorem mem_pairSet {G : SimpleGraph V} {p q x : V} :
    x ∈ pairSet G p q ↔ x ≠ p ∧ x ≠ q ∧ ¬ (G.Adj p x ↔ G.Adj q x) := by simp [pairSet]

/-- A pair set has `2k-2` vertices. -/
theorem card_pairSet (hA : Moore A k) {p q : V} (hpq : p ≠ q) : #(pairSet A p q) = 2 * k - 2 := by
  have half : ∀ p q : V, p ≠ q → #{x | x ≠ q ∧ A.Adj p x ∧ ¬ A.Adj q x} = k - 1 := by
    intro p q hpq
    by_cases ha : A.Adj p q
    · have : ({x | x ≠ q ∧ A.Adj p x ∧ ¬ A.Adj q x} : Finset V)
          = ({x | A.Adj p x} : Finset V).erase q := by
        ext x; simp only [mem_filter, mem_univ, true_and, mem_erase]
        exact ⟨fun h => ⟨h.1, h.2.1⟩, fun h => ⟨h.1, h.2, fun h1 => hA.tri p q x ha h1 h.2⟩⟩
      rw [this, card_erase_of_mem (by simpa using ha), hA.deg]
    · obtain ⟨c, h1, h2⟩ := hA.diam p q hpq ha
      have : ({x | x ≠ q ∧ A.Adj p x ∧ ¬ A.Adj q x} : Finset V)
          = ({x | A.Adj p x} : Finset V).erase c := by
        ext x; simp only [mem_filter, mem_univ, true_and, mem_erase]
        constructor
        · rintro ⟨_, h3, h4⟩
          exact ⟨fun e => h4 (e ▸ h2.symm), h3⟩
        · rintro ⟨h3, h4⟩
          refine ⟨fun e => ha (e ▸ h4), h4, fun h5 => h3 ?_⟩
          exact (hA.quad p q x c h4 h5.symm h1 h2).resolve_left hpq
      rw [this, card_erase_of_mem (by simpa using h1), hA.deg]
  have hu : pairSet A p q = ({x | x ≠ q ∧ A.Adj p x ∧ ¬ A.Adj q x} : Finset V) ∪
      ({x | x ≠ p ∧ A.Adj q x ∧ ¬ A.Adj p x} : Finset V) := by
    ext x; simp only [mem_pairSet, mem_union, mem_filter, mem_univ, true_and]
    have i1 : A.Adj p x → x ≠ p := fun h => h.ne'
    have i2 : A.Adj q x → x ≠ q := fun h => h.ne'
    tauto
  rw [hu, card_union_of_disjoint, half p q hpq, half q p hpq.symm]
  · omega
  · rw [disjoint_left]; intro x h1 h2
    simp only [mem_filter, mem_univ, true_and] at h1 h2
    exact h2.2.2 h1.2.1

/-- Two points as in `Pair` make `S` contain their pair set. -/
theorem Pair.subset (hA : Moore A k) (hk : 2 ≤ k) (hP : Pair A S k) :
    ∃ p q, p ≠ q ∧ pairSet A p q ⊆ S := by
  obtain ⟨p, q, hp, hq, hpq, h1, h2, h3⟩ := hP
  refine ⟨p, q, hpq, ?_⟩
  have one : ∀ p q : V, p ∉ S → q ∉ S → p ≠ q → #(I A S p) = k - 1 →
      (∀ y ∈ S, A.Adj y p → ¬ A.Adj y q) → ∀ x, x ≠ q → A.Adj p x → ¬ A.Adj q x → x ∈ S := by
    intro p q hp hq hpq h1 h3 x hxq hpx hqx
    by_contra hxS
    have hd := card_C_add (S := S) hA p
    have hx : x ∈ C A S p := mem_C.2 ⟨hxS, hpx⟩
    have hone : ∀ w ∉ S, A.Adj p w → w = x := fun w hw h4 =>
      card_le_one.1 (show #(C A S p) ≤ 1 by omega) w (mem_C.2 ⟨hw, h4⟩) x hx
    by_cases ha : A.Adj p q
    · exact hxq (hone q hq ha).symm
    · obtain ⟨w, h4, h5⟩ := hA.diam p q hpq ha
      by_cases hw : w ∈ S
      · exact h3 w hw h4.symm h5
      · exact hqx (hone w hw h4 ▸ h5.symm)
  intro x hx
  obtain ⟨hxp, hxq, hne⟩ := mem_pairSet.1 hx
  by_cases h4 : A.Adj p x
  · exact one p q hp hq hpq h1 h3 x hxq h4 fun h5 => hne ⟨fun _ => h5, fun _ => h4⟩
  · have h5 : A.Adj q x := by by_contra h5; exact hne ⟨fun h => absurd h h4, fun h => absurd h h5⟩
    exact one q p hq hp hpq.symm h2 (fun y hy a b => h3 y hy b a) x hxp h5 h4

/-- **Main theorem.** Let `A` and `B` be Moore graphs of degree `k ≥ 7` with the same edges outside
a set `S` of at most `2k-3` vertices. Then renaming the vertices of `S` turns `A` into `B`. -/
theorem restore_unique (hA : Moore A k) (hB : Moore B k) (hk : 7 ≤ k) (hS : #S ≤ 2 * k - 3)
    (h : ∀ u v, u ∉ S → v ∉ S → (A.Adj u v ↔ B.Adj u v)) :
    ∃ s : Equiv.Perm V, (∀ v ∉ S, s v = v) ∧ ∀ u v, A.Adj u v ↔ B.Adj (s u) (s v) := by
  refine restore hA hB hk (by omega) h fun hP => ?_
  obtain ⟨p, q, hpq, hsub⟩ := hP.subset hA (by omega)
  have := card_le_card hsub
  rw [card_pairSet hA hpq] at this; omega

/-- Every pair set can be restored in a second way, by exchanging the two vertices. -/
theorem restore_two (hA : Moore A k) (hk : 4 ≤ k) {p q : V} (hpq : p ≠ q) :
    ∃ B : SimpleGraph V, Moore B k ∧
      (∀ u v, u ∉ pairSet A p q → v ∉ pairSet A p q → (A.Adj u v ↔ B.Adj u v)) ∧
      ¬ ∃ s : Equiv.Perm V, (∀ v ∉ pairSet A p q, s v = v) ∧
        ∀ u v, A.Adj u v ↔ B.Adj (s u) (s v) := by
  set S := pairSet A p q with hSdef
  have hpS : p ∉ S := fun h => (mem_pairSet.1 h).1 rfl
  have hqS : q ∉ S := fun h => (mem_pairSet.1 h).2.1 rfl
  have out : ∀ u, u ∉ S → u ≠ p → u ≠ q → (A.Adj p u ↔ A.Adj q u) := fun u h1 h2 h3 => by
    by_contra h4; exact h1 (mem_pairSet.2 ⟨h2, h3, h4⟩)
  refine ⟨A.comap (Equiv.swap p q), hA.comap _, ?_, ?_⟩
  · intro u v hu hv
    rw [SimpleGraph.comap_adj]
    by_cases u1 : u = p
    · subst u1
      by_cases v1 : v = u
      · subst v1; simp
      by_cases v2 : v = q
      · subst v2; simp [A.adj_comm]
      rw [Equiv.swap_apply_left, Equiv.swap_apply_of_ne_of_ne v1 v2]; exact out v hv v1 v2
    by_cases u2 : u = q
    · subst u2
      by_cases v1 : v = p
      · subst v1; simp [A.adj_comm]
      by_cases v2 : v = u
      · subst v2; simp
      rw [Equiv.swap_apply_right, Equiv.swap_apply_of_ne_of_ne v1 v2]; exact (out v hv v1 v2).symm
    rw [Equiv.swap_apply_of_ne_of_ne u1 u2]
    by_cases v1 : v = p
    · subst v1; rw [Equiv.swap_apply_left, A.adj_comm u, A.adj_comm u]; exact out u hu u1 u2
    by_cases v2 : v = q
    · subst v2
      rw [Equiv.swap_apply_right, A.adj_comm u, A.adj_comm u]; exact (out u hu u1 u2).symm
    rw [Equiv.swap_apply_of_ne_of_ne v1 v2]
  · rintro ⟨s, s1, s2⟩
    have hcom : ∀ x, x ≠ q → #{u | A.Adj x u ∧ A.Adj q u} ≤ 1 := fun x hx => by
      rw [card_le_one]; intro u hu v hv
      simp only [mem_filter, mem_univ, true_and] at hu hv
      exact (hA.quad x q u v hu.1 hu.2.symm hv.1 hv.2.symm).resolve_left hx
    obtain ⟨x, hx⟩ := card_pos.1 (show
        0 < #((({u | A.Adj p u} : Finset V) \ ({u | A.Adj p u ∧ A.Adj q u} : Finset V)).erase q) by
      have h1 := le_card_sdiff ({u | A.Adj p u ∧ A.Adj q u} : Finset V) {u | A.Adj p u}
      have h2 := pred_card_le_card_erase
        (s := ({u | A.Adj p u} : Finset V) \ ({u | A.Adj p u ∧ A.Adj q u} : Finset V)) (a := q)
      have h3 := hcom p hpq
      rw [hA.deg] at h1; omega)
    simp only [mem_erase, mem_sdiff, mem_filter, mem_univ, true_and, not_and] at hx
    obtain ⟨hxq, hpx, hqx⟩ := hx
    have hqx := hqx hpx
    have hxS : x ∈ S := mem_pairSet.2 ⟨hpx.ne', hxq, fun h => hqx (h.1 hpx)⟩
    have hsx : s x ∈ S := by
      by_contra h1
      have := s.injective (s1 _ h1); rw [this] at h1; exact h1 hxS
    have swx : Equiv.swap p q (s x) = s x := Equiv.swap_apply_of_ne_of_ne
      (fun h1 => hpS (h1 ▸ hsx)) fun h1 => hqS (h1 ▸ hsx)
    obtain ⟨l, hl, l', hl', hll⟩ := one_lt_card.1 (show
        1 < #((({u | A.Adj x u} : Finset V) \ ({u | A.Adj x u ∧ A.Adj q u} : Finset V)).erase p) by
      have h1 := le_card_sdiff ({u | A.Adj x u ∧ A.Adj q u} : Finset V) {u | A.Adj x u}
      have h2 := pred_card_le_card_erase
        (s := ({u | A.Adj x u} : Finset V) \ ({u | A.Adj x u ∧ A.Adj q u} : Finset V)) (a := p)
      have h3 := hcom x hxq
      rw [hA.deg] at h1; omega)
    have pt : ∀ l ∈ (({u | A.Adj x u} : Finset V) \ ({u | A.Adj x u ∧ A.Adj q u} : Finset V)).erase p,
        A.Adj x l ∧ A.Adj (s x) l := by
      intro l hl
      simp only [mem_erase, mem_sdiff, mem_filter, mem_univ, true_and, not_and] at hl
      obtain ⟨h1, h2, h3⟩ := hl
      have h3 := h3 h2
      have h4 : ¬ A.Adj p l := hA.tri p x l hpx h2
      have h5 : l ≠ q := by rintro rfl; exact hqx h2.symm
      have h6 : l ∉ S := fun h => (mem_pairSet.1 h).2.2 ⟨fun h => absurd h h4, fun h => absurd h h3⟩
      have h7 := (s2 x l).1 h2
      rw [SimpleGraph.comap_adj, swx, s1 l h6, Equiv.swap_apply_of_ne_of_ne h1 h5] at h7
      exact ⟨h2, h7⟩
    have e := eq_of_two hA hll (pt l hl).1 (pt l' hl').1 (pt l hl).2 (pt l' hl').2
    have h6 := (s2 x p).1 hpx.symm
    rw [SimpleGraph.comap_adj, swx, s1 p hpS, Equiv.swap_apply_left, ← e] at h6
    exact hqx h6.symm

/-- **Classification.** For `k ≥ 7`, a set of `2k-2` vertices can be restored in a second way
exactly when it is a pair set. -/
theorem restore_two_iff (hA : Moore A k) (hk : 7 ≤ k) (hS : #S = 2 * k - 2) :
    (∃ B : SimpleGraph V, Moore B k ∧ (∀ u v, u ∉ S → v ∉ S → (A.Adj u v ↔ B.Adj u v)) ∧
      ¬ ∃ s : Equiv.Perm V, (∀ v ∉ S, s v = v) ∧ ∀ u v, A.Adj u v ↔ B.Adj (s u) (s v)) ↔
    ∃ p q, p ≠ q ∧ S = pairSet A p q := by
  constructor
  · rintro ⟨B, hB, h, hn⟩
    by_contra hcon
    refine hn (restore hA hB hk (by omega) h fun hP => hcon ?_)
    obtain ⟨p, q, hpq, hsub⟩ := hP.subset hA (by omega)
    exact ⟨p, q, hpq, (eq_of_subset_of_card_le hsub (by rw [card_pairSet hA hpq, hS])).symm⟩
  · rintro ⟨p, q, hpq, rfl⟩
    exact restore_two hA (by omega) hpq

/-- Two Moore graphs of degree `k ≥ 7` with isomorphic induced subgraphs on all but at most `2k-3`
vertices are isomorphic, by an isomorphism that extends the given one. -/
theorem extend {W : Type*} [Fintype W] {H : SimpleGraph W} (hA : Moore A k) (hH : Moore H k)
    (hk : 7 ≤ k) (hS : #S ≤ 2 * k - 3) (hVW : Fintype.card V = Fintype.card W) (f : V → W)
    (hf : Set.InjOn f {v | v ∉ S})
    (h : ∀ u v, u ∉ S → v ∉ S → (A.Adj u v ↔ H.Adj (f u) (f v))) :
    ∃ φ : A ≃g H, ∀ v ∉ S, φ v = f v := by
  obtain ⟨g, hg⟩ := Finset.exists_equiv_extend_of_card_eq (α := V) (t := (univ : Finset W))
    (s := Sᶜ) (f := f) (by simpa using hVW) (subset_univ _) (by rw [coe_compl]; exact hf)
  let e : V ≃ W := g.trans (Equiv.subtypeUnivEquiv (by simp))
  have he : ∀ v ∉ S, e v = f v := fun v hv => hg v (by simpa using hv)
  have hB : Moore (H.comap e) k := by
    refine ⟨fun u v w h1 h2 h3 => hH.tri _ _ _ h1 h2 h3, fun u v p q h1 h2 h3 h4 => ?_, fun v => ?_,
      fun u v huv h => ?_⟩
    · rcases hH.quad _ _ _ _ h1 h2 h3 h4 with h | h
      · exact .inl (e.injective h)
      · exact .inr (e.injective h)
    · rw [← hH.deg (e v)]
      exact card_bij (fun u _ => e u) (by simp) (fun _ _ _ _ h => e.injective h)
        fun u hu => ⟨e.symm u, by simpa using hu, by simp⟩
    · obtain ⟨w, h1, h2⟩ := hH.diam (e u) (e v) (e.injective.ne huv) h
      exact ⟨e.symm w, by simpa using h1, by simpa using h2⟩
  obtain ⟨s, s1, s2⟩ := restore_unique hA hB hk hS fun u v hu hv => by
    rw [SimpleGraph.comap_adj, he u hu, he v hv]; exact h u v hu hv
  exact ⟨⟨s.trans e, fun {u v} => (s2 u v).symm⟩, fun v hv => by
    change e (s v) = f v; rw [s1 v hv, he v hv]⟩

/-- Degree 57: any 111 vertices can be restored in only one way. -/
theorem restore_57 (hA : Moore A 57) (hB : Moore B 57) (hS : #S ≤ 111)
    (h : ∀ u v, u ∉ S → v ∉ S → (A.Adj u v ↔ B.Adj u v)) :
    ∃ s : Equiv.Perm V, (∀ v ∉ S, s v = v) ∧ ∀ u v, A.Adj u v ↔ B.Adj (s u) (s v) :=
  restore_unique hA hB (by norm_num) (by omega) h

end ErasedVertices

import PetersenParity.Forced.Apart
/-! # Counting sparse patterns near the largest number of edges: placing points one at a time

`H` is a pattern on the points `W`, and `S` is the part of it that is already placed. -/
set_option linter.unusedSectionVars false
namespace PetersenParity.Near
open Finset Classical
variable {W : Type*} [Fintype W] {H : SimpleGraph W}

/-- The number of neighbours of `v` in `S`. -/
noncomputable def d (H : SimpleGraph W) (S : Finset W) (v : W) : ℕ := (S.filter fun w => H.Adj v w).card

/-- The number of lines inside `S`. -/
noncomputable def e (H : SimpleGraph W) (S : Finset W) : ℕ := (∑ v ∈ S, d H S v) / 2

theorem sum_insert_d {S : Finset W} {v : W} (hv : v ∉ S) :
    ∑ w ∈ insert v S, d H (insert v S) w = ∑ w ∈ S, d H S w + 2 * d H S v := by
  have h1 : d H (insert v S) v = d H S v := by simp [d, filter_insert]
  have h2 : ∀ w ∈ S, d H (insert v S) w = d H S w + if H.Adj w v then 1 else 0 := by
    intro w _
    unfold d
    rw [filter_insert]
    split_ifs with h
    · rw [card_insert_of_notMem (by simp [hv])]
    · rfl
  have h3 : ∑ w ∈ S, (if H.Adj w v then 1 else 0) = d H S v := by
    rw [← card_filter]; unfold d; congr 1; ext w; simp [H.adj_comm]
  rw [sum_insert hv, h1, sum_congr rfl h2, sum_add_distrib, h3]; ring

theorem even_sum (S : Finset W) : Even (∑ v ∈ S, d H S v) := by
  induction S using Finset.induction_on with
  | empty => simp
  | insert v S hv ih => rw [sum_insert_d hv]; exact ih.add (even_two_mul _)

theorem e_insert {S : Finset W} {v : W} (hv : v ∉ S) : e H (insert v S) = e H S + d H S v := by
  unfold e; rw [sum_insert_d hv]; omega

theorem two_e (S : Finset W) : 2 * e H S = ∑ v ∈ S, d H S v := by
  have := even_sum (H := H) S; unfold e; obtain ⟨r, hr⟩ := this; omega

/-- Any `s` points span at most `s + 3` lines. -/
def Three (H : SimpleGraph W) : Prop := ∀ S : Finset W, e H S ≤ S.card + 3

theorem ball (g : Girth5 H) (S : Finset W) {u : W} (hu : u ∈ S) : 1 + ∑ y ∈ S.filter (fun y => H.Adj u y), d H S y ≤ S.card := by
  let N := S.filter fun y => H.Adj u y
  let f : W → Finset W := fun y => (S.filter fun w => H.Adj y w).erase u
  have mN : ∀ {y}, y ∈ N ↔ y ∈ S ∧ H.Adj u y := by simp [N]
  have mf : ∀ {y w}, w ∈ f y ↔ w ≠ u ∧ w ∈ S ∧ H.Adj y w := by simp [f]
  have h1 : ∀ y ∈ N, (f y).card + 1 = d H S y := fun y hy => card_erase_add_one (by
    simp only [mem_filter]; exact ⟨hu, (mN.1 hy).2.symm⟩)
  have dis : (N : Set W).PairwiseDisjoint f := by
    intro y hy y' hy' ne
    rw [Function.onFun, disjoint_left]
    intro w hw hw'
    exact ne (g.uniq (mf.1 hw).1.symm (mN.1 hy).2.symm (mf.1 hw).2.2 (mN.1 hy').2.symm (mf.1 hw').2.2)
  have h2 : (insert u (N ∪ N.biUnion f)).card = 1 + (N.card + ∑ y ∈ N, (f y).card) := by
    rw [card_insert_of_notMem, card_union_of_disjoint, card_biUnion dis, add_comm]
    · rw [disjoint_left]
      intro w hw hw'
      obtain ⟨y, hy, hw'⟩ := mem_biUnion.1 hw'
      exact g.tri (mN.1 hy).2 (mf.1 hw').2.2 (mN.1 hw).2.symm
    · simp only [mem_union, mem_biUnion, not_or, not_exists, not_and]
      exact ⟨fun h => H.irrefl (mN.1 h).2, fun y _ h => (mf.1 h).1 rfl⟩
  have h3 : insert u (N ∪ N.biUnion f) ⊆ S := by
    intro w hw
    simp only [mem_insert, mem_union, mem_biUnion] at hw
    rcases hw with rfl | h | ⟨y, _, h⟩
    · exact hu
    · exact (mN.1 h).1
    · exact (mf.1 h).2.1
  have h4 := card_le_card h3
  rw [h2, card_eq_sum_ones, ← sum_add_distrib] at h4
  rw [sum_congr rfl fun y hy => (h1 y hy).symm]
  rw [sum_congr rfl fun y _ => add_comm _ 1]
  exact h4

theorem ball_three (g : Girth5 H) (S : Finset W) {u : W} (hu : u ∈ S) (h : 3 ≤ d H S u) (h' : ∀ y ∈ S, H.Adj u y → 3 ≤ d H S y) :
    10 ≤ S.card := by
  have h1 := ball g S hu
  have h2 : (S.filter fun y => H.Adj u y).card * 3 ≤ ∑ y ∈ S.filter (fun y => H.Adj u y), d H S y := by
    rw [← smul_eq_mul]; exact card_nsmul_le_sum _ _ _ fun y hy => h' y (mem_filter.1 hy).1 (mem_filter.1 hy).2
  have : (S.filter fun y => H.Adj u y).card = d H S u := rfl
  omega

/-- The sum of the degrees when the points outside `A` have at least three neighbours. -/
theorem sum_bound (hT : Three H) {A S : Finset W} (hA : A ⊆ S) (h : ∀ v ∈ S \ A, 3 ≤ d H S v) :
    3 * (S.card - A.card) + ∑ v ∈ A, d H S v ≤ 2 * S.card + 6 := by
  have h1 := hT S
  have h2 := two_e (H := H) S
  rw [← sum_sdiff hA] at h2
  have h3 := card_nsmul_le_sum _ (fun v => d H S v) _ h
  rw [smul_eq_mul, card_sdiff_of_subset hA] at h3
  have := card_le_card hA
  omega

theorem peel_one (g : Girth5 H) (hT : Three H) {a : W} {S : Finset W} (ha : a ∈ S) (hS : S ≠ {a}) :
    ∃ v ∈ S \ {a}, d H S v ≤ 2 := by
  by_contra c
  push Not at c
  have hA : ({a} : Finset W) ⊆ S := singleton_subset_iff.2 ha
  have h1 := sum_bound hT hA fun v hv => c v hv
  rw [card_singleton, sum_singleton] at h1
  have h2 : 1 < S.card := by
    by_contra h
    exact hS (eq_singleton_iff_unique_mem.2 ⟨ha, fun x hx => card_le_one.1 (not_lt.1 h) x hx a ha⟩)
  by_cases h : ∃ u ∈ S, u ≠ a ∧ ¬ H.Adj a u
  · obtain ⟨u, hu, hua, hn⟩ := h
    have := ball_three g S hu (c u (by simp [hu, hua])) fun y hy hy' => c y (by
      simp only [mem_sdiff, mem_singleton]; exact ⟨hy, fun e => hn (e ▸ hy'.symm)⟩)
    omega
  · push Not at h
    obtain ⟨u, hu, hua⟩ := exists_mem_ne h2 a
    have h3 := c u (by simp [hu, hua])
    have : ∃ y ∈ S.filter (fun w => H.Adj u w), y ≠ a := exists_mem_ne (by unfold d at h3; omega) a
    obtain ⟨y, hy, hya⟩ := this
    rw [mem_filter] at hy
    exact g.tri (h u hu hua) hy.2 (h y hy.1 hya).symm

theorem peel_none (g : Girth5 H) (hT : Three H) {S : Finset W} (hS : S.Nonempty) : ∃ v ∈ S, d H S v ≤ 2 := by
  by_contra c
  push Not at c
  have h1 := sum_bound hT (empty_subset S) fun v hv => c v (mem_sdiff.1 hv).1
  obtain ⟨u, hu⟩ := hS
  have := ball_three g S hu (c u hu) fun y hy _ => c y hy
  simp at h1
  omega

theorem peel_two (g : Girth5 H) (hT : Three H) {a b : W} (ab : a ≠ b) (hab : ¬ H.Adj a b) {S : Finset W} (ha : a ∈ S) (hb : b ∈ S)
    (hS : S ≠ {a, b}) : ∃ v ∈ S \ {a, b}, d H S v ≤ 2 := by
  by_contra c
  push Not at c
  have c' : ∀ v ∈ S, v ≠ a → v ≠ b → 3 ≤ d H S v := fun v h h1 h2 => c v (by simp [h, h1, h2])
  have hA : ({a, b} : Finset W) ⊆ S := by intro x hx; rcases mem_insert.1 hx with rfl | h; exacts [ha, mem_singleton.1 h ▸ hb]
  have h1 := sum_bound hT hA fun v hv => c v hv
  rw [card_pair ab, sum_pair ab] at h1
  obtain ⟨o, ho, oa⟩ : ∃ o ∈ S \ {a, b}, True := by
    by_contra h
    push Not at h
    exact hS (Subset.antisymm (fun x hx => by by_contra h'; exact h x (mem_sdiff.2 ⟨hx, h'⟩)) hA)
  have mem : ∀ {v}, v ∈ S \ {a, b} → v ∈ S ∧ v ≠ a ∧ v ≠ b := fun hv => by simpa using hv
  obtain ⟨oS, oa, ob⟩ := mem ho
  -- the part without `a` and `b`
  have hU : S.card + 2 ≤ 10 + 2 := by
    have q1 : S = insert a (insert b (S \ {a, b})) := by
      ext x; simp only [mem_insert, mem_sdiff, mem_singleton]; constructor
      · intro hx; tauto
      · rintro (rfl | rfl | h); exacts [ha, hb, h.1]
    have b1 : b ∉ S \ {a, b} := by simp
    have a1 : a ∉ insert b (S \ {a, b}) := by simp [ab]
    have e1 := e_insert (H := H) b1
    have e2 := e_insert (H := H) a1
    have i1 : d H (S \ {a, b}) b = d H S b := by
      unfold d; congr 1; ext x; simp only [mem_filter, mem_sdiff, mem_insert, mem_singleton]
      exact ⟨fun h => ⟨h.1.1, h.2⟩, fun h => ⟨⟨h.1, by rintro (rfl | rfl); exacts [hab h.2.symm, H.irrefl h.2]⟩, h.2⟩⟩
    have i2 : d H (insert b (S \ {a, b})) a = d H S a := by
      unfold d; congr 1; ext x; simp only [mem_filter, mem_sdiff, mem_insert, mem_singleton]
      constructor
      · rintro ⟨rfl | h, h'⟩; exacts [⟨hb, h'⟩, ⟨h.1, h'⟩]
      · rintro ⟨h, h'⟩
        refine ⟨Or.inr ⟨h, ?_⟩, h'⟩
        rintro (rfl | rfl); exacts [H.irrefl h', hab h']
    rw [← q1] at e2
    have t := hT (S \ {a, b})
    rw [card_sdiff_of_subset hA, card_pair ab] at t
    have t2 := two_e (H := H) S
    rw [← sum_sdiff hA, sum_pair ab] at t2
    have t3 := card_nsmul_le_sum (S \ {a, b}) (fun v => d H S v) 3 c
    rw [smul_eq_mul, card_sdiff_of_subset hA, card_pair ab] at t3
    have := card_le_card hA
    rw [card_pair ab] at this
    omega
  have far : ∀ u ∈ S \ {a, b}, ¬ H.Adj a u → ¬ H.Adj b u → 10 ≤ S.card := fun u hu n1 n2 =>
    ball_three g S (mem hu).1 (c u hu) fun y hy hy' => c' y hy (fun e => n1 (e ▸ hy'.symm)) fun e => n2 (e ▸ hy'.symm)
  have cU : (S \ {a, b}).card = S.card - 2 := by rw [card_sdiff_of_subset hA, card_pair ab]
  -- if some point is joined to neither `a` nor `b`
  by_cases h : ∃ u ∈ S \ {a, b}, ¬ H.Adj a u ∧ ¬ H.Adj b u
  · obtain ⟨u, hu, n1, n2⟩ := h
    have h10 := far u hu n1 n2
    have h10 : S.card = 10 := by omega
    -- every such point has a common neighbour with each of `a` and `b`
    have reach : ∀ x ∈ ({a, b} : Finset W), ∀ u ∈ S \ {a, b}, ¬ H.Adj a u → ¬ H.Adj b u → ∃ y ∈ S, H.Adj u y ∧ H.Adj y x := by
      intro x hx u hu n1 n2
      by_contra no
      push Not at no
      have hxS := hA hx
      have b1 := ball g (S.erase x) (u := u) (mem_erase.2 ⟨by rintro rfl; exact (mem_sdiff.1 hu).2 hx, (mem hu).1⟩)
      have xu : ¬ H.Adj u x := by
        rcases mem_insert.1 hx with rfl | h
        · exact fun e => n1 e.symm
        · rw [mem_singleton.1 h]; exact fun e => n2 e.symm
      have q : (S.erase x).filter (fun y => H.Adj u y) = S.filter fun y => H.Adj u y := by
        ext y; simp only [mem_filter, mem_erase]; exact ⟨fun h => ⟨h.1.2, h.2⟩, fun h => ⟨⟨by rintro rfl; exact xu h.2, h.1⟩, h.2⟩⟩
      have q' : ∀ y ∈ S.filter (fun y => H.Adj u y), 3 ≤ d H (S.erase x) y := by
        intro y hy
        rw [mem_filter] at hy
        refine (c' y hy.1 (fun e => n1 (e ▸ hy.2.symm)) fun e => n2 (e ▸ hy.2.symm)).trans (le_of_eq ?_)
        unfold d; congr 1; ext w; simp only [mem_filter, mem_erase]
        exact ⟨fun h => ⟨⟨by rintro rfl; exact no y hy.1 hy.2 h.2, h.1⟩, h.2⟩, fun h => ⟨h.1.2, h.2⟩⟩
      rw [q] at b1
      have q2 := card_nsmul_le_sum _ (fun y => d H (S.erase x) y) _ q'
      have q3 : 3 ≤ (S.filter fun y => H.Adj u y).card := c u hu
      rw [smul_eq_mul] at q2
      rw [card_erase_of_mem hxS] at b1
      omega
    obtain ⟨p, hp, _, pa⟩ := reach a (by simp) u hu n1 n2
    obtain ⟨q, hq, _, qb⟩ := reach b (by simp) u hu n1 n2
    have da : 1 ≤ d H S a := card_pos.2 ⟨p, mem_filter.2 ⟨hp, pa.symm⟩⟩
    have db : 1 ≤ d H S b := card_pos.2 ⟨q, mem_filter.2 ⟨hq, qb.symm⟩⟩
    have da1 : d H S a = 1 := by omega
    have db1 : d H S b = 1 := by omega
    have pS : p ∈ S \ {a, b} := by
      simp only [mem_sdiff, mem_insert, mem_singleton]; exact ⟨hp, by rintro (rfl | rfl); exacts [H.irrefl pa, hab pa.symm]⟩
    have onlyp : ∀ y ∈ S, H.Adj a y → y = p := fun y hy h => card_le_one.1 (le_of_eq da1) y (mem_filter.2 ⟨hy, h⟩) p (mem_filter.2 ⟨hp, pa.symm⟩)
    have onlyq : ∀ y ∈ S, H.Adj b y → y = q := fun y hy h => card_le_one.1 (le_of_eq db1) y (mem_filter.2 ⟨hy, h⟩) q (mem_filter.2 ⟨hq, qb.symm⟩)
    have sub : (S \ {a, b}) \ {p, q} ⊆ S.filter fun w => H.Adj p w := by
      intro w hw
      obtain ⟨hw1, hw2⟩ := mem_sdiff.1 hw
      simp only [mem_insert, mem_singleton, not_or] at hw2
      obtain ⟨y, hy, h1, h2⟩ := reach a (by simp) w hw1 (fun h => hw2.1 (onlyp w (mem hw1).1 h)) fun h => hw2.2 (onlyq w (mem hw1).1 h)
      rw [onlyp y hy h2.symm] at h1
      exact mem_filter.2 ⟨(mem hw1).1, h1.symm⟩
    have s1 := card_le_card sub
    have s2 := le_card_sdiff ({p, q} : Finset W) (S \ {a, b})
    have s3 : ({p, q} : Finset W).card ≤ 2 := card_le_two
    have s4 : d H S p ≤ 3 := by
      have t2 := two_e (H := H) S
      have t1 := hT S
      rw [← sum_sdiff hA, sum_pair ab, ← add_sum_erase _ _ pS] at t2
      have t3 := card_nsmul_le_sum ((S \ {a, b}).erase p) (fun v => d H S v) 3 fun v hv => c v (mem_of_mem_erase hv)
      rw [smul_eq_mul, card_erase_of_mem pS] at t3
      omega
    have : (S.filter fun w => H.Adj p w).card = d H S p := rfl
    omega
  · push Not at h
    have all : ∀ u ∈ S \ {a, b}, H.Adj a u ∨ H.Adj b u := fun u hu => by
      by_contra h'; push Not at h'; exact h'.2 (h u hu h'.1)
    have cov : (S \ {a, b}).card ≤ d H S a + d H S b := by
      refine (card_le_card (t := (S.filter fun w => H.Adj a w) ∪ S.filter fun w => H.Adj b w) fun u hu => ?_).trans (card_union_le _ _)
      rw [mem_union, mem_filter, mem_filter]
      exact (all u hu).imp (fun h => ⟨(mem hu).1, h⟩) fun h => ⟨(mem hu).1, h⟩
    have c7 : S.card ≤ 7 := by
      have := card_le_card hA; rw [card_pair ab] at this; omega
    -- a neighbour of `o` besides `a` and `b`
    have key : ∀ o ∈ S \ {a, b}, H.Adj a o ∧ H.Adj b o := by
      intro o ho
      have bl := ball g S (mem ho).1
      have o3 : 3 ≤ (S.filter fun y => H.Adj o y).card := c o ho
      have gen : ∀ x y : W, x ∈ S → x ≠ y → (∀ v ∈ S, v ≠ x → v ≠ y → 3 ≤ d H S v) → H.Adj o x → ¬ H.Adj o y → 1 ≤ d H S x → False := by
        intro x y hx xy cc ox oy dx
        have m : x ∈ S.filter fun y => H.Adj o y := mem_filter.2 ⟨hx, ox⟩
        rw [← add_sum_erase _ _ m] at bl
        have t3 := card_nsmul_le_sum ((S.filter fun y => H.Adj o y).erase x) (fun v => d H S v) 3 fun v hv => cc v (mem_filter.1 (mem_of_mem_erase hv)).1
          (ne_of_mem_erase hv) (fun e => oy (e ▸ (mem_filter.1 (mem_of_mem_erase hv)).2))
        rw [smul_eq_mul, card_erase_of_mem m] at t3
        omega
      have pos : ∀ x, H.Adj o x → 1 ≤ d H S x := fun x h => card_pos.2 ⟨o, mem_filter.2 ⟨(mem ho).1, h.symm⟩⟩
      rcases all o ho with h1 | h1
      · refine ⟨h1, ?_⟩
        by_contra h2
        exact gen a b ha ab c' h1.symm (fun h => h2 h.symm) (pos a h1.symm)
      · refine ⟨?_, h1⟩
        by_contra h2
        exact gen b a hb ab.symm (fun v h h1 h2 => c' v h h2 h1) h1.symm (fun h => h2 h.symm) (pos b h1.symm)
    have o3 : 2 < (S.filter fun y => H.Adj o y).card := c o ho
    have : ∃ y ∈ S.filter (fun y => H.Adj o y), y ∉ ({a, b} : Finset W) := exists_mem_notMem_of_card_lt_card (lt_of_le_of_lt card_le_two o3)
    obtain ⟨y, hy, hy'⟩ := this
    rw [mem_filter] at hy
    exact g.tri (key o ho).1 hy.2 (key y (mem_sdiff.2 ⟨hy.1, hy'⟩)).1.symm
end PetersenParity.Near

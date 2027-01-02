import Mathlib

/-!
# Generalised quadrangles

`quadrangle_eq`: two generalised quadrangles of order `(s, t)` on the same points are equal if at
every point fewer than half of the `t + 1` lines of the first are missing from the second.
-/

namespace Forced

open Finset

variable {P : Type*} [DecidableEq P]

/-- A generalised quadrangle of order `(s, t)`, given by its lines as sets of points. -/
structure GQ (L : Finset (Finset P)) (s t : ℕ) : Prop where
  size : ∀ l ∈ L, #l = s + 1
  deg : ∀ p, #{l ∈ L | p ∈ l} = t + 1
  one : ∀ l ∈ L, ∀ n ∈ L, l ≠ n → #(l ∩ n) ≤ 1
  proj : ∀ p, ∀ l ∈ L, p ∉ l → ∃! q, q ∈ l ∧ ∃ n ∈ L, p ∈ n ∧ q ∈ n

variable {L L' : Finset (Finset P)} {s t m : ℕ}

theorem GQ.line_eq (h : GQ L s t) {l n : Finset P} (hl : l ∈ L) (hn : n ∈ L) {p q : P} (hpq : p ≠ q)
    (h1 : p ∈ l) (h2 : q ∈ l) (h3 : p ∈ n) (h4 : q ∈ n) : l = n := by
  by_contra hne
  have := h.one l hl n hn hne
  rw [card_le_one] at this
  exact hpq (this p (mem_inter.2 ⟨h1, h3⟩) q (mem_inter.2 ⟨h2, h4⟩))

/-- No triangles: a point joined to two points of a line is on the line. -/
theorem GQ.no_triangle (h : GQ L s t) {l : Finset P} (hl : l ∈ L) {p q r : P} (hqr : q ≠ r)
    (hq : q ∈ l) (hr : r ∈ l) (h1 : ∃ n ∈ L, p ∈ n ∧ q ∈ n) (h2 : ∃ n ∈ L, p ∈ n ∧ r ∈ n) : p ∈ l := by
  by_contra hp
  obtain ⟨_, _, hu⟩ := h.proj p l hl hp
  exact hqr ((hu q ⟨hq, h1⟩).trans (hu r ⟨hr, h2⟩).symm)

/-- Points joined in `L` are joined in `L'`. -/
theorem joined (h : GQ L s t) (h' : GQ L' s t) (hm : ∀ p, #{l ∈ L' \ L | p ∈ l} ≤ m)
    (hmt : 2 * m < t + 1) {x y : P} (hxy : x ≠ y) (hj : ∃ l ∈ L, x ∈ l ∧ y ∈ l) :
    ∃ l ∈ L', x ∈ l ∧ y ∈ l := by
  by_contra hn
  push Not at hn
  obtain ⟨l, hl, hxl, hyl⟩ := hj
  -- each line `a` of `L'` on `x` is matched with a line `b` of `L'` on `y`
  have ex : ∀ a ∈ ({a ∈ L' | x ∈ a} : Finset _), ∃ b ∈ L', y ∈ b ∧ ∃ z, z ∈ a ∧ z ∈ b := by
    intro a ha
    rw [mem_filter] at ha
    obtain ⟨z, ⟨hz, b, hb, hyb, hzb⟩, -⟩ := h'.proj y a ha.1 (hn a ha.1 ha.2)
    exact ⟨b, hb, hyb, z, hz, hzb⟩
  choose! f hf using ex
  have finj : Set.InjOn f ({a ∈ L' | x ∈ a} : Finset _) := by
    intro a ha a' ha' e
    obtain ⟨hb, hyb, z, hza, hzb⟩ := hf a ha
    obtain ⟨-, -, z', hza', hzb'⟩ := hf a' ha'
    rw [← e] at hzb'
    have ha := mem_filter.1 ha
    have ha' := mem_filter.1 ha'
    have hxb : x ∉ f a := fun hx => hn _ hb hx hyb
    have hzz : z = z' := by
      by_contra hne
      exact hxb (h'.no_triangle hb hne hzb hzb' ⟨a, ha.1, ha.2, hza⟩ ⟨a', ha'.1, ha'.2, hza'⟩)
    subst hzz
    exact h'.line_eq ha.1 ha'.1 (fun h => hxb (by rw [h]; exact hzb)) ha.2 hza ha'.2 hza'
  have cov : ({a ∈ L' | x ∈ a} : Finset _) ⊆
      {a ∈ L' \ L | x ∈ a} ∪ {a ∈ {a ∈ L' | x ∈ a} | f a ∈ L' \ L} := by
    intro a ha
    obtain ⟨hb, hyb, z, hza, hzb⟩ := hf a ha
    have ha1 := mem_filter.1 ha
    simp only [mem_union, mem_filter, mem_sdiff]
    by_contra hc
    rw [not_or] at hc
    have haL : a ∈ L := by by_contra h0; exact hc.1 ⟨⟨ha1.1, h0⟩, ha1.2⟩
    have hbL : f a ∈ L := by by_contra h0; exact hc.2 ⟨ha1, hb, h0⟩
    have hzl : z ∈ l := h.no_triangle hl hxy hxl hyl ⟨a, haL, hza, ha1.2⟩ ⟨f a, hbL, hzb, hyb⟩
    have hzx : z ≠ x := by rintro rfl; exact hn _ hb hzb hyb
    have : a = l := h.line_eq haL hl hzx hza ha1.2 hzl hxl
    exact hn a ha1.1 ha1.2 (this ▸ hyl)
  have c1 := card_le_card cov
  have c2 := card_union_le {a ∈ L' \ L | x ∈ a} {a ∈ {a ∈ L' | x ∈ a} | f a ∈ L' \ L}
  have c3 : #{a ∈ {a ∈ L' | x ∈ a} | f a ∈ L' \ L} ≤ #{l ∈ L' \ L | y ∈ l} := by
    refine card_le_card_of_injOn f (fun a ha => ?_) (finj.mono fun a ha => (mem_filter.1 ha).1)
    have ha := mem_filter.1 ha
    exact mem_coe.2 (mem_filter.2 ⟨ha.2, (hf a ha.1).2.1⟩)
  rw [h'.deg x] at c1
  have := hm x
  have := hm y
  omega

theorem GQ.sub (h : GQ L s t) (h' : GQ L' s t) (hm : ∀ p, #{l ∈ L' \ L | p ∈ l} ≤ m)
    (hmt : 2 * m < t + 1) (hs : 1 ≤ s) : L ⊆ L' := by
  intro l hl
  obtain ⟨x, hx, y, hy, hxy⟩ := one_lt_card.1 (show 1 < #l by rw [h.size l hl]; omega)
  obtain ⟨n, hn, hxn, hyn⟩ := joined h h' hm hmt hxy ⟨l, hl, hx, hy⟩
  have : l ⊆ n := by
    intro z hz
    by_cases hzx : z = x
    · exact hzx ▸ hxn
    by_cases hzy : z = y
    · exact hzy ▸ hyn
    exact h'.no_triangle hn hxy hxn hyn (joined h h' hm hmt hzx ⟨l, hl, hz, hx⟩)
      (joined h h' hm hmt hzy ⟨l, hl, hz, hy⟩)
  rw [eq_of_subset_of_card_le this (by rw [h.size l hl, h'.size n hn])]
  exact hn

/-- **Two quadrangles of order `(s, t)` on the same points that differ in fewer than half of the
lines at each point are equal.** -/
theorem quadrangle_eq (h : GQ L s t) (h' : GQ L' s t) (hs : 1 ≤ s)
    (hm : ∀ p, 2 * #{l ∈ L' \ L | p ∈ l} < t + 1) : L = L' := by
  have hm' : ∀ p, #{l ∈ L' \ L | p ∈ l} ≤ t / 2 := fun p => by have := hm p; omega
  have a := h.sub h' hm' (by omega) hs
  refine eq_of_subset_of_card_le a ?_
  -- equal numbers of lines at each point, so nothing is left over
  by_contra hc
  obtain ⟨l, hl', hl⟩ := exists_mem_notMem_of_card_lt_card (not_le.1 hc)
  obtain ⟨x, hx⟩ := card_pos.1 (show 0 < #l by rw [h'.size l hl']; omega)
  have h1 : {l ∈ L | x ∈ l} ⊂ {l ∈ L' | x ∈ l} :=
    Finset.ssubset_iff_subset_ne.2 ⟨filter_subset_filter _ a, fun e => hl (by
      have : l ∈ ({l ∈ L' | x ∈ l} : Finset _) := by simp [hl', hx]
      rw [← e] at this; exact (mem_filter.1 this).1)⟩
  have := card_lt_card h1
  rw [h.deg, h'.deg] at this
  omega

end Forced

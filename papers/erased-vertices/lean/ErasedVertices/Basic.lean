import Mathlib

/-!
# Erased vertices of a Moore graph: definitions and counting

`A` and `B` are Moore graphs of degree `k` on the same vertex set, and `S` is a set of vertices.
They agree outside `S`. Vertices outside `S` are called points.
-/

set_option linter.unusedSectionVars false

namespace ErasedVertices

open Finset
open scoped Classical

variable {V : Type*} [Fintype V]

/-- A Moore graph of diameter two and degree `k`. -/
structure Moore (G : SimpleGraph V) (k : ℕ) : Prop where
  tri : ∀ u v w, G.Adj u v → G.Adj v w → ¬ G.Adj u w
  quad : ∀ u v p q, G.Adj u p → G.Adj p v → G.Adj u q → G.Adj q v → u = v ∨ p = q
  deg : ∀ v, #{u | G.Adj v u} = k
  diam : ∀ u v, u ≠ v → ¬ G.Adj u v → ∃ w, G.Adj u w ∧ G.Adj w v

/-- The two graphs have the same edges outside `S`. -/
def Agree (A B : SimpleGraph V) (S : Finset V) : Prop :=
  ∀ u v, u ∉ S → v ∉ S → (A.Adj u v ↔ B.Adj u v)

/-- The trace of `x`: its neighbours outside `S`. -/
noncomputable def C (G : SimpleGraph V) (S : Finset V) (x : V) : Finset V := {p | p ∉ S ∧ G.Adj x p}

/-- The neighbours of `x` inside `S`. -/
noncomputable def I (G : SimpleGraph V) (S : Finset V) (x : V) : Finset V := {y ∈ S | G.Adj x y}

variable {A B G : SimpleGraph V} {S : Finset V} {k : ℕ}

@[simp] theorem mem_C {x p : V} : p ∈ C G S x ↔ p ∉ S ∧ G.Adj x p := by simp [C]
@[simp] theorem mem_I {x y : V} : y ∈ I G S x ↔ y ∈ S ∧ G.Adj x y := by simp [I]

theorem Agree.symm (h : Agree A B S) : Agree B A S := fun u v hu hv => (h u v hu hv).symm

theorem card_C_add (hG : Moore G k) (x : V) : #(C G S x) + #(I G S x) = k := by
  rw [← hG.deg x, ← card_union_of_disjoint]
  · congr 1; ext y; simp only [mem_union, mem_C, mem_I, mem_filter, mem_univ, true_and]; tauto
  · rw [disjoint_left]; intro y h1 h2; exact (mem_C.1 h1).1 (mem_I.1 h2).1

/-- A point has the same number of neighbours in `S` in both graphs. -/
theorem card_I_eq (hA : Moore A k) (hB : Moore B k) (h : Agree A B S) {p : V} (hp : p ∉ S) :
    #(I A S p) = #(I B S p) := by
  have e : C A S p = C B S p := by
    ext q; simp only [mem_C]; constructor <;> rintro ⟨h1, h2⟩
    · exact ⟨h1, (h p q hp h1).1 h2⟩
    · exact ⟨h1, (h p q hp h1).2 h2⟩
  have h1 := card_C_add (S := S) hA p
  have h2 := card_C_add (S := S) hB p
  rw [e] at h1; omega

/-- Two points with a common neighbour in `S` in one graph have one in the other. -/
theorem share (hA : Moore A k) (hB : Moore B k) (h : Agree A B S) {p q y : V} (hp : p ∉ S)
    (hq : q ∉ S) (hpq : p ≠ q) (hy : y ∈ S) (h1 : B.Adj y p) (h2 : B.Adj y q) :
    ∃ x ∈ S, A.Adj x p ∧ A.Adj x q := by
  have hn : ¬ A.Adj p q := fun h3 => hB.tri p y q h1.symm h2 ((h p q hp hq).1 h3)
  obtain ⟨w, h3, h4⟩ := hA.diam p q hpq hn
  by_cases hw : w ∈ S
  · exact ⟨w, hw, h3.symm, h4⟩
  · rcases hB.quad p q w y ((h p w hp hw).1 h3) ((h w q hw hq).1 h4) h1.symm h2 with h5 | h5
    · exact absurd h5 hpq
    · exact absurd (h5 ▸ hy) hw

/-- Vertices with two common points are equal. -/
theorem eq_of_two (hG : Moore G k) {x y p q : V} (hpq : p ≠ q) (h1 : G.Adj x p) (h2 : G.Adj x q)
    (h3 : G.Adj y p) (h4 : G.Adj y q) : x = y :=
  (hG.quad p q x y h1.symm h2 h3.symm h4).resolve_left hpq

/-- A longest line `x`, in a set `D` of points with exactly one line (a member of `S`) through every
two points and no line containing all of `D`. -/
theorem longest (D S : Finset V) (R : V → V → Prop) (hD : 2 ≤ #D)
    (h1 : ∀ p ∈ D, ∀ q ∈ D, p ≠ q → ∃ x ∈ S, R x p ∧ R x q)
    (h2 : ∀ p q x y, p ≠ q → R x p → R x q → R y p → R y q → x = y)
    (h3 : ∀ x ∈ S, ∃ p ∈ D, ¬ R x p) :
    ∃ x ∈ S, 2 ≤ #{p ∈ D | R x p} ∧
      (∀ p ∈ D, ¬ R x p → #{p ∈ D | R x p} ≤ #{x ∈ S | R x p}) ∧
      (∀ p ∈ D, R x p → 2 ≤ #{x ∈ S | R x p}) ∧
      (∀ p ∈ D, #D - 1 ≤ #{x ∈ S | R x p} * (#{p ∈ D | R x p} - 1)) := by
  set t : V → ℕ := fun p => #{x ∈ S | R x p} with ht
  set c : V → ℕ := fun x => #{p ∈ D | R x p} with hc
  obtain ⟨p0, hp0, q0, hq0, hpq0⟩ := one_lt_card.1 (show 1 < #D by omega)
  obtain ⟨x0, hx0, hx1, hx2⟩ := h1 p0 hp0 q0 hq0 hpq0
  obtain ⟨x, hx, hmax⟩ := exists_max_image S c ⟨x0, hx0⟩
  have hc2 : 2 ≤ c x := by
    refine le_trans ?_ (hmax x0 hx0)
    exact one_lt_card.2 ⟨p0, by simp [hp0, hx1], q0, by simp [hq0, hx2], hpq0⟩
  obtain ⟨q, hq, hxq⟩ := h3 x hx
  -- a point off the longest line
  have off : ∀ p ∈ D, ¬ R x p → c x ≤ t p := by
    intro p hp hxp
    have hne : ∀ r ∈ ({r ∈ D | R x r} : Finset V), ∃ y ∈ S, R y p ∧ R y r := by
      intro r hr
      obtain ⟨hr1, hr2⟩ := mem_filter.1 hr
      exact h1 p hp r hr1 (by rintro rfl; exact hxp hr2)
    choose! y hy hy1 hy2 using hne
    refine card_le_card_of_injOn y (fun r hr => ?_) ?_
    · simp [hy r hr, hy1 r hr]
    · intro r hr r' hr' e
      by_contra hrr
      have := h2 r r' x (y r) hrr (mem_filter.1 hr).2 (mem_filter.1 hr').2 (hy2 r hr)
        (by rw [e]; exact hy2 r' hr')
      exact hxp (this ▸ hy1 r hr)
  have on : ∀ p ∈ D, R x p → 2 ≤ t p := by
    intro p hp hxp
    obtain ⟨y, hy, hy1, hy2⟩ := h1 p hp q hq (by rintro rfl; exact hxq hxp)
    exact one_lt_card.2 ⟨x, by simp [hx, hxp], y, by simp [hy, hy1], by rintro rfl; exact hxq hy2⟩
  have star : ∀ p ∈ D, #D - 1 ≤ t p * (c x - 1) := by
    intro p hp
    have hsub : D.erase p ⊆ ({y ∈ S | R y p} : Finset V).biUnion
        fun y => ({r ∈ D | R y r} : Finset V).erase p := by
      intro r hr
      obtain ⟨hr1, hr2⟩ := mem_erase.1 hr
      obtain ⟨y, hy, hy1, hy2⟩ := h1 p hp r hr2 (Ne.symm hr1)
      simp only [mem_biUnion, mem_filter, mem_erase]
      exact ⟨y, ⟨hy, hy1⟩, hr1, hr2, hy2⟩
    rw [← card_erase_of_mem hp]
    refine (card_le_card hsub).trans (card_biUnion_le_card_mul _ _ _ fun y hy => ?_)
    obtain ⟨hy1, hy2⟩ := mem_filter.1 hy
    rw [card_erase_of_mem (by simp [hp, hy2])]
    have := hmax y hy1
    simp only [hc] at this ⊢; omega
  exact ⟨x, hx, hc2, off, on, star⟩

/-- A lower bound for a sum whose terms are at least 2. -/
theorem sum_ge {D T : Finset V} {f : V → ℕ} (hT : T ⊆ D) (hf : ∀ p ∈ D, 2 ≤ f p) :
    ∑ p ∈ T, f p + 2 * (#D - #T) ≤ ∑ p ∈ D, f p := by
  have h1 := sum_sdiff (f := f) hT
  have h2 : #(D \ T) * 2 ≤ ∑ p ∈ D \ T, f p :=
    card_nsmul_le_sum _ _ _ fun p hp => hf p (mem_sdiff.1 hp).1
  have h3 := card_sdiff_add_card_eq_card hT
  omega

/-- **Lower count.** Let every two points of `D` lie on exactly one line (a member of `S`), with no
line containing `D`. Then there are at least `3(|D|-1)` incidences. If this is attained, or exceeded
by 1 with `|D| ≥ 6`, then all points but one are on one line. -/
theorem linear_space (D S : Finset V) (R : V → V → Prop) (hD : 2 ≤ #D)
    (h1 : ∀ p ∈ D, ∀ q ∈ D, p ≠ q → ∃ x ∈ S, R x p ∧ R x q)
    (h2 : ∀ p q x y, p ≠ q → R x p → R x q → R y p → R y q → x = y)
    (h3 : ∀ x ∈ S, ∃ p ∈ D, ¬ R x p) :
    3 ≤ #D ∧ 3 * (#D - 1) ≤ ∑ p ∈ D, #{x ∈ S | R x p} ∧
    (∑ p ∈ D, #{x ∈ S | R x p} ≤ 3 * (#D - 1) ∨
        (6 ≤ #D ∧ ∑ p ∈ D, #{x ∈ S | R x p} ≤ 3 * (#D - 1) + 1) →
      ∃ x ∈ S, ∃ q ∈ D, ¬ R x q ∧ #D - 1 ≤ #{x ∈ S | R x q} ∧
        ∀ p ∈ D, p ≠ q → R x p ∧ 2 ≤ #{x ∈ S | R x p}) := by
  obtain ⟨x, hx, hc2, off, on, star⟩ := longest D S R hD h1 h2 h3
  obtain ⟨q, hq, hxq⟩ := h3 x hx
  set t : V → ℕ := fun p => #{x ∈ S | R x p} with ht
  set c := #{p ∈ D | R x p} with hc
  have hsplit : ∑ p ∈ D, t p = ∑ p ∈ D with R x p, t p + ∑ p ∈ D with ¬ R x p, t p :=
    (sum_filter_add_sum_filter_not D (R x) t).symm
  have hcard : c + #{p ∈ D | ¬ R x p} = #D := card_filter_add_card_filter_not (s := D) (R x)
  have hoff1 : 1 ≤ #{p ∈ D | ¬ R x p} := card_pos.2 ⟨q, by simp [hq, hxq]⟩
  have s1 : c * 2 ≤ ∑ p ∈ D with R x p, t p :=
    card_nsmul_le_sum _ _ _ fun p hp => on p (mem_filter.1 hp).1 (mem_filter.1 hp).2
  have s2 : #{p ∈ D | ¬ R x p} * c ≤ ∑ p ∈ D with ¬ R x p, t p :=
    card_nsmul_le_sum _ _ _ fun p hp => off p (mem_filter.1 hp).1 (mem_filter.1 hp).2
  set o := #{p ∈ D | ¬ R x p} with ho
  have all : ∀ b, (∀ p ∈ D, b ≤ t p) → #D * b ≤ ∑ p ∈ D, t p := fun b hb => card_nsmul_le_sum _ _ _ hb
  change 3 ≤ #D ∧ 3 * (#D - 1) ≤ ∑ p ∈ D, t p ∧ (∑ p ∈ D, t p ≤ 3 * (#D - 1) ∨
    (6 ≤ #D ∧ ∑ p ∈ D, t p ≤ 3 * (#D - 1) + 1) →
    ∃ x ∈ S, ∃ q ∈ D, ¬ R x q ∧ #D - 1 ≤ t q ∧ ∀ p ∈ D, p ≠ q → R x p ∧ 2 ≤ t p)
  have two : c = 2 → #D * (#D - 1) ≤ ∑ p ∈ D, t p := fun h =>
    all (#D - 1) fun p hp => by have := star p hp; rw [h] at this; simpa using this
  refine ⟨by omega, ?_, fun hle => ?_⟩
  · by_cases h : c = 2
    · exact le_trans (Nat.mul_le_mul_right _ (by omega)) (two h)
    · obtain ⟨c', hc'⟩ := Nat.exists_eq_add_of_le (show 3 ≤ c by omega)
      obtain ⟨o', ho'⟩ := Nat.exists_eq_add_of_le hoff1
      rw [hsplit, show #D - 1 = c + o' by omega]
      rw [ho', hc'] at s2; rw [hc'] at s1 ⊢
      nlinarith [Nat.zero_le (o' * c')]
  · have ho1 : o = 1 := by
      by_contra hne
      obtain ⟨o', ho'⟩ := Nat.exists_eq_add_of_le (show 2 ≤ o by omega)
      by_cases h : c = 2
      · have h4 := two h
        obtain ⟨n, hn⟩ := Nat.exists_eq_add_of_le (show 4 ≤ #D by omega)
        rw [hn, show 4 + n - 1 = n + 3 by omega] at h4 hle
        have : ∑ p ∈ D, t p ≤ 3 * (n + 3) + 1 := by omega
        nlinarith
      -- every point of the longest line is on at most one other line
      have hL : ∑ p ∈ D with R x p, t p ≤ c * 2 := by
        obtain ⟨c', hc'⟩ := Nat.exists_eq_add_of_le (show 3 ≤ c by omega)
        rw [hsplit, show #D - 1 = c + o' + 1 by omega] at hle
        rw [ho', hc'] at s2
        rcases hle with hle | ⟨h6, hle⟩
        · rw [hc'] at hle ⊢; nlinarith [Nat.zero_le (o' * c')]
        · rcases Nat.eq_zero_or_pos c' with h0 | h0
          · have := all 3 fun p hp => by
              have := star p hp
              rw [hc', h0] at this
              change _ ≤ t p * 2 at this
              omega
            rw [hsplit] at this; omega
          · rw [hc'] at hle ⊢; nlinarith [Nat.zero_le (o' * c')]
      have hL2 : ∀ p ∈ D, R x p → t p = 2 := by
        intro p hp hxp
        by_contra h5
        have h6 := on p hp hxp
        have : ∑ p ∈ D with R x p, 2 < ∑ p ∈ D with R x p, t p :=
          sum_lt_sum (fun r hr => on r (mem_filter.1 hr).1 (mem_filter.1 hr).2)
            ⟨p, by simp [hp, hxp], by change 2 ≤ t p at h6; omega⟩
        rw [sum_const, smul_eq_mul] at this
        change c * 2 < _ at this
        omega
      obtain ⟨a, ha, b, hb, hab⟩ := one_lt_card.1 (show 1 < o by omega)
      obtain ⟨ha1, ha2⟩ := mem_filter.1 ha
      obtain ⟨hb1, hb2⟩ := mem_filter.1 hb
      have common : ∀ p ∈ D, R x p → ∃ y, R y p ∧ R y a ∧ R y b := by
        intro p hp hxp
        obtain ⟨y, hy, hy1, hy2⟩ := h1 p hp a ha1 (by rintro rfl; exact ha2 hxp)
        obtain ⟨z, hz, hz1, hz2⟩ := h1 p hp b hb1 (by rintro rfl; exact hb2 hxp)
        have hxy : x ≠ y := by rintro rfl; exact ha2 hy2
        have hxz : x ≠ z := by rintro rfl; exact hb2 hz2
        by_cases hyz : y = z
        · subst hyz; exact ⟨y, hy1, hy2, hz2⟩
        · have h5 : ({x, y, z} : Finset V) ⊆ ({x ∈ S | R x p} : Finset V) := by
            intro v hv
            simp only [mem_insert, mem_singleton] at hv
            rcases hv with rfl | rfl | rfl
            exacts [by simp [hx, hxp], by simp [hy, hy1], by simp [hz, hz1]]
          have h6 := card_le_card h5
          rw [card_eq_three.2 ⟨x, y, z, hxy, hxz, hyz, rfl⟩] at h6
          have := hL2 p hp hxp
          change 3 ≤ t p at h6; omega
      obtain ⟨l, hl, l', hl', hll⟩ := one_lt_card.1 (show 1 < c by omega)
      obtain ⟨hl1, hl2⟩ := mem_filter.1 hl
      obtain ⟨hl3, hl4⟩ := mem_filter.1 hl'
      obtain ⟨y, y1, y2, y3⟩ := common l hl1 hl2
      obtain ⟨z, z1, z2, z3⟩ := common l' hl3 hl4
      have hyz : y = z := h2 a b y z hab y2 y3 z2 z3
      subst hyz
      exact ha2 (h2 l l' y x hll y1 z1 hl2 hl4 ▸ y2)
    obtain ⟨q', hq'⟩ := card_eq_one.1 ho1
    have hqq : q = q' := by
      have : q ∈ ({p ∈ D | ¬ R x p} : Finset V) := by simp [hq, hxq]
      rw [hq'] at this; simpa using this
    subst hqq
    have hon : ∀ p ∈ D, p ≠ q → R x p := by
      intro p hp hne
      by_contra h
      have : p ∈ ({p ∈ D | ¬ R x p} : Finset V) := by simp [hp, h]
      rw [hq'] at this; exact hne (by simpa using this)
    have hq1 := off q hq hxq
    change c ≤ t q at hq1
    exact ⟨x, hx, q, hq, hxq, by omega, fun p hp hne => ⟨hon p hp hne, on p hp (hon p hp hne)⟩⟩

/-- **Upper count.** If the members of `W` share no point with `x`, the trace of `x` has few
incidences with `S`. -/
theorem upper (hG : Moore G k) {x : V} (hx : x ∈ S) (W : Finset V) (hW : W ⊆ S)
    (h0 : ∀ y ∈ W, y ≠ x ∧ ∀ p ∈ C G S x, ¬ G.Adj y p) :
    ∑ p ∈ C G S x, #{y ∈ S | G.Adj y p} + #W + 1 ≤ #(C G S x) + #S := by
  have e : ∑ p ∈ C G S x, #{y ∈ S | G.Adj y p} = ∑ y ∈ S, #{p ∈ C G S x | G.Adj y p} :=
    (sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow fun y p => G.Adj y p).symm
  have hxW : x ∉ W := fun h => (h0 x h).1 rfl
  have hsub : insert x W ⊆ S := insert_subset hx hW
  have h1 : ∑ y ∈ insert x W, #{p ∈ C G S x | G.Adj y p} ≤ #(C G S x) := by
    rw [sum_insert hxW, sum_eq_zero, add_zero]
    · exact card_filter_le _ _
    · intro y hy
      rw [card_eq_zero, filter_eq_empty_iff]
      exact fun p hp => (h0 y hy).2 p hp
  have h2 : ∑ y ∈ S \ insert x W, #{p ∈ C G S x | G.Adj y p} ≤ #(S \ insert x W) := by
    rw [card_eq_sum_ones]
    refine sum_le_sum fun y hy => ?_
    rw [card_le_one]
    intro p hp q hq
    simp only [mem_filter, mem_C] at hp hq
    by_contra hne
    have := eq_of_two hG hne hp.1.2 hq.1.2 hp.2 hq.2
    subst this; simp at hy
  have h3 := sum_sdiff (f := fun y => #{p ∈ C G S x | G.Adj y p}) hsub
  have h4 := card_sdiff_add_card_eq_card hsub
  rw [card_insert_of_notMem hxW] at h4
  rw [e]; omega

/-- Two vertices of a set of at most `2k-2`, each with all but one neighbour inside it, are adjacent. -/
theorem two_deg (hG : Moore G k) (hS : #S + 2 ≤ 2 * k) {x y : V} (hx : x ∈ S) (hy : y ∈ S) (hne : x ≠ y)
    (h1 : k ≤ #(I G S x) + 1) (h2 : k ≤ #(I G S y) + 1) :
    G.Adj x y ∧ #(I G S x) + #(I G S y) ≤ #S := by
  have hu := card_union_add_card_inter (I G S x) (I G S y)
  by_cases ha : G.Adj x y
  · have : I G S x ∩ I G S y = ∅ := by
      rw [eq_empty_iff_forall_notMem]; intro z hz
      simp only [mem_inter, mem_I] at hz
      exact hG.tri x y z ha hz.2.2 hz.1.2
    have h3 : #(I G S x ∪ I G S y) ≤ #S := card_le_card fun z hz => by
      rcases mem_union.1 hz with h | h <;> exact (mem_I.1 h).1
    rw [this, card_empty] at hu; exact ⟨ha, by omega⟩
  · exfalso
    have : #(I G S x ∩ I G S y) ≤ 1 := by
      rw [card_le_one]; intro p hp q hq
      simp only [mem_inter, mem_I] at hp hq
      exact (hG.quad x y p q hp.1.2 hp.2.2.symm hq.1.2 hq.2.2.symm).resolve_left hne
    have h4 : x ∉ I G S x ∪ I G S y := by
      simp only [mem_union, mem_I, not_or, not_and]
      exact ⟨fun _ => G.loopless.irrefl x, fun _ h => ha h.symm⟩
    have h5 : y ∉ insert x (I G S x ∪ I G S y) := by
      simp only [mem_insert, mem_union, mem_I, not_or, not_and]
      exact ⟨hne.symm, fun _ h => ha h, fun _ => G.loopless.irrefl y⟩
    have h3 : #(insert y (insert x (I G S x ∪ I G S y))) ≤ #S := card_le_card fun z hz => by
      rcases mem_insert.1 hz with h | h
      · exact h ▸ hy
      rcases mem_insert.1 h with h | h
      · exact h ▸ hx
      · rcases mem_union.1 h with h | h <;> exact (mem_I.1 h).1
    rw [card_insert_of_notMem h5, card_insert_of_notMem h4] at h3; omega

end ErasedVertices

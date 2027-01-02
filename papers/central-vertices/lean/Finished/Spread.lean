import Finished.Covered
import Finished.Split
import Finished.Twice

/-!
# Spread-out failures need about `4k` vertices

Let `x` be unfinished and let `g` be a finished neighbour of `x`. The rows of `M` at the unfinished
neighbours of `g` add up to zero. So either another unfinished neighbour of `g` has the opposite
row, or `g` has at least two other unfinished neighbours whose rows are not plus or minus row `x`.
Counting both kinds shows that row `x` has about `2k` zeros, besides its `2k` nonzero entries.
-/

namespace Finished

open Finset SimpleGraph Classical

set_option linter.unusedSectionVars false

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} {k : ℕ}

/-- vertices with the same row as `x` -/
noncomputable def Same (G : SimpleGraph V) (k : ℕ) (x : V) : Finset V :=
  univ.filter fun y => ∀ v, M G k y v = M G k x v
/-- vertices with the opposite row -/
noncomputable def Opp (G : SimpleGraph V) (k : ℕ) (x : V) : Finset V :=
  univ.filter fun y => ∀ v, M G k y v = - M G k x v
/-- unfinished vertices at which row `x` is zero, with neither the same nor the opposite row -/
noncomputable def Rest (G : SimpleGraph V) (k : ℕ) (x : V) : Finset V :=
  (B G).filter fun y => M G k x y = 0 ∧ y ∉ Same G k x ∧ y ∉ Opp G k x

theorem mem_Same {x y : V} : y ∈ Same G k x ↔ ∀ v, M G k y v = M G k x v := by simp [Same]
theorem mem_Opp {x y : V} : y ∈ Opp G k x ↔ ∀ v, M G k y v = - M G k x v := by simp [Opp]
theorem mem_Rest {x y : V} : y ∈ Rest G k x ↔
    y ∈ B G ∧ M G k x y = 0 ∧ y ∉ Same G k x ∧ y ∉ Opp G k x := by simp [Rest]

/-- the other unfinished neighbours of `g` -/
noncomputable def T (G : SimpleGraph V) (x g : V) : Finset V :=
  (B G).filter fun w => G.Adj g w ∧ w ≠ x

theorem mem_T {x g w : V} : w ∈ T G x g ↔ w ∈ B G ∧ G.Adj g w ∧ w ≠ x := by simp [T]

theorem T_sum (hr : G.IsRegularOfDegree k) (hn : Fintype.card V = k ^ 2 + 1) {x g : V}
    (hx : x ∈ B G) (hg : Fin G g) (hxg : G.Adj g x) (v : V) :
    ∑ w ∈ T G x g, M G k w v = - M G k x v := by
  have h := cancel hr hn v hg
  have h1 : ∑ y, M G k v y * a G y g = ∑ w ∈ insert x (T G x g), M G k w v := by
    rw [← sum_subset (subset_univ (insert x (T G x g)))]
    · refine sum_congr rfl fun w hw => ?_
      have : G.Adj w g := by
        rcases mem_insert.1 hw with rfl | h
        · exact hxg.symm
        · exact (mem_T.1 h).2.1.symm
      rw [a_adj G this, mul_one, M_symm]
    · intro w _ hw
      by_cases hwg : G.Adj w g
      · have : M G k v w = 0 := by
          by_contra hne
          have hwB := (zero_of hr hn hne).2
          rw [mem_insert, mem_T] at hw; push Not at hw
          exact hw.1 (hw.2 hwB hwg.symm)
        rw [this, zero_mul]
      · simp [a, hwg]
  rw [h1, sum_insert (by simp [T])] at h
  linarith

theorem Same_Opp (hr : G.IsRegularOfDegree k) (hn : Fintype.card V = k ^ 2 + 1) {x : V}
    (hx : x ∈ B G) : Disjoint (Same G k x) (Opp G k x) := by
  rw [Finset.disjoint_left]; intro y h1 h2
  obtain ⟨v, hv⟩ := exists_neg (k := k) hx
  have := mem_Same.1 h1 v; have := mem_Opp.1 h2 v
  lia

/-- each finished neighbour of `x` has an opposite vertex next to it, or two vertices of `Rest` -/
theorem one_or_two (hr : G.IsRegularOfDegree k) (hn : Fintype.card V = k ^ 2 + 1) {x g : V}
    (hx : x ∈ B G) (hg : Fin G g) (hxg : G.Adj g x) :
    (T G x g ∩ Opp G k x).Nonempty ∨ 2 ≤ (T G x g ∩ Rest G k x).card := by
  by_contra hc
  push Not at hc
  obtain ⟨hO, hR⟩ := hc
  obtain ⟨u, hu⟩ := exists_neg (k := k) hx
  obtain ⟨v, hv⟩ := exists_pos hr hn hx
  have hxu : x ≠ u := by rintro rfl; rw [M_self hr] at hu; lia
  have hu1 := M_ge (G := G) (k := k) x u hxu
  have hu : M G k x u = -1 := by lia
  -- every vertex of `T` is in one of the three sets
  have h3 : ∀ w ∈ T G x g, w ∈ Same G k x ∨ w ∈ T G x g ∩ Rest G k x := by
    intro w hw
    by_contra h; push Not at h
    have h0 := mem_T.1 hw
    refine h.2 (mem_inter.2 ⟨hw, mem_Rest.2 ⟨h0.1, good_mid hr hn hg hxg.symm h0.2.1 h0.2.2.symm, h.1,
      fun h4 => ?_⟩⟩)
    have : w ∈ T G x g ∩ Opp G k x := mem_inter.2 ⟨hw, h4⟩
    rw [hO] at this; simp at this
  have split : ∀ y, ((T G x g ∩ Same G k x).card : ℤ) * M G k x y
      + ∑ w ∈ T G x g ∩ Rest G k x, M G k w y = - M G k x y := by
    intro y
    rw [← T_sum hr hn hx hg hxg y, ← nsmul_eq_mul, ← sum_const,
      ← sum_congr rfl fun w hw => mem_Same.1 (mem_inter.1 hw).2 y, ← sum_union]
    · congr 1; ext w
      constructor
      · intro h; rcases mem_union.1 h with h | h <;> exact (mem_inter.1 h).1
      · intro h; rcases h3 w h with h4 | h4
        · exact mem_union_left _ (mem_inter.2 ⟨h, h4⟩)
        · exact mem_union_right _ h4
    · rw [Finset.disjoint_left]; intro w h1 h2
      exact (mem_Rest.1 (mem_inter.1 h2).2).2.2.1 (mem_inter.1 h1).2
  have su := split u
  have sv := split v
  have hcs : (T G x g ∩ Rest G k x).card = 0 ∨ (T G x g ∩ Rest G k x).card = 1 := by lia
  rcases hcs with h | h
  · rw [card_eq_zero.1 h] at sv
    rw [sum_empty] at sv
    have : (0 : ℤ) ≤ ((T G x g ∩ Same G k x).card : ℤ) * M G k x v := by positivity
    lia
  · obtain ⟨w, hw⟩ := card_eq_one.1 h
    have hwR : w ∈ Rest G k x := (mem_inter.1 (hw ▸ mem_singleton_self w)).2
    have hwR := mem_Rest.1 hwR
    rw [hw, sum_singleton] at su sv
    set s : ℤ := ((T G x g ∩ Same G k x).card : ℤ) with hs
    have hs0 : 0 ≤ s := by positivity
    have hwv : w ≠ v := by rintro rfl; rw [hwR.2.1] at hv; lia
    have h1 := M_ge (G := G) (k := k) w v hwv
    have : s = 0 := by nlinarith
    refine hwR.2.2.2 (mem_Opp.2 fun y => ?_)
    have := split y
    rw [hw, sum_singleton] at this
    have h5 : s * M G k x y = 0 := by rw [‹s = 0›, zero_mul]
    lia

theorem T_disj (hr : G.IsRegularOfDegree k) (hn : Fintype.card V = k ^ 2 + 1) {x g h w : V}
    (hg : Fin G g) (h1 : G.Adj g x) (h2 : G.Adj h x) (h3 : w ∈ T G x g) (h4 : w ∈ T G x h) :
    g = h := by
  by_contra hne
  have h3 := mem_T.1 h3; have h4 := mem_T.1 h4
  exact h3.2.2 (one_walk hr hn hg hne h3.2.1 h4.2.1.symm h1 h2.symm)

/-- **The two kinds of finished neighbours.** -/
theorem kinds (hr : G.IsRegularOfDegree k) (hn : Fintype.card V = k ^ 2 + 1) {x : V}
    (hx : x ∈ B G) : ∃ i o : ℕ, (i : ℤ) + o = k - d G x ∧ i ≤ (Opp G k x).card ∧
      2 * o ≤ (Rest G k x).card := by
  set F := univ.filter fun g => G.Adj g x ∧ Fin G g with hF
  have hFm : ∀ g, g ∈ F ↔ G.Adj g x ∧ Fin G g := fun g => by simp [hF]
  refine ⟨(F.filter fun g => (T G x g ∩ Opp G k x).Nonempty).card,
    (F.filter fun g => ¬ (T G x g ∩ Opp G k x).Nonempty).card, ?_, ?_, ?_⟩
  · rw [← fin_nbrs hr x, ← Nat.cast_add, card_filter_add_card_filter_not]
  · have : ∀ g ∈ F.filter fun g => (T G x g ∩ Opp G k x).Nonempty,
        ∃ w, w ∈ T G x g ∩ Opp G k x := fun g hg => (mem_filter.1 hg).2
    choose! f hf using this
    refine card_le_card_of_injOn f (fun g hg => (mem_inter.1 (hf g hg)).2) fun g hg h hh e => ?_
    have a1 := (hFm g).1 (mem_filter.1 hg).1
    have a2 := (hFm h).1 (mem_filter.1 hh).1
    have e : f g = f h := e
    exact T_disj hr hn a1.2 a1.1 a2.1 (mem_inter.1 (hf g hg)).1 (e ▸ (mem_inter.1 (hf h hh)).1)
  · rw [mul_comm, ← smul_eq_mul]
    have h2 : ∀ g ∈ F.filter fun g => ¬ (T G x g ∩ Opp G k x).Nonempty,
        2 ≤ (T G x g ∩ Rest G k x).card := fun g hg =>
      (one_or_two hr hn hx ((hFm g).1 (mem_filter.1 hg).1).2
        ((hFm g).1 (mem_filter.1 hg).1).1).resolve_left (mem_filter.1 hg).2
    refine (card_nsmul_le_sum _ _ _ h2).trans ?_
    rw [← card_biUnion]
    · exact card_le_card (biUnion_subset.2 fun g _ => inter_subset_right)
    · intro g hg h hh hne
      have a1 := (hFm g).1 (mem_filter.1 hg).1
      have a2 := (hFm h).1 (mem_filter.1 hh).1
      rw [Function.onFun, Finset.disjoint_left]; intro w h3 h4
      exact hne (T_disj hr hn a1.2 a1.1 a2.1 (mem_inter.1 h3).1 (mem_inter.1 h4).1)

/-- the unfinished vertices, seen from `x` -/
theorem parts (hr : G.IsRegularOfDegree k) (hn : Fintype.card V = k ^ 2 + 1) {x : V}
    (hx : x ∈ B G) : (Neg G k x).card + (Pos G k x).card + (Same G k x).card + (Opp G k x).card
      + (Rest G k x).card ≤ (B G).card := by
  have zS : ∀ y ∈ Same G k x, M G k x y = 0 ∧ y ∈ B G := fun y hy => by
    have h := mem_Same.1 hy
    refine ⟨by rw [← h y, M_self hr], ?_⟩
    obtain ⟨v, hv⟩ := exists_neg (k := k) hx
    exact (zero_of hr hn (x := y) (y := v) (by rw [h v]; lia)).1
  have zO : ∀ y ∈ Opp G k x, M G k x y = 0 ∧ y ∈ B G := fun y hy => by
    have h := mem_Opp.1 hy
    refine ⟨by have := h y; rw [M_self hr] at this; lia, ?_⟩
    obtain ⟨v, hv⟩ := exists_neg (k := k) hx
    exact (zero_of hr hn (x := y) (y := v) (by rw [h v]; lia)).1
  have d2 : Disjoint (Neg G k x ∪ Pos G k x) (Same G k x ∪ Opp G k x ∪ Rest G k x) := by
    rw [Finset.disjoint_left]; intro y h1 h2
    have h1 : M G k x y ≠ 0 := by
      rcases mem_union.1 h1 with h | h
      · simp [Neg] at h; lia
      · simp [Pos] at h; lia
    rcases mem_union.1 h2 with h | h
    · rcases mem_union.1 h with h | h
      · exact h1 (zS y h).1
      · exact h1 (zO y h).1
    · exact h1 (mem_Rest.1 h).2.1
  have d3 : Disjoint (Same G k x ∪ Opp G k x) (Rest G k x) := by
    rw [Finset.disjoint_left]; intro y h1 h2
    have := mem_Rest.1 h2
    rcases mem_union.1 h1 with h | h
    · exact this.2.2.1 h
    · exact this.2.2.2 h
  have h := card_le_card (s := (Neg G k x ∪ Pos G k x) ∪ (Same G k x ∪ Opp G k x ∪ Rest G k x))
    (t := B G) (by
      refine union_subset (neg_pos_sub hr hn x) (union_subset (union_subset ?_ ?_) (filter_subset _ _))
      · exact fun y hy => (zS y hy).2
      · exact fun y hy => (zO y hy).2)
  rw [card_union_of_disjoint d2, card_union_of_disjoint d3, card_union_of_disjoint (neg_pos_disj x),
    card_union_of_disjoint (Same_Opp hr hn hx)] at h
  lia

/-- **The zeros of a row**, when `x` has few opposite vertices. -/
theorem zeros_few (hr : G.IsRegularOfDegree k) (hn : Fintype.card V = k ^ 2 + 1) {x : V}
    (hx : x ∈ B G) : ((Neg G k x).card : ℤ) + (Pos G k x).card + 2 * (k - d G x)
      ≤ (B G).card + (Opp G k x).card := by
  obtain ⟨i, o, h1, h2, h3⟩ := kinds hr hn hx
  have := parts hr hn hx
  lia

/-- **The zeros of a row**, when `x'` is opposite to `x`. -/
theorem zeros_opp (hr : G.IsRegularOfDegree k) (hn : Fintype.card V = k ^ 2 + 1) {x x' : V}
    (hx : x ∈ B G) (h' : x' ∈ Opp G k x) : ((Neg G k x).card : ℤ) + (Pos G k x).card
      + (k - d G x) + (k - d G x') ≤ (B G).card := by
  have e := mem_Opp.1 h'
  have hx' : x' ∈ B G := by
    obtain ⟨v, hv⟩ := exists_neg (k := k) hx
    exact (zero_of hr hn (x := x') (y := v) (by rw [e v]; lia)).1
  have e1 : Opp G k x' = Same G k x := by ext y; simp [mem_Opp, mem_Same, e]
  have e2 : Same G k x' = Opp G k x := by ext y; simp [mem_Opp, mem_Same, e]
  have e3 : Rest G k x' = Rest G k x := by
    ext y; simp only [mem_Rest, e1, e2, e, neg_eq_zero]; tauto
  obtain ⟨i, o, h1, h2, h3⟩ := kinds hr hn hx
  obtain ⟨i', o', h1', h2', h3'⟩ := kinds hr hn hx'
  have := parts hr hn hx
  rw [e1] at h2'; rw [e3] at h3'
  lia

/-- the finite check: `q` crowded vertices, `m₁`, `m₂` the smallest `d` on the two signs of a row,
`e` the value of `d` at its vertex -/
def Check (k D S b q : ℕ) : Prop := ∀ m₁ < D, ∀ m₂ < D,
  S < q * (D * (D - 1)) + (k - m₂ - q) * (m₁ * (m₁ - 1)) + (k - m₁ - q) * (m₂ * (m₂ - 1)) ∨
  ∀ e ≤ min m₁ m₂,
    S < q * (D * (D - 1)) + (k - m₂ - q) * (m₁ * (m₁ - 1)) + (k - m₁ - q) * (m₂ * (m₂ - 1))
      + (4 * k - m₁ - m₂ - 2 * e - b - q)
        * (min D (4 * k - m₁ - m₂ - e - b) * (min D (4 * k - m₁ - m₂ - e - b) - 1))

instance (k D S b q : ℕ) : Decidable (Check k D S b q) := by unfold Check; infer_instance

/-- **Few failures.** With the finite checks, a graph with at most `b` unfinished vertices has none. -/
theorem spread (hr : G.IsRegularOfDegree k) (hn : Fintype.card V = k ^ 2 + 1) (hk : 5 ≤ k)
    (D S b q₀ : ℕ) (hb : (B G).card ≤ b) (hS : b * (b - (k + 1)) ≤ S) (hb4 : b < 4 * (k - 2))
    (hq2 : 2 * q₀ ≤ k + 1) (hqD : q₀ + D ≤ k) (hq : S < (q₀ + 1) * (D * (D - 1)))
    (hc : ∀ q ≤ q₀, Check k D S b q) (x : V) : Fin G x := by
  have hB : ∑ x ∈ B G, d G x * (d G x - 1) ≤ S := by
    refine (squares hr hn).trans ?_
    rcases le_or_gt (B G).card (k + 1) with h | h
    · have : ((B G).card : ℤ) ≤ k + 1 := by exact_mod_cast h
      have h0 : (0 : ℤ) ≤ S := by positivity
      nlinarith [Nat.cast_nonneg (α := ℤ) (B G).card]
    · have h1 : (B G).card * ((B G).card - (k + 1)) ≤ S :=
        (Nat.mul_le_mul hb (by lia)).trans hS
      have h2 : (((B G).card * ((B G).card - (k + 1)) : ℕ) : ℤ) ≤ S := by exact_mod_cast h1
      rw [Nat.cast_mul, Nat.cast_sub h.le] at h2
      push_cast at h2; linarith
  set Q := (B G).filter fun x => (D : ℤ) ≤ d G x with hQ
  have QB : Q ⊆ B G := filter_subset _ _
  have cnt : ∀ (T : Finset V) (m : ℕ), (∀ w ∈ T, (m : ℤ) ≤ d G w) →
      ((T.card * (m * (m - 1)) : ℕ) : ℤ) ≤ ∑ x ∈ T, d G x * (d G x - 1) := by
    intro T m h
    rw [Nat.cast_mul, ← nsmul_eq_mul]
    exact card_nsmul_le_sum _ _ _ fun w hw => f_mono (h w hw)
  have hQs := cnt Q D fun w hw => (mem_filter.1 hw).2
  have hqc : Q.card ≤ q₀ := by
    by_contra h
    have h1 := sum_le_sum_of_subset_of_nonneg QB fun w _ _ => f_nonneg (G := G) w
    have h1 : Q.card * (D * (D - 1)) ≤ S := by exact_mod_cast hQs.trans (h1.trans hB)
    have : (q₀ + 1) * (D * (D - 1)) ≤ Q.card * (D * (D - 1)) := Nat.mul_le_mul_right _ (by lia)
    lia
  by_cases hL : L G k Q = ∅
  · refine (covered_big hr hn hk Q (by lia) (fun x hx y hy => ?_)).resolve_right (by lia) x
    by_contra h
    have : x ∈ L G k Q := mem_L.2 ⟨hx, y, hy, h⟩
    rw [hL] at this; simp at this
  exfalso
  have light : ∀ y, y ∉ Q → y ∈ B G → d G y < D := by
    intro y h1 h2; by_contra h; exact h1 (mem_filter.2 ⟨h2, by linarith⟩)
  obtain ⟨x, hx, hmin⟩ := exists_min_image _ (fun y => d G y) (nonempty_iff_ne_empty.2 hL)
  have hxB := L_sub hr hn hx
  obtain ⟨hxQ, y, hyQ, hy⟩ := mem_L.1 hx
  have big : ∀ T : Finset V, (k : ℤ) - d G y ≤ T.card → (T \ Q).Nonempty := by
    intro T hT
    have h1 := light y hyQ (zero_of hr hn hy).2
    rw [nonempty_iff_ne_empty]; intro h
    have := card_le_card (sdiff_eq_empty_iff_subset.1 h)
    lia
  have both : (Neg G k x \ Q).Nonempty ∧ (Pos G k x \ Q).Nonempty := by
    rcases lt_or_gt_of_ne hy with h | h
    · exact ⟨⟨y, by simp [Neg, h, hyQ]⟩, big _ ((other_sign hr hn x y).1 h)⟩
    · exact ⟨big _ ((other_sign hr hn x y).2 h), ⟨y, by simp [Pos, h, hyQ]⟩⟩
  obtain ⟨y₁, hy1, hy1'⟩ := exists_min_image _ (fun y => d G y) both.1
  obtain ⟨z₁, hz1, hz1'⟩ := exists_min_image _ (fun y => d G y) both.2
  have hy0 : M G k x y₁ < 0 ∧ y₁ ∉ Q := by simpa [Neg] using hy1
  have hz0 : 0 < M G k x z₁ ∧ z₁ ∉ Q := by simpa [Pos] using hz1
  obtain ⟨m₁, hm1⟩ := Int.eq_ofNat_of_zero_le (d_nonneg (G := G) y₁)
  obtain ⟨m₂, hm2⟩ := Int.eq_ofNat_of_zero_le (d_nonneg (G := G) z₁)
  obtain ⟨e, he⟩ := Int.eq_ofNat_of_zero_le (d_nonneg (G := G) x)
  have l1 := light y₁ hy0.2 (zero_of hr hn hy0.1.ne).2
  have l2 := light z₁ hz0.2 (zero_of hr hn hz0.1.ne').2
  have s1 := (other_sign hr hn x z₁).2 hz0.1
  have s2 := (other_sign hr hn x y₁).1 hy0.1
  have e1 := hmin y₁ (L_right hx hy0.2 hy0.1.ne)
  have e2 := hmin z₁ (L_right hx hz0.2 hz0.1.ne')
  have c1 := card_sdiff_add_card_inter (Neg G k x) Q
  have c2 := card_sdiff_add_card_inter (Pos G k x) Q
  have c3 := card_le_card (inter_subset_right (s₁ := Neg G k x) (s₂ := Q))
  have c4 := card_le_card (inter_subset_right (s₁ := Pos G k x) (s₂ := Q))
  have c5 := card_sdiff_add_card_inter (Opp G k x) Q
  have c6 := card_le_card (inter_subset_right (s₁ := Opp G k x) (s₂ := Q))
  have few := zeros_few hr hn hxB
  set r : ℕ := min D (4 * k - m₁ - m₂ - e - b) with hrdef
  have t1 := cnt (Neg G k x \ Q) m₁ fun w hw => hm1 ▸ hy1' w hw
  have t2 := cnt (Pos G k x \ Q) m₂ fun w hw => hm2 ▸ hz1' w hw
  have t3 := cnt (Opp G k x \ Q) r fun w hw => by
    have := zeros_opp hr hn hxB (mem_sdiff.1 hw).1
    have := d_nonneg (G := G) w
    lia
  have OB : ∀ w ∈ Opp G k x, w ∈ B G ∧ M G k x w = 0 := fun w hw => by
    have h := mem_Opp.1 hw
    obtain ⟨v, hv⟩ := exists_neg (k := k) hxB
    exact ⟨(zero_of hr hn (x := w) (y := v) (by rw [h v]; lia)).1,
      by have := h w; rw [M_self hr] at this; lia⟩
  have D1 : Disjoint (Neg G k x \ Q) (Pos G k x \ Q) :=
    (neg_pos_disj x).mono sdiff_subset sdiff_subset
  have D2 : Disjoint (Neg G k x \ Q ∪ Pos G k x \ Q) (Opp G k x \ Q) := by
    rw [Finset.disjoint_left]; intro w h1 h2
    have h2 := (OB w (mem_sdiff.1 h2).1).2
    rcases mem_union.1 h1 with h | h
    · have := (mem_sdiff.1 h).1; simp [Neg, h2] at this
    · have := (mem_sdiff.1 h).1; simp [Pos, h2] at this
  have D3 : Disjoint (Neg G k x \ Q ∪ Pos G k x \ Q ∪ Opp G k x \ Q) Q := by
    rw [Finset.disjoint_left]; intro w h1
    rcases mem_union.1 h1 with h | h
    · rcases mem_union.1 h with h | h <;> exact (mem_sdiff.1 h).2
    · exact (mem_sdiff.1 h).2
  have sub : Neg G k x \ Q ∪ Pos G k x \ Q ∪ Opp G k x \ Q ∪ Q ⊆ B G := by
    refine union_subset (union_subset (union_subset ?_ ?_) ?_) QB
    · exact fun w hw => neg_pos_sub hr hn x (mem_union_left _ (mem_sdiff.1 hw).1)
    · exact fun w hw => neg_pos_sub hr hn x (mem_union_right _ (mem_sdiff.1 hw).1)
    · exact fun w hw => (OB w (mem_sdiff.1 hw).1).1
  have tot := sum_le_sum_of_subset_of_nonneg sub fun w _ _ => f_nonneg (G := G) w
  rw [sum_union D3, sum_union D2, sum_union D1] at tot
  have fin : Q.card * (D * (D - 1)) + (k - m₂ - Q.card) * (m₁ * (m₁ - 1))
      + (k - m₁ - Q.card) * (m₂ * (m₂ - 1))
      + (4 * k - m₁ - m₂ - 2 * e - b - Q.card) * (r * (r - 1)) ≤ S := by
    have g1 : (k - m₂ - Q.card) * (m₁ * (m₁ - 1)) ≤ (Neg G k x \ Q).card * (m₁ * (m₁ - 1)) :=
      Nat.mul_le_mul_right _ (by lia)
    have g2 : (k - m₁ - Q.card) * (m₂ * (m₂ - 1)) ≤ (Pos G k x \ Q).card * (m₂ * (m₂ - 1)) :=
      Nat.mul_le_mul_right _ (by lia)
    have g3 : (4 * k - m₁ - m₂ - 2 * e - b - Q.card) * (r * (r - 1))
        ≤ (Opp G k x \ Q).card * (r * (r - 1)) := Nat.mul_le_mul_right _ (by lia)
    have : (Neg G k x \ Q).card * (m₁ * (m₁ - 1)) + (Pos G k x \ Q).card * (m₂ * (m₂ - 1))
        + (Opp G k x \ Q).card * (r * (r - 1)) + Q.card * (D * (D - 1)) ≤ S := by
      have : (((Neg G k x \ Q).card * (m₁ * (m₁ - 1)) + (Pos G k x \ Q).card * (m₂ * (m₂ - 1))
        + (Opp G k x \ Q).card * (r * (r - 1)) + Q.card * (D * (D - 1)) : ℕ) : ℤ) ≤ S := by
        rw [Nat.cast_add, Nat.cast_add, Nat.cast_add]; linarith
      exact_mod_cast this
    lia
  rcases hc _ hqc m₁ (by lia) m₂ (by lia) with h | h
  · have := Nat.zero_le ((4 * k - m₁ - m₂ - 2 * e - b - Q.card) * (r * (r - 1)))
    lia
  · have := h e (by lia)
    lia

/-- Degree 13: no unfinished vertex, or at least 28. -/
theorem spread13 (hr : G.IsRegularOfDegree 13) (hn : Fintype.card V = 13 ^ 2 + 1)
    (hB : (B G).Nonempty) : 28 ≤ (B G).card := by
  by_contra h
  obtain ⟨x, hx⟩ := hB
  exact mem_B.1 hx (spread hr hn (by norm_num) 10 351 27 3 (by lia) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by decide +kernel) x)

/-- Degree 21: no unfinished vertex, or at least 51. -/
theorem spread21 (hr : G.IsRegularOfDegree 21) (hn : Fintype.card V = 21 ^ 2 + 1)
    (hB : (B G).Nonempty) : 51 ≤ (B G).card := by
  by_contra h
  obtain ⟨x, hx⟩ := hB
  exact mem_B.1 hx (spread hr hn (by norm_num) 16 1400 50 5 (by lia) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by decide +kernel) x)

/-- Degree 31: no unfinished vertex, or at least 82. -/
theorem spread31 (hr : G.IsRegularOfDegree 31) (hn : Fintype.card V = 31 ^ 2 + 1)
    (hB : (B G).Nonempty) : 82 ≤ (B G).card := by
  by_contra h
  obtain ⟨x, hx⟩ := hB
  exact mem_B.1 hx (spread hr hn (by norm_num) 22 3969 81 8 (by lia) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by decide +kernel) x)

/-- Degree 43: no unfinished vertex, or at least 121. -/
theorem spread43 (hr : G.IsRegularOfDegree 43) (hn : Fintype.card V = 43 ^ 2 + 1)
    (hB : (B G).Nonempty) : 121 ≤ (B G).card := by
  by_contra h
  obtain ⟨x, hx⟩ := hB
  exact mem_B.1 hx (spread hr hn (by norm_num) 35 9120 120 7 (by lia) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by decide +kernel) x)

/-- **Degree 57: no unfinished vertex, or at least 167.** -/
theorem spread57 (hr : G.IsRegularOfDegree 57) (hn : Fintype.card V = 57 ^ 2 + 1)
    (hB : (B G).Nonempty) : 167 ≤ (B G).card := by
  by_contra h
  obtain ⟨x, hx⟩ := hB
  exact mem_B.1 hx (spread hr hn (by norm_num) 49 17928 166 7 (by lia) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by decide +kernel) x)

end Finished

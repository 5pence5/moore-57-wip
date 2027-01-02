import Finished.Spread

/-!
# The bound of `Spread`, with a sharper sum of squares

A finished vertex has `t` unfinished neighbours with `t^2 ≥ 5t - 6`. This bounds the sum of
`(d - 2)^2` over the unfinished vertices. Also, for `x` with the fewest unfinished neighbours in
`L`, each finished neighbour of `x` leads to a zero of row `x` which is crowded or lies in `L`.
-/

namespace Finished

open Finset SimpleGraph Classical

set_option linter.unusedSectionVars false

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} {k : ℕ}

/-- **Sum of squares.** -/
theorem squares_two (hr : G.IsRegularOfDegree k) (hn : Fintype.card V = k ^ 2 + 1) :
    ∑ x ∈ B G, (d G x - 2) ^ 2 ≤ ((B G).card : ℤ) * (B G).card - (4 * k + 3) * (B G).card
      + 6 * (k ^ 2 + 1) := by
  have hB : ∀ x, ∑ y ∈ B G, M G k x y = 0 := by
    intro x
    rw [← row hr hn x]
    refine sum_subset (subset_univ _) fun y _ hy => ?_
    by_contra h; exact hy (zero_of hr hn h).2
  -- all squares
  have h1 : ∑ g, d G g * d G g = (B G).card * (B G).card - ∑ x ∈ B G, d G x + (k - 1) * (B G).card := by
    have : ∀ g, d G g * d G g = ∑ x ∈ B G, ∑ y ∈ B G, a G x g * a G g y := by
      intro g; unfold d; rw [sum_mul_sum]
      exact sum_congr rfl fun x _ => sum_congr rfl fun y _ => by rw [a_symm G x g]
    simp_rw [this]
    rw [sum_comm]
    have : ∀ x ∈ B G, ∑ g, ∑ y ∈ B G, a G x g * a G g y = (B G).card - d G x + (k - 1) := by
      intro x hx
      rw [sum_comm]
      have e : ∀ y, ∑ g, a G x g * a G g y = M G k x y - a G x y + 1 + (if x = y then (k : ℤ) - 1 else 0) := by
        intro y; unfold M; ring
      simp_rw [e, sum_add_distrib, sum_sub_distrib, hB]
      rw [sum_ite_eq]; simp [hx, d]; ring
    rw [sum_congr rfl this]
    simp only [sum_add_distrib, sum_sub_distrib, sum_const, nsmul_eq_mul]; ring
  have h2 : ∑ g, d G g = k * (B G).card := by
    unfold d; rw [sum_comm, sum_congr rfl fun y _ => deg' hr y]; simp [mul_comm]
  have h3 : ∀ g ∈ univ.filter (fun g => ¬ g ∈ B G), 5 * d G g - 6 ≤ d G g * d G g := by
    intro g _
    rcases le_or_gt (d G g) 2 with h | h <;> nlinarith
  have h4 := sum_le_sum h3
  have h5 := sum_filter_add_sum_filter_not univ (fun g => g ∈ B G) (fun g => d G g * d G g)
  have h6 := sum_filter_add_sum_filter_not univ (fun g => g ∈ B G) (fun g => d G g)
  have hf : univ.filter (fun g => g ∈ B G) = B G := by ext; simp
  have hc : ((univ.filter (fun g => ¬ g ∈ B G)).card : ℤ) = k ^ 2 + 1 - (B G).card := by
    have := card_filter_add_card_filter_not (s := (univ : Finset V)) (fun g => g ∈ B G)
    rw [hf, card_univ, hn] at this
    have : (((B G).card + (univ.filter (fun g => ¬ g ∈ B G)).card : ℕ) : ℤ) = ((k ^ 2 + 1 : ℕ) : ℤ) := by
      rw [this]
    push_cast at this; linarith
  rw [hf] at h5 h6
  rw [sum_sub_distrib, ← mul_sum, sum_const, nsmul_eq_mul, hc] at h4
  have h7 : ∑ x ∈ B G, (d G x - 2) ^ 2
      = ∑ x ∈ B G, d G x * d G x - 4 * ∑ x ∈ B G, d G x + 4 * (B G).card := by
    rw [mul_sum, ← sum_sub_distrib, mul_comm (4 : ℤ), ← nsmul_eq_mul, ← sum_const, ← sum_add_distrib]
    exact sum_congr rfl fun x _ => by ring
  rw [h7]; nlinarith

/-- `(t-2)^2`, and `0` below `2` -/
def F (t : ℕ) : ℕ := (t - 2) * (t - 2)

theorem F_mono {s t : ℕ} (h : s ≤ t) : F s ≤ F t := Nat.mul_le_mul (by lia) (by lia)

theorem F_le {x : V} {m : ℕ} (h : (m : ℤ) ≤ d G x) : ((F m : ℕ) : ℤ) ≤ (d G x - 2) ^ 2 := by
  unfold F
  rcases le_or_gt m 2 with h2 | h2
  · rw [Nat.sub_eq_zero_of_le h2]; simpa using sq_nonneg (d G x - 2)
  · rw [Nat.cast_mul, Nat.cast_sub h2.le]; push_cast
    have : (2 : ℤ) < m := by exact_mod_cast h2
    nlinarith

/-- the finite check, as `Check` with the two improvements -/
def Check' (k D S b q : ℕ) : Prop := ∀ m₁ < D, ∀ m₂ < D,
  S < q * F D + (k - m₂ - q) * F m₁ + (k - m₁ - q) * F m₂ ∨
  ∀ e ≤ min m₁ m₂,
    S < q * F D + (k - m₂ - q) * F m₁ + (k - m₁ - q) * F m₂
      + (4 * k - m₁ - m₂ - 2 * e - b - q) * F (max e (min D (4 * k - m₁ - m₂ - e - b)))
      + (k - e - q - (4 * k - m₁ - m₂ - 2 * e - b - q)) * F e

instance (k D S b q : ℕ) : Decidable (Check' k D S b q) := by unfold Check'; infer_instance

/-- **Few failures, sharper.** With the finite checks, a graph with at most `b` unfinished vertices
has none. -/
theorem tight (hr : G.IsRegularOfDegree k) (hn : Fintype.card V = k ^ 2 + 1) (hk : 7 ≤ k)
    (D S b q₀ : ℕ) (hb : (B G).card ≤ b) (hb3 : 2 * k + 3 ≤ b)
    (hS : b * b + 6 * (k ^ 2 + 1) ≤ S + (4 * k + 3) * b) (hb4 : b < 4 * (k - 2))
    (hq2 : 2 * q₀ ≤ k + 1) (hqD : q₀ + D ≤ k) (hq : S < (q₀ + 1) * F D)
    (hc : ∀ q ≤ q₀, Check' k D S b q) (x : V) : Fin G x := by
  rcases (B G).eq_empty_or_nonempty with h0 | h0
  · by_contra h; have := mem_B.2 h; rw [h0] at this; simp at this
  have hB : ∑ x ∈ B G, (d G x - 2) ^ 2 ≤ (S : ℤ) := by
    refine (squares_two hr hn).trans ?_
    have h1 : 2 * (k : ℤ) ≤ (B G).card := by exact_mod_cast twice hr hn hk h0
    have h2 : ((B G).card : ℤ) ≤ b := by exact_mod_cast hb
    have h3 : 2 * (k : ℤ) + 3 ≤ b := by exact_mod_cast hb3
    have h4 : (b : ℤ) * b + 6 * (k ^ 2 + 1) ≤ S + (4 * k + 3) * b := by exact_mod_cast hS
    nlinarith
  set Q := (B G).filter fun x => (D : ℤ) ≤ d G x with hQ
  have QB : Q ⊆ B G := filter_subset _ _
  have cnt : ∀ (T : Finset V) (m : ℕ), (∀ w ∈ T, (m : ℤ) ≤ d G w) →
      ((T.card * F m : ℕ) : ℤ) ≤ ∑ x ∈ T, (d G x - 2) ^ 2 := by
    intro T m h
    rw [Nat.cast_mul, ← nsmul_eq_mul]
    exact card_nsmul_le_sum _ _ _ fun w hw => F_le (h w hw)
  have hQs := cnt Q D fun w hw => (mem_filter.1 hw).2
  have hqc : Q.card ≤ q₀ := by
    by_contra h
    have h1 := sum_le_sum_of_subset_of_nonneg QB fun w _ _ => sq_nonneg (d G w - 2)
    have h1 : Q.card * F D ≤ S := by exact_mod_cast hQs.trans (h1.trans hB)
    have : (q₀ + 1) * F D ≤ Q.card * F D := Nat.mul_le_mul_right _ (by lia)
    lia
  by_cases hL : L G k Q = ∅
  · refine (covered_big hr hn (by lia) Q (by lia) (fun x hx y hy => ?_)).resolve_right (by lia) x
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
  set r : ℕ := max e (min D (4 * k - m₁ - m₂ - e - b)) with hrdef
  have OL : ∀ w ∈ Opp G k x, w ∉ Q → w ∈ L G k Q := fun w hw hwQ =>
    mem_L.2 ⟨hwQ, y, hyQ, by rw [mem_Opp.1 hw y]; exact neg_ne_zero.2 hy⟩
  -- zeros of row `x` next to its finished neighbours
  set J := (B G).filter fun w => M G k x w = 0 ∧ (w ∈ L G k Q ∨ w ∈ Q) with hJ
  have Jc : (k : ℤ) - d G x ≤ J.card := by
    rw [← fin_nbrs hr x]
    have : ∀ g ∈ univ.filter (fun g => G.Adj g x ∧ Fin G g), ∃ w, w ∈ T G x g ∧ M G k w y ≠ 0 := by
      intro g hg
      have hg : G.Adj g x ∧ Fin G g := by simpa using hg
      by_contra c; push Not at c
      have h := T_sum hr hn hxB hg.2 hg.1 y
      rw [sum_eq_zero c] at h
      exact hy (by lia)
    choose! f hf using this
    norm_cast
    refine card_le_card_of_injOn f (fun g hg => ?_) fun g hg h hh e => ?_
    · have h1 := hf g hg
      have hg : G.Adj g x ∧ Fin G g := by simpa using hg
      have h2 := mem_T.1 h1.1
      refine mem_coe.2 (mem_filter.2 ⟨h2.1, good_mid hr hn hg.2 hg.1.symm h2.2.1 h2.2.2.symm, ?_⟩)
      by_cases h3 : f g ∈ Q
      · exact Or.inr h3
      · exact Or.inl (mem_L.2 ⟨h3, y, hyQ, h1.2⟩)
    · have a1 := hf g hg
      have a2 := hf h hh
      have hg : G.Adj g x ∧ Fin G g := by simpa using hg
      have hh : G.Adj h x ∧ Fin G h := by simpa using hh
      have e : f g = f h := e
      exact T_disj hr hn hg.2 hg.1 hh.1 a1.1 (e ▸ a2.1)
  have c7 : J.card ≤ ((J \ Q) \ Opp G k x).card + Q.card + (Opp G k x \ Q).card := by
    have : J ⊆ ((J \ Q) \ Opp G k x) ∪ Q ∪ (Opp G k x \ Q) := fun w hw => by
      simp only [mem_union, mem_sdiff]; tauto
    exact (card_le_card this).trans ((card_union_le _ _).trans (Nat.add_le_add_right (card_union_le _ _) _))
  have t4 := cnt ((J \ Q) \ Opp G k x) e fun w hw => by
    have h1 := mem_sdiff.1 (mem_sdiff.1 hw).1
    exact he ▸ hmin w ((mem_filter.1 h1.1).2.2.resolve_right h1.2)
  have t1 := cnt (Neg G k x \ Q) m₁ fun w hw => hm1 ▸ hy1' w hw
  have t2 := cnt (Pos G k x \ Q) m₂ fun w hw => hm2 ▸ hz1' w hw
  have t3 := cnt (Opp G k x \ Q) r fun w hw => by
    have h1 := zeros_opp hr hn hxB (mem_sdiff.1 hw).1
    have h2 := d_nonneg (G := G) w
    have h3 := hmin w (OL w (mem_sdiff.1 hw).1 (mem_sdiff.1 hw).2)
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
  have D4 : Disjoint (Neg G k x \ Q ∪ Pos G k x \ Q ∪ Opp G k x \ Q ∪ Q) ((J \ Q) \ Opp G k x) := by
    rw [Finset.disjoint_left]; intro w h1 h2
    have h3 := mem_sdiff.1 h2
    have h4 := mem_sdiff.1 h3.1
    have h5 := (mem_filter.1 h4.1).2.1
    rcases mem_union.1 h1 with h | h
    · rcases mem_union.1 h with h | h
      · rcases mem_union.1 h with h | h
        · have := (mem_sdiff.1 h).1; simp [Neg, h5] at this
        · have := (mem_sdiff.1 h).1; simp [Pos, h5] at this
      · exact h3.2 (mem_sdiff.1 h).1
    · exact h4.2 h
  have sub : Neg G k x \ Q ∪ Pos G k x \ Q ∪ Opp G k x \ Q ∪ Q ∪ ((J \ Q) \ Opp G k x) ⊆ B G := by
    refine union_subset (union_subset (union_subset (union_subset ?_ ?_) ?_) QB)
      fun w hw => (mem_filter.1 (mem_sdiff.1 (mem_sdiff.1 hw).1).1).1
    · exact fun w hw => neg_pos_sub hr hn x (mem_union_left _ (mem_sdiff.1 hw).1)
    · exact fun w hw => neg_pos_sub hr hn x (mem_union_right _ (mem_sdiff.1 hw).1)
    · exact fun w hw => (OB w (mem_sdiff.1 hw).1).1
  have tot := sum_le_sum_of_subset_of_nonneg sub fun w _ _ => sq_nonneg (d G w - 2)
  rw [sum_union D4, sum_union D3, sum_union D2, sum_union D1] at tot
  have fin : Q.card * F D + (k - m₂ - Q.card) * F m₁ + (k - m₁ - Q.card) * F m₂
      + (4 * k - m₁ - m₂ - 2 * e - b - Q.card) * F r
      + (k - e - Q.card - (4 * k - m₁ - m₂ - 2 * e - b - Q.card)) * F e ≤ S := by
    have g1 : (k - m₂ - Q.card) * F m₁ ≤ (Neg G k x \ Q).card * F m₁ :=
      Nat.mul_le_mul_right _ (by lia)
    have g2 : (k - m₁ - Q.card) * F m₂ ≤ (Pos G k x \ Q).card * F m₂ :=
      Nat.mul_le_mul_right _ (by lia)
    have hre : F e ≤ F r := F_mono (le_max_left _ _)
    have g3 : (4 * k - m₁ - m₂ - 2 * e - b - Q.card) * F r
        + (k - e - Q.card - (4 * k - m₁ - m₂ - 2 * e - b - Q.card)) * F e
        ≤ (Opp G k x \ Q).card * F r + ((J \ Q) \ Opp G k x).card * F e := by
      obtain ⟨j, hj⟩ := Nat.exists_eq_add_of_le (show 4 * k - m₁ - m₂ - 2 * e - b - Q.card
        ≤ (Opp G k x \ Q).card by lia)
      have h1 : k - e - Q.card - (4 * k - m₁ - m₂ - 2 * e - b - Q.card)
          ≤ ((J \ Q) \ Opp G k x).card + j := by lia
      have h2 := Nat.mul_le_mul_right (F e) h1
      have h3 := Nat.mul_le_mul_left j hre
      rw [hj, add_mul]; rw [add_mul] at h2
      lia
    have : (Neg G k x \ Q).card * F m₁ + (Pos G k x \ Q).card * F m₂
        + (Opp G k x \ Q).card * F r + Q.card * F D + ((J \ Q) \ Opp G k x).card * F e ≤ S := by
      have : (((Neg G k x \ Q).card * F m₁ + (Pos G k x \ Q).card * F m₂
        + (Opp G k x \ Q).card * F r + Q.card * F D + ((J \ Q) \ Opp G k x).card * F e : ℕ) : ℤ)
          ≤ S := by
        rw [Nat.cast_add, Nat.cast_add, Nat.cast_add, Nat.cast_add]; linarith
      exact_mod_cast this
    lia
  rcases hc _ hqc m₁ (by lia) m₂ (by lia) with h | h
  · have h1 := Nat.zero_le ((4 * k - m₁ - m₂ - 2 * e - b - Q.card) * F r)
    have h2 := Nat.zero_le ((k - e - Q.card - (4 * k - m₁ - m₂ - 2 * e - b - Q.card)) * F e)
    lia
  · have := h e (by lia)
    lia

/-- Degree 21: no unfinished vertex, or at least 56. -/
theorem tight21 (hr : G.IsRegularOfDegree 21) (hn : Fintype.card V = 21 ^ 2 + 1)
    (hB : (B G).Nonempty) : 56 ≤ (B G).card := by
  by_contra h
  obtain ⟨x, hx⟩ := hB
  exact mem_B.1 hx (tight hr hn (by norm_num) 18 892 55 3 (by lia) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by decide +kernel) (by decide +kernel) x)

/-- Degree 31: no unfinished vertex, or at least 90. -/
theorem tight31 (hr : G.IsRegularOfDegree 31) (hn : Fintype.card V = 31 ^ 2 + 1)
    (hB : (B G).Nonempty) : 90 ≤ (B G).card := by
  by_contra h
  obtain ⟨x, hx⟩ := hB
  exact mem_B.1 hx (tight hr hn (by norm_num) 28 2390 89 3 (by lia) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by decide +kernel) (by decide +kernel) x)

/-- Degree 43: no unfinished vertex, or at least 132. -/
theorem tight43 (hr : G.IsRegularOfDegree 43) (hn : Fintype.card V = 43 ^ 2 + 1)
    (hB : (B G).Nonempty) : 132 ≤ (B G).card := by
  by_contra h
  obtain ⟨x, hx⟩ := hB
  exact mem_B.1 hx (tight hr hn (by norm_num) 40 5336 131 3 (by lia) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by decide +kernel) (by decide +kernel) x)

/-- Degree 57: no unfinished vertex, or at least 181. -/
theorem tight57 (hr : G.IsRegularOfDegree 57) (hn : Fintype.card V = 57 ^ 2 + 1)
    (hB : (B G).Nonempty) : 181 ≤ (B G).card := by
  by_contra h
  obtain ⟨x, hx⟩ := hB
  exact mem_B.1 hx (tight hr hn (by norm_num) 54 10320 180 3 (by lia) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by decide +kernel) (by decide +kernel) x)

end Finished

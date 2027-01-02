import Finished.Split
import Finished.Covered
import Finished.Tight

/-!
# For large `k`, at most `4k - 6` failures means a Moore graph or one edge swap

The error matrix `M` has no eigenvalue below `-(k - 3/4)`. If the failures are not covered by a few
vertices, and there are at most `4k` of them, then some row of `M` is so tight that the block of its
negative entries, or a combination with its parallel rows, would need a smaller eigenvalue.
-/

namespace Finished

open Finset SimpleGraph Classical

set_option linter.unusedSectionVars false

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} {k : ℕ}

/-- **Least eigenvalue of the error matrix.** -/
theorem quad (hr : G.IsRegularOfDegree k) (hn : Fintype.card V = k ^ 2 + 1) (h0 : 1 ≤ k)
    (v : V → ℝ) :
    -((k : ℝ) - 3 / 4) * ∑ x, v x ^ 2 ≤ ∑ x, ∑ y, v x * (M G k x y : ℝ) * v y := by
  let w : V → ℝ := fun z => (∑ x, (a G z x : ℝ) * v x) + v z / 2
  have h1 : ∑ z, w z ^ 2 = (∑ x, ∑ y, v x * (M G k x y : ℝ) * v y) + (k - 3 / 4) * ∑ x, v x ^ 2
      + (∑ x, v x) ^ 2 := by
    have e1 : ∀ x y, (M G k x y : ℝ) = (∑ z, (a G z x : ℝ) * a G z y) + a G x y - 1
        - (if x = y then (k : ℝ) - 1 else 0) := by
      intro x y; unfold M; push_cast
      rw [sum_congr rfl fun z _ => by rw [a_symm G x z]]
    have e2 : ∑ z, w z ^ 2 = (∑ x, ∑ y, v x * (∑ z, (a G z x : ℝ) * a G z y) * v y)
        + (∑ x, ∑ y, v x * (a G x y : ℝ) * v y) + (∑ x, v x ^ 2) / 4 := by
      have : ∀ z, w z ^ 2 = (∑ x, ∑ y, ((a G z x : ℝ) * v x) * ((a G z y : ℝ) * v y))
          + (∑ y, v z * (a G z y : ℝ) * v y) + v z ^ 2 / 4 := by
        intro z
        rw [← sum_mul_sum]
        have : ∑ y, v z * (a G z y : ℝ) * v y = v z * ∑ y, (a G z y : ℝ) * v y := by
          rw [mul_sum]; exact sum_congr rfl fun y _ => by ring
        rw [this]; simp only [w]; ring
      rw [sum_congr rfl fun z _ => this z, sum_add_distrib, sum_add_distrib, sum_div]
      congr 2
      rw [sum_comm]
      refine sum_congr rfl fun x _ => ?_
      rw [sum_comm]
      refine sum_congr rfl fun y _ => ?_
      rw [mul_sum, sum_mul]; exact sum_congr rfl fun z _ => by ring
    have e3 : ∑ x, ∑ y, v x * (M G k x y : ℝ) * v y
        = (∑ x, ∑ y, v x * (∑ z, (a G z x : ℝ) * a G z y) * v y)
          + (∑ x, ∑ y, v x * (a G x y : ℝ) * v y) - (∑ x, v x) ^ 2
          - ((k : ℝ) - 1) * ∑ x, v x ^ 2 := by
      have : ∀ x, ∑ y, v x * (M G k x y : ℝ) * v y
          = (∑ y, v x * (∑ z, (a G z x : ℝ) * a G z y) * v y) + (∑ y, v x * (a G x y : ℝ) * v y)
            - v x * ∑ y, v y - ((k : ℝ) - 1) * v x ^ 2 := by
        intro x
        have : ((k : ℝ) - 1) * v x ^ 2 = ∑ y, if x = y then ((k : ℝ) - 1) * v x * v y else 0 := by
          simp; ring
        rw [this, mul_sum, ← sum_add_distrib, ← sum_sub_distrib, ← sum_sub_distrib]
        refine sum_congr rfl fun y _ => ?_
        rw [e1]; split_ifs <;> ring
      rw [sum_congr rfl fun x _ => this x, sum_sub_distrib, sum_sub_distrib, sum_add_distrib,
        ← sum_mul, ← mul_sum]; ring
    rw [e2, e3]; ring
  have h2 : ∑ z, w z = (k + 1 / 2) * ∑ x, v x := by
    simp only [w]
    rw [sum_add_distrib, sum_comm, ← sum_div]
    have : ∀ x, ∑ z, (a G z x : ℝ) * v x = k * v x := by
      intro x; rw [← sum_mul]; congr 1; exact_mod_cast deg' hr x
    rw [sum_congr rfl fun x _ => this x, ← mul_sum]; ring
  have h3 := sq_sum_le_card_mul_sum_sq (s := (univ : Finset V)) (f := w)
  rw [h2, card_univ, hn] at h3
  push_cast at h3
  have h4 : (∑ x, v x) ^ 2 ≤ ∑ z, w z ^ 2 := by
    have h5 : (0 : ℝ) < k ^ 2 + 1 := by positivity
    have h6 : 0 ≤ (∑ x, v x) ^ 2 := sq_nonneg _
    have h7 : (1 : ℝ) ≤ k := by exact_mod_cast h0
    have h8 : ((k : ℝ) ^ 2 + 1) * (∑ x, v x) ^ 2 ≤ ((k + 1 / 2) * ∑ x, v x) ^ 2 := by
      rw [mul_pow]; exact mul_le_mul_of_nonneg_right (by nlinarith) h6
    exact le_of_mul_le_mul_left (h8.trans h3) h5
  linarith

/-- finished neighbours -/
noncomputable def FN (G : SimpleGraph V) (x : V) : Finset V :=
  univ.filter fun g => G.Adj g x ∧ Fin G g

/-- the other unfinished neighbours of `g` -/
noncomputable def Tg (G : SimpleGraph V) (x g : V) : Finset V :=
  ((B G).filter fun y => G.Adj g y).erase x

/-- finished neighbours of `x` with exactly one other unfinished neighbour -/
noncomputable def sg (G : SimpleGraph V) (x : V) : Finset V := (FN G x).filter fun g => (Tg G x g).card = 1

/-- vertices whose row is minus the row of `x` -/
noncomputable def Op (G : SimpleGraph V) (k : ℕ) (x : V) : Finset V :=
  univ.filter fun y => ∀ w, M G k w y = - M G k w x

theorem mem_FN {x g : V} : g ∈ FN G x ↔ G.Adj g x ∧ Fin G g := by simp [FN]
theorem mem_Tg {x g y : V} : y ∈ Tg G x g ↔ y ≠ x ∧ y ∈ B G ∧ G.Adj g y := by simp [Tg]

section rows
variable (hr : G.IsRegularOfDegree k) (hn : Fintype.card V = k ^ 2 + 1)
include hr hn

theorem Tg_sum {x g : V} (hg : g ∈ FN G x) (w : V) : ∑ y ∈ Tg G x g, M G k w y = - M G k w x := by
  obtain ⟨h1, h2⟩ := mem_FN.1 hg
  have hc := cancel hr hn w h2
  rw [← add_sum_erase _ _ (mem_univ x), a_adj G h1.symm, mul_one] at hc
  have : ∑ y ∈ univ.erase x, M G k w y * a G y g = ∑ y ∈ Tg G x g, M G k w y := by
    symm
    rw [← sum_subset (s₁ := Tg G x g) (f := fun y => M G k w y * a G y g)]
    · exact sum_congr rfl fun y hy => by rw [a_adj G (mem_Tg.1 hy).2.2.symm, mul_one]
    · intro y hy; simp [(mem_Tg.1 hy).1]
    · intro y hy hy'
      by_contra c
      refine hy' (mem_Tg.2 ⟨ne_of_mem_erase hy, (zero_of hr hn (left_ne_zero_of_mul c)).2, ?_⟩)
      by_contra c'; exact right_ne_zero_of_mul c (by simp [a, G.adj_comm y g, c'])
  rw [this] at hc; lia

theorem Tg_zero {x g y : V} (hg : g ∈ FN G x) (hy : y ∈ Tg G x g) : M G k x y = 0 :=
  good_mid hr hn (mem_FN.1 hg).2 (mem_FN.1 hg).1.symm (mem_Tg.1 hy).2.2 (mem_Tg.1 hy).1.symm

theorem Tg_disj {x g g' : V} (hg : g ∈ FN G x) (hg' : g' ∈ FN G x) (h : g ≠ g') :
    Disjoint (Tg G x g) (Tg G x g') := by
  rw [Finset.disjoint_left]; intro y h1 h2
  exact (mem_Tg.1 h1).1 (one_walk hr hn (mem_FN.1 hg).2 h (mem_FN.1 hg).1 (mem_FN.1 hg').1.symm
    (mem_Tg.1 h1).2.2 (mem_Tg.1 h2).2.2.symm).symm

theorem Tg_pos {x g : V} (hx : x ∈ B G) (hg : g ∈ FN G x) : 1 ≤ (Tg G x g).card := by
  rw [Nat.one_le_iff_ne_zero]; intro h
  obtain ⟨y, hy⟩ := exists_neg (k := k) hx
  have := Tg_sum hr hn hg y
  rw [card_eq_zero.1 h, sum_empty, M_symm] at this; lia

/-- each single gives an opposite vertex, and they are different -/
theorem Op_card {x : V} : (sg G x).card ≤ (Op G k x).card := by
  have h : ∀ g ∈ sg G x, ∃ y, Tg G x g = {y} := fun g hg => card_eq_one.1 (mem_filter.1 hg).2
  choose! f hf using h
  refine card_le_card_of_injOn f (fun g hg => ?_) fun g hg g' hg' e => ?_
  · have h1 := Tg_sum hr hn (mem_filter.1 hg).1
    rw [hf g hg] at h1
    simp only [sum_singleton] at h1
    exact mem_coe.2 (by simp only [Op, mem_filter, mem_univ, true_and]; exact h1)
  · by_contra c
    have := Tg_disj hr hn (mem_filter.1 hg).1 (mem_filter.1 hg').1 c
    rw [hf g hg, hf g' hg', e] at this; simp at this

theorem FN_card (x : V) : ((FN G x).card : ℤ) = k - d G x := by rw [← fin_nbrs hr x]; rfl

/-- a positive entry `z` of row `x` is right with many negative entries of row `x` -/
theorem UP_low {x z : V} (hz : z ∈ Pos G k x) :
    -(((Neg G k x).card : ℤ) - (k - d G z)) ≤ ∑ w ∈ Neg G k x, M G k z w := by
  have hz' : 0 < M G k x z := by simpa [Pos] using hz
  have h : ∀ g ∈ FN G z, ∃ w ∈ Tg G z g, M G k x w < 0 := by
    intro g hg
    by_contra c; push Not at c
    have h1 := Tg_sum hr hn hg x
    have := sum_nonneg c
    lia
  choose! f f1 f2 using h
  have h1 : (FN G z).card ≤ ((Neg G k x).filter fun w => M G k z w = 0).card := by
    refine card_le_card_of_injOn f (fun g hg => ?_) fun g hg g' hg' e => ?_
    · exact mem_coe.2 (mem_filter.2 ⟨by simpa [Neg] using f2 g hg, Tg_zero hr hn hg (f1 g hg)⟩)
    · by_contra c
      exact Finset.disjoint_left.1 (Tg_disj hr hn hg hg' c) (f1 g hg) (e ▸ f1 g' hg')
  have h2 := card_filter_add_card_filter_not (s := Neg G k x) (fun w => M G k z w = 0)
  have h3 : ∑ w ∈ Neg G k x, M G k z w ≥ ∑ w ∈ Neg G k x, if M G k z w = 0 then (0 : ℤ) else -1 := by
    refine sum_le_sum fun w _ => ?_
    split_ifs with h
    · exact h.ge
    · exact M_ge _ _ (by rintro rfl; exact h (M_self hr z))
  have h4 : ∑ w ∈ Neg G k x, (if M G k z w = 0 then (0 : ℤ) else -1)
      = -(((Neg G k x).filter fun w => ¬ M G k z w = 0).card : ℤ) := by
    rw [sum_ite, sum_const_zero, zero_add, sum_const, nsmul_eq_mul]; ring
  rw [h4] at h3
  have h5 := FN_card hr hn z
  lia

/-- **One row.** The sum of `M` over the block of negative entries of row `x`. -/
theorem UU_up {x : V} (hx : x ∈ B G) :
    ∑ w ∈ Neg G k x, ∑ y ∈ Neg G k x, M G k w y ≤
      (Neg G k x).card * (1 - (k - d G x))
      + ∑ z ∈ Pos G k x, (((Neg G k x).card : ℤ) - (k - d G z))
      + (Neg G k x).card * ((B G).card - (Neg G k x).card - (Pos G k x).card - 1 - 2 * (k - d G x)
        + (sg G x).card) := by
  set U := Neg G k x with hU
  set P := Pos G k x with hP
  set T := (FN G x).biUnion (Tg G x) with hT
  have xU : ∀ y ∈ U, M G k x y < 0 := fun y hy => by simpa [hU, Neg] using hy
  have xP : ∀ y ∈ P, 0 < M G k x y := fun y hy => by simpa [hP, Pos] using hy
  have xT : ∀ y ∈ T, M G k x y = 0 := fun y hy => by
    obtain ⟨g, h1, h2⟩ := mem_biUnion.1 hy; exact Tg_zero hr hn h1 h2
  have dUP : Disjoint U P := Finset.disjoint_left.2 fun y h1 h2 => by
    have := xU y h1; have := xP y h2; lia
  have dUT : Disjoint (U ∪ P) T := Finset.disjoint_left.2 fun y h1 h2 => by
    have := xT y h2
    rcases mem_union.1 h1 with h | h
    · have := xU y h; lia
    · have := xP y h; lia
  have dx : x ∉ (U ∪ P) ∪ T := by
    intro h
    rcases mem_union.1 h with h | h
    · rcases mem_union.1 h with h | h
      · have := xU x h; rw [M_self hr] at this; lia
      · have := xP x h; rw [M_self hr] at this; lia
    · obtain ⟨g, _, h2⟩ := mem_biUnion.1 h; exact (mem_Tg.1 h2).1 rfl
  set A := insert x ((U ∪ P) ∪ T) with hA
  have AB : A ⊆ B G := by
    intro y hy
    rcases mem_insert.1 hy with rfl | h
    · exact hx
    rcases mem_union.1 h with h | h
    · rcases mem_union.1 h with h | h
      · exact (zero_of hr hn (xU y h).ne).2
      · exact (zero_of hr hn (xP y h).ne').2
    · obtain ⟨g, _, h2⟩ := mem_biUnion.1 h; exact (mem_Tg.1 h2).2.1
  have cT : T.card = ∑ g ∈ FN G x, (Tg G x g).card :=
    card_biUnion fun g hg g' hg' h => Tg_disj hr hn hg hg' h
  have cT' : 2 * ((FN G x).card : ℤ) - (sg G x).card ≤ T.card := by
    rw [cT]
    have h1 : ((sg G x).card : ℤ) = ∑ g ∈ FN G x, if (Tg G x g).card = 1 then 1 else 0 := by
      rw [sum_boole]; rfl
    rw [h1, Nat.cast_sum, sub_le_iff_le_add, ← sum_add_distrib, mul_comm, ← nsmul_eq_mul]
    refine card_nsmul_le_sum _ _ _ fun g hg => ?_
    have := Tg_pos hr hn hx hg
    split_ifs <;> lia
  have cA : A.card = 1 + U.card + P.card + T.card := by
    rw [hA, card_insert_of_notMem dx, card_union_of_disjoint dUT, card_union_of_disjoint dUP]; ring
  have cR := card_sdiff_add_card_eq_card AB
  have fN := FN_card hr hn x
  have rowsum : ∀ w ∈ U, ∑ y ∈ U, M G k w y ≤ (1 - ((FN G x).card : ℤ)) - ∑ y ∈ P, M G k w y
      + (B G \ A).card := by
    intro w hw
    have h0 : ∑ y ∈ B G, M G k w y = 0 := by
      rw [← row hr hn w]
      refine sum_subset (subset_univ _) fun y _ hy => ?_
      by_contra h; exact hy (zero_of hr hn h).2
    rw [← sum_sdiff AB, hA, sum_insert dx, sum_union dUT, sum_union dUP, ← hA] at h0
    have h1 : ∑ y ∈ T, M G k w y = - ((FN G x).card * M G k w x) := by
      rw [hT, sum_biUnion fun g hg g' hg' h => Tg_disj hr hn hg hg' h,
        sum_congr rfl fun g hg => Tg_sum hr hn hg w]; simp
    have h2 : M G k w x = -1 := by
      have h3 := xU w hw
      have := M_ge (G := G) (k := k) x w (by rintro rfl; rw [M_self hr] at h3; lia)
      rw [M_symm]; lia
    have h3 : -((B G \ A).card : ℤ) ≤ ∑ y ∈ B G \ A, M G k w y := by
      have : ∑ y ∈ B G \ A, (-1 : ℤ) ≤ ∑ y ∈ B G \ A, M G k w y := by
        refine sum_le_sum fun y hy => ?_
        by_cases e : w = y
        · rw [e, M_self hr]; lia
        · exact M_ge _ _ e
      simpa using this
    rw [h1, h2] at h0; lia
  have h1 := sum_le_sum rowsum
  rw [sum_add_distrib, sum_sub_distrib, sum_const, sum_const, nsmul_eq_mul, nsmul_eq_mul] at h1
  have h2 : ∑ w ∈ U, ∑ y ∈ P, M G k w y = ∑ z ∈ P, ∑ w ∈ U, M G k z w := by
    rw [sum_comm]; exact sum_congr rfl fun z _ => sum_congr rfl fun w _ => M_symm G w z
  have h3 := sum_le_sum fun z (hz : z ∈ P) => UP_low hr hn hz
  rw [sum_neg_distrib] at h3
  have h4 : ((B G \ A).card : ℤ) ≤ (B G).card - U.card - P.card - 1 - 2 * (k - d G x) + (sg G x).card := by
    rw [fN] at cT'; lia
  have h5 := mul_le_mul_of_nonneg_left h4 (Nat.cast_nonneg (α := ℤ) U.card)
  rw [h2] at h1
  rw [fN] at h1
  linarith

end rows

/-- numbers, first case: with little slack there must be many singles. Here `a`, `e` are the means of
`d` over the negative and positive entries of the row, and `l` is `d x`. -/
theorem arithA {k b u p l a e i UU T : ℝ} (hk : 9000 ≤ k) (hb : b ≤ 4 * k) (hub : u ≤ b)
    (hu : 389 / 400 * k ≤ u) (hp : 389 / 400 * k ≤ p) (hue : k - e ≤ u) (hpa : k - a ≤ p)
    (hla : l ≤ a) (hle : l ≤ e) (hsq : u * (a - 2) ^ 2 + p * (e - 2) ^ 2 ≤ 6 * k ^ 2)
    (hT : T ≤ u * (u - k + e))
    (h1 : UU ≤ u * (1 - (k - l)) + T + u * (b - u - p - 1 - 2 * (k - l) + i))
    (h2 : -(k - 3 / 4) * (u * (b - u)) ≤ b * UU) : 3 * k / 20 ≤ i := by
  have k0 : 0 < k := by linarith
  have u0 : 0 < u := by linarith
  have b0 : 0 < b := by linarith
  by_contra hi; push Not at hi
  have q1 : 389 / 400 * ((a - 2) ^ 2 + (e - 2) ^ 2) ≤ 6 * k := by
    have h3 := mul_le_mul_of_nonneg_right hu (sq_nonneg (a - 2))
    have h4 := mul_le_mul_of_nonneg_right hp (sq_nonneg (e - 2))
    have h5 : k * (389 / 400 * ((a - 2) ^ 2 + (e - 2) ^ 2)) ≤ k * (6 * k) := by linarith
    exact le_of_mul_le_mul_left h5 k0
  have t : 5 / 2 * (a - 2) + 11 / 4 * (e - 2) ≤ 98 / 1000 * k := by
    nlinarith [sq_nonneg ((a - 2) - 5 / 2 / (158 / 10000)), sq_nonneg ((e - 2) - 11 / 4 / (158 / 10000))]
  have e2 : UU ≤ u * (-k + (3 * l + a + e) + i) := by
    have : UU ≤ u * (b - u - p - 3 * k + 3 * l + i + (u - k + e)) := by linarith
    exact this.trans (mul_le_mul_of_nonneg_left (by linarith) u0.le)
  have e3 := mul_le_mul_of_nonneg_left e2 b0.le
  have e4 : -(k * (u * (b - u))) ≤ -(k - 3 / 4) * (u * (b - u)) := by
    have : 0 ≤ u * (b - u) := mul_nonneg u0.le (by linarith)
    linarith
  have e6 : 0 ≤ u * (b * (3 * l + a + e + i) - k * u) := by linarith
  have e7 : 0 ≤ b * (3 * l + a + e + i) - k * u := by
    by_contra c; push Not at c
    have := mul_neg_of_pos_of_neg u0 c; linarith
  have x0 : 0 ≤ 3 * l + a + e + i := by
    by_contra c; push Not at c
    have := mul_neg_of_pos_of_neg b0 c
    have := mul_pos k0 u0; linarith
  have e8 : k * u ≤ k * (4 * (3 * l + a + e + i)) := by
    have := mul_le_mul_of_nonneg_right hb x0; linarith
  have e9 := le_of_mul_le_mul_left e8 k0
  linarith

/-- numbers, second case: many opposite vertices. `l'` is the least `d` over them. -/
theorem arithB {k b u l l' a e i i' s UU PP UP T T' : ℝ} (hk : 9000 ≤ k) (hb : b ≤ 4 * k)
    (hu : 389 / 400 * k ≤ u) (hle : l ≤ e) (hi : 3 * k / 20 ≤ i) (hi' : 0 ≤ i') (hs : i + i' ≤ s)
    (hsq : i * (l' - 2) ^ 2 + u * (a - 2) ^ 2 + u * (e - 2) ^ 2 ≤ 6 * k ^ 2)
    (hT : T ≤ u * (u - k + e)) (hT' : T' ≤ u * (u - k + a))
    (h1 : UU ≤ u * (1 - (k - l)) + T + u * (b - u - u - 1 - 2 * (k - l) + i))
    (h2 : PP ≤ u * (1 - (k - l')) + T' + u * (b - u - u - 1 - 2 * (k - l') + i'))
    (h3 : -T ≤ UP)
    (h4 : -(k - 3 / 4) * (2 * u + s) ≤ UU + PP - 2 * UP - 4 * u * s) : False := by
  have k0 : 0 < k := by linarith
  have u0 : 0 < u := by linarith
  have s0 : 0 < s := by linarith
  have q1 : 3 / 20 * (l' - 2) ^ 2 + 389 / 400 * ((a - 2) ^ 2 + (e - 2) ^ 2) ≤ 6 * k := by
    have g1 := mul_le_mul_of_nonneg_right hi (sq_nonneg (l' - 2))
    have g2 := mul_le_mul_of_nonneg_right hu (sq_nonneg (a - 2))
    have g3 := mul_le_mul_of_nonneg_right hu (sq_nonneg (e - 2))
    have h5 : k * (3 / 20 * (l' - 2) ^ 2 + 389 / 400 * ((a - 2) ^ 2 + (e - 2) ^ 2)) ≤ k * (6 * k) := by
      linarith
    exact le_of_mul_le_mul_left h5 k0
  have t : 3 * (l' - 2) + 6 * (e - 2) + (a - 2) ≤ 26 / 100 * k := by
    nlinarith [sq_nonneg ((l' - 2) - 3 / (3 / 20) / (425 / 10000)),
      sq_nonneg ((e - 2) - 6 / (389 / 400) / (425 / 10000)),
      sq_nonneg ((a - 2) - 1 / (389 / 400) / (425 / 10000))]
  have e1 : UU + PP - 2 * UP - 4 * u * s ≤ u * (-2 * k + (3 * l' + 6 * e + a) - 3 * s) := by
    have : UU + PP - 2 * UP - 4 * u * s ≤ u * (2 * b - 10 * k + 3 * l + 3 * l' + 3 * e + a + i + i'
        - 4 * s) := by linarith
    exact this.trans (mul_le_mul_of_nonneg_left (by linarith) u0.le)
  have e2 : -(k * (2 * u + s)) ≤ -(k - 3 / 4) * (2 * u + s) := by linarith
  have e3 : u * (3 * s - (3 * l' + 6 * e + a)) ≤ k * s := by linarith
  have e4 : 389 / 400 * k * (3 * s - 263 / 1000 * k) ≤ u * (3 * s - (3 * l' + 6 * e + a)) :=
    mul_le_mul hu (by linarith) (by linarith) u0.le
  have e5 : k * (389 / 400 * (3 * s - 263 / 1000 * k)) ≤ k * s := by linarith
  have e6 := le_of_mul_le_mul_left e5 k0
  linarith

/-- numbers for one row with a light wrong pair: both least values are below `k/10` -/
theorem arith_row {k m₁ m₂ N₁ N₂ q D : ℝ} (hk : 9000 ≤ k) (hD : D = k - 7) (h1 : m₁ + 1 ≤ D)
    (h2 : m₂ + 1 ≤ D) (hm1 : 0 ≤ m₁) (hm2 : 0 ≤ m₂) (hN1 : 1 ≤ N₁) (hN2 : 1 ≤ N₂) (hq : 0 ≤ q)
    (hq' : q ≤ 6) (h3 : k - m₂ + (k - m₁) ≤ N₁ + N₂ + q) (h4 : k - m₂ - q ≤ N₁) (h5 : k - m₁ - q ≤ N₂)
    (h6 : ∀ g₁ g₂ : ℝ, (g₁ = 0 ∨ 2 ≤ m₁ ∧ g₁ = (m₁ - 2) ^ 2) → (g₂ = 0 ∨ 2 ≤ m₂ ∧ g₂ = (m₂ - 2) ^ 2) →
      N₁ * g₁ + N₂ * g₂ + q * (D - 2) ^ 2 ≤ 6 * k ^ 2) :
    m₁ ≤ k / 10 := by
  have k0 : 0 < k := by linarith
  have k2 : 0 < k ^ 2 := by positivity
  have D0 : 0 ≤ q * (D - 2) ^ 2 := mul_nonneg hq (sq_nonneg _)
  by_contra hc; push Not at hc
  have a1 : 99 / 10000 * k ^ 2 ≤ (m₁ - 2) ^ 2 := by
    have : (995 / 10000 * k) ^ 2 ≤ (m₁ - 2) ^ 2 := pow_le_pow_left₀ (by positivity) (by linarith) 2
    nlinarith
  have b1 := h6 _ 0 (Or.inr ⟨by linarith, rfl⟩) (Or.inl rfl)
  have n1 : N₁ ≤ 607 := by
    by_contra c; push Not at c
    have := mul_lt_mul c a1 (by positivity) (by linarith)
    nlinarith
  have hm2' : 93 / 100 * k ≤ m₂ := by linarith
  have a2 : 86 / 100 * k ^ 2 ≤ (m₂ - 2) ^ 2 := by
    have : (929 / 1000 * k) ^ 2 ≤ (m₂ - 2) ^ 2 := pow_le_pow_left₀ (by positivity) (by linarith) 2
    nlinarith
  have b2 := h6 0 _ (Or.inl rfl) (Or.inr ⟨by linarith, rfl⟩)
  have n2 : N₂ ≤ 7 := by
    by_contra c; push Not at c
    have := mul_lt_mul c a2 (by positivity) (by linarith)
    nlinarith
  have g : ∀ m : ℝ, k - 630 ≤ m → (k - 632) ^ 2 ≤ (m - 2) ^ 2 := fun m h =>
    pow_le_pow_left₀ (by linarith) (by linarith) 2
  have g' : ∀ m : ℝ, k - 20 ≤ m → 99 / 100 * k ^ 2 ≤ (m - 2) ^ 2 := by
    intro m h
    have : (k - 22) ^ 2 ≤ (m - 2) ^ 2 := pow_le_pow_left₀ (by linarith) (by linarith) 2
    nlinarith
  have f1 := g' m₁ (by linarith)
  have n1' : N₁ ≤ 7 := by
    by_contra c; push Not at c
    have := mul_lt_mul c f1 (by positivity) (by linarith)
    nlinarith
  have f2 := g' m₂ (by linarith)
  have f3 := g' D (by linarith)
  have b3 := h6 _ _ (Or.inr ⟨by linarith, rfl⟩) (Or.inr ⟨by linarith, rfl⟩)
  have j1 := mul_le_mul_of_nonneg_left f1 (show 0 ≤ N₁ by linarith)
  have j2 := mul_le_mul_of_nonneg_left f2 (show 0 ≤ N₂ by linarith)
  have j3 := mul_le_mul_of_nonneg_left f3 hq
  have : 16 * (99 / 100 * k ^ 2) ≤ (N₁ + N₂ + q) * (99 / 100 * k ^ 2) :=
    mul_le_mul_of_nonneg_right (by linarith) (by positivity)
  nlinarith

/-- indicator -/
noncomputable def ind (S : Finset V) (x : V) : ℝ := if x ∈ S then 1 else 0

theorem sum_ind (S : Finset V) (h : V → ℝ) : ∑ x, ind S x * h x = ∑ x ∈ S, h x := by
  simp [ind]

theorem sum_ind' (S : Finset V) (h : V → ℝ) : ∑ x, h x * ind S x = ∑ x ∈ S, h x := by
  simp [ind]

section final
variable (hr : G.IsRegularOfDegree k) (hn : Fintype.card V = k ^ 2 + 1)
include hr hn

/-- the eigenvalue bound for one set of unfinished vertices, after subtracting the mean -/
theorem quad_set (h0 : 1 ≤ k) {U : Finset V} (hU : U ⊆ B G) :
    -((k : ℝ) - 3 / 4) * (U.card * ((B G).card - U.card))
      ≤ (B G).card * ∑ w ∈ U, ∑ y ∈ U, (M G k w y : ℝ) := by
  set b : ℝ := ((B G).card : ℝ)
  set u : ℝ := (U.card : ℝ)
  rcases Nat.eq_zero_or_pos (B G).card with hb | hb
  · have : U = ∅ := by rw [card_eq_zero.1 hb] at hU; exact subset_empty.1 hU
    simp [u, this]
  have b0 : 0 < b := by simp only [b]; exact_mod_cast hb
  have hq := quad hr hn h0 (fun x => b * ind U x - u * ind (B G) x)
  have z1 : ∀ w, ∑ y ∈ B G, (M G k w y : ℝ) = 0 := by
    intro w
    have : ∑ y ∈ B G, M G k w y = 0 := by
      rw [← row hr hn w]
      refine sum_subset (subset_univ _) fun y _ hy => ?_
      by_contra h; exact hy (zero_of hr hn h).2
    exact_mod_cast this
  have e1 : ∑ x, (b * ind U x - u * ind (B G) x) ^ 2 = b * (u * (b - u)) := by
    have : ∀ x, (b * ind U x - u * ind (B G) x) ^ 2
        = (b ^ 2 - 2 * b * u) * (ind U x * 1) + u ^ 2 * (ind (B G) x * 1) := by
      intro x
      by_cases h1 : x ∈ U
      · simp [ind, h1, hU h1]; ring
      · by_cases h2 : x ∈ B G <;> simp [ind, h1, h2]
    rw [sum_congr rfl fun x _ => this x, sum_add_distrib, ← mul_sum, ← mul_sum, sum_ind, sum_ind]
    simp only [sum_const, nsmul_eq_mul, mul_one]
    change (b ^ 2 - 2 * b * u) * u + u ^ 2 * b = _
    ring
  have e2 : ∑ x, ∑ y, (b * ind U x - u * ind (B G) x) * (M G k x y : ℝ) * (b * ind U y - u * ind (B G) y)
      = b * (b * ∑ w ∈ U, ∑ y ∈ U, (M G k w y : ℝ)) := by
    have i1 : ∀ x, ∑ y, (b * ind U x - u * ind (B G) x) * (M G k x y : ℝ)
        * (b * ind U y - u * ind (B G) y)
        = b * (b * (ind U x * ∑ y ∈ U, (M G k x y : ℝ)))
          - u * (b * (ind (B G) x * ∑ y ∈ U, (M G k x y : ℝ))) := by
      intro x
      have : ∀ y, (b * ind U x - u * ind (B G) x) * (M G k x y : ℝ) * (b * ind U y - u * ind (B G) y)
          = (b * ind U x - u * ind (B G) x) * (b * ((M G k x y : ℝ) * ind U y)
            - u * ((M G k x y : ℝ) * ind (B G) y)) := fun y => by ring
      rw [sum_congr rfl fun y _ => this y, ← mul_sum, sum_sub_distrib, ← mul_sum, ← mul_sum,
        sum_ind', sum_ind', z1]; ring
    rw [sum_congr rfl fun x _ => i1 x, sum_sub_distrib, ← mul_sum, ← mul_sum, ← mul_sum, ← mul_sum,
      sum_ind, sum_ind]
    have : ∑ x ∈ B G, ∑ y ∈ U, (M G k x y : ℝ) = 0 := by
      rw [sum_comm]; refine sum_eq_zero fun y _ => ?_
      rw [← z1 y]; exact sum_congr rfl fun x _ => by rw [M_symm]
    rw [this]; ring
  rw [e1, e2] at hq
  refine le_of_mul_le_mul_left ?_ b0
  linarith

/-- the eigenvalue bound for the signed combination in the second case -/
theorem quad_four (h0 : 1 ≤ k) {x x' : V} (hx' : x' ∈ Op G k x) (hx : x ∈ B G) :
    -((k : ℝ) - 3 / 4) * (2 * (Neg G k x).card + ((Op G k x').card + (Op G k x).card)) ≤
      (∑ w ∈ Neg G k x, ∑ y ∈ Neg G k x, (M G k w y : ℝ))
      + (∑ w ∈ Pos G k x, ∑ y ∈ Pos G k x, (M G k w y : ℝ))
      - 2 * (∑ z ∈ Pos G k x, ∑ w ∈ Neg G k x, (M G k z w : ℝ))
      - 4 * (Neg G k x).card * ((Op G k x').card + (Op G k x).card) ∧
    (Pos G k x).card = (Neg G k x).card := by
  have ox' : ∀ w, M G k w x' = - M G k w x := by simpa [Op] using hx'
  set U := Neg G k x with hU
  set P := Pos G k x with hP
  set X := Op G k x' with hX
  set Y := Op G k x with hY
  have rX : ∀ y ∈ X, ∀ w, M G k w y = M G k w x := fun y hy w => by
    have : ∀ w, M G k w y = - M G k w x' := by simpa [hX, Op] using hy
    rw [this, ox', neg_neg]
  have rY : ∀ y ∈ Y, ∀ w, M G k w y = - M G k w x := fun y hy => by simpa [hY, Op] using hy
  have vU : ∀ y ∈ U, M G k x y = -1 := fun y hy => by
    have h1 : M G k x y < 0 := by simpa [hU, Neg] using hy
    have := M_ge (G := G) (k := k) x y (by rintro rfl; rw [M_self hr] at h1; lia)
    lia
  have vP : ∀ y ∈ P, M G k x y = 1 := fun y hy => by
    have h1 : 0 < M G k x y := by simpa [hP, Pos] using hy
    have h2 := ox' y
    rw [M_symm _ y x] at h2
    have := M_ge (G := G) (k := k) y x' (by rintro rfl; rw [M_self hr] at h2; lia)
    lia
  have hup : P.card = U.card := by
    have h1 := row_signs hr hn x
    rw [sum_congr rfl vP] at h1
    simpa using h1
  have vX : ∀ y ∈ X, M G k x y = 0 := fun y hy => by rw [rX y hy, M_self hr]
  have vY : ∀ y ∈ Y, M G k x y = 0 := fun y hy => by rw [rY y hy, M_self hr, neg_zero]
  have dXY : ∀ y ∈ X, y ∉ Y := fun y h1 h2 => by
    obtain ⟨w, hw⟩ := exists_neg (k := k) hx
    have h3 := rX y h1 w; have h4 := rY y h2 w
    rw [M_symm] at hw; lia
  have hq := quad hr hn h0 (fun y => ind U y + ind X y - ind P y - ind Y y)
  have e1 : ∑ y, (ind U y + ind X y - ind P y - ind Y y) ^ 2
      = 2 * U.card + (X.card + Y.card) := by
    have : ∀ y, (ind U y + ind X y - ind P y - ind Y y) ^ 2
        = ind U y * 1 + ind X y * 1 + ind P y * 1 + ind Y y * 1 := by
      intro y
      by_cases a1 : y ∈ U
      · have h := vU y a1
        have a2 : y ∉ P := fun c => by have := vP y c; lia
        have a3 : y ∉ X := fun c => by have := vX y c; lia
        have a4 : y ∉ Y := fun c => by have := vY y c; lia
        simp [ind, a1, a2, a3, a4]
      by_cases a2 : y ∈ P
      · have h := vP y a2
        have a3 : y ∉ X := fun c => by have := vX y c; lia
        have a4 : y ∉ Y := fun c => by have := vY y c; lia
        simp [ind, a1, a2, a3, a4]
      by_cases a3 : y ∈ X
      · simp [ind, a1, a2, a3, dXY y a3]
      · by_cases a4 : y ∈ Y <;> simp [ind, a1, a2, a3, a4]
    rw [sum_congr rfl fun y _ => this y, sum_add_distrib, sum_add_distrib, sum_add_distrib]
    rw [sum_ind, sum_ind, sum_ind, sum_ind]
    simp only [sum_const, nsmul_eq_mul, mul_one]
    rw [hup]; ring
  let h : V → ℝ := fun w => (∑ y ∈ U, (M G k w y : ℝ)) + X.card * M G k w x
    - (∑ y ∈ P, (M G k w y : ℝ)) + Y.card * M G k w x
  have e2 : ∀ w, ∑ y, (ind U w + ind X w - ind P w - ind Y w) * (M G k w y : ℝ)
      * (ind U y + ind X y - ind P y - ind Y y)
      = ind U w * h w + ind X w * h w - ind P w * h w - ind Y w * h w := by
    intro w
    have t : ∀ y, (ind U w + ind X w - ind P w - ind Y w) * (M G k w y : ℝ)
        * (ind U y + ind X y - ind P y - ind Y y) = (ind U w + ind X w - ind P w - ind Y w)
          * ((M G k w y : ℝ) * ind U y + (M G k w y : ℝ) * ind X y - (M G k w y : ℝ) * ind P y
            - (M G k w y : ℝ) * ind Y y) := fun y => by ring
    rw [sum_congr rfl fun y _ => t y, ← mul_sum, sum_sub_distrib, sum_sub_distrib, sum_add_distrib,
      sum_ind', sum_ind', sum_ind', sum_ind']
    have t1 : ∑ y ∈ X, (M G k w y : ℝ) = X.card * M G k w x := by
      rw [sum_congr rfl fun y hy => by rw [rX y hy w]]; simp
    have t2 : ∑ y ∈ Y, (M G k w y : ℝ) = -(Y.card * M G k w x) := by
      rw [sum_congr rfl fun y hy => by rw [rY y hy w]]; simp
    rw [t1, t2]; simp only [h]; ring
  have hXv : ∀ w ∈ X, h w = -2 * U.card := by
    intro w hw
    have t : ∀ y, M G k w y = M G k x y := fun y => by rw [M_symm, rX w hw, M_symm]
    simp only [h]
    have t1 : ∑ y ∈ U, (M G k w y : ℝ) = ∑ y ∈ U, (-1 : ℝ) :=
      sum_congr rfl fun y hy => by rw [t y, vU y hy]; norm_num
    have t2 : ∑ y ∈ P, (M G k w y : ℝ) = ∑ y ∈ P, (1 : ℝ) :=
      sum_congr rfl fun y hy => by rw [t y, vP y hy]; norm_num
    rw [t1, t2, t x, M_self hr]
    simp [hup]; ring
  have hYv : ∀ w ∈ Y, h w = 2 * U.card := by
    intro w hw
    have t : ∀ y, M G k w y = - M G k x y := fun y => by rw [M_symm, rY w hw, M_symm]
    simp only [h]
    have t1 : ∑ y ∈ U, (M G k w y : ℝ) = ∑ y ∈ U, (1 : ℝ) :=
      sum_congr rfl fun y hy => by rw [t y, vU y hy]; norm_num
    have t2 : ∑ y ∈ P, (M G k w y : ℝ) = ∑ y ∈ P, (-1 : ℝ) :=
      sum_congr rfl fun y hy => by rw [t y, vP y hy]; norm_num
    rw [t1, t2, t x, M_self hr]
    simp [hup]; ring
  have hUv : ∑ w ∈ U, h w = (∑ w ∈ U, ∑ y ∈ U, (M G k w y : ℝ))
      - (∑ z ∈ P, ∑ w ∈ U, (M G k z w : ℝ)) - U.card * (X.card + Y.card) := by
    have t : ∀ w ∈ U, h w = (∑ y ∈ U, (M G k w y : ℝ)) - (∑ y ∈ P, (M G k w y : ℝ))
        - (X.card + Y.card) := by
      intro w hw; simp only [h]; rw [M_symm _ w x, vU w hw]; push_cast; ring
    have t1 : ∑ w ∈ U, ∑ y ∈ P, (M G k w y : ℝ) = ∑ z ∈ P, ∑ w ∈ U, (M G k z w : ℝ) := by
      rw [sum_comm]; exact sum_congr rfl fun z _ => sum_congr rfl fun w _ => by rw [M_symm]
    rw [sum_congr rfl t, sum_sub_distrib, sum_sub_distrib, t1]
    simp only [sum_const, nsmul_eq_mul]
  have hPv : ∑ w ∈ P, h w = (∑ z ∈ P, ∑ w ∈ U, (M G k z w : ℝ))
      - (∑ w ∈ P, ∑ y ∈ P, (M G k w y : ℝ)) + U.card * (X.card + Y.card) := by
    have t : ∀ w ∈ P, h w = (∑ y ∈ U, (M G k w y : ℝ)) - (∑ y ∈ P, (M G k w y : ℝ))
        + (X.card + Y.card) := by
      intro w hw; simp only [h]; rw [M_symm _ w x, vP w hw]; push_cast; ring
    rw [sum_congr rfl t, sum_add_distrib, sum_sub_distrib]
    simp only [sum_const, nsmul_eq_mul]
    rw [hup]
  rw [e1, sum_congr rfl fun w _ => e2 w, sum_sub_distrib, sum_sub_distrib, sum_add_distrib,
    sum_ind, sum_ind, sum_ind, sum_ind, hUv, hPv, sum_congr rfl hXv, sum_congr rfl hYv] at hq
  simp only [sum_const, nsmul_eq_mul] at hq
  exact ⟨by linarith, hup⟩

/-- **Theorem (large degree).** For `k ≥ 9000`, a `k`-regular graph on `k² + 1` vertices with at
most `4k - 6` unfinished vertices is a Moore graph, or a Moore graph after one edge swap. -/
theorem large (hk : 9000 ≤ k) (hb : (B G).card + 6 ≤ 4 * k) :
    (∀ x, Fin G x) ∨ ∃ (H : SimpleGraph V) (a b c d : V), H.IsRegularOfDegree k ∧ (∀ x, Fin H x) ∧
      Apart H a b c d ∧ G = swap H a b c d := by
  have kR : (9000 : ℝ) ≤ k := by exact_mod_cast hk
  have bR : ((B G).card : ℝ) ≤ 4 * k := by
    have : (B G).card ≤ 4 * k := by lia
    exact_mod_cast this
  have hS : ∑ x ∈ B G, ((d G x : ℝ) - 2) ^ 2 ≤ 6 * (k : ℝ) ^ 2 := by
    rcases (B G).eq_empty_or_nonempty with h0 | h0
    · rw [h0]; simp
    have h1 := squares_two hr hn
    have h2 : ∑ x ∈ B G, ((d G x : ℝ) - 2) ^ 2 ≤ ((B G).card : ℝ) * (B G).card
        - (4 * k + 3) * (B G).card + 6 * ((k : ℝ) ^ 2 + 1) := by exact_mod_cast h1
    have h3 : (2 : ℝ) ≤ (B G).card := by
      obtain ⟨x, hx⟩ := h0
      have h4 := card_signs hr hn hx
      have h5 : 1 ≤ (Neg G k x).card := by
        obtain ⟨y, hy⟩ := exists_neg (k := k) hx
        exact card_pos.2 ⟨y, by simpa [Neg] using hy⟩
      exact_mod_cast (by lia : 2 ≤ (B G).card)
    nlinarith
  have fR : ∀ x, 0 ≤ ((d G x : ℝ) - 2) ^ 2 := fun x => sq_nonneg _
  have dR : ∀ x, 0 ≤ (d G x : ℝ) := fun x => by exact_mod_cast d_nonneg (G := G) x
  have sub : ∀ T ⊆ B G, ∑ x ∈ T, ((d G x : ℝ) - 2) ^ 2 ≤ 6 * (k : ℝ) ^ 2 := fun T hT =>
    (sum_le_sum_of_subset_of_nonneg hT fun x _ _ => fR x).trans hS
  have low : ∀ (T : Finset V) (c : ℝ), 2 ≤ c → (∀ x ∈ T, c ≤ d G x) →
      T.card * (c - 2) ^ 2 ≤ ∑ x ∈ T, ((d G x : ℝ) - 2) ^ 2 := by
    intro T c h0 h
    rw [← nsmul_eq_mul]
    exact card_nsmul_le_sum _ _ _ fun x hx => pow_le_pow_left₀ (by linarith) (by linarith [h x hx]) 2
  -- the mean of `d` over a set
  let av : Finset V → ℝ := fun T => (∑ x ∈ T, (d G x : ℝ)) / T.card
  have avs : ∀ T : Finset V, 0 < (T.card : ℝ) → ∑ x ∈ T, (d G x : ℝ) = T.card * av T := by
    intro T h; simp only [av]; field_simp
  have avq : ∀ T : Finset V, 0 < (T.card : ℝ) →
      T.card * (av T - 2) ^ 2 ≤ ∑ x ∈ T, ((d G x : ℝ) - 2) ^ 2 := by
    intro T h
    have h1 := sq_sum_le_card_mul_sum_sq (s := T) (f := fun x => (d G x : ℝ) - 2)
    have h2 : ∑ x ∈ T, ((d G x : ℝ) - 2) = T.card * (av T - 2) := by
      rw [sum_sub_distrib, avs T h]; simp; ring
    rw [h2] at h1
    refine le_of_mul_le_mul_left ?_ h
    linarith
  have avge : ∀ (T : Finset V) (c : ℝ), 0 < (T.card : ℝ) → (∀ x ∈ T, c ≤ d G x) → c ≤ av T := by
    intro T c h h1
    have h2 := card_nsmul_le_sum T (fun x => (d G x : ℝ)) c h1
    rw [nsmul_eq_mul, avs T h] at h2
    exact le_of_mul_le_mul_left h2 h
  set D := k - 7 with hD
  have DR : (D : ℝ) = k - 7 := by rw [hD, Nat.cast_sub (by lia)]; norm_num
  set Q := (B G).filter fun x => (D : ℤ) ≤ d G x with hQ
  have QB : Q ⊆ B G := filter_subset _ _
  have dQ : ∀ x ∈ Q, (D : ℝ) ≤ d G x := fun x hx => by exact_mod_cast (mem_filter.1 hx).2
  have hqc : Q.card ≤ 6 := by
    by_contra h
    have h1 := (low Q D (by rw [DR]; linarith) dQ).trans (sub Q QB)
    have h2 : (7 : ℝ) ≤ Q.card := by exact_mod_cast (by lia : 7 ≤ Q.card)
    have h3 : 99 / 100 * (k : ℝ) ^ 2 ≤ ((D : ℝ) - 2) ^ 2 := by rw [DR]; nlinarith
    have h4 := mul_le_mul h2 h3 (by positivity) (by positivity)
    nlinarith
  have hqR : (Q.card : ℝ) ≤ 6 := by exact_mod_cast hqc
  rcases (L G k Q).eq_empty_or_nonempty with hL | hL
  · rcases covered_exact hr hn (by lia) Q (by lia) (fun x hx y hy => by
      by_contra h
      have : x ∈ L G k Q := mem_L.2 ⟨hx, y, hy, h⟩
      rw [hL] at this; simp at this) with h | ⟨H, a, b, c, d, h1, h2, h3, h4, -⟩ | h
    · exact Or.inl h
    · exact Or.inr ⟨H, a, b, c, d, h1, h2, h3, h4⟩
    · lia
  exfalso
  have light : ∀ y, y ∉ Q → y ∈ B G → d G y + 1 ≤ D := by
    intro y h1 h2; by_contra h; exact h1 (mem_filter.2 ⟨h2, by lia⟩)
  obtain ⟨x, hxL, hmin⟩ := exists_min_image _ (fun y => d G y) hL
  have hx : x ∈ B G := L_sub hr hn hxL
  obtain ⟨hxQ, y, hyQ, hy⟩ := mem_L.1 hxL
  have NB : ∀ v, Neg G k v ⊆ B G := fun v w hw => by
    have : M G k v w < 0 := by simpa [Neg] using hw
    exact (zero_of hr hn this.ne).2
  have PB : ∀ v, Pos G k v ⊆ B G := fun v w hw => by
    have : 0 < M G k v w := by simpa [Pos] using hw
    exact (zero_of hr hn this.ne').2
  have hdis : Disjoint (Neg G k x) (Pos G k x) := by
    rw [Finset.disjoint_left]; intro y; simp [Neg, Pos]; intro h; linarith
  -- both signs have a light entry with small `d`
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
  have l1 : (d G y₁ : ℝ) + 1 ≤ D := by exact_mod_cast light y₁ hy0.2 (zero_of hr hn hy0.1.ne).2
  have l2 : (d G z₁ : ℝ) + 1 ≤ D := by exact_mod_cast light z₁ hz0.2 (zero_of hr hn hz0.1.ne').2
  have s1 : (k : ℝ) - d G z₁ ≤ (Neg G k x).card := by exact_mod_cast (other_sign hr hn x z₁).2 hz0.1
  have s2 : (k : ℝ) - d G y₁ ≤ (Pos G k x).card := by exact_mod_cast (other_sign hr hn x y₁).1 hy0.1
  have c1 : ((Neg G k x \ Q).card : ℝ) + (Neg G k x ∩ Q).card = (Neg G k x).card := by
    exact_mod_cast card_sdiff_add_card_inter (Neg G k x) Q
  have c2 : ((Pos G k x \ Q).card : ℝ) + (Pos G k x ∩ Q).card = (Pos G k x).card := by
    exact_mod_cast card_sdiff_add_card_inter (Pos G k x) Q
  have c3 : ((Neg G k x ∩ Q).card : ℝ) + (Pos G k x ∩ Q).card ≤ Q.card := by
    have : (Neg G k x ∩ Q).card + (Pos G k x ∩ Q).card ≤ Q.card := by
      rw [← card_union_of_disjoint (hdis.mono inter_subset_left inter_subset_left)]
      exact card_le_card (union_subset inter_subset_right inter_subset_right)
    exact_mod_cast this
  have n1 : (1 : ℝ) ≤ (Neg G k x \ Q).card := by exact_mod_cast both.1.card_pos
  have n2 : (1 : ℝ) ≤ (Pos G k x \ Q).card := by exact_mod_cast both.2.card_pos
  have c5 : ∀ g₁ g₂ : ℝ, (g₁ = 0 ∨ 2 ≤ (d G y₁ : ℝ) ∧ g₁ = ((d G y₁ : ℝ) - 2) ^ 2) →
      (g₂ = 0 ∨ 2 ≤ (d G z₁ : ℝ) ∧ g₂ = ((d G z₁ : ℝ) - 2) ^ 2) →
      ((Neg G k x \ Q).card : ℝ) * g₁ + (Pos G k x \ Q).card * g₂ + Q.card * ((D : ℝ) - 2) ^ 2
        ≤ 6 * (k : ℝ) ^ 2 := by
    intro g₁ g₂ h1 h2
    have h1 : ((Neg G k x \ Q).card : ℝ) * g₁ ≤ ∑ x ∈ Neg G k x \ Q, ((d G x : ℝ) - 2) ^ 2 := by
      rcases h1 with h | ⟨h, rfl⟩
      · rw [h, mul_zero]; exact sum_nonneg fun x _ => fR x
      · exact low _ _ h fun w hw => by exact_mod_cast hy1' w hw
    have h2 : ((Pos G k x \ Q).card : ℝ) * g₂ ≤ ∑ x ∈ Pos G k x \ Q, ((d G x : ℝ) - 2) ^ 2 := by
      rcases h2 with h | ⟨h, rfl⟩
      · rw [h, mul_zero]; exact sum_nonneg fun x _ => fR x
      · exact low _ _ h fun w hw => by exact_mod_cast hz1' w hw
    have h3 := low Q D (by rw [DR]; linarith) dQ
    have h4 := sub ((Neg G k x \ Q) ∪ (Pos G k x \ Q) ∪ Q)
      (union_subset (union_subset (sdiff_subset.trans (NB x)) (sdiff_subset.trans (PB x))) QB)
    rw [sum_union (disjoint_union_left.2 ⟨sdiff_disjoint, sdiff_disjoint⟩),
      sum_union (hdis.mono sdiff_subset sdiff_subset)] at h4
    linarith
  have i1 : (0 : ℝ) ≤ (Neg G k x ∩ Q).card := Nat.cast_nonneg _
  have i2 : (0 : ℝ) ≤ (Pos G k x ∩ Q).card := Nat.cast_nonneg _
  have my : (d G y₁ : ℝ) ≤ k / 10 :=
    arith_row kR DR l1 l2 (dR _) (dR _) n1 n2 (Nat.cast_nonneg _) hqR (by linarith) (by linarith)
      (by linarith) c5
  have mz : (d G z₁ : ℝ) ≤ k / 10 :=
    arith_row kR DR l2 l1 (dR _) (dR _) n2 n1 (Nat.cast_nonneg _) hqR (by linarith) (by linarith)
      (by linarith) fun g₁ g₂ h1 h2 => by linarith [c5 g₂ g₁ h2 h1]
  have hu0 : 9 / 10 * (k : ℝ) ≤ (Neg G k x).card := by linarith
  have hp0 : 9 / 10 * (k : ℝ) ≤ (Pos G k x).card := by linarith
  have up0 : (0 : ℝ) < (Neg G k x).card := by linarith
  have pp0 : (0 : ℝ) < (Pos G k x).card := by linarith
  have hlow : ∀ v ∈ B G, M G k x v ≠ 0 → d G x ≤ d G v := by
    intro v hv hvn
    by_cases h : v ∈ Q
    · have h1 := light x hxQ hx
      have h2 := (mem_filter.1 h).2; lia
    · exact hmin v (L_right hxL h hvn)
  have nN : ∀ v ∈ Neg G k x, M G k x v < 0 := fun v hv => by simpa [Neg] using hv
  have nP : ∀ v ∈ Pos G k x, 0 < M G k x v := fun v hv => by simpa [Pos] using hv
  have hla : (d G x : ℝ) ≤ av (Neg G k x) := avge _ _ up0 fun v hv => by
    exact_mod_cast hlow v (NB x hv) (nN v hv).ne
  have hle : (d G x : ℝ) ≤ av (Pos G k x) := avge _ _ pp0 fun v hv => by
    exact_mod_cast hlow v (PB x hv) (nP v hv).ne'
  have hue : (k : ℝ) - av (Pos G k x) ≤ (Neg G k x).card := by
    have := avge (Pos G k x) (k - (Neg G k x).card) pp0 fun v hv => by
      have : (k : ℝ) - d G v ≤ (Neg G k x).card := by exact_mod_cast (other_sign hr hn x v).2 (nP v hv)
      linarith
    linarith
  have hpa : (k : ℝ) - av (Neg G k x) ≤ (Pos G k x).card := by
    have := avge (Neg G k x) (k - (Pos G k x).card) up0 fun v hv => by
      have : (k : ℝ) - d G v ≤ (Pos G k x).card := by exact_mod_cast (other_sign hr hn x v).1 (nN v hv)
      linarith
    linarith
  have small : ∀ T ⊆ B G, 9 / 10 * (k : ℝ) ≤ T.card → av T ≤ 11 / 400 * k := by
    intro T hT h
    have h1 := (avq T (by linarith)).trans (sub T hT)
    by_contra c; push Not at c
    have h2 : (272 / 10000 * (k : ℝ)) ^ 2 ≤ (av T - 2) ^ 2 :=
      pow_le_pow_left₀ (by positivity) (by linarith) 2
    have h3 := mul_le_mul h h2 (by positivity) (by positivity)
    have h4 : 0 < (k : ℝ) ^ 2 * (9 / 10 * (272 / 10000) ^ 2 * k - 5.9) := mul_pos (by positivity) (by norm_num; linarith)
    nlinarith
  have hu : 389 / 400 * (k : ℝ) ≤ (Neg G k x).card := by linarith [small _ (PB x) hp0]
  have hp : 389 / 400 * (k : ℝ) ≤ (Pos G k x).card := by linarith [small _ (NB x) hu0]
  have hpu : ((Pos G k x).card : ℝ) ≤ (Neg G k x).card := by
    have h1 := row_signs hr hn x
    have h2 : ∑ y ∈ Pos G k x, (1 : ℤ) ≤ ∑ y ∈ Pos G k x, M G k x y :=
      sum_le_sum fun y hy => by have : 0 < M G k x y := by simpa [Pos] using hy
                                lia
    rw [h1] at h2
    have h3 : (Pos G k x).card ≤ (Neg G k x).card := by simpa using h2
    exact_mod_cast h3
  -- the sum over a sign
  have sgn : ∀ (T : Finset V) (u : ℝ), 0 < (T.card : ℝ) →
      ∑ z ∈ T, (u - (k - (d G z : ℝ))) = T.card * (u - k + av T) := by
    intro T u h
    have : ∑ z ∈ T, (u - (k - (d G z : ℝ))) = T.card * (u - k) + ∑ z ∈ T, (d G z : ℝ) := by
      rw [← nsmul_eq_mul, ← sum_const, ← sum_add_distrib]; exact sum_congr rfl fun z _ => by ring
    rw [this, avs T h]; ring
  have uu : ∀ v ∈ B G, ∑ w ∈ Neg G k v, ∑ y ∈ Neg G k v, (M G k w y : ℝ) ≤
      (Neg G k v).card * (1 - (k - (d G v : ℝ)))
      + ∑ z ∈ Pos G k v, (((Neg G k v).card : ℝ) - (k - (d G z : ℝ)))
      + (Neg G k v).card * ((B G).card - (Neg G k v).card - (Pos G k v).card - 1 - 2 * (k - (d G v : ℝ))
        + (sg G v).card) := by
    intro v hv
    exact_mod_cast UU_up hr hn hv
  have h1k : 1 ≤ k := by lia
  have ux := uu x hx
  have hT : ∑ z ∈ Pos G k x, (((Neg G k x).card : ℝ) - (k - (d G z : ℝ)))
      ≤ (Neg G k x).card * ((Neg G k x).card - k + av (Pos G k x)) := by
    rw [sgn _ _ pp0]; exact mul_le_mul_of_nonneg_right hpu (by linarith)
  have hsq : ((Neg G k x).card : ℝ) * (av (Neg G k x) - 2) ^ 2
      + (Pos G k x).card * (av (Pos G k x) - 2) ^ 2 ≤ 6 * (k : ℝ) ^ 2 := by
    have h1 := sub _ (union_subset (NB x) (PB x))
    rw [sum_union hdis] at h1
    linarith [avq _ up0, avq _ pp0]
  have hi : 3 * (k : ℝ) / 20 ≤ (sg G x).card :=
    arithA kR bR (by exact_mod_cast card_le_card (NB x)) hu hp hue hpa hla hle hsq hT ux
      (quad_set hr hn h1k (NB x))
  -- many opposite vertices
  have hY : ((sg G x).card : ℝ) ≤ (Op G k x).card := by exact_mod_cast Op_card hr hn (x := x)
  have hYn : (Op G k x).Nonempty := by
    rw [← card_pos]; have : (0 : ℝ) < (Op G k x).card := by linarith
    exact_mod_cast this
  obtain ⟨x', hx', hmin'⟩ := exists_min_image _ (fun y => d G y) hYn
  have ox' : ∀ w, M G k w x' = - M G k w x := by simpa [Op] using hx'
  have YB : Op G k x ⊆ B G := by
    intro v hv
    have h1 : ∀ w, M G k w v = - M G k w x := by simpa [Op] using hv
    have h2 : M G k y v ≠ 0 := by rw [h1, M_symm]; lia
    exact (zero_of hr hn h2).2
  have sN : Neg G k x' = Pos G k x := by
    ext w; simp only [Neg, Pos, mem_filter, mem_univ, true_and]; rw [M_symm _ x' w, ox', M_symm _ w x]; lia
  have sP : Pos G k x' = Neg G k x := by
    ext w; simp only [Neg, Pos, mem_filter, mem_univ, true_and]; rw [M_symm _ x' w, ox', M_symm _ w x]; lia
  obtain ⟨q4, hup⟩ := quad_four hr hn h1k hx' hx
  have ux' := uu x' (YB hx')
  rw [sN, sP] at ux'
  have up : -∑ z ∈ Pos G k x, (((Neg G k x).card : ℝ) - (k - (d G z : ℝ)))
      ≤ ∑ z ∈ Pos G k x, ∑ w ∈ Neg G k x, (M G k z w : ℝ) := by
    have h1 := sum_le_sum fun z (hz : z ∈ Pos G k x) => UP_low hr hn hz
    rw [sum_neg_distrib] at h1
    exact_mod_cast h1
  have hX : ((sg G x').card : ℝ) ≤ (Op G k x').card := by exact_mod_cast Op_card hr hn (x := x')
  have hT' : ∑ z ∈ Neg G k x, (((Pos G k x).card : ℝ) - (k - (d G z : ℝ)))
      ≤ (Neg G k x).card * ((Neg G k x).card - k + av (Neg G k x)) := by
    rw [sgn _ _ up0, hup]
  -- the opposite vertices also cost something in the sum of squares
  have hsq3 : ((sg G x).card : ℝ) * ((max (d G x' : ℝ) 2) - 2) ^ 2
      + (Neg G k x).card * (av (Neg G k x) - 2) ^ 2
      + (Neg G k x).card * (av (Pos G k x) - 2) ^ 2 ≤ 6 * (k : ℝ) ^ 2 := by
    have dY : Disjoint (Op G k x) (Neg G k x ∪ Pos G k x) := by
      rw [Finset.disjoint_left]; intro v hv hv'
      have h1 : ∀ w, M G k w v = - M G k w x := by simpa [Op] using hv
      have h2 : M G k x v = 0 := by rw [h1, M_self hr, neg_zero]
      rcases mem_union.1 hv' with h | h
      · exact (nN v h).ne h2
      · exact (nP v h).ne' h2
    have h1 := sub _ (union_subset YB (union_subset (NB x) (PB x)))
    rw [sum_union dY, sum_union hdis] at h1
    have h2 : ((sg G x).card : ℝ) * ((max (d G x' : ℝ) 2) - 2) ^ 2
        ≤ ∑ v ∈ Op G k x, ((d G v : ℝ) - 2) ^ 2 := by
      rcases le_total (d G x' : ℝ) 2 with h | h
      · rw [max_eq_right h, sub_self]; simp; exact sum_nonneg fun v _ => fR v
      · rw [max_eq_left h]
        exact (mul_le_mul_of_nonneg_right hY (sq_nonneg _)).trans
          (low _ _ h fun w hw => by exact_mod_cast hmin' w hw)
    have h3 := avq _ up0
    have h4 := avq _ pp0
    have h5 : ((Pos G k x).card : ℝ) = (Neg G k x).card := by exact_mod_cast hup
    rw [h5] at h4; linarith
  have hl' : (d G x' : ℝ) ≤ max (d G x' : ℝ) 2 := le_max_left _ _
  rw [hup] at ux ux' hT'
  refine arithB kR bR hu hle hi (Nat.cast_nonneg _) (by linarith) hsq3 hT hT' ux
    (T' := ∑ z ∈ Neg G k x, (((Neg G k x).card : ℝ) - (k - (d G z : ℝ)))) (ux'.trans ?_) up q4
  have := mul_le_mul_of_nonneg_left hl' up0.le
  linarith

end final

end Finished

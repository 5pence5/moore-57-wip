import Finished.Main

/-!
# At least `2k` vertices are unfinished, or none
-/

namespace Finished

open Finset SimpleGraph Classical

set_option linter.unusedSectionVars false

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} {k : ℕ}

/-- a row is called short if it has fewer than `k + extra k` nonzero entries -/
def extra (k : ℕ) : ℕ := if k ≤ 8 then 1 else if k ≤ 10 then 2 else k / 4 + 1

theorem extra_pos (k : ℕ) : 1 ≤ extra k := by unfold extra; split_ifs <;> lia

theorem extra_sq {k : ℕ} (hk : 7 ≤ k) : k - 2 ≤ (extra k + 2) * (extra k + 1) := by
  unfold extra
  split_ifs
  · lia
  · lia
  · have h1 : k < 4 * (k / 4) + 4 := by lia
    have h2 : 2 ≤ k / 4 := by lia
    generalize k / 4 = q at *
    have : k ≤ (q + 1 + 2) * (q + 1 + 1) := by nlinarith
    lia

theorem small_check : ∀ k ∈ Finset.Icc 7 35, ∀ u ∈ Finset.Icc 1 44, ∀ p ∈ Finset.Icc 1 44,
    u + p < k + extra k → (u ≠ 1 ∨ p ≠ 1) →
    2 * k * k + 2 < u * ((k - p) * (k - p - 1)) + p * ((k - u) * (k - u - 1)) + 5 * k := by
  decide +kernel

theorem big_check (k u p : ℤ) (hk : 36 ≤ k) (hu : 1 ≤ u) (hup : u ≤ p) (h : 4 * (u + p) ≤ 5 * k)
    (h1 : 2 ≤ p) (P Q : ℤ) (hP : 0 ≤ P) (hP' : p ≤ 2 → P = (k - p) * (k - p - 1))
    (hQ : Q = (k - u) * (k - u - 1)) : 2 * k * k + 2 < u * P + p * Q + 5 * k := by
  have hm : 3 * k ≤ 8 * (k - u) := by lia
  have hQ0 : 0 ≤ Q := by rw [hQ]; exact mul_nonneg (by lia) (by lia)
  have huP : 0 ≤ u * P := mul_nonneg (by lia) hP
  rcases (by lia : u = 1 ∨ u = 2 ∨ u = 3 ∨ 4 ≤ u) with rfl | rfl | rfl | h4
  · rcases (by lia : p = 2 ∨ 3 ≤ p) with rfl | h3
    · rw [hP' le_rfl, hQ]; nlinarith
    · have := mul_le_mul_of_nonneg_right h3 hQ0
      rw [hQ] at *; nlinarith
  · rcases (by lia : p = 2 ∨ 3 ≤ p) with rfl | h3
    · rw [hP' le_rfl, hQ]; nlinarith
    · have := mul_le_mul_of_nonneg_right h3 hQ0
      rw [hQ] at *; nlinarith
  · have := mul_le_mul_of_nonneg_right hup hQ0
    rw [hQ] at *; nlinarith
  · have h5 := mul_le_mul_of_nonneg_right hup hQ0
    have step : ∀ s t : ℤ, 0 ≤ s → 1 ≤ t → s ≤ u → t ≤ k - u → s * (t * (t - 1)) ≤ u * Q := by
      intro s t h1 h2 h3 h4
      have : t * (t - 1) ≤ Q := by
        rw [hQ]; exact mul_le_mul h4 (by lia) (by lia) (by lia)
      exact mul_le_mul h3 this (mul_nonneg (by lia) (by lia)) (by lia)
    rcases le_or_gt (4 * u) k with h6 | h6
    · have hh : 3 * k ≤ 4 * (k - u) := by lia
      have : 9 * k * k - 12 * k ≤ 16 * Q := by rw [hQ]; nlinarith
      have := mul_le_mul_of_nonneg_right h4 hQ0
      nlinarith
    rcases le_or_gt (2 * u) k with h7 | h7
    · have hh : k ≤ 2 * (k - u) := by lia
      have h8 : k * (k - 2) ≤ 4 * Q := by rw [hQ]; nlinarith
      have h9 : k * (k * (k - 2)) ≤ (4 * u) * (4 * Q) :=
        mul_le_mul h6.le h8 (mul_nonneg (by lia) (by lia)) (by lia)
      have : 34 * (k * k) ≤ k * (k * (k - 2)) := by nlinarith [mul_nonneg (mul_nonneg (by lia : 0 ≤ k) (by lia : 0 ≤ k)) (by lia : 0 ≤ k - 36)]
      nlinarith
    · have h8 : 3 * k * (3 * k - 8) ≤ 64 * Q := by rw [hQ]; nlinarith
      have h9 : k * (3 * k * (3 * k - 8)) ≤ (2 * u) * (64 * Q) :=
        mul_le_mul h7.le h8 (mul_nonneg (by lia) (by lia)) (by lia)
      have : 300 * (k * k) ≤ k * (3 * k * (3 * k - 8)) := by nlinarith [mul_nonneg (mul_nonneg (by lia : 0 ≤ k) (by lia : 0 ≤ k)) (by lia : 0 ≤ k - 36)]
      nlinarith

/-- the numerical step: few entries in a row force the row to have one `-1` and one positive -/
theorem num {k u p : ℕ} (hk : 7 ≤ k) (hu : 1 ≤ u) (hp : 1 ≤ p) (h : u + p < k + extra k)
    (h1 : u ≠ 1 ∨ p ≠ 1) :
    2 * k * k + 2 < u * ((k - p) * (k - p - 1)) + p * ((k - u) * (k - u - 1)) + 5 * k := by
  rcases le_or_gt k 35 with h35 | h35
  · have he : extra k ≤ 9 := by unfold extra; split_ifs <;> lia
    exact small_check k (by simp; lia) u (by simp; lia) p (by simp; lia) h h1
  have h : 4 * (u + p) ≤ 5 * k := by
    unfold extra at h; rw [ite_eq_right (by lia), ite_eq_right (by lia)] at h; lia
  have c : ∀ u p : ℕ, 1 ≤ u → u ≤ p → 4 * (u + p) ≤ 5 * k → 2 ≤ p →
      2 * k * k + 2 < u * ((k - p) * (k - p - 1)) + p * ((k - u) * (k - u - 1)) + 5 * k := by
    intro u p hu hup h h2
    have e : ∀ t : ℕ, t + 1 ≤ k → (((k - t) * (k - t - 1) : ℕ) : ℤ) = ((k : ℤ) - t) * (k - t - 1) := by
      intro t ht; rw [Nat.cast_mul, Nat.cast_sub (by lia : 1 ≤ k - t), Nat.cast_sub (by lia : t ≤ k)]; simp
    have := big_check k u p (by lia) (by lia) (by lia) (by lia) (by lia)
      (((k - p) * (k - p - 1) : ℕ) : ℤ) (((k - u) * (k - u - 1) : ℕ) : ℤ) (by positivity)
      (fun h => e p (by lia)) (e u (by lia))
    exact_mod_cast this
  rcases le_total u p with hup | hup
  · exact c u p hu hup h (by lia)
  · have := c p u hp hup (by lia) (by lia); lia

theorem sq_nonneg' (t : ℤ) : 0 ≤ t * (t - 1) := by
  rcases le_or_gt t 0 with h | h <;> nlinarith

theorem sq_mono {t : ℤ} {n : ℕ} (h : (n : ℤ) ≤ t) : ((n * (n - 1) : ℕ) : ℤ) ≤ t * (t - 1) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simpa using sq_nonneg' t
  · rw [Nat.cast_mul, Nat.cast_sub hn]; push_cast
    exact mul_le_mul h (by lia) (by lia) (by lia)

theorem neg_pos_sub (hr : G.IsRegularOfDegree k) (hn : Fintype.card V = k ^ 2 + 1) (x : V) :
    Neg G k x ∪ Pos G k x ⊆ B G := by
  intro w hw
  rcases mem_union.1 hw with h | h
  · exact (zero_of hr hn (x := x) (by simp [Neg] at h; exact h.ne)).2
  · exact (zero_of hr hn (x := x) (by simp [Pos] at h; exact h.ne')).2

theorem neg_pos_disj (x : V) : Disjoint (Neg G k x) (Pos G k x) := by
  rw [Finset.disjoint_left]; intro y; simp [Neg, Pos]; intro h; linarith

/-- the squares forced by one row -/
theorem row_squares (hr : G.IsRegularOfDegree k) (hn : Fintype.card V = k ^ 2 + 1) (x : V) :
    (((Neg G k x).card * ((k - (Pos G k x).card) * (k - (Pos G k x).card - 1))
      + (Pos G k x).card * ((k - (Neg G k x).card) * (k - (Neg G k x).card - 1)) : ℕ) : ℤ)
      ≤ ∑ v ∈ Neg G k x ∪ Pos G k x, d G v * (d G v - 1) := by
  rw [sum_union (neg_pos_disj x), Nat.cast_add, Nat.cast_mul (Neg G k x).card, Nat.cast_mul (Pos G k x).card]
  refine add_le_add ?_ ?_
  · rw [← nsmul_eq_mul]
    refine card_nsmul_le_sum _ _ _ fun w hw => sq_mono ?_
    have := (other_sign hr hn x w).1 (by simpa [Neg] using hw)
    have := d_nonneg (G := G) w; lia
  · rw [← nsmul_eq_mul]
    refine card_nsmul_le_sum _ _ _ fun w hw => sq_mono ?_
    have := (other_sign hr hn x w).2 (by simpa [Pos] using hw)
    have := d_nonneg (G := G) w; lia

/-- neighbours never have a negative entry, and a positive one gives a triangle inside `B` -/
theorem adj_entry (hr : G.IsRegularOfDegree k) (hn : Fintype.card V = k ^ 2 + 1) {v h : V}
    (e : G.Adj v h) : 0 ≤ M G k v h ∧ (0 < M G k v h → ∃ w ∈ B G, G.Adj v w ∧ w ≠ h) := by
  have hs := fun w (_ : w ∈ univ) => mul_nonneg (a_nonneg G v w) (a_nonneg G w h)
  have e0 : M G k v h = ∑ w, a G v w * a G w h := by unfold M; simp [a_adj G e, e.ne]
  refine ⟨e0 ▸ sum_nonneg hs, fun h0 => ?_⟩
  rw [e0] at h0
  obtain ⟨w, _, hw⟩ := exists_ne_zero_of_sum_ne_zero h0.ne'
  have h1 : G.Adj v w := by by_contra c; simp [a, c] at hw
  have h2 : G.Adj w h := by by_contra c; simp [a, c] at hw
  exact ⟨w, mem_B.2 fun hf => no_tri hr hn hf h1.symm h2 e, h1, h2.ne⟩

/-- **Theorem.** For `k ≥ 7`: no vertex is unfinished, or at least `2k` are. -/
theorem twice (hr : G.IsRegularOfDegree k) (hn : Fintype.card V = k ^ 2 + 1) (hk : 7 ≤ k)
    (hB : (B G).Nonempty) : 2 * k ≤ (B G).card := by
  by_contra hb
  push Not at hb
  have hsq := squares hr hn
  have hbk : k < (B G).card := by
    have h0 : 0 ≤ ∑ x ∈ B G, d G x * (d G x - 1) := sum_nonneg fun x _ => sq_nonneg' _
    have := hB.card_pos
    have : 0 ≤ ((B G).card : ℤ) - k - 1 := by
      by_contra c; push Not at c
      have : ((B G).card : ℤ) * ((B G).card - k - 1) < 0 := mul_neg_of_pos_of_neg (by lia) c
      lia
    lia
  have hR : ((B G).card : ℤ) * ((B G).card - k - 1) ≤ 2 * k * k - 5 * k + 2 := by
    have h1 : ((B G).card : ℤ) ≤ 2 * k - 1 := by lia
    have h2 : (k : ℤ) < (B G).card := by lia
    nlinarith
  have hpos : ∀ x ∈ B G, 1 ≤ (Neg G k x).card ∧ 1 ≤ (Pos G k x).card := by
    intro x hx
    obtain ⟨y, hy⟩ := exists_neg (k := k) hx
    obtain ⟨z, hz⟩ := exists_pos hr hn hx
    exact ⟨card_pos.2 ⟨y, by simpa [Neg] using hy⟩, card_pos.2 ⟨z, by simpa [Pos] using hz⟩⟩
  have one : ∀ x ∈ B G, (Neg G k x).card + (Pos G k x).card < k + extra k →
      (Neg G k x).card = 1 ∧ (Pos G k x).card = 1 := by
    intro x hx h
    by_contra c
    have h1 := num hk (hpos x hx).1 (hpos x hx).2 h (by lia)
    have h2 := row_squares hr hn x
    have h3 : ∑ v ∈ Neg G k x ∪ Pos G k x, d G v * (d G v - 1) ≤ ∑ v ∈ B G, d G v * (d G v - 1) :=
      sum_le_sum_of_subset_of_nonneg (neg_pos_sub hr hn x) fun v _ _ => sq_nonneg' _
    zify at h1 h2
    lia
  -- some row is short
  obtain ⟨x, hx, hxs⟩ : ∃ x ∈ B G, (Neg G k x).card + (Pos G k x).card < k + extra k := by
    by_contra c; push Not at c
    have ht := extra_sq hk
    have he := extra_pos k
    set t : ℤ := extra k + 2 with ht'
    have h1 : ∀ x ∈ B G, (k + t - 2 : ℤ) ≤ ∑ z ∈ B G, a G x z * d G z := by
      intro x hx; have := c x hx; have := signs_le hr hn hx; lia
    have h2 := card_nsmul_le_sum _ _ _ h1
    rw [sum_comm] at h2
    have h3 : ∑ z ∈ B G, ∑ x ∈ B G, a G x z * d G z = ∑ z ∈ B G, d G z * d G z := by
      refine sum_congr rfl fun z _ => ?_
      rw [← sum_mul]; congr 1; exact sum_congr rfl fun x _ => a_symm G x z
    rw [h3] at h2
    have h5 : ∑ x ∈ B G, d G x * (d G x - 1) = ∑ x ∈ B G, d G x * d G x - ∑ x ∈ B G, d G x := by
      rw [← sum_sub_distrib]; exact sum_congr rfl fun x _ => by ring
    have h6 : ∑ x ∈ B G, (d G x - t) ^ 2 = ∑ x ∈ B G, d G x * d G x - 2 * t * ∑ x ∈ B G, d G x
        + (B G).card * t ^ 2 := by
      rw [mul_sum, ← sum_sub_distrib, ← nsmul_eq_mul, ← sum_const, ← sum_add_distrib]
      exact sum_congr rfl fun x _ => by ring
    rw [h5] at hsq
    rw [nsmul_eq_mul] at h2
    have hb0 : (0 : ℤ) < (B G).card := by lia
    have hb2 : ((B G).card : ℤ) ≤ 2 * k - 1 := by lia
    have ht2 : (k : ℤ) - 2 ≤ t * (t - 1) := by
      have : ((k - 2 : ℕ) : ℤ) ≤ ((extra k + 2) * (extra k + 1) : ℕ) := by exact_mod_cast ht
      push_cast at this; rw [ht']; push_cast [Nat.cast_sub (by lia : 2 ≤ k)] at this; linarith
    have ht3 : 3 ≤ t := by lia
    have i0 : ∑ x ∈ B G, (d G x - t) ^ 2 ≤ 0 := by
      rw [h6]
      generalize ∑ z ∈ B G, d G z * d G z = Q at *
      generalize ∑ z ∈ B G, d G z = s at *
      generalize ((B G).card : ℤ) = b at *
      have i1 : b * (b - k - 1) ≤ b * (k - 2) := mul_le_mul_of_nonneg_left (by lia) hb0.le
      have i2 : b * t ≤ s := by nlinarith
      have i3 := mul_le_mul_of_nonneg_left i2 (by lia : 0 ≤ 2 * t - 1)
      have i4 := mul_le_mul_of_nonneg_left ht2 hb0.le
      nlinarith
    have i1 : ∀ x ∈ B G, d G x = t := by
      intro x hx
      have := single_le_sum (fun v _ => sq_nonneg (d G v - t)) hx
      have : (d G x - t) ^ 2 = 0 := le_antisymm (this.trans i0) (sq_nonneg _)
      have := pow_eq_zero_iff (two_ne_zero) |>.1 this; lia
    obtain ⟨x, hx⟩ := hB
    obtain ⟨y, hy⟩ := exists_neg (k := k) hx
    obtain ⟨z, hz⟩ := exists_pos hr hn hx
    have j1 := (other_sign hr hn x y).1 hy
    have j2 := (other_sign hr hn x z).2 hz
    rw [i1 y (zero_of hr hn hy.ne).2] at j1
    rw [i1 z (zero_of hr hn hz.ne').2] at j2
    have j3 := signs_le hr hn hx
    have j4 : ∑ z ∈ B G, a G x z * d G z = t * t := by
      rw [sum_congr rfl fun z hz => by rw [i1 z hz], ← sum_mul]
      change d G x * t = _; rw [i1 x hx]
    have j5 : ∑ x ∈ B G, d G x * d G x - ∑ x ∈ B G, d G x = (B G).card * (t * t - t) := by
      rw [← sum_sub_distrib, sum_congr rfl fun z hz => by rw [i1 z hz], sum_const, nsmul_eq_mul]
    rw [j5] at hsq
    have j6 : t * t - t ≤ (B G).card - k - 1 := le_of_mul_le_mul_left hsq hb0
    nlinarith
  obtain ⟨hN, hP⟩ := one x hx hxs
  have hrow := row_squares hr hn x
  have hdisj := neg_pos_disj (G := G) (k := k) x
  have hsub := neg_pos_sub hr hn x
  obtain ⟨y, hy⟩ := card_eq_one.1 hN
  obtain ⟨z, hz⟩ := card_eq_one.1 hP
  have hyz : y ≠ z := by rintro rfl; rw [hy, hz] at hdisj; simp at hdisj
  have hyd := (other_sign hr hn x y).1 (by have : y ∈ Neg G k x := by simp [hy]
                                           simpa [Neg] using this)
  have hzd := (other_sign hr hn x z).2 (by have : z ∈ Pos G k x := by simp [hz]
                                           simpa [Pos] using this)
  have hset : Neg G k x ∪ Pos G k x = {y, z} := by rw [hy, hz]; rfl
  rw [hN, hP, hset] at hrow
  rw [hset] at hsub
  rw [hP] at hyd; rw [hN] at hzd
  have hk1 : (((1 * ((k - 1) * (k - 1 - 1)) + 1 * ((k - 1) * (k - 1 - 1)) : ℕ)) : ℤ)
      = 2 * (((k : ℤ) - 1) * (k - 2)) := by
    push_cast [Nat.cast_sub (by lia : 1 ≤ k), Nat.cast_sub (by lia : 1 ≤ k - 1)]; ring
  rw [hk1] at hrow
  have hsplit := sum_sdiff (f := fun v => d G v * (d G v - 1)) hsub
  have hrest : ∑ v ∈ B G \ {y, z}, d G v * (d G v - 1) ≤ k - 2 := by nlinarith
  have small : ∀ v ∈ B G \ {y, z}, d G v < k - 1 := by
    intro v hv
    by_contra c; push Not at c
    have := single_le_sum (fun v _ => sq_nonneg' (d G v)) hv
    have hk' : (7 : ℤ) ≤ k := by exact_mod_cast hk
    nlinarith
  -- every other neighbour of `y` or `z` in `B` has two neighbours in `B`
  have two : ∀ v ∈ B G \ {y, z}, a G v y + a G v z ≤ d G v * (d G v - 1) := by
    intro v hv
    have hvB := (mem_sdiff.1 hv).1
    have hge : ∀ w ∈ B G, ∀ h ∈ B G, w ≠ h → a G v w + a G v h ≤ d G v := by
      intro w hw h hh hne
      rw [← sum_pair (f := fun z => a G v z) hne]
      exact sum_le_sum_of_subset_of_nonneg (by intro t ht; simp at ht; rcases ht with rfl | rfl <;> assumption)
        fun t _ _ => a_nonneg G v t
    have hsum := hge y (hsub (by simp)) z (hsub (by simp)) hyz
    have hd2 : ∀ h ∈ ({y, z} : Finset V), G.Adj v h → 2 ≤ d G v := by
      intro h hh e
      by_contra c; push Not at c
      -- then `v` has only `h` in `B`
      have hh' := hsub hh
      have hs : ∑ t ∈ B G, a G v t * d G t ≤ k := by
        have e1 : ∀ t ∈ B G, t ≠ h → a G v t * d G t = 0 := by
          intro t ht hne
          have := hge t ht h hh' hne
          rw [a_adj G e] at this
          have := a_nonneg G v t
          rw [show a G v t = 0 by lia, zero_mul]
        rw [sum_eq_single_of_mem h hh' e1, a_adj G e, one_mul]; exact d_le hr h
      have h1 := signs_le hr hn hvB
      obtain ⟨n1, p1⟩ := one v hvB (by have := extra_pos k; lia)
      obtain ⟨y', hy'⟩ := card_eq_one.1 n1
      obtain ⟨z', hz'⟩ := card_eq_one.1 p1
      have my : M G k v y' < 0 := by
        have : y' ∈ Neg G k v := by simp [hy']
        simpa [Neg] using this
      have mz : 0 < M G k v z' := by
        have : z' ∈ Pos G k v := by simp [hz']
        simpa [Pos] using this
      have dy := (other_sign hr hn v y').1 my
      have dz := (other_sign hr hn v z').2 mz
      rw [p1] at dy; rw [n1] at dz
      have iy : y' ∈ ({y, z} : Finset V) := by
        by_contra c; have := small y' (mem_sdiff.2 ⟨(zero_of hr hn my.ne).2, c⟩); push_cast at dy; lia
      have iz : z' ∈ ({y, z} : Finset V) := by
        by_contra c; have := small z' (mem_sdiff.2 ⟨(zero_of hr hn mz.ne').2, c⟩); push_cast at dz; lia
      have hne : y' ≠ z' := by rintro rfl; lia
      obtain ⟨a0, a1⟩ := adj_entry hr hn e
      have : h = y' ∨ h = z' := by
        simp only [mem_insert, mem_singleton] at iy iz hh
        rcases iy with rfl | rfl <;> rcases iz with rfl | rfl <;> rcases hh with rfl | rfl <;> simp_all
      rcases this with rfl | rfl
      · lia
      · obtain ⟨w, hw, h2, h3⟩ := a1 mz
        have := hge w hw h hh' h3
        rw [a_adj G e, a_adj G h2] at this; lia
    by_cases h1 : G.Adj v y
    · have := hd2 y (by simp) h1; nlinarith
    · by_cases h2 : G.Adj v z
      · have := hd2 z (by simp) h2; nlinarith
      · simpa [a, h1, h2] using sq_nonneg' (d G v)
  have h9 := sum_le_sum two
  rw [sum_add_distrib] at h9
  have hcol : ∀ h, ∑ v ∈ B G \ {y, z}, a G v h = d G h - (a G y h + a G z h) := by
    intro h
    have := sum_sdiff (f := fun v => a G v h) hsub
    rw [sum_pair hyz] at this
    have e : ∑ v ∈ B G, a G v h = d G h := sum_congr rfl fun v _ => a_symm G v h
    lia
  rw [hcol, hcol, a_self, a_self] at h9
  have := a_le G z y; have := a_le G y z
  push_cast at hyd hzd
  lia

/-- **Degree 57.** If some vertex is unfinished, at least 114 are. -/
theorem moore57' (hr : G.IsRegularOfDegree 57) (hn : Fintype.card V = 57 ^ 2 + 1)
    (hB : (B G).Nonempty) : 114 ≤ (B G).card := twice hr hn (by norm_num) hB

end Finished

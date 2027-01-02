import Digraph.All

/-! # The number of cops for roads of any lengths -/

namespace Chase
open Finset

variable {P : Type} {H : SimpleGraph P} {B : Set P} [Fintype B]

/-- If `y ≥ 1` and `2 ^ (4 y ^ 2 + 6 y) ≤ n` then `(44 y + 67) n ln n / 2 ^ y` cops win, whatever the lengths of
the roads are. -/
theorem every_copsWin [Fintype P] (hH : H.Connected) (h2 : TwoNbrs H B) {y : ℕ} (hy : 1 ≤ y)
    (hn : 2 ^ (4 * y ^ 2 + 6 * y) ≤ Fintype.card B) {I : Type} [Fintype I]
    (hc : (44 * y + 67) * (Fintype.card B * Real.log (Fintype.card B)) / 2 ^ y ≤ (Fintype.card I : ℝ)) :
    CopsWin (fun a b => a = b ∨ H.Adj a b) I := by
  classical
  have h1 : 2 ≤ 2 ^ y := by calc 2 = 2 ^ 1 := rfl
                              _ ≤ 2 ^ y := Nat.pow_le_pow_right (by omega) hy
  have hlt : 2 ^ y < Fintype.card B := lt_of_lt_of_le (Nat.pow_lt_pow_right (by omega) (by nlinarith)) hn
  have hM : 2 ^ y * (2 ^ y * (2 ^ y - 1) * (2 ^ y * (2 ^ y - 1 + 1)) ^ (2 * y + 1)) * 2 ^ y ≤ Fintype.card B := by
    refine le_trans ?_ hn
    rw [Nat.sub_add_cancel (by omega)]
    calc 2 ^ y * (2 ^ y * (2 ^ y - 1) * (2 ^ y * 2 ^ y) ^ (2 * y + 1)) * 2 ^ y
        ≤ 2 ^ y * (2 ^ y * 2 ^ y * (2 ^ y * 2 ^ y) ^ (2 * y + 1)) * 2 ^ y := by gcongr; omega
      _ = 2 ^ (4 * y ^ 2 + 6 * y) := by
          simp only [← pow_add, ← pow_mul]; congr 1; ring
  refine all_copsWin hH h2 (h := 2 ^ y) (k := 2 ^ y) (s := 2 ^ y - 1) (J := 2 * y + 1) (by omega) (by omega) h1 hlt
    (by rw [show 2 * y + 1 = y + (1 + y) by ring, pow_add, pow_add, pow_one]) (le_trans ?_ hc)
  have hM' : ((2 ^ y : ℕ) : ℝ) * (((2 ^ y : ℕ) : ℝ) * ((2 ^ y - 1 : ℕ) : ℝ) *
      (((2 ^ y : ℕ) : ℝ) * (((2 ^ y - 1 : ℕ) : ℝ) + 1)) ^ (2 * y + 1)) * ((2 ^ y : ℕ) : ℝ) ≤ Fintype.card B := by
    exact_mod_cast hM
  rw [Nat.cast_sub (by omega : 1 ≤ 2 ^ y)] at hM' ⊢
  push_cast at hM' ⊢
  obtain ⟨q, hq⟩ : ∃ q : ℝ, q = 2 ^ y := ⟨_, rfl⟩
  obtain ⟨n, hn'⟩ : ∃ n : ℝ, n = Fintype.card B := ⟨_, rfl⟩
  obtain ⟨M, hMe⟩ : ∃ M : ℝ, M = q * (q * (q - 1) * (q * (q - 1 + 1)) ^ (2 * y + 1)) := ⟨_, rfl⟩
  have q2 : 2 ≤ q := by rw [hq]; exact_mod_cast h1
  have qn : q ≤ n := by rw [hq, hn']; exact_mod_cast hlt.le
  have hn4 : (4 : ℝ) ≤ n := by
    rw [hn']
    have : 2 ^ 2 ≤ 2 ^ (4 * y ^ 2 + 6 * y) := Nat.pow_le_pow_right (by omega) (by nlinarith)
    exact_mod_cast (show 4 ≤ Fintype.card B by omega)
  have hl : 1 ≤ Real.log n := by
    rw [Real.le_log_iff_exp_le (by linarith)]
    have := Real.exp_one_lt_d9
    linarith
  rw [← hq, ← hn'] at hM' ⊢
  rw [← hMe] at hM' ⊢
  obtain ⟨X, hX⟩ : ∃ X, X = n * Real.log n / q := ⟨_, rfl⟩
  have q0 : 0 < q := by linarith
  have n0 : 0 ≤ n * Real.log n := by positivity
  have a1 : n * Real.log n / (q - 1) ≤ 2 * X := by
    rw [hX, mul_div_assoc', div_le_div_iff₀ (by linarith) q0]
    nlinarith
  have a2 : n / q ≤ X := by
    rw [hX]; gcongr; nlinarith
  have a3 : M ≤ X := ((le_div_iff₀ q0).2 hM').trans a2
  have a4 : 1 ≤ X := ((one_le_div q0).2 qn).trans a2
  have e1 : 4 * n / (q - 1) * Real.log n = 4 * (n * Real.log n / (q - 1)) := by ring
  have e2 : 5 * n * Real.log n / (q - 1) = 5 * (n * Real.log n / (q - 1)) := by ring
  have e3 : (44 * (y : ℝ) + 67) * (n * Real.log n) / q = (44 * y + 67) * X := by rw [hX]; ring
  rw [e1, e2, e3]
  have y0 : (0 : ℝ) ≤ y := Nat.cast_nonneg _
  have a5 : (2 * (2 * (y : ℝ) + 1) + 3) * (5 * (n * Real.log n / (q - 1)) + 1) ≤ (2 * (2 * (y : ℝ) + 1) + 3) * (11 * X) :=
    mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  nlinarith

/-- **Theorem C.** For every `ε > 0` there is `N` such that on every connected graph with `n ≥ N` junctions, all other
vertices having exactly two neighbours, `n 2 ^ (- (1 / 2 - ε) √(log₂ n))` cops win. Nothing is assumed about the lengths
of the roads. -/
theorem every_copsWin_asymp {ε : ℝ} (hε : 0 < ε) : ∃ N : ℕ, ∀ {P : Type} {H : SimpleGraph P} {B : Set P} [Fintype B]
    [Fintype P], H.Connected → TwoNbrs H B → N ≤ Fintype.card B → ∀ {I : Type} [Fintype I],
    Fintype.card B * (2 : ℝ) ^ (-(1 / 2 - ε) * √(Real.logb 2 (Fintype.card B))) ≤ (Fintype.card I : ℝ) →
    CopsWin (fun a b => a = b ∨ H.Adj a b) I := by
  have l2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have l2' : Real.log 2 ≤ 1 := by have := Real.log_two_lt_d9; linarith
  have lim : ∀ᶠ t : ℝ in Filter.atTop, 356 * t ^ 3 ≤ (2 : ℝ) ^ (ε * t) := by
    have h := (isLittleO_pow_exp_pos_mul_atTop (k := 3) (mul_pos l2 hε)).bound (show (0 : ℝ) < 1 / 356 by norm_num)
    filter_upwards [h, Filter.eventually_ge_atTop 0] with t ht h0
    rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (Real.exp_pos _).le] at ht
    rw [Real.rpow_def_of_pos (by norm_num), ← mul_assoc]
    linarith
  obtain ⟨t₀, ht₀⟩ := Filter.eventually_atTop.1 lim
  refine ⟨⌈(2 : ℝ) ^ ((max t₀ 4) ^ 2)⌉₊, fun {P H B _ _} hH h2 hN {I _} hc => ?_⟩
  obtain ⟨n, hn⟩ : ∃ n : ℝ, n = Fintype.card B := ⟨_, rfl⟩
  have h1 : (2 : ℝ) ^ ((max t₀ 4) ^ 2) ≤ n := by rw [hn]; exact Nat.ceil_le.1 hN
  have n0 : 0 < n := (Real.rpow_pos_of_pos (by norm_num) _).trans_le h1
  obtain ⟨t, ht⟩ : ∃ t, t = √(Real.logb 2 n) := ⟨_, rfl⟩
  have h3 : (max t₀ 4) ^ 2 ≤ Real.logb 2 n := (Real.le_logb_iff_rpow_le (by norm_num) n0).2 h1
  have h4 : max t₀ 4 ≤ t := by rw [ht]; exact Real.le_sqrt_of_sq_le h3
  have t4 : 4 ≤ t := (le_max_right _ _).trans h4
  have tt : t ^ 2 = Real.logb 2 n := by rw [ht]; exact Real.sq_sqrt ((sq_nonneg _).trans h3)
  have hnt : n = (2 : ℝ) ^ (t ^ 2) := by rw [tt, Real.rpow_logb (by norm_num) (by norm_num) n0]
  have hlog : Real.log n = t ^ 2 * Real.log 2 := by rw [hnt, Real.log_rpow (by norm_num)]
  obtain ⟨y, hy⟩ : ∃ y, y = ⌊t / 2 - 3 / 4⌋₊ := ⟨_, rfl⟩
  have y1 : (y : ℝ) ≤ t / 2 - 3 / 4 := by rw [hy]; exact Nat.floor_le (by linarith)
  have y2 : t / 2 - 3 / 4 < y + 1 := by rw [hy]; exact Nat.lt_floor_add_one _
  have y3 : 1 ≤ y := by rw [hy]; exact Nat.le_floor (by push_cast; linarith)
  refine every_copsWin hH h2 y3 ?_ (le_trans ?_ hc)
  · have : ((2 ^ (4 * y ^ 2 + 6 * y) : ℕ) : ℝ) ≤ Fintype.card B := by
      rw [← hn, hnt]
      push_cast
      rw [← Real.rpow_natCast]
      refine Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_
      push_cast
      have : (0 : ℝ) ≤ y := Nat.cast_nonneg _
      nlinarith
    exact_mod_cast this
  · rw [← hn, ← ht]
    have b1 : (2 : ℝ) ^ (t / 2) ≤ 4 * 2 ^ y := by
      calc (2 : ℝ) ^ (t / 2) ≤ 2 ^ ((y : ℝ) + 2) := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
        _ = 4 * 2 ^ y := by rw [Real.rpow_add (by norm_num), Real.rpow_natCast]; norm_num; ring
    have b2 := ht₀ t ((le_max_left _ _).trans h4)
    have b3 : (2 : ℝ) ^ (-(1 / 2 - ε) * t) * 2 ^ (t / 2) = 2 ^ (ε * t) := by
      rw [← Real.rpow_add (by norm_num)]; congr 1; ring
    have b4 : (44 * (y : ℝ) + 67) * Real.log n ≤ 89 * t ^ 3 := by
      have c1 : 44 * (y : ℝ) + 67 ≤ 89 * t := by linarith
      have c2 : Real.log n ≤ t ^ 2 := by rw [hlog]; nlinarith [sq_nonneg t]
      calc _ ≤ 89 * t * t ^ 2 := mul_le_mul c1 c2 (by rw [hlog]; positivity) (by linarith)
        _ = _ := by ring
    have b5 := Real.rpow_pos_of_pos (show (0 : ℝ) < 2 by norm_num) (-(1 / 2 - ε) * t)
    rw [div_le_iff₀ (by positivity)]
    have b6 : (44 * (y : ℝ) + 67) * Real.log n ≤ (2 : ℝ) ^ (-(1 / 2 - ε) * t) * 2 ^ y := by
      have := mul_le_mul_of_nonneg_left b1 b5.le
      rw [b3] at this
      linarith
    calc _ = n * ((44 * (y : ℝ) + 67) * Real.log n) := by ring
      _ ≤ n * ((2 : ℝ) ^ (-(1 / 2 - ε) * t) * 2 ^ y) := mul_le_mul_of_nonneg_left b6 n0.le
      _ = _ := by ring

end Chase

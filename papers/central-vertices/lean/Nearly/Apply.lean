import Nearly.Graph

/-! # Moore graphs and friendship graphs -/

namespace Nearly
open Finset

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj] {k : ℕ}

theorem moore_count (hn : Fintype.card V = k ^ 2 + 1) :
    (k : ℤ) * (k - (0 : ℕ) - 1) = (Fintype.card V - k - 1) * (1 : ℕ) := by
  rw [hn]; push_cast; ring

/-- The numbers for a graph of Moore size when `4k - 3` is not a square: `b` wrong vertices,
`s` the sum over them of their wrong neighbours. -/
theorem moore_numbers (hr : G.IsRegularOfDegree k) (hn : Fintype.card V = k ^ 2 + 1) (hk : 3 ≤ k)
    (hsq : ¬ IsSquare (4 * (k : ℤ) - 3)) :
    ∃ r s : ℕ, r + 1 ≤ (W G 0 1).card ∧ ((k : ℤ) * (k - 2)) ^ 2 ≤ r ^ 2 * (4 * k - 3) ∧
      (4 * (k : ℤ) - 2) * r - 2 * (k * (k - 2)) ≤ 4 * s ∧
      (s : ℤ) ^ 2 ≤ (W G 0 1).card * (-s + (k - 1) * (W G 0 1).card + (W G 0 1).card ^ 2) := by
  haveI : Nonempty V := Fintype.card_pos_iff.1 (by rw [hn]; positivity)
  have hp := moore_count hn
  have hk' : (3 : ℤ) ≤ k := by exact_mod_cast hk
  have e : ((( (0 : ℕ) : ℤ) - (1 : ℕ)) ^ 2 + 4 * ((k : ℤ) - (1 : ℕ))) = 4 * k - 3 := by push_cast; ring
  have e' : 2 * (k : ℤ) + (Fintype.card V - 1) * (((0 : ℕ) : ℤ) - (1 : ℕ)) = -(k * (k - 2)) := by
    rw [hn]; push_cast; ring
  obtain ⟨r, h1, h2, h3⟩ := main (G := G) (l := 0) (m := 1) hr hp (by lia) (by rwa [e])
    (by rw [e']; intro h; nlinarith)
  have h4 := squares (G := G) (l := 0) (m := 1) hr hp
  rw [e, e'] at h2
  rw [e'] at h3
  refine ⟨r, ∑ x ∈ W G 0 1, wd G 0 1 x, h1, by nlinarith, ?_, ?_⟩
  · push_cast at h3 ⊢; linarith
  · have h5 : ((∑ x ∈ W G 0 1, (wd G 0 1 x : ℚ))) ^ 2 ≤ (W G 0 1).card *
        (-(∑ x ∈ W G 0 1, (wd G 0 1 x : ℚ)) + (k - 1) * (W G 0 1).card + (W G 0 1).card ^ 2) := by
      push_cast at h4; linarith
    exact_mod_cast h5

/-- Degree 56, next to the open degree 57: at least 448 vertices are wrong. -/
theorem moore_56 (hr : G.IsRegularOfDegree 56) (hn : Fintype.card V = 56 ^ 2 + 1) :
    448 ≤ (W G 0 1).card := by
  obtain ⟨r, s, -, h2, h3, h4⟩ := moore_numbers hr hn (by norm_num)
    (by rintro ⟨x, hx⟩
        have h1 : x.natAbs * x.natAbs = 221 := by
          rw [← Int.natAbs_mul, ← hx]; norm_num
        clear hx
        have : x.natAbs ≤ 14 ∨ 15 ≤ x.natAbs := by lia
        generalize x.natAbs = y at *
        rcases this with h | h
        · have := Nat.mul_le_mul h h; lia
        · have := Nat.mul_le_mul h h; lia)
  push_cast at h2 h3 h4
  have hr : (204 : ℤ) ≤ r := by by_contra h; push Not at h; nlinarith
  have hs : (9810 : ℤ) ≤ s := by linarith
  by_contra hb
  have hb : ((W G 0 1).card : ℤ) ≤ 447 := by lia
  have h0 : (0 : ℤ) ≤ (W G 0 1).card := by positivity
  generalize ((W G 0 1).card : ℤ) = b at *
  · have h5 : b * (55 * b + b ^ 2) ≤ 447 * (55 * 447 + 447 ^ 2) := by
      have : 55 * b + b ^ 2 ≤ 55 * 447 + 447 ^ 2 := by nlinarith
      nlinarith [mul_le_mul hb this (by positivity) (by norm_num)]
    have h6 : 0 ≤ b * s := by positivity
    have h7 : (9810 : ℤ) ^ 2 + b * 9810 ≤ s ^ 2 + b * s := by nlinarith
    have h8 : b * (55 * b + b ^ 2 - 9810) ≤ 447 * (55 * 447 + 447 ^ 2 - 9810) := by
      have e : 447 * (55 * 447 + 447 ^ 2 - 9810) - b * (55 * b + b ^ 2 - 9810)
        = (447 - b) * (447 ^ 2 + 447 * b + b ^ 2 + 55 * (447 + b) - 9810) := by ring
      have : 0 ≤ (447 - b) * (447 ^ 2 + 447 * b + b ^ 2 + 55 * (447 + b) - 9810) :=
        mul_nonneg (by linarith) (by nlinarith)
      linarith
    nlinarith

/-- **Growth.** If `4k - 3` is not a square and `k ≥ 30`, at least `(k^5/16)^(1/3)` vertices of
any `k`-regular graph on `k^2 + 1` vertices are wrong. -/
theorem moore_growth (hr : G.IsRegularOfDegree k) (hn : Fintype.card V = k ^ 2 + 1) (hk : 30 ≤ k)
    (hsq : ¬ IsSquare (4 * (k : ℤ) - 3)) : k ^ 5 ≤ 16 * (W G 0 1).card ^ 3 := by
  obtain ⟨r, s, -, h2, h3, h4⟩ := moore_numbers hr hn (by lia) hsq
  set b := (W G 0 1).card
  have hk' : (30 : ℝ) ≤ k := by exact_mod_cast hk
  have h2' : ((k : ℝ) * (k - 2)) ^ 2 ≤ r ^ 2 * (4 * k - 3) := by exact_mod_cast h2
  have h3' : (4 * (k : ℝ) - 2) * r - 2 * (k * (k - 2)) ≤ 4 * s := by exact_mod_cast h3
  have h4' : (s : ℝ) ^ 2 ≤ b * (-s + (k - 1) * b + b ^ 2) := by exact_mod_cast h4
  have hs0 : (0 : ℝ) ≤ s := by positivity
  have hb0 : (0 : ℝ) ≤ b := by positivity
  have hr0 : (0 : ℝ) ≤ r := by positivity
  -- `s^2 ≥ k^5 / 8`
  have h5 : (k : ℝ) ^ 5 ≤ 8 * s ^ 2 := by
    obtain ⟨q, hq0, hq⟩ : ∃ q : ℝ, 0 ≤ q ∧ q ^ 2 = 4 * k - 3 :=
      ⟨√(4 * k - 3), Real.sqrt_nonneg _, Real.sq_sqrt (by linarith)⟩
    have hq10 : 10.8 ≤ q := by nlinarith
    have hkq : (k : ℝ) * (k - 2) ≤ r * q := by
      refine abs_le_of_sq_le_sq' ?_ (by positivity) |>.2
      rw [mul_pow (r : ℝ) q, hq]; exact h2'
    -- 4 s q ≥ (4k-2) k(k-2) - 2 k (k-2) q = k (k-2) (q-1)^2
    have h6 : (k : ℝ) * (k - 2) * (q - 1) ^ 2 ≤ 4 * s * q := by
      have h7 : (4 * (k : ℝ) - 2) * (k * (k - 2)) ≤ (4 * k - 2) * (r * q) :=
        mul_le_mul_of_nonneg_left hkq (by linarith)
      have h8 := mul_le_mul_of_nonneg_right h3' hq0
      have h9 : (k : ℝ) * (k - 2) * (q - 1) ^ 2
          = (4 * k - 2) * (k * (k - 2)) - 2 * (k * (k - 2)) * q := by
        linear_combination (k : ℝ) * (k - 2) * hq
      rw [h9]; linarith
    have h7 : 0.823 * q ≤ (q - 1) ^ 2 / q := by
      rw [le_div_iff₀ (by linarith)]; nlinarith
    have h9 : (k : ℝ) * (k - 2) * (0.823 * q) ≤ 4 * s := by
      have : (k : ℝ) * (k - 2) * ((q - 1) ^ 2 / q) ≤ 4 * s := by
        rw [← mul_div_assoc, div_le_iff₀ (by linarith)]; exact h6
      exact (mul_le_mul_of_nonneg_left h7 (by nlinarith)).trans this
    have h10 : ((k : ℝ) * (k - 2) * (0.823 * q)) ^ 2 ≤ (4 * s) ^ 2 :=
      pow_le_pow_left₀ (by have : 0 ≤ (k : ℝ) - 2 := by linarith
                           positivity) h9 2
    have h11 : ((k : ℝ) * (k - 2) * (0.823 * q)) ^ 2
        = k ^ 2 * ((k - 2) ^ 2 * (0.823 ^ 2 * (4 * k - 3))) := by rw [← hq]; ring
    have h12 : 2 * (k : ℝ) ^ 3 ≤ (k - 2) ^ 2 * (0.823 ^ 2 * (4 * k - 3)) := by
      have : 0 ≤ (k - 30 : ℝ) := by linarith
      have h13 : (k : ℝ) = (k - 30) + 30 := by ring
      generalize (k - 30 : ℝ) = u at *
      rw [h13]; ring_nf; nlinarith [pow_nonneg this 2, pow_nonneg this 3]
    have h14 := mul_le_mul_of_nonneg_left h12 (sq_nonneg (k : ℝ))
    rw [h11] at h10; nlinarith
  have hbs : 0 ≤ (b : ℝ) * s := by positivity
  rcases le_or_gt (k : ℝ) b with h | h
  · have : (k : ℝ) ^ 5 ≤ 16 * b ^ 3 := by
      have := mul_le_mul_of_nonneg_right h (sq_nonneg (b : ℝ))
      nlinarith
    exact_mod_cast this
  · exfalso
    have h6 : (b : ℝ) ^ 2 ≤ k ^ 2 := pow_le_pow_left₀ hb0 h.le 2
    have h7 : (b : ℝ) ^ 3 ≤ k ^ 3 := pow_le_pow_left₀ hb0 h.le 3
    have h8 : (k - 1 : ℝ) * b ^ 2 ≤ (k - 1) * k ^ 2 := mul_le_mul_of_nonneg_left h6 (by linarith)
    have h9 : (k : ℝ) ^ 5 ≤ 16 * k ^ 3 := by nlinarith [pow_nonneg (by linarith : (0:ℝ) ≤ k) 2]
    have h10 : (900 : ℝ) ≤ k ^ 2 := by nlinarith
    have h11 : 0 < (k : ℝ) ^ 3 := by positivity
    nlinarith

/-- From degree 32 on, if `4k - 3` is not a square then more than `4k - 6` vertices are wrong,
the number that one edge swap spoils in a Moore graph. -/
theorem above_swap (hr : G.IsRegularOfDegree k) (hn : Fintype.card V = k ^ 2 + 1) (hk : 32 ≤ k)
    (hsq : ¬ IsSquare (4 * (k : ℤ) - 3)) : 4 * k ≤ (W G 0 1).card := by
  have h := moore_growth hr hn (by lia) hsq
  by_contra hc
  have h1 : (W G 0 1).card ^ 3 < (4 * k) ^ 3 := Nat.pow_lt_pow_left (by lia) (by norm_num)
  have h2 : k ^ 3 * 32 ^ 2 ≤ k ^ 3 * k ^ 2 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hk 2)
  have h3 : k ^ 5 = k ^ 3 * k ^ 2 := by ring
  have h4 : (4 * k) ^ 3 = 64 * k ^ 3 := by ring
  lia

/-- Degree 57: if some vertex is wrong, some wrong vertex has at least eight wrong neighbours. -/
theorem moore57_degree (hr : G.IsRegularOfDegree 57) (hn : Fintype.card V = 57 ^ 2 + 1)
    (hne : (W G 0 1).Nonempty) : ∃ x ∈ W G 0 1, 8 ≤ wd G 0 1 x := by
  obtain ⟨x, hx, h⟩ := wrong_degree hr (moore_count hn) hne
  refine ⟨x, hx, ?_⟩
  by_contra hc
  have : (wd G 0 1 x : ℤ) ≤ 7 := by lia
  have h0 : (0 : ℤ) ≤ wd G 0 1 x := by positivity
  norm_num at h
  nlinarith

/-- **Friendship theorem with errors.** In a `k`-regular graph on `k^2 - k + 1` vertices, `k - 1`
not a square, many vertices fail to have exactly one common neighbour with every other vertex. -/
theorem friendship (hr : G.IsRegularOfDegree k) (hn : Fintype.card V + k = k ^ 2 + 1) (hk : 1 ≤ k)
    (hsq : ¬ IsSquare ((k : ℤ) - 1)) :
    k ^ 2 * (k - 1) ≤ (W G 1 1).card ^ 3 + (k - 1) * (W G 1 1).card ^ 2 := by
  haveI : Nonempty V := Fintype.card_pos_iff.1 (by nlinarith)
  have hn' : (Fintype.card V : ℤ) = k ^ 2 + 1 - k := by
    have : (Fintype.card V : ℤ) + k = k ^ 2 + 1 := by exact_mod_cast hn
    linarith
  have hk' : (1 : ℤ) ≤ k := by exact_mod_cast hk
  have hp : (k : ℤ) * (k - (1 : ℕ) - 1) = (Fintype.card V - k - 1) * (1 : ℕ) := by
    rw [hn']; push_cast; ring
  have e : (((1 : ℕ) : ℤ) - (1 : ℕ)) ^ 2 + 4 * ((k : ℤ) - (1 : ℕ)) = 2 ^ 2 * (k - 1) := by
    push_cast; ring
  obtain ⟨r, -, h2, h3⟩ := main (G := G) (l := 1) (m := 1) hr hp hk
    (by
      rw [e]; rintro ⟨x, hx⟩
      have h2x : (2 : ℤ) ∣ x := by
        have : (2 : ℤ) ∣ x * x := ⟨2 * (k - 1), by rw [← hx]; ring⟩
        rcases Int.prime_two.dvd_or_dvd this with h | h <;> exact h
      obtain ⟨y, rfl⟩ := h2x
      exact hsq ⟨y, by linarith⟩)
    (by push_cast; lia)
  have h4 := squares (G := G) (l := 1) (m := 1) hr hp
  set b := (W G 1 1).card
  have h5 : ((∑ x ∈ W G 1 1, wd G 1 1 x : ℕ) : ℤ) ^ 2 ≤ b * ((k - 1) * b + b ^ 2) := by
    have : ((∑ x ∈ W G 1 1, (wd G 1 1 x : ℚ))) ^ 2 ≤ b * ((k - 1) * b + b ^ 2) := by
      push_cast at h4; linarith
    exact_mod_cast this
  push_cast at h2 h3 h5
  generalize ∑ x ∈ W G 1 1, (wd G 1 1 x : ℤ) = s at *
  have h6 : (k : ℤ) ^ 2 ≤ r ^ 2 * (k - 1) := by nlinarith
  have h7 : ((k : ℤ) - 1) * r ≤ s := by nlinarith
  have h8 : (((k : ℤ) - 1) * r) ^ 2 ≤ s ^ 2 :=
    pow_le_pow_left₀ (mul_nonneg (by linarith) (by positivity)) h7 2
  have h9 : (k : ℤ) ^ 2 * (k - 1) ≤ b ^ 3 + (k - 1) * b ^ 2 := by nlinarith
  zify [hk]; exact h9

end Nearly

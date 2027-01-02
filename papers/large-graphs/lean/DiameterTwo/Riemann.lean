import DiameterTwo.Rates
import DiameterTwo.Almost
/-! What the Riemann hypothesis gives. One polarity graph is enough, and the loss is about `D ^ (3 / 2) log D`.
The prime gap bound enters as a named hypothesis and is not proved here. -/
open Finset Real
open scoped Classical
namespace Copies

/-- The conclusion of Theorem 5 of Carneiro, Milinovich and Soundararajan (arXiv 1708.04122). -/
def SqrtGap : Prop := ∀ x : ℝ, 4 ≤ x → ∃ p : ℕ, p.Prime ∧ x ≤ p ∧ (p : ℝ) ≤ x + 22 / 25 * √x * log x

/-- Their theorem as they state it: the Riemann hypothesis gives the gap bound. -/
def CMSTheorem : Prop := RiemannHypothesis → SqrtGap

theorem gap_le (y : ℝ) (hy : 12 ≤ y) : 22 / 25 * √y * log y ≤ y - 4 := by
  set s := √y with hs
  have s2 : s ^ 2 = y := sq_sqrt (by linarith)
  have s1 : 3.46 ≤ s := le_sqrt_of_sq_le (by linarith)
  have l1 : log y = 2 * log s := by rw [← s2, log_pow]; norm_num
  have l2 : log s ≤ s / 4 - 1 + 2 * log 2 := by
    have h := log_le_sub_one_of_pos (show 0 < s / 4 by linarith)
    rw [log_div (by linarith) (by norm_num), show (4 : ℝ) = 2 ^ 2 by norm_num, log_pow] at h
    norm_num at h ⊢; linarith
  have l3 := log_two_lt_d9
  have l4 : log s ≤ s / 4 + 0.3864 := by linarith
  rw [l1]
  have := mul_le_mul_of_nonneg_left l4 (show 0 ≤ s by linarith)
  nlinarith

/-- A prime just below `y`. -/
theorem prime_below (H : SqrtGap) (y : ℝ) (hy : 12 ≤ y) :
    ∃ p : ℕ, p.Prime ∧ y - 22 / 25 * √y * log y ≤ p ∧ (p : ℝ) ≤ y := by
  have g := gap_le y hy
  have g0 : 0 ≤ 22 / 25 * √y * log y := by have := log_nonneg (by linarith : (1 : ℝ) ≤ y); positivity
  obtain ⟨p, hp, a, b⟩ := H (y - 22 / 25 * √y * log y) (by linarith)
  refine ⟨p, hp, a, b.trans ?_⟩
  set x := y - 22 / 25 * √y * log y
  have x4 : 4 ≤ x := by simp only [x]; linarith
  have xy : x ≤ y := by simp only [x]; linarith
  have h1 : √x ≤ √y := sqrt_le_sqrt xy
  have h2 : log x ≤ log y := log_le_log (by linarith) xy
  have h3 : 0 ≤ log x := log_nonneg (by linarith)
  have : √x * log x ≤ √y * log y := mul_le_mul h1 h2 h3 (sqrt_nonneg _)
  simp only [x] at this ⊢
  linarith

theorem hasGraph_prime (p D : ℕ) (hp : p.Prime) (h : p + 1 ≤ D) : HasGraph D (p ^ 2 + p + 1) := by
  have : Fact p.Prime := ⟨hp⟩
  refine ⟨Pt (ZMod p), inferInstance, brown (ZMod p), inferInstance, diamTwo_brown _, ?_, fun v => ?_⟩
  · rw [card_pt, ZMod.card]
  · have := degree_brown (ZMod p) v
    rw [ZMod.card] at this
    exact this.trans h

/-- **Every degree `D ≥ 3`, with explicit constants.** -/
theorem every_degree (H : SqrtGap) (D : ℕ) (hD : 3 ≤ D) :
    ∃ n, HasGraph D n ∧ (D : ℝ) ^ 2 - 44 / 25 * (D * √D * log D) - D ≤ n := by
  by_cases s : D ≤ 12
  · refine ⟨_, hasGraph_prime 2 D Nat.prime_two hD, ?_⟩
    have l2 := log_two_gt_d9
    have key : ∀ (a r l : ℝ), 0 ≤ r → 0 ≤ l → r ^ 2 ≤ D → l ≤ log D → a ≤ 44 / 25 * (r * l) → (D : ℝ) - 1 ≤ a →
        (D : ℝ) ^ 2 - 44 / 25 * (D * √D * log D) - D ≤ ((2 ^ 2 + 2 + 1 : ℕ) : ℝ) := by
      intro a r l r0 l0 hr hl ha hDa
      have h1 : r ≤ √D := le_sqrt_of_sq_le hr
      have h2 : r * l ≤ √D * log D := mul_le_mul h1 hl l0 (sqrt_nonneg _)
      have h3 : (D : ℝ) * (D - 1) ≤ D * (44 / 25 * (√D * log D)) :=
        mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg _)
      push_cast; linarith
    have lg : ∀ (m k : ℕ), 2 ^ k ≤ D ^ m → (k : ℝ) * log 2 ≤ m * log D := by
      intro m k h
      rw [← log_pow, ← log_pow]
      exact log_le_log (by positivity) (by exact_mod_cast h)
    interval_cases D
    · exact key 2 1.7 1.03 (by norm_num) (by norm_num) (by norm_num) (by have := lg 2 3 (by norm_num); norm_num at this ⊢; linarith) (by norm_num) (by norm_num)
    · exact key 3 2 1.38 (by norm_num) (by norm_num) (by norm_num) (by have := lg 1 2 (by norm_num); norm_num at this ⊢; linarith) (by norm_num) (by norm_num)
    · exact key 4 2.2 1.38 (by norm_num) (by norm_num) (by norm_num) (by have := lg 1 2 (by norm_num); norm_num at this ⊢; linarith) (by norm_num) (by norm_num)
    · exact key 5 2.4 1.7 (by norm_num) (by norm_num) (by norm_num) (by have := lg 2 5 (by norm_num); norm_num at this ⊢; linarith) (by norm_num) (by norm_num)
    · exact key 6 2.6 1.7 (by norm_num) (by norm_num) (by norm_num) (by have := lg 2 5 (by norm_num); norm_num at this ⊢; linarith) (by norm_num) (by norm_num)
    · exact key 7 2.8 2.07 (by norm_num) (by norm_num) (by norm_num) (by have := lg 1 3 (by norm_num); norm_num at this ⊢; linarith) (by norm_num) (by norm_num)
    · exact key 8 3 2.07 (by norm_num) (by norm_num) (by norm_num) (by have := lg 1 3 (by norm_num); norm_num at this ⊢; linarith) (by norm_num) (by norm_num)
    · exact key 9 3.1 2.07 (by norm_num) (by norm_num) (by norm_num) (by have := lg 1 3 (by norm_num); norm_num at this ⊢; linarith) (by norm_num) (by norm_num)
    · exact key 10 3.3 2.07 (by norm_num) (by norm_num) (by norm_num) (by have := lg 1 3 (by norm_num); norm_num at this ⊢; linarith) (by norm_num) (by norm_num)
    · exact key 11 3.4 2.07 (by norm_num) (by norm_num) (by norm_num) (by have := lg 1 3 (by norm_num); norm_num at this ⊢; linarith) (by norm_num) (by norm_num)
  have D13 : (13 : ℝ) ≤ D := by exact_mod_cast (by omega : 13 ≤ D)
  obtain ⟨p, hp, a, b⟩ := prime_below H (D - 1) (by linarith)
  have pD : p + 1 ≤ D := by
    have : (p : ℝ) + 1 ≤ D := by linarith
    exact_mod_cast this
  refine ⟨_, hasGraph_prime p D hp pD, ?_⟩
  have h0 := gap_le ((D : ℝ) - 1) (by linarith)
  have h1 : √((D : ℝ) - 1) ≤ √D := sqrt_le_sqrt (by linarith)
  have h2 : log ((D : ℝ) - 1) ≤ log D := log_le_log (by linarith) (by linarith)
  have h3 : 0 ≤ log ((D : ℝ) - 1) := log_nonneg (by linarith)
  have h4 : √((D : ℝ) - 1) * log ((D : ℝ) - 1) ≤ √D * log D := mul_le_mul h1 h2 h3 (sqrt_nonneg _)
  have h5 : 0 ≤ √((D : ℝ) - 1) * log ((D : ℝ) - 1) := by positivity
  set u := √((D : ℝ) - 1) * log ((D : ℝ) - 1) with hu
  set v := √(D : ℝ) * log D with hv
  have a' : (D : ℝ) - 1 - 22 / 25 * u ≤ p := by rw [hu]; linarith
  have h0' : 22 / 25 * u ≤ D - 5 := by rw [hu]; linarith
  have e : (D : ℝ) * √D * log D = D * v := by rw [hv]; ring
  rw [e]; push_cast
  have w : (D : ℝ) * u ≤ D * v := mul_le_mul_of_nonneg_left h4 (by linarith)
  have q : ((D : ℝ) - 1 - 22 / 25 * u) ^ 2 ≤ (p : ℝ) ^ 2 := pow_le_pow_left₀ (by linarith) a' 2
  nlinarith [sq_nonneg u]

/-- **Regular graphs, all large degrees, half the loss.** -/
theorem regular_sqrt (H : SqrtGap) (ε : ℝ) (hε : 0 < ε) :
    ∃ D₀ : ℕ, ∀ D ≥ D₀, ∃ n, HasRegular D n ∧
      (D : ℝ) ^ 2 - (22 / 25 + ε) * (D * √D * log D) ≤ n := by
  have l1 := (isLittleO_log_rpow_atTop (show (0 : ℝ) < 1 / 2 by norm_num)).bound
    (show (0 : ℝ) < 1 / 4 by norm_num)
  have l2 := (tendsto_rpow_atTop (show (0 : ℝ) < 1 / 2 by norm_num)).eventually_ge_atTop (32 / ε ^ 2 + 6 / ε + 1)
  obtain ⟨R, hR⟩ := Filter.eventually_atTop.1 ((l1.and l2).and (Filter.eventually_ge_atTop 100))
  refine ⟨⌈R⌉₊, fun D hD => ?_⟩
  obtain ⟨⟨h1, h2⟩, D2⟩ := hR D ((Nat.le_ceil R).trans (by exact_mod_cast hD))
  obtain ⟨p, pp, p1, p2⟩ := prime_below H (D - 2) (by linarith)
  have logD : 1 ≤ log (D : ℝ) := by
    rw [le_log_iff_exp_le (by linarith)]; have := exp_one_lt_d9; linarith
  rw [← sqrt_eq_rpow] at h2
  rw [← sqrt_eq_rpow, norm_of_nonneg (by linarith), norm_of_nonneg (sqrt_nonneg _)] at h1
  set s := √(D : ℝ) with hs
  set l := log (D : ℝ) with hl
  have s2 : s ^ 2 = D := sq_sqrt (by linarith)
  set G := s * l with hG
  have i1 : 0 < 32 / ε ^ 2 := by positivity
  have i2 : 0 < 6 / ε := by positivity
  have s0 : 1 ≤ s := by linarith
  have hG1 : s ≤ G := by rw [hG]; nlinarith
  have h4 : G ≤ 1 / 4 * D := by rw [hG, ← s2]; nlinarith
  have g1 : √((D : ℝ) - 2) * log ((D : ℝ) - 2) ≤ G :=
    mul_le_mul (sqrt_le_sqrt (by linarith)) (log_le_log (by linarith) (by linarith))
      (log_nonneg (by linarith)) (sqrt_nonneg _)
  have b1 : (p : ℝ) + 2 ≤ D := by linarith
  have b2 : (D : ℝ) ≤ 2 * p + 1 := by linarith
  have b3 : (16 : ℝ) ≤ p := by linarith
  obtain ⟨n, hn, hb⟩ := primePow_regular p D pp.isPrimePow (by exact_mod_cast b3) (by exact_mod_cast b1)
    (by exact_mod_cast b2)
  refine ⟨n, hn, le_trans ?_ hb.le⟩
  have gap1 : (D : ℝ) - 1 - p ≤ 2 * G := by linarith
  have root : 2 * √(((D : ℝ) - 1 - p) * log (p + 1)) ≤ ε / 2 * G := by
    have a : √(((D : ℝ) - 1 - p) * log (p + 1)) ≤ ε / 4 * G := by
      apply sqrt_le_iff.2
      refine ⟨by positivity, ?_⟩
      have b : log ((p : ℝ) + 1) ≤ l := log_le_log (by positivity) (by linarith)
      have b0 : 0 ≤ log ((p : ℝ) + 1) := log_nonneg (by linarith)
      have c : 32 ≤ ε ^ 2 * s := by
        have : 32 / ε ^ 2 ≤ s := by linarith
        rw [div_le_iff₀ (by positivity)] at this; linarith
      calc _ ≤ (2 * G) * l := mul_le_mul gap1 b b0 (by linarith)
        _ ≤ (ε / 4 * G) ^ 2 := by
          have : G * l * 32 ≤ G * l * (ε ^ 2 * s) := mul_le_mul_of_nonneg_left c (by positivity)
          have e : (ε / 4 * G) ^ 2 = G * l * (ε ^ 2 * s) / 16 := by rw [hG]; ring
          rw [e]; linarith
    linarith
  have three : 3 ≤ ε / 2 * G := by
    have h5 : 6 / ε ≤ G := by linarith
    have := (div_le_iff₀ hε).1 h5
    linarith
  have e : (D : ℝ) * s * l = D * G := by rw [hG]; ring
  rw [e]
  set r := 2 * √(((D : ℝ) - 1 - p) * log (p + 1)) with hr
  have r0 : 0 ≤ r := by positivity
  have s1 : (p : ℝ) * r ≤ D * (ε / 2 * G) := mul_le_mul (by linarith) root r0 (by linarith)
  have s2 : ((D : ℝ) - 2 - 22 / 25 * G) * (D - 1) ≤ p * (D - 1) := mul_le_mul_of_nonneg_right (by linarith) (by linarith)
  have s3 : (D : ℝ) * 3 ≤ D * (ε / 2 * G) := mul_le_mul_of_nonneg_left three (by linarith)
  nlinarith

/-- The second hypothesis: for large `X`, all but `O(X / (log X) ^ 2)` of the `n ≤ X` have a prime in
`(n, n + (log X) ^ 4]`. Under the Riemann hypothesis this follows from Selberg's mean square bound. -/
def LogGap : Prop := ∃ (C : ℝ) (X₀ : ℕ), ∀ X ≥ X₀, (((Icc 1 X).filter fun n : ℕ =>
  ¬ ∃ p : ℕ, p.Prime ∧ n < p ∧ (p : ℝ) ≤ n + (log X) ^ 4).card : ℝ) ≤ C * (X / (log X) ^ 2)

/-- **Almost every degree** has loss at most `64 D (log D) ^ 4`. -/
theorem almost_every_log (H : LogGap) : ∃ (C : ℝ) (X₀ : ℕ), ∀ X ≥ X₀, (((Icc 1 X).filter fun D : ℕ =>
    ¬ ∃ n, HasGraph D n ∧ (D : ℝ) ^ 2 - 64 * (D * (log D) ^ 4) ≤ n).card : ℝ) ≤ C * (X / (log X) ^ 2) := by
  obtain ⟨C, X₀, hX⟩ := H
  have t1 := (isLittleO_pow_log_id_atTop (n := 4)).bound (show (0 : ℝ) < 1 / 256 by norm_num)
  have t2 := (isLittleO_pow_log_id_atTop (n := 8)).bound (show (0 : ℝ) < 1 / 100 by norm_num)
  obtain ⟨T, hT⟩ := Filter.eventually_atTop.1 (t1.and (t2.and (Filter.eventually_ge_atTop 100)))
  refine ⟨C + 1, X₀ + ⌈T⌉₊, fun X hX' => ?_⟩
  obtain ⟨q1, q2, x1⟩ := hT X ((Nat.le_ceil T).trans (by exact_mod_cast (by omega : ⌈T⌉₊ ≤ X)))
  set L := log (X : ℝ) with hL
  have L1 : 1 ≤ L := by
    rw [hL, le_log_iff_exp_le (by linarith)]; have := exp_one_lt_d9; linarith
  rw [norm_of_nonneg (by positivity), id, norm_of_nonneg (by linarith)] at q1 q2
  have x0 : (0 : ℝ) < X := by linarith
  set s := √(X : ℝ) with hs
  have s2 : s ^ 2 = X := sq_sqrt x0.le
  have s0 : 10 ≤ s := le_sqrt_of_sq_le (by linarith)
  have L4 : L ^ 4 * 10 ≤ s := by
    apply le_sqrt_of_sq_le
    have : (L ^ 4 * 10) ^ 2 = L ^ 8 * 100 := by ring
    rw [this]; linarith
  have L41 : 1 ≤ L ^ 4 := one_le_pow₀ L1
  have L24 : L ^ 2 ≤ L ^ 4 := pow_le_pow_right₀ L1 (by norm_num)
  set h := ⌈L ^ 4⌉₊ with hh
  have h1 : L ^ 4 ≤ h := Nat.le_ceil _
  have h2 : (h : ℝ) ≤ 2 * L ^ 4 := by have := Nat.ceil_lt_add_one (by positivity : 0 ≤ L ^ 4); linarith
  set Y := ⌊(X : ℝ) / L ^ 2⌋₊ with hY
  have Yle : (Y : ℝ) ≤ X / L ^ 2 := Nat.floor_le (by positivity)
  have sY : s ≤ X / L ^ 2 := by
    rw [le_div_iff₀ (by positivity), ← s2, sq s]
    exact mul_le_mul_of_nonneg_left (by linarith) (by linarith)
  have sub : (Icc 1 X).filter (fun D : ℕ => ¬ ∃ n, HasGraph D n ∧ (D : ℝ) ^ 2 - 64 * (D * (log D) ^ 4) ≤ n) ⊆
      Icc 1 Y ∪ ((Icc 1 X).filter fun n : ℕ =>
        ¬ ∃ p : ℕ, p.Prime ∧ n < p ∧ (p : ℝ) ≤ n + L ^ 4).image (· + 1 + h) := by
    intro D hD
    rw [mem_filter, mem_Icc] at hD
    obtain ⟨⟨D1, DX⟩, hg⟩ := hD
    rw [mem_union, mem_Icc, mem_image]
    by_cases c : D ≤ Y
    · exact Or.inl ⟨D1, c⟩
    right
    have sD : s ≤ D := by
      have := Nat.lt_floor_add_one ((X : ℝ) / L ^ 2)
      have h4 : (Y : ℝ) + 1 ≤ D := by exact_mod_cast (by omega : Y + 1 ≤ D)
      linarith
    have hD2 : h + 2 ≤ D := by
      have : (h : ℝ) + 2 ≤ D := by linarith
      exact_mod_cast this
    refine ⟨D - 1 - h, mem_filter.2 ⟨mem_Icc.2 ⟨by omega, by omega⟩, ?_⟩, by omega⟩
    rintro ⟨p, hp, a, b⟩
    apply hg
    have cst : ((D - 1 - h : ℕ) : ℝ) = D - 1 - h := by
      rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]; norm_num
    rw [cst] at b
    have pD : p + 1 ≤ D := by
      have : (p : ℝ) + 1 ≤ D := by linarith
      exact_mod_cast this
    refine ⟨_, hasGraph_prime p D hp pD, ?_⟩
    have a' : (D : ℝ) - h ≤ p := by
      have : D ≤ p + h := by omega
      have : (D : ℝ) ≤ p + h := by exact_mod_cast this
      linarith
    have lD : L / 2 ≤ log D := by
      have : log s = L / 2 := by rw [hs, log_sqrt x0.le]
      rw [← this]; exact log_le_log (by linarith) sD
    have l4 : L ^ 4 ≤ 16 * (log D) ^ 4 := by
      have := pow_le_pow_left₀ (by linarith) lD 4
      have e : (L / 2) ^ 4 = L ^ 4 / 16 := by ring
      rw [e] at this; linarith
    have hh4 : (h : ℝ) ≤ 32 * (log D) ^ 4 := by linarith
    have D0 : (0 : ℝ) ≤ D := Nat.cast_nonneg _
    have hD' : (h : ℝ) ≤ D := by exact_mod_cast (by omega : h ≤ D)
    have m := mul_le_mul_of_nonneg_left hh4 D0
    have q := pow_le_pow_left₀ (by linarith) a' 2
    push_cast
    nlinarith [sq_nonneg (h : ℝ), (Nat.cast_nonneg p : (0 : ℝ) ≤ p)]
  have c := (card_le_card sub).trans ((card_union_le _ _).trans (add_le_add_right card_image_le _))
  rw [Nat.card_Icc, Nat.add_sub_cancel] at c
  have c' : (((Icc 1 X).filter fun D : ℕ => ¬ ∃ n, HasGraph D n ∧ (D : ℝ) ^ 2 - 64 * (D * (log D) ^ 4) ≤ n).card : ℝ) ≤
      Y + ((Icc 1 X).filter fun n : ℕ => ¬ ∃ p : ℕ, p.Prime ∧ n < p ∧ (p : ℝ) ≤ n + L ^ 4).card := by exact_mod_cast c
  have := hX X (by omega)
  linarith

end Copies

namespace Flags
open Copies

set_option maxHeartbeats 1600000 in
/-- One prime in a block. The relative loss is `O(Δ ^ (-1 / (2 j)) log Δ)`. -/
theorem rate_one (H : SqrtGap) (j D : ℕ) (hj : 1 ≤ j) (B : Block j D) : ∃ (C : ℝ) (Δ₀ : ℕ), ∀ Δ ≥ Δ₀,
    ∃ (V : Type) (_ : Fintype V) (Q : V → V → Prop), (∀ a b, Q a b → Q b a) ∧
      (∀ v, Nat.card {w // Q v w} ≤ Δ) ∧ (∀ u v, Wk Q u D v) ∧
      (Δ : ℝ) ^ D * (1 - C * ((Δ : ℝ) ^ (-(1 / (2 * (j : ℝ)))) * log Δ)) ≤ Fintype.card V := by
  have j1 : (1 : ℝ) ≤ j := by exact_mod_cast hj
  have j0 : (0 : ℝ) < j := by linarith
  set n := j * (D + 1) with hn
  set M : ℝ := j * D + 2 * n + 2 with hM
  have M2 : 2 ≤ M := by rw [hM]; have : (0 : ℝ) ≤ (j : ℝ) * D + 2 * n := by positivity
                        linarith
  have t1 := (isLittleO_log_rpow_atTop (show 0 < 1 / (2 * (j : ℝ)) by positivity)).bound
    (show (0 : ℝ) < 1 / M by positivity)
  have t2 := (tendsto_rpow_atTop (show 0 < 1 / (j : ℝ) by positivity)).eventually_ge_atTop 13
  obtain ⟨T, hT⟩ := Filter.eventually_atTop.1 (t1.and (t2.and (Filter.eventually_ge_atTop 3)))
  refine ⟨M, ⌈T⌉₊, fun Δ hΔ => ?_⟩
  obtain ⟨small, y13, Δ3⟩ := hT Δ ((Nat.le_ceil T).trans (by exact_mod_cast hΔ))
  have Δ0 : (0 : ℝ) < Δ := by linarith
  have l1 : 1 ≤ log (Δ : ℝ) := by
    rw [le_log_iff_exp_le Δ0]; have := exp_one_lt_d9; linarith
  set y := (Δ : ℝ) ^ (1 / (j : ℝ)) with hy
  set w := (Δ : ℝ) ^ (1 / (2 * (j : ℝ))) with hw
  have w0 : 0 < w := rpow_pos_of_pos Δ0 _
  have wy : w ^ 2 = y := by
    rw [hw, hy, ← rpow_natCast, ← rpow_mul Δ0.le]; congr 1; push_cast; field_simp
  have w1 : 1 ≤ w := one_le_rpow (by linarith) (by positivity)
  have yj : y ^ j = Δ := by
    rw [hy, ← rpow_natCast, ← rpow_mul Δ0.le, one_div, inv_mul_cancel₀ j0.ne', rpow_one]
  have sy : √y = w := by rw [← wy, sqrt_sq w0.le]
  have ly : log y ≤ log Δ := by
    rw [hy, log_rpow Δ0]
    have : 1 / (j : ℝ) ≤ 1 := by rw [div_le_one j0]; exact j1
    nlinarith
  rw [norm_of_nonneg (by linarith), norm_of_nonneg w0.le] at small
  set e := (Δ : ℝ) ^ (-(1 / (2 * (j : ℝ)))) * log Δ with he
  have ew : e * w = log Δ := by
    rw [he, hw, rpow_neg Δ0.le]; field_simp
  have e0 : 0 < e := by rw [he]; positivity
  have small' : M * e ≤ 1 := by
    have h1 : M * log Δ ≤ w := by
      rw [div_mul_eq_mul_div, one_mul, le_div_iff₀ (by linarith)] at small; linarith
    have : M * e * w ≤ 1 * w := by rw [mul_assoc, ew, one_mul]; exact h1
    exact le_of_mul_le_mul_right this w0
  have ye : y * e = w * log Δ := by rw [← wy, ← ew]; ring
  have ye1 : 1 ≤ y * e := by rw [ye]; nlinarith
  obtain ⟨q, hq, a, b⟩ := prime_below H (y - 1) (by linarith)
  have g : √(y - 1) * log (y - 1) ≤ y * e := by
    rw [ye, ← sy]
    exact mul_le_mul (sqrt_le_sqrt (by linarith)) ((log_le_log (by linarith) (by linarith)).trans ly)
      (log_nonneg (by linarith)) (sqrt_nonneg _)
  have y0 : 0 < y := by linarith
  have A1 : y * (1 - e) ≤ q + 1 := by nlinarith
  have q0 : (0 : ℝ) ≤ q := Nat.cast_nonneg q
  have e2 : e ≤ 1 / 2 := by nlinarith
  have inv : 1 / ((q : ℝ) + 1) ≤ 2 * e := by
    rw [div_le_iff₀ (by linarith)]
    have : y / 2 ≤ (q : ℝ) + 1 := by nlinarith
    nlinarith
  obtain ⟨V, fV, R, sR, dR, wR, oR⟩ := B q hq
  refine ⟨V, fV, R, sR, fun v => (dR v).trans ?_, wR, ?_⟩
  · have : ((q : ℝ) + 1) ^ j ≤ Δ := yj ▸ pow_le_pow_left₀ (by linarith) (by linarith) j
    exact_mod_cast this
  have o1 := block_order j D q _ hq.one_le oR
  rw [← hn] at o1
  have n0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have m0 : (0 : ℝ) ≤ (j : ℝ) * D := by positivity
  set u := (j * D : ℝ) * e with hu
  set z := (n : ℝ) * e with hz
  have u0 : 0 ≤ u := by positivity
  have z0 : 0 ≤ z := by positivity
  have g1 : M * e = u + 2 * z + 2 * e := by rw [hM, hu, hz]; ring
  rw [g1] at small' ⊢
  have bb := one_add_mul_le_pow (a := -e) (by linarith) (j * D)
  have bb' : 1 - u ≤ (1 - e) ^ (j * D) := by
    push_cast at bb; rw [hu]; rw [← sub_eq_add_neg] at bb; linarith
  have k1 : (Δ : ℝ) ^ D * (1 - u) ≤ ((q : ℝ) + 1) ^ (j * D) := by
    calc _ ≤ (Δ : ℝ) ^ D * (1 - e) ^ (j * D) := by gcongr
      _ = (y * (1 - e)) ^ (j * D) := by rw [mul_pow, pow_mul y, yj]
      _ ≤ _ := pow_le_pow_left₀ (by apply mul_nonneg <;> linarith) A1 _
  have k2 : 1 - 2 * z ≤ 1 - (n : ℝ) * (1 / ((q : ℝ) + 1)) := by
    have := mul_le_mul_of_nonneg_left inv n0
    rw [hz]; linarith
  calc (Δ : ℝ) ^ D * (1 - (u + 2 * z + 2 * e))
      ≤ (Δ : ℝ) ^ D * ((1 - u) * (1 - 2 * z)) := by
        gcongr; nlinarith [mul_nonneg u0 z0]
    _ = ((Δ : ℝ) ^ D * (1 - u)) * (1 - 2 * z) := by ring
    _ ≤ ((q : ℝ) + 1) ^ (j * D) * (1 - 2 * z) := mul_le_mul_of_nonneg_right k1 (by linarith)
    _ ≤ ((q : ℝ) + 1) ^ (j * D) * (1 - (n : ℝ) * (1 / ((q : ℝ) + 1))) := by gcongr
    _ ≤ _ := o1

theorem rel_sqrt (H : SqrtGap) (D : ℕ) (hD : 2 ≤ D) : ∃ (C : ℝ) (Δ₀ : ℕ), ∀ Δ ≥ Δ₀,
    ∃ (V : Type) (_ : Fintype V) (Q : V → V → Prop), (∀ a b, Q a b → Q b a) ∧
      (∀ v, Nat.card {w // Q v w} ≤ Δ) ∧ (∀ u v, Wk Q u D v) ∧
      (Δ : ℝ) ^ D * (1 - C * ((Δ : ℝ) ^ (-(1 / (2 * (expo D : ℝ)))) * log Δ)) ≤ Fintype.card V := by
  have B : Block (expo D) D ∧ 1 ≤ expo D := by
    by_cases h : Even D
    · obtain ⟨i, hi⟩ := h
      have : expo D = i := by rw [expo, ite_eq_left ⟨i, hi⟩]; omega
      rw [this, show D = 2 * i by omega]; exact ⟨block_even i, by omega⟩
    · obtain ⟨i, hi⟩ := Nat.not_even_iff_odd.1 h
      have : expo D = 2 * i + 1 := by rw [expo, ite_eq_right h]; omega
      rw [this, hi]; exact ⟨block_odd i, by omega⟩
  exact rate_one H _ D B.2 B.1

/-- **Every fixed diameter.** -/
theorem every_diameter_sqrt (H : SqrtGap) (D : ℕ) (hD : 2 ≤ D) : ∃ (C : ℝ) (Δ₀ : ℕ), ∀ Δ ≥ Δ₀,
    ∃ (V : Type) (_ : Fintype V) (G : SimpleGraph V),
      (∀ v, Nat.card (G.neighborSet v) ≤ Δ) ∧ (∀ u v, ∃ p : G.Walk u v, p.length ≤ D) ∧
      (Δ : ℝ) ^ D * (1 - C * ((Δ : ℝ) ^ (-(1 / (2 * (expo D : ℝ)))) * log Δ)) ≤ Fintype.card V := by
  obtain ⟨C, Δ₀, h⟩ := rel_sqrt H D hD
  refine ⟨C, Δ₀, fun Δ hΔ => ?_⟩
  obtain ⟨V, f, Q, sQ, dQ, wQ, oQ⟩ := h Δ hΔ
  refine ⟨V, f, SimpleGraph.fromRel Q, fun v => ?_, fun u v => walk_of_wk Q u D v (wQ u v), oQ⟩
  refine le_trans ?_ (dQ v)
  exact Nat.card_le_card_of_injective (fun w : (SimpleGraph.fromRel Q).neighborSet v =>
    (⟨w.1, ((SimpleGraph.fromRel_adj _ _ _).1 w.2).2.elim id (sQ _ _)⟩ : {w // Q v w}))
    (fun a b h => Subtype.ext (congrArg (fun z : {w // Q v w} => z.1) h))

/-- The bipartite double of a relation with exact walks of length `D`. -/
theorem double_spec {V : Type} [Fintype V] (Q : V → V → Prop) (sQ : ∀ a b, Q a b → Q b a) (Δ D : ℕ)
    (hD : 2 ≤ D) (dQ : ∀ v, Nat.card {w // Q v w} ≤ Δ) (wQ : ∀ u v, Wk Q u D v) :
    (double Q sQ).Colorable 2 ∧ (∀ v, Nat.card ((double Q sQ).neighborSet v) ≤ Δ) ∧
      ∀ u v, ∃ p : (double Q sQ).Walk u v, p.length ≤ D + 1 := by
  refine ⟨?_, fun v => ?_, ?_⟩
  · have c : (double Q sQ).Coloring Bool := SimpleGraph.Coloring.mk (fun v => v.2) (fun h => h.2)
    simpa using c.colorable
  · refine le_trans ?_ (dQ v.1)
    refine Nat.card_le_card_of_injective (fun w : (double Q sQ).neighborSet v =>
      (⟨w.1.1, w.2.1⟩ : {w // Q v.1 w})) (fun a b h => Subtype.ext (Prod.ext (congrArg (fun z : {w // Q v.1 w} => z.1) h) ?_))
    have h1 := a.2.2; have h2 := b.2.2
    revert h1 h2; cases v.2 <;> cases a.1.2 <;> cases b.1.2 <;> simp
  · rintro ⟨x, a⟩ ⟨y, b⟩
    obtain ⟨p, hp⟩ := walk_double Q sQ x a D y (wQ x y)
    have w' : Wk Q x (D + 1) y := by
      obtain ⟨E, rfl⟩ : ∃ E, D = E + 1 := ⟨D - 1, by omega⟩
      obtain ⟨z, -, hz⟩ := wQ y y
      exact ⟨z, wQ x z, hz⟩
    obtain ⟨p', hp'⟩ := walk_double Q sQ x a (D + 1) y w'
    by_cases e : b = if D % 2 = 0 then a else !a
    · subst e; exact ⟨p, by omega⟩
    · have : b = if (D + 1) % 2 = 0 then a else !a := by
        rcases Nat.mod_two_eq_zero_or_one D with d | d
        · have d' : (D + 1) % 2 = 1 := by omega
          simp only [d, d'] at e ⊢; cases a <;> cases b <;> simp_all
        · have d' : (D + 1) % 2 = 0 := by omega
          simp only [d, d'] at e ⊢; cases a <;> cases b <;> simp_all
      subst this; exact ⟨p', by omega⟩

/-- **Bipartite graphs of every diameter `D + 1 ≥ 3`.** -/
theorem every_bipartite_sqrt (H : SqrtGap) (D : ℕ) (hD : 2 ≤ D) : ∃ (C : ℝ) (Δ₀ : ℕ), ∀ Δ ≥ Δ₀,
    ∃ (V : Type) (_ : Fintype V) (G : SimpleGraph V), G.Colorable 2 ∧
      (∀ v, Nat.card (G.neighborSet v) ≤ Δ) ∧ (∀ u v, ∃ p : G.Walk u v, p.length ≤ D + 1) ∧
      2 * (Δ : ℝ) ^ D * (1 - C * ((Δ : ℝ) ^ (-(1 / (2 * (expo D : ℝ)))) * log Δ)) ≤ Fintype.card V := by
  obtain ⟨C, Δ₀, h⟩ := rel_sqrt H D hD
  refine ⟨C, Δ₀, fun Δ hΔ => ?_⟩
  obtain ⟨V, f, Q, sQ, dQ, wQ, oQ⟩ := h Δ hΔ
  obtain ⟨a, b, c⟩ := double_spec Q sQ Δ D hD dQ wQ
  refine ⟨V × Bool, inferInstance, double Q sQ, a, b, c, ?_⟩
  rw [Fintype.card_prod, Fintype.card_bool]; push_cast; linarith

end Flags

/-- The headline with the Riemann hypothesis in Mathlib's own form. -/
theorem Copies.every_degree_of_riemann (R : RiemannHypothesis) (T : CMSTheorem) (D : ℕ) (hD : 3 ≤ D) :
    ∃ n, HasGraph D n ∧ (D : ℝ) ^ 2 - 44 / 25 * (D * √D * log D) - D ≤ n := every_degree (T R) D hD

import DiameterTwo.Product
/-! The assumption `AlmostAllPrimeGap` follows from Jia's theorem as he states it. -/
open Finset Real
open scoped Classical
namespace Copies

/-- Number of primes in the open interval `(n, n + n ^ θ)`. -/
noncomputable def primesIn (θ : ℝ) (n : ℕ) : ℕ :=
  ((range (2 * n + 2)).filter fun p => p.Prime ∧ n < p ∧ (p : ℝ) < n + (n : ℝ) ^ θ).card

/-- The theorem of C. Jia, Almost all short intervals containing prime numbers, Acta Arith. 76 (1996),
p. 22: for large `B`, small `ε` and large `X`, all `n` in `(X, 2X)` except `O(X / (log X) ^ B)` have
at least `0.005 n ^ (1/20 + ε) / log n` primes in `(n, n + n ^ (1/20 + ε))`. -/
def JiaTheorem : Prop :=
  ∃ (B₀ ε₀ : ℝ), 0 < ε₀ ∧ ∀ B ≥ B₀, ∀ ε : ℝ, 0 < ε → ε < ε₀ → ∃ (C : ℝ) (X₀ : ℕ), ∀ X ≥ X₀,
    (((Ioo X (2 * X)).filter fun n : ℕ =>
      ¬ 0.005 * (n : ℝ) ^ (1 / 20 + ε) / log n ≤ primesIn (1 / 20 + ε) n).card : ℝ)
      ≤ C * X / (log X) ^ B

theorem exceptional_of (β θ : ℝ) (h : θ ≤ β) (n : ℕ) (hn : 2 ≤ n) (E : Exceptional β n) :
    ¬ 0.005 * (n : ℝ) ^ θ / log n ≤ primesIn θ n := by
  have n1 : (1 : ℝ) < n := by exact_mod_cast (by omega : 1 < n)
  have z : primesIn θ n = 0 := by
    rw [primesIn, card_eq_zero, filter_eq_empty_iff]
    rintro p - ⟨a, b, c⟩
    exact E ⟨p, a, b, c.le.trans (by gcongr; exact n1.le)⟩
  rw [z, not_le, Nat.cast_zero]
  have := log_pos n1
  positivity

theorem almostAll_of_jia (J : JiaTheorem) (β : ℝ) (hβ : 1 / 20 < β) : AlmostAllPrimeGap β := by
  obtain ⟨B₀, ε₀, e0, H⟩ := J
  obtain ⟨C, X₀, hC⟩ := H (max B₀ 3) (le_max_left _ _) (min (ε₀ / 2) (β - 1 / 20))
    (lt_min (by linarith) (by linarith)) ((min_le_left _ _).trans_lt (by linarith))
  set ε := min (ε₀ / 2) (β - 1 / 20)
  have eβ : 1 / 20 + ε ≤ β := by have := min_le_right (ε₀ / 2) (β - 1 / 20); linarith
  set E : ℕ → ℕ := fun X => ((Icc 1 X).filter (Exceptional β)).card with hE
  have step : ∀ Y : ℕ, X₀ + 3 ≤ Y → (E (2 * Y + 1) : ℝ) ≤ E Y + |C| * Y / (log Y) ^ 3 + 2 := by
    intro Y hY
    have sub : (Icc 1 (2 * Y + 1)).filter (Exceptional β) ⊆ (Icc 1 Y).filter (Exceptional β) ∪
        ((Ioo Y (2 * Y)).filter fun n : ℕ =>
          ¬ 0.005 * (n : ℝ) ^ (1 / 20 + ε) / log n ≤ primesIn (1 / 20 + ε) n) ∪ {2 * Y, 2 * Y + 1} := by
      intro n hn
      rw [mem_filter, mem_Icc] at hn
      rw [mem_union, mem_union, mem_filter, mem_filter, mem_Icc, mem_Ioo, mem_insert, mem_singleton]
      by_cases a : n ≤ Y
      · exact Or.inl (Or.inl ⟨⟨hn.1.1, a⟩, hn.2⟩)
      by_cases b : n < 2 * Y
      · exact Or.inl (Or.inr ⟨⟨by omega, b⟩, exceptional_of β _ eβ n (by omega) hn.2⟩)
      · right; omega
    have c1 := (card_le_card sub).trans ((card_union_le _ _).trans
      (add_le_add (card_union_le _ _) card_le_two))
    have c2 := hC Y (by omega)
    have l1 : 1 ≤ log Y := by
      rw [le_log_iff_exp_le (by exact_mod_cast (by omega : 0 < Y))]
      have : (3 : ℝ) ≤ Y := by exact_mod_cast (by omega : 3 ≤ Y)
      linarith [exp_one_lt_d9]
    have c3 : C * Y / (log Y) ^ (max B₀ 3) ≤ |C| * Y / (log Y) ^ 3 := by
      have : (log Y) ^ 3 ≤ (log Y) ^ (max B₀ 3) := by
        rw [← rpow_natCast]; exact rpow_le_rpow_of_exponent_le l1 (by push_cast; exact le_max_right _ _)
      have : (0 : ℝ) < (log Y) ^ 3 := by positivity
      calc _ ≤ |C| * Y / (log Y) ^ (max B₀ 3) := by gcongr; exact le_abs_self C
        _ ≤ _ := by gcongr
    have c1' : (E (2 * Y + 1) : ℝ) ≤ E Y + (((Ioo Y (2 * Y)).filter fun n : ℕ =>
          ¬ 0.005 * (n : ℝ) ^ (1 / 20 + ε) / log n ≤ primesIn (1 / 20 + ε) n).card : ℝ) + 2 := by
      exact_mod_cast c1
    linarith
  have small : ∀ᶠ x : ℝ in Filter.atTop, 2 * (log x) ^ 3 ≤ x := by
    have := (isLittleO_pow_log_id_atTop (n := 3)).bound (show (0 : ℝ) < 1 / 2 by norm_num)
    filter_upwards [this, Filter.eventually_ge_atTop 1] with x hx h1
    rw [norm_of_nonneg (by have := log_nonneg h1; positivity), id, norm_of_nonneg (by linarith)] at hx
    linarith
  obtain ⟨R, hR⟩ := Filter.eventually_atTop.1 small
  obtain ⟨S, hS⟩ := Filter.eventually_atTop.1 (tendsto_log_atTop.eventually_ge_atTop 30)
  set M : ℕ := X₀ + 3 + ⌈R⌉₊ + ⌈S⌉₊ with hM
  have Mb : ∀ Y : ℕ, M ≤ Y → 2 * (log Y) ^ 3 ≤ Y ∧ 30 ≤ log Y := fun Y hY =>
    ⟨hR _ ((Nat.le_ceil R).trans (by exact_mod_cast (by omega : ⌈R⌉₊ ≤ Y))),
     hS _ ((Nat.le_ceil S).trans (by exact_mod_cast (by omega : ⌈S⌉₊ ≤ Y)))⟩
  set K : ℝ := (log (2 * M + 1 : ℕ)) ^ 3 + 4 * |C| + 10 with hK
  have trivial_bd : ∀ X, (E X : ℝ) ≤ X := fun X => by
    exact_mod_cast (card_filter_le _ _).trans (by simp)
  have main : ∀ X : ℕ, M ≤ X → (E X : ℝ) * (log X) ^ 3 ≤ K * X := by
    intro X
    induction X using Nat.strong_induction_on with
    | _ X ih =>
      intro hX
      have lX := (Mb X hX).2
      by_cases hs : X ≤ 2 * M + 1
      · have : log X ≤ log (2 * M + 1 : ℕ) := log_le_log (by exact_mod_cast (by omega : 0 < X))
          (by exact_mod_cast hs)
        have h3 : (log X) ^ 3 ≤ K := by
          have := pow_le_pow_left₀ (by linarith) this 3
          have := abs_nonneg C
          linarith
        have := trivial_bd X
        calc (E X : ℝ) * (log X) ^ 3 ≤ X * K := by gcongr
          _ = _ := mul_comm _ _
      · obtain ⟨Y, hY1, hY2, hY3⟩ : ∃ Y, M ≤ Y ∧ 2 * Y ≤ X ∧ X ≤ 2 * Y + 1 := ⟨X / 2, by omega, by omega, by omega⟩
        have i := ih Y (by omega) hY1
        have s := step Y (by omega)
        have m : (E X : ℝ) ≤ E (2 * Y + 1) := by
          exact_mod_cast card_le_card (filter_subset_filter _ (Icc_subset_Icc_right hY3))
        have lY := Mb Y hY1
        have y0 : (0 : ℝ) < Y := by exact_mod_cast (by omega : 0 < Y)
        have y1 : (1 : ℝ) ≤ Y := by exact_mod_cast (by omega : 1 ≤ Y)
        have lXY : log X ≤ log Y + 1.2 := by
          have h1 : (X : ℝ) ≤ 3 * Y := by
            have : (X : ℝ) ≤ 2 * Y + 1 := by exact_mod_cast hY3
            linarith
          have h2 := log_le_log (by exact_mod_cast (by omega : 0 < X)) h1
          rw [log_mul (by norm_num) y0.ne'] at h2
          have : log 3 ≤ 1.2 := by
            rw [log_le_iff_le_exp (by norm_num)]
            have := quadratic_le_exp_of_nonneg (show (0 : ℝ) ≤ 1.2 by norm_num)
            have e := exp_one_gt_d9
            have : exp 1.2 = exp 1 * exp 0.2 := by rw [← exp_add]; norm_num
            have := add_one_le_exp (0.2 : ℝ)
            nlinarith
          linarith
        have cube : (log X) ^ 3 ≤ 1.2 * (log Y) ^ 3 := by
          have h1 : log X ≤ 1.04 * log Y := by linarith
          calc _ ≤ (1.04 * log Y) ^ 3 := pow_le_pow_left₀ (by linarith) h1 3
            _ = 1.124864 * (log Y) ^ 3 := by ring
            _ ≤ _ := by have : 0 ≤ (log Y) ^ 3 := by have := lY.2; positivity
                        linarith
        have yX : 2 * (Y : ℝ) ≤ X := by exact_mod_cast hY2
        have l3 : 0 < (log Y) ^ 3 := by have := lY.2; positivity
        have e1 : (|C| * Y / (log Y) ^ 3) * (log Y) ^ 3 = |C| * Y := div_mul_cancel₀ _ l3.ne'
        have t : (E X : ℝ) * (log Y) ^ 3 ≤ K * Y + |C| * Y + Y := by
          have := mul_le_mul_of_nonneg_right (m.trans s) l3.le
          nlinarith
        have a0 := abs_nonneg C
        have K0 : 4 * |C| + 10 ≤ K := by
          have : 0 ≤ (log (2 * M + 1 : ℕ)) ^ 3 := by have := log_natCast_nonneg (2 * M + 1); positivity
          linarith
        calc (E X : ℝ) * (log X) ^ 3 ≤ E X * (1.2 * (log Y) ^ 3) := by gcongr
          _ = 1.2 * (E X * (log Y) ^ 3) := by ring
          _ ≤ 1.2 * (K * Y + |C| * Y + Y) := by gcongr
          _ ≤ 2 * K * Y := by nlinarith
          _ ≤ K * X := by nlinarith
  obtain ⟨T, hT⟩ := Filter.eventually_atTop.1 (tendsto_log_atTop.eventually_ge_atTop K)
  refine ⟨M + ⌈T⌉₊, fun X hX => ?_⟩
  have h1 := main X (by omega)
  have h2 : K ≤ log X := hT _ ((Nat.le_ceil T).trans (by exact_mod_cast (by omega : ⌈T⌉₊ ≤ X)))
  have l := (Mb X (by omega)).2
  have x0 : (0 : ℝ) ≤ X := Nat.cast_nonneg X
  rw [le_div_iff₀ (by positivity)]
  have : (E X : ℝ) * (log X) ^ 2 * log X ≤ X * log X := by
    calc _ = (E X : ℝ) * (log X) ^ 3 := by ring
      _ ≤ K * X := h1
      _ ≤ _ := by nlinarith
  exact le_of_mul_le_mul_right this (by linarith)

/-- **Theorem 1.2**, from Jia's theorem: for every `ε > 0` and all large `D` there is a `D`-regular
graph of diameter two with at least `D ^ 2 - D ^ (59 / 39 + ε)` vertices. -/
theorem diameter_two_of_jia (J : JiaTheorem) (ε : ℝ) (e0 : 0 < ε) :
    ∃ D₀ : ℕ, ∀ D ≥ D₀, ∃ n, HasRegular D n ∧ (D : ℝ) ^ 2 - (D : ℝ) ^ (59 / 39 + ε) ≤ n := by
  set δ := min ε (1 / 2) with hδ
  have d0 : 0 < δ := lt_min e0 (by norm_num)
  have d1 : δ ≤ 1 / 2 := min_le_right _ _
  obtain ⟨C, D₀, h⟩ := product_bound (1 / 20 + δ / 4) (by linarith) (by linarith)
    (almostAll_of_jia J _ (by linarith))
  have ex : 1 + 1 / (2 - (1 / 20 + δ / 4)) + δ / 2 ≤ 59 / 39 + ε := by
    have : 1 / (2 - (1 / 20 + δ / 4)) ≤ 20 / 39 + δ / 2 := by
      rw [div_le_iff₀ (by linarith)]; nlinarith
    have := min_le_left ε (1 / 2)
    linarith
  obtain ⟨T, hT⟩ := Filter.eventually_atTop.1
    ((tendsto_rpow_atTop (show 0 < δ / 2 by linarith)).eventually_ge_atTop C)
  refine ⟨D₀ + ⌈T⌉₊ + 1, fun D hD => ?_⟩
  obtain ⟨n, hn, b⟩ := h D (by omega)
  refine ⟨n, hn, le_trans ?_ b⟩
  have x1 : (1 : ℝ) ≤ D := by exact_mod_cast (by omega : 1 ≤ D)
  have c := hT D ((Nat.le_ceil T).trans (by exact_mod_cast (by omega : ⌈T⌉₊ ≤ D)))
  have : C * (D : ℝ) ^ (1 + 1 / (2 - (1 / 20 + δ / 4))) ≤ (D : ℝ) ^ (59 / 39 + ε) := by
    calc _ ≤ (D : ℝ) ^ (δ / 2) * (D : ℝ) ^ (1 + 1 / (2 - (1 / 20 + δ / 4))) := by gcongr
      _ = (D : ℝ) ^ (1 + 1 / (2 - (1 / 20 + δ / 4)) + δ / 2) := by
        rw [← rpow_add (by linarith), add_comm]
      _ ≤ _ := rpow_le_rpow_of_exponent_le x1 ex
  linarith

end Copies

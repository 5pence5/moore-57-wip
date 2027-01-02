import Mathlib
/-! Products `(q + 1) (r + 1)` with `q`, `r` prime just below a given number, from a theorem on primes
in almost all short intervals. -/
open Finset Real
open scoped Classical
namespace Copies

/-- `n` is exceptional if there is no prime `p` with `n < p ≤ n + n ^ β`. -/
def Exceptional (β : ℝ) (n : ℕ) : Prop := ¬ ∃ p : ℕ, p.Prime ∧ n < p ∧ (p : ℝ) ≤ n + (n : ℝ) ^ β

/-- The assumption: at most `X / (log X) ^ 2` of the numbers up to `X` are exceptional, for large `X`.
For every `β > 1/20` this follows from the theorem of Jia (1996), which is not proved here. -/
def AlmostAllPrimeGap (β : ℝ) : Prop :=
  ∃ X₀ : ℕ, ∀ X ≥ X₀, (((Icc 1 X).filter (Exceptional β)).card : ℝ) ≤ X / (log X) ^ 2

/-- Chebyshev: at least `Q / log (4 Q)` primes in `(Q, 4 Q]` for large `Q`. -/
theorem many_primes : ∃ Q₀ : ℕ, ∀ Q ≥ Q₀,
    (Q : ℝ) ≤ ((Ioc Q (4 * Q)).filter Nat.Prime).card * log (4 * Q) := by
  have l := (isLittleO_log_rpow_atTop (show (0 : ℝ) < 1 / 2 by norm_num)).bound
    (show (0 : ℝ) < 1 / 50 by norm_num)
  obtain ⟨R, hR⟩ := Filter.eventually_atTop.1 (l.and (Filter.eventually_ge_atTop 7))
  refine ⟨⌈R⌉₊ + 7, fun Q hQ => ?_⟩
  have hQ7 : 7 ≤ Q := by omega
  have hQr : (7 : ℝ) ≤ Q := by exact_mod_cast hQ7
  obtain ⟨h1, -⟩ := hR (4 * Q) (by
    have : (⌈R⌉₊ : ℝ) ≤ Q := by exact_mod_cast (by omega : ⌈R⌉₊ ≤ Q)
    have := Nat.le_ceil R
    linarith)
  have L0 : 0 ≤ log (4 * (Q : ℝ)) := log_nonneg (by linarith)
  rw [norm_of_nonneg L0, norm_of_nonneg (by positivity), ← sqrt_eq_rpow] at h1
  have psi : 4 * (Q : ℝ) * log 2 ≤ Chebyshev.psi (4 * Q : ℕ) := by
    rw [Chebyshev.psi_eq_log_lcmUpto]
    have h := Chebyshev.two_pow_le_lcmUpto (n := 4 * Q) (by omega)
    have h' : ((2 : ℝ) ^ (4 * Q)) ≤ (Nat.lcmUpto (4 * Q) : ℝ) := by exact_mod_cast h
    have := log_le_log (by positivity) h'
    rw [log_pow] at this
    push_cast at this; linarith
  have d := Chebyshev.abs_psi_sub_theta_le_sqrt_mul_log (x := ((4 * Q : ℕ) : ℝ)) (by push_cast; linarith)
  have d2 := (abs_le.1 d).2
  have up := Chebyshev.theta_le_log4_mul_x (x := (Q : ℝ)) (by linarith)
  have split : Chebyshev.theta ((4 * Q : ℕ) : ℝ) =
      Chebyshev.theta (Q : ℝ) + ∑ p ∈ (Ioc Q (4 * Q)).filter Nat.Prime, log p := by
    unfold Chebyshev.theta
    rw [Nat.floor_natCast, Nat.floor_natCast, ← sum_union]
    · congr 1; ext p; simp only [mem_union, mem_filter, mem_Ioc]; constructor
      · rintro ⟨⟨a, b⟩, c⟩
        by_cases h : p ≤ Q
        · exact Or.inl ⟨⟨a, h⟩, c⟩
        · exact Or.inr ⟨⟨by omega, b⟩, c⟩
      · rintro (⟨⟨a, b⟩, c⟩ | ⟨⟨a, b⟩, c⟩)
        · exact ⟨⟨a, by omega⟩, c⟩
        · exact ⟨⟨by omega, b⟩, c⟩
    · rw [Finset.disjoint_left]; intro p; simp only [mem_filter, mem_Ioc]; omega
  have sumle : ∑ p ∈ (Ioc Q (4 * Q)).filter Nat.Prime, log (p : ℝ) ≤
      ((Ioc Q (4 * Q)).filter Nat.Prime).card * log (4 * Q) := by
    rw [← nsmul_eq_mul]
    apply sum_le_card_nsmul
    intro p hp
    simp only [mem_filter, mem_Ioc] at hp
    apply log_le_log
    · exact_mod_cast hp.2.pos
    · exact_mod_cast hp.1.2
  have l4 : log (4 : ℝ) = 2 * log 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, log_pow]; norm_num
  have l2 := log_two_gt_d9
  have sm : √(4 * (Q : ℝ)) * log (4 * Q) ≤ 1 / 50 * (4 * Q) := by
    calc _ ≤ √(4 * (Q : ℝ)) * (1 / 50 * √(4 * (Q : ℝ))) := mul_le_mul_of_nonneg_left h1 (sqrt_nonneg _)
      _ = 1 / 50 * (√(4 * (Q : ℝ)) * √(4 * (Q : ℝ))) := by ring
      _ = _ := by rw [mul_self_sqrt (by positivity)]
  push_cast at d2 psi split
  rw [l4] at up
  nlinarith

set_option maxHeartbeats 2000000 in
theorem semiprime_below (β : ℝ) (h0 : 0 < β) (h1 : β < 1) (H : AlmostAllPrimeGap β) :
    ∃ D₀ : ℕ, ∀ D ≥ D₀, ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ (q + 1) * (r + 1) ≤ D ∧
      (D : ℝ) ≤ (q + 1) * (r + 1) + 63 * (D : ℝ) ^ (1 / (2 - β)) ∧
      (q : ℝ) ≤ 8 * (D : ℝ) ^ (1 / (2 - β)) ∧ (r : ℝ) ≤ 2 * (D : ℝ) ^ (1 / (2 - β)) := by
  obtain ⟨X₀, hX⟩ := H
  obtain ⟨Q₀, hQ₀⟩ := many_primes
  set κ := 1 / (2 - β) with hκ
  have k0 : κ * (2 - β) = 1 := by rw [hκ]; field_simp; exact div_self (by linarith)
  have k1 : 1 / 2 ≤ κ := by rw [hκ]; apply one_div_le_one_div_of_le <;> linarith
  have k2 : κ < 1 := by rw [hκ, div_lt_one] <;> linarith
  have t1 := (tendsto_rpow_atTop (show 0 < 1 - κ by linarith)).eventually_ge_atTop (2 * (Q₀ : ℝ) + 100)
  have t2 := (tendsto_rpow_atTop (show 0 < κ by linarith)).eventually_ge_atTop ((X₀ : ℝ) + 100)
  have t3 := tendsto_log_atTop.eventually_ge_atTop 6000
  obtain ⟨R, hR⟩ := Filter.eventually_atTop.1 ((t1.and t2).and (t3.and (Filter.eventually_ge_atTop 2)))
  refine ⟨⌈R⌉₊, fun D hD => ?_⟩
  obtain ⟨⟨hu, hw⟩, hl, hx2⟩ := hR D ((Nat.le_ceil R).trans (by exact_mod_cast hD))
  set x : ℝ := (D : ℝ) with hx
  have x0 : 0 < x := by linarith
  set u := x ^ (1 - κ) with hudef
  set w := x ^ κ with hwdef
  set v := x ^ (κ * β) with hvdef
  have uw : u * w = x := by rw [hudef, hwdef, ← rpow_add x0]; simp
  have uv : u * v = w := by
    rw [hudef, hvdef, hwdef, ← rpow_add x0]; congr 1; linarith
  have v1 : 1 ≤ v := one_le_rpow (by linarith) (by positivity)
  have Q0 : (0 : ℝ) ≤ Q₀ := Nat.cast_nonneg _
  have X0 : (0 : ℝ) ≤ X₀ := Nat.cast_nonneg _
  have uw' : u ≤ w := by rw [← uv]; nlinarith
  -- parameters
  set N := ⌈w⌉₊ with hN
  have N1 : w ≤ N := Nat.le_ceil _
  have N2 : (N : ℝ) ≤ 2 * w := by have := Nat.ceil_lt_add_one (show 0 ≤ w by linarith); linarith
  have N0 : (0 : ℝ) < N := by linarith
  set Q := ⌈x / N⌉₊ with hQ
  have Q1 : x / N ≤ Q := Nat.le_ceil _
  have Qlow : u / 2 ≤ Q := by
    refine le_trans ?_ Q1
    rw [le_div_iff₀ N0, ← uw]
    nlinarith
  have Q2 : (Q : ℝ) ≤ 2 * u := by
    have h2 := Nat.ceil_lt_add_one (show 0 ≤ x / N by positivity)
    have h3 : x / N ≤ u := by
      rw [div_le_iff₀ N0, ← uw]; exact mul_le_mul_of_nonneg_left N1 (by linarith)
    linarith
  set h := ⌈(N : ℝ) ^ β⌉₊ with hh
  have hN1 : (N : ℝ) ^ β ≤ h := Nat.le_ceil _
  have vdef : w ^ β = v := by rw [hwdef, hvdef, rpow_mul x0.le]
  have hv : v ≤ h := by
    refine le_trans ?_ hN1
    rw [← vdef]; exact rpow_le_rpow (by linarith) N1 h0.le
  have hv3 : (h : ℝ) ≤ 3 * v := by
    have h2 := Nat.ceil_lt_add_one (show 0 ≤ (N : ℝ) ^ β by positivity)
    have h3 : (N : ℝ) ^ β ≤ 2 * v := by
      calc (N : ℝ) ^ β ≤ (2 * w) ^ β := rpow_le_rpow N0.le N2 h0.le
        _ = 2 ^ β * v := by rw [mul_rpow (by norm_num) (by linarith), vdef]
        _ ≤ 2 * v := by
          apply mul_le_mul_of_nonneg_right _ (by linarith)
          calc (2 : ℝ) ^ β ≤ 2 ^ (1 : ℝ) := rpow_le_rpow_of_exponent_le (by norm_num) h1.le
            _ = 2 := rpow_one 2
    linarith
  let P := (Ioc Q (4 * Q)).filter Nat.Prime
  let a : ℕ → ℕ := fun q => D / (q + 1)
  have inP : ∀ q ∈ P, q.Prime ∧ (Q : ℝ) < q ∧ (q : ℝ) ≤ 4 * Q := by
    intro q hq
    simp only [P, mem_filter, mem_Ioc] at hq
    exact ⟨hq.2, by exact_mod_cast hq.1.1, by exact_mod_cast hq.1.2⟩
  have aup : ∀ q ∈ P, a q ≤ N := by
    intro q hq
    obtain ⟨-, g1, -⟩ := inP q hq
    have : (a q : ℝ) ≤ x / ((q + 1 : ℕ) : ℝ) := Nat.cast_div_le
    have h2 : x / ((q + 1 : ℕ) : ℝ) ≤ N := by
      rw [div_le_iff₀ (by positivity)]
      rw [div_le_iff₀ N0] at Q1
      push_cast
      nlinarith
    exact_mod_cast this.trans h2
  have alow : ∀ q ∈ P, 2 * h + 2 ≤ a q := by
    intro q hq
    obtain ⟨-, -, g2⟩ := inP q hq
    rw [Nat.le_div_iff_mul_le (by omega)]
    have : ((2 * h + 2 : ℕ) : ℝ) * ((q + 1 : ℕ) : ℝ) ≤ x := by
      push_cast
      calc (2 * (h : ℝ) + 2) * (q + 1) ≤ (8 * v) * (9 * u) :=
            mul_le_mul (by linarith) (by linarith) (by positivity) (by linarith)
        _ = 72 * w := by rw [← uv]; ring
        _ ≤ u * w := mul_le_mul_of_nonneg_right (by linarith) (by linarith)
        _ = x := uw
    rw [hx] at this
    exact_mod_cast this
  -- some `q` and some start of an interval are not exceptional
  have good : ∃ q ∈ P, ∃ i ≤ h, ¬ Exceptional β (a q - 1 - 2 * h + i) := by
    by_contra hc
    push Not at hc
    let E := (Icc 1 N).filter (Exceptional β)
    have maps : ∀ z ∈ P ×ˢ range (h + 1), a z.1 - 1 - 2 * h + z.2 ∈ E := by
      rintro ⟨q, i⟩ hz
      rw [mem_product, mem_range] at hz
      simp only [E, mem_filter, mem_Icc]
      have := aup q hz.1; have := alow q hz.1
      exact ⟨by omega, hc q hz.1 i (by simp at hz; omega)⟩
    have fib : ∀ n ∈ E, ((P ×ˢ range (h + 1)).filter fun z => a z.1 - 1 - 2 * h + z.2 = n).card ≤ 324 := by
      intro n _
      set S := (P ×ˢ range (h + 1)).filter fun z => a z.1 - 1 - 2 * h + z.2 = n with hS
      have inj : Set.InjOn Prod.fst (S : Set (ℕ × ℕ)) := by
        rintro ⟨q, i⟩ h2 ⟨q', i'⟩ h3 (rfl : q = q')
        simp only [hS, coe_filter, Set.mem_ofPred_eq] at h2 h3
        have : i = i' := by omega
        rw [this]
      rw [← card_image_of_injOn inj]
      rcases (S.image Prod.fst).eq_empty_or_nonempty with e | ne
      · rw [e]; simp
      set q₁ := (S.image Prod.fst).min' ne
      have sub : S.image Prod.fst ⊆ Ico q₁ (q₁ + 324) := by
        intro q hq
        have hle := min'_le _ _ hq
        have hm := min'_mem _ ne
        rw [mem_Ico]; refine ⟨hle, ?_⟩
        rw [mem_image] at hq hm
        obtain ⟨⟨q2, i⟩, h2, e2⟩ := hq
        obtain ⟨⟨q3, i'⟩, h3, e3⟩ := hm
        have e2 : q2 = q := e2
        have e3 : q3 = q₁ := e3
        rw [e2] at h2
        rw [e3] at h3
        simp only [hS, mem_filter, mem_product, mem_range] at h2 h3
        have b1 := alow q h2.1.1; have b2 := alow q₁ h3.1.1
        have b3 : a q₁ ≤ a q + h := by omega
        obtain ⟨-, -, g2⟩ := inP q h2.1.1
        obtain ⟨-, -, g3⟩ := inP q₁ h3.1.1
        have c1 : D < (a q₁ + 1) * (q₁ + 1) := by
          have := Nat.lt_div_mul_add (a := D) (b := q₁ + 1) (by omega)
          have e : a q₁ = D / (q₁ + 1) := rfl
          rw [e]; linarith
        have c2 : a q * (q + 1) ≤ D := Nat.div_mul_le_self _ _
        have c1' : x < (a q₁ + 1) * (q₁ + 1) := by rw [hx]; exact_mod_cast c1
        have c2' : (a q : ℝ) * (q + 1) ≤ x := by rw [hx]; exact_mod_cast c2
        have b3' : (a q₁ : ℝ) ≤ a q + h := by exact_mod_cast b3
        have hle' : (q₁ : ℝ) ≤ q := by exact_mod_cast hle
        by_contra hlt
        have hlt' : (q₁ : ℝ) + 324 ≤ q := by exact_mod_cast (not_lt.1 hlt)
        have q0 : (0 : ℝ) ≤ q₁ := Nat.cast_nonneg _
        -- x (q - q₁) < (h + 1) (q + 1) (q₁ + 1)
        have d1 : x * (q + 1) < (a q + h + 1) * (q₁ + 1) * (q + 1) := by
          apply mul_lt_mul_of_pos_right _ (by linarith)
          refine c1'.trans_le (mul_le_mul_of_nonneg_right (by linarith) (by linarith))
        have d2 : (a q : ℝ) * (q + 1) * (q₁ + 1) ≤ x * (q₁ + 1) := mul_le_mul_of_nonneg_right c2' (by linarith)
        have d3 : x * (q - q₁) < (h + 1) * ((q₁ + 1) * (q + 1)) := by nlinarith
        have d4 : ((h : ℝ) + 1) * ((q₁ + 1) * (q + 1)) ≤ (4 * v) * ((9 * u) * (9 * u)) := by
          apply mul_le_mul (by linarith) _ (by positivity) (by linarith)
          exact mul_le_mul (by linarith) (by linarith) (by linarith) (by linarith)
        have d5 : (4 * v) * ((9 * u) * (9 * u)) = 324 * x := by rw [← uw, ← uv]; ring
        have d6 : x * 324 ≤ x * (q - q₁) := mul_le_mul_of_nonneg_left (by linarith) x0.le
        linarith
      exact (card_le_card sub).trans (by simp)
    have cnt := card_le_mul_card_image_of_maps_to maps 324 fib
    rw [card_product, card_range] at cnt
    have cntR : (P.card : ℝ) * (h + 1) ≤ 324 * E.card := by exact_mod_cast cnt
    have E1 : (E.card : ℝ) ≤ N / (log N) ^ 2 := hX N (by
      have : (X₀ : ℝ) ≤ N := by linarith
      exact_mod_cast this)
    have P1 : (Q : ℝ) ≤ P.card * log (4 * Q) := hQ₀ Q (by
      have : (Q₀ : ℝ) ≤ Q := by linarith
      exact_mod_cast this)
    have L1 : log (4 * (Q : ℝ)) ≤ log x := by
      apply log_le_log (by linarith)
      rw [← uw]; nlinarith
    have L2 : log x / 2 ≤ log N := by
      have h3 : log w ≤ log N := log_le_log (by linarith) N1
      rw [hwdef, log_rpow x0] at h3
      nlinarith
    have P2 : (Q : ℝ) ≤ P.card * log x := P1.trans (mul_le_mul_of_nonneg_left L1 (Nat.cast_nonneg _))
    have E2 : (E.card : ℝ) * (log x) ^ 2 ≤ 8 * w := by
      have h4 : (0 : ℝ) < (log N) ^ 2 := by apply pow_pos; linarith
      rw [le_div_iff₀ h4] at E1
      have h5 : (log x) ^ 2 ≤ 4 * (log N) ^ 2 := by nlinarith
      have := mul_le_mul_of_nonneg_left h5 (Nat.cast_nonneg E.card)
      linarith
    have f1 : (Q : ℝ) * (h + 1) * log x ≤ 324 * (8 * w) := by
      calc (Q : ℝ) * (h + 1) * log x ≤ (P.card * log x) * (h + 1) * log x := by gcongr
        _ = (P.card * (h + 1)) * (log x) ^ 2 := by ring
        _ ≤ (324 * E.card) * (log x) ^ 2 := by gcongr
        _ = 324 * (E.card * (log x) ^ 2) := by ring
        _ ≤ _ := by gcongr
    have f2 : w / 2 ≤ Q * (h + 1) := by
      rw [← uv]
      calc u * v / 2 = (u / 2) * v := by ring
        _ ≤ _ := mul_le_mul Qlow (by linarith) (by linarith) (by linarith)
    have f3 : w / 2 * 6000 ≤ Q * (h + 1) * log x := mul_le_mul f2 hl (by norm_num) (by positivity)
    linarith
  obtain ⟨q, hq, i, hi, hg⟩ := good
  unfold Exceptional at hg
  rw [not_not] at hg
  obtain ⟨r, rp, r1, r2⟩ := hg
  have au := aup q hq
  have al := alow q hq
  obtain ⟨qp, g1, g2⟩ := inP q hq
  set n := a q - 1 - 2 * h + i with hn
  have nN : (n : ℝ) ≤ N := by exact_mod_cast (by omega : n ≤ N)
  have r3 : (r : ℝ) ≤ ((n + h : ℕ) : ℝ) := by
    push_cast
    have : (n : ℝ) ^ β ≤ (N : ℝ) ^ β := rpow_le_rpow (Nat.cast_nonneg _) nN h0.le
    linarith
  have r4 : r ≤ n + h := by exact_mod_cast r3
  have r5 : r + 1 ≤ a q := by omega
  have r6 : a q ≤ r + 1 + 2 * h := by omega
  have e1 : a q * (q + 1) ≤ D := Nat.div_mul_le_self _ _
  have e2 : D < (a q + 1) * (q + 1) := by
    have := Nat.lt_div_mul_add (a := D) (b := q + 1) (by omega)
    have e : a q = D / (q + 1) := rfl
    rw [e]; linarith
  refine ⟨q, r, qp, rp, ?_, ?_, ?_, ?_⟩
  · calc (q + 1) * (r + 1) ≤ (q + 1) * a q := Nat.mul_le_mul_left _ r5
      _ ≤ D := by rw [mul_comm]; exact e1
  · have e2' : x < (a q + 1) * (q + 1) := by rw [hx]; exact_mod_cast e2
    have r6' : (a q : ℝ) ≤ r + 1 + 2 * h := by exact_mod_cast r6
    have e3 : ((a q : ℝ) + 1) * (q + 1) ≤ (r + 1 + 2 * h + 1) * (q + 1) :=
      mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    have e4 : (2 * (h : ℝ) + 1) * (q + 1) ≤ (7 * v) * (9 * u) :=
      mul_le_mul (by linarith) (by linarith) (by positivity) (by linarith)
    have e5 : (7 * v) * (9 * u) = 63 * w := by rw [← uv]; ring
    nlinarith
  · linarith
  · have : (r : ℝ) + 1 ≤ a q := by exact_mod_cast r5
    have : (a q : ℝ) ≤ N := by exact_mod_cast au
    linarith

end Copies

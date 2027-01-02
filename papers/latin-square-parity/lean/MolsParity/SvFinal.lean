/-
**The sieve with a power-length interval**, proved: among any `K ^ 361` consecutive integers one
avoids two given classes modulo every prime `p < K` (one class modulo 2), for every `K ≥ 2 ^ 512`.
-/
import MolsParity.SvMain
import MolsParity.SvPrimes
import MolsParity.SvNum
import MolsParity.Growing

open Finset

namespace MolsParity.Sv

theorem exp24 : Real.exp 24 ≤ 3 ^ 24 := by
  have h : Real.exp 24 = Real.exp 1 ^ 24 := by rw [← Real.exp_natCast_mul]; norm_num
  rw [h]
  exact pow_le_pow_left₀ (Real.exp_pos 1).le (Real.exp_one_lt_d9.le.trans (by norm_num)) 24

set_option linter.constructorNameAsVariable false in
theorem sieve_pow (K : ℕ) (hK : 2 ^ 512 ≤ K) : Sieve K (K ^ 361) := by
  intro x c d hcd
  classical
  let Ω : ∀ p, Finset (ZMod p) := fun p => {c p, d p}
  have hΩ : ∀ p, (Ω p).card ≤ 2 := fun p => card_le_two
  have hΩ2 : (Ω 2).card ≤ 1 := by simp [Ω, hcd]
  set P := (range K).filter Nat.Prime with hP
  set J := rg K with hJ
  set T := range (J + 1) with hT
  set R : ℕ → Finset ℕ := fun j => P.filter (fun p => rg p = j) with hRdef
  set r : ℕ → ℕ := fun j => 21 + (J - j) with hr
  have hRj : ∀ j, ∀ p ∈ R j, p.Prime ∧ rg p = j := by
    intro j p hp
    simp only [hRdef, hP, mem_filter] at hp
    exact ⟨hp.1.2, hp.2⟩
  have hR : ∀ j ∈ T, ∀ p ∈ R j, p.Prime := fun j _ p hp => (hRj j p hp).1
  have hd : (T : Set ℕ).PairwiseDisjoint R := by
    intro i _ j _ hij
    simp only [Function.onFun]
    rw [disjoint_left]
    intro p hi hj
    exact hij ((hRj i p hi).2.symm.trans (hRj j p hj).2)
  have key := survivors hΩ T R r hR hd x (K ^ 361)
  -- the densities
  have g0 : ∀ p, 0 ≤ gg Ω p := fun p => by unfold gg; positivity
  have g1 : ∀ p, p.Prime → gg Ω p ≤ 2 / p := by
    intro p hp
    unfold gg
    exact div_le_div_of_nonneg_right (by exact_mod_cast hΩ p) (Nat.cast_nonneg _)
  have g2 : ∀ p, p.Prime → gg Ω p ≤ 2 / 3 := by
    intro p hp
    rcases hp.eq_two_or_odd' with h | h
    · subst h; unfold gg
      have : ((Ω 2).card : ℝ) ≤ 1 := by exact_mod_cast hΩ2
      push_cast; linarith
    · have h3 : (3 : ℝ) ≤ p := by
        have := hp.two_le
        have : p ≠ 2 := by rintro rfl; norm_num at h
        exact_mod_cast (show 3 ≤ p by omega)
      refine (g1 p hp).trans ?_
      exact div_le_div_of_nonneg_left (by norm_num) (by norm_num) h3
  have G8 : ∀ j, ∑ p ∈ R j, gg Ω p ≤ 8 := fun j =>
    (sum_le_sum fun p hp => g1 p (hRj j p hp).1).trans (sum_rg (hRj j))
  have hV : ∀ j, 1 / 3 ^ 24 ≤ V Ω (R j) := by
    intro j
    have h := prod_one_sub (R j) (gg Ω) (fun p _ => g0 p) (fun p hp => g2 p (hRj j p hp).1)
    have hpos : 0 ≤ V Ω (R j) := prod_nonneg fun p hp => by linarith [g2 p (hRj j p hp).1]
    have h2 : Real.exp (3 * ∑ p ∈ R j, gg Ω p) ≤ 3 ^ 24 :=
      (Real.exp_le_exp.2 (by linarith [G8 j])).trans exp24
    rw [div_le_iff₀ (by norm_num)]
    calc (1 : ℝ) ≤ V Ω (R j) * Real.exp (3 * ∑ p ∈ R j, gg Ω p) := h
      _ ≤ V Ω (R j) * 3 ^ 24 := mul_le_mul_of_nonneg_left h2 hpos
  have hν0 : ∀ j, 0 ≤ esymm (R j) (gg Ω) (2 * r j + 1) := fun j =>
    sum_nonneg fun S _ => prod_nonneg fun p _ => g0 p
  have hν : ∀ j, esymm (R j) (gg Ω) (2 * r j + 1) ≤
      (8 : ℝ) ^ (2 * r j + 1) / (2 * r j + 1).factorial := by
    intro j
    have h := esymm_le (R j) (gg Ω) (fun p _ => g0 p) (2 * r j + 1)
    rw [le_div_iff₀ (by positivity)]
    exact h.trans (pow_le_pow_left₀ (sum_nonneg fun p _ => g0 p) (G8 j) _)
  have hu : ∀ j, V Ω (R j) ≤ uμ Ω (R j) (r j) := fun j => (model (R j) (fun p hp => (hRj j p hp).1) (r j)).1
  have hu1 : ∀ j, 1 / 3 ^ 24 ≤ uμ Ω (R j) (r j) := fun j => (hV j).trans (hu j)
  have hu0 : ∀ j, 0 ≤ uμ Ω (R j) (r j) := fun j => le_trans (by positivity) (hu1 j)
  set u := fun j => uμ Ω (R j) (r j) with hudef
  set ν := fun j => esymm (R j) (gg Ω) (2 * r j + 1) with hνdef
  -- the main term
  have hsel : ∀ j ∈ T, ∏ i ∈ T, (if i = j then ν i else u i) ≤ 3 ^ 24 * ν j * ∏ i ∈ T, u i := by
    intro j hj
    rw [← mul_prod_erase T _ hj, ← mul_prod_erase T u hj, if_pos rfl]
    have e : ∏ i ∈ T.erase j, (if i = j then ν i else u i) = ∏ i ∈ T.erase j, u i :=
      prod_congr rfl fun i hi => if_neg (ne_of_mem_erase hi)
    rw [e]
    have h0 : 0 ≤ ∏ i ∈ T.erase j, u i := prod_nonneg fun i _ => hu0 i
    have h1 : 1 ≤ 3 ^ 24 * u j := by
      have := hu1 j; rw [div_le_iff₀ (by norm_num)] at this; linarith
    have := hν0 j
    calc ν j * ∏ i ∈ T.erase j, u i = ν j * (∏ i ∈ T.erase j, u i) * 1 := by ring
      _ ≤ ν j * (∏ i ∈ T.erase j, u i) * (3 ^ 24 * u j) :=
          mul_le_mul_of_nonneg_left h1 (mul_nonneg this h0)
      _ = _ := by ring
  have hνsum : ∑ j ∈ T, ν j ≤ 2 * ((8 : ℝ) ^ 43 / ((43 : ℕ).factorial : ℝ)) :=
    (sum_le_sum fun j _ => hν j).trans (geo_sum J)
  have hprod : 0 ≤ ∏ i ∈ T, u i := prod_nonneg fun i _ => hu0 i
  have hA : (1 / 2) * ∏ i ∈ T, u i ≤
      ∏ i ∈ T, u i - ∑ j ∈ T, ∏ i ∈ T, (if i = j then ν i else u i) := by
    have h1 := sum_le_sum hsel
    rw [← sum_mul, ← mul_sum] at h1
    have h2 : (3 : ℝ) ^ 24 * ∑ j ∈ T, ν j ≤ 1 / 2 := by
      have hc := small_const
      have hf : (0 : ℝ) < (43 : ℕ).factorial := by positivity
      calc (3 : ℝ) ^ 24 * ∑ j ∈ T, ν j ≤ 3 ^ 24 * (2 * ((8 : ℝ) ^ 43 / ((43 : ℕ).factorial : ℝ))) :=
            mul_le_mul_of_nonneg_left hνsum (by positivity)
        _ ≤ 1 / 2 := by rw [mul_div_assoc', mul_div_assoc', div_le_iff₀ hf]; linarith
    nlinarith [mul_le_mul_of_nonneg_right h2 hprod]
  have hU : ((1 : ℝ) / 3 ^ 24) ^ (J + 1) ≤ ∏ i ∈ T, u i := by
    calc ((1 : ℝ) / 3 ^ 24) ^ (J + 1) = ∏ i ∈ T, ((1 : ℝ) / 3 ^ 24) := by rw [prod_const, card_range]
      _ ≤ _ := prod_le_prod₀ (fun i _ => by positivity) (fun i _ => hu1 i)
  -- the weights
  have hJ9 : 9 ≤ J := by
    have h1 : Nat.log 2 (2 ^ 512) ≤ Nat.log 2 K := Nat.log_mono_right hK
    rw [Nat.log_pow (by norm_num)] at h1
    have h2 : Nat.log 2 512 ≤ Nat.log 2 (Nat.log 2 K) := Nat.log_mono_right h1
    rw [show (512 : ℕ) = 2 ^ 9 by norm_num, Nat.log_pow (by norm_num)] at h2
    exact h2
  have hK0 : K ≠ 0 := by have : 0 < 2 ^ 512 := by positivity
                         omega
  have hlogK : Nat.log 2 K ≠ 0 := by
    have : Nat.log 2 (2 ^ 512) ≤ Nat.log 2 K := Nat.log_mono_right hK
    rw [Nat.log_pow (by norm_num)] at this; omega
  have h2J : 2 ^ J ≤ Nat.log 2 K := Nat.pow_log_le_self 2 hlogK
  have h2K : 2 ^ Nat.log 2 K ≤ K := Nat.pow_log_le_self 2 hK0
  have hWn : ∏ j ∈ T, (2 * (R j).card + 1) ^ (2 * r j + 1) ≤ K ^ 360 := by
    have h1 : ∀ j ∈ T, (2 * (R j).card + 1) ^ (2 * r j + 1) ≤ 2 ^ (2 ^ (j + 2) * (2 * r j + 1)) := by
      intro j _
      rw [pow_mul]
      apply Nat.pow_le_pow_left
      have hc := card_rg (hRj j)
      have ha : 4 ≤ 2 ^ (2 ^ (j + 1)) := by
        calc 4 = 2 ^ 2 := by norm_num
          _ ≤ 2 ^ (2 ^ (j + 1)) := Nat.pow_le_pow_right (by norm_num)
              (by calc 2 = 2 ^ 1 := by norm_num
                    _ ≤ 2 ^ (j + 1) := Nat.pow_le_pow_right (by norm_num) (by omega))
      have e : 2 ^ (2 ^ (j + 2)) = 2 ^ (2 ^ (j + 1)) * 2 ^ (2 ^ (j + 1)) := by
        rw [← pow_add]; congr 1; rw [pow_succ]; ring
      rw [e]; nlinarith
    have h2 : ∑ j ∈ T, 2 ^ (j + 2) * (2 * r j + 1) ≤ 360 * 2 ^ J := by
      have w := wt_sum 43 J
      have e : ∑ j ∈ T, 2 ^ (j + 2) * (2 * r j + 1) = 4 * ∑ j ∈ range (J + 1), 2 ^ j * (43 + 2 * (J - j)) := by
        rw [mul_sum]; refine sum_congr rfl fun j _ => ?_
        simp only [hr]; rw [pow_add]; ring
      rw [e]
      have : 2 ^ (J + 1) * (43 + 2) = 90 * 2 ^ J := by rw [pow_succ]; ring
      omega
    calc ∏ j ∈ T, (2 * (R j).card + 1) ^ (2 * r j + 1) ≤ ∏ j ∈ T, 2 ^ (2 ^ (j + 2) * (2 * r j + 1)) :=
          prod_le_prod' h1
      _ = 2 ^ (∑ j ∈ T, 2 ^ (j + 2) * (2 * r j + 1)) := prod_pow_eq_pow_sum _ _ _
      _ ≤ 2 ^ (360 * Nat.log 2 K) := Nat.pow_le_pow_right (by norm_num) (h2.trans (by omega))
      _ = (2 ^ Nat.log 2 K) ^ 360 := by rw [← pow_mul, mul_comm]
      _ ≤ K ^ 360 := Nat.pow_le_pow_left h2K 360
  have hW : ∏ j ∈ T, ((2 * (R j).card + 1 : ℝ) ^ (2 * r j + 1)) ≤ (K : ℝ) ^ 360 := by
    exact_mod_cast hWn
  -- the final inequality
  have hbig := big J hJ9
  have hbigK : 2 * (J + 2) * 3 ^ (24 * (J + 1)) < K :=
    lt_of_lt_of_le hbig ((Nat.pow_le_pow_right (by norm_num) h2J).trans h2K)
  have hbigR : (2 * (J + 2) * 3 ^ (24 * (J + 1)) : ℝ) < K := by exact_mod_cast hbigK
  have hTc : (T.card : ℝ) + 1 = J + 2 := by rw [hT, card_range]; push_cast; ring
  have hpos : 0 < ∑ n ∈ Ico x (x + K ^ 361), ∏ j ∈ T, f Ω (R j) n := by
    refine lt_of_lt_of_le ?_ key
    rw [hTc]
    have hK' : (0 : ℝ) < K := by exact_mod_cast Nat.pos_of_ne_zero hK0
    have hq : ((1 : ℝ) / 3 ^ 24) ^ (J + 1) = 1 / 3 ^ (24 * (J + 1)) := by
      rw [one_div_pow, ← pow_mul]
    have hβ : (1 / 2) * (1 / (3 : ℝ) ^ (24 * (J + 1))) ≤
        ∏ j ∈ T, u j - ∑ j ∈ T, ∏ i ∈ T, (if i = j then ν i else u i) := by
      rw [← hq]; exact (mul_le_mul_of_nonneg_left hU (by norm_num)).trans hA
    have hlt : ((J : ℝ) + 2) < K * ((1 / 2) * (1 / (3 : ℝ) ^ (24 * (J + 1)))) := by
      have h3 : (0 : ℝ) < 3 ^ (24 * (J + 1)) := by positivity
      have e : (K : ℝ) * ((1 / 2) * (1 / (3 : ℝ) ^ (24 * (J + 1)))) = K / (2 * 3 ^ (24 * (J + 1))) := by
        field_simp
      rw [e, lt_div_iff₀ (by positivity)]; linarith
    have e361 : ((K ^ 361 : ℕ) : ℝ) = (K : ℝ) * (K : ℝ) ^ 360 := by push_cast; ring
    rw [e361]
    have hE0 : (0 : ℝ) < (K : ℝ) ^ 360 := by positivity
    generalize (K : ℝ) ^ 360 = E at hW hE0 ⊢
    generalize ∏ j ∈ T, u j - ∑ j ∈ T, ∏ i ∈ T, (if i = j then ν i else u i) = A at hβ ⊢
    generalize ∏ j ∈ T, ((2 * (R j).card + 1 : ℝ) ^ (2 * r j + 1)) = W at hW ⊢
    generalize (1 / 2) * (1 / (3 : ℝ) ^ (24 * (J + 1))) = β at hβ hlt
    have hJ0 : (0 : ℝ) ≤ (J : ℝ) + 2 := by positivity
    have s1 : ((J : ℝ) + 2) * W ≤ ((J : ℝ) + 2) * E := mul_le_mul_of_nonneg_left hW hJ0
    have s2 : ((J : ℝ) + 2) * E < (K * β) * E := mul_lt_mul_of_pos_right hlt hE0
    have s3 : (K * β) * E ≤ (K * A) * E := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hβ hK'.le) hE0.le
    have s4 : (K : ℝ) * E * A = (K * A) * E := by ring
    rw [s4]; linarith
  -- a survivor
  obtain ⟨n, hn, hpn⟩ : ∃ n ∈ Ico x (x + K ^ 361), 0 < ∏ j ∈ T, f Ω (R j) n := by
    by_contra h
    apply (not_le.2 hpos)
    apply sum_nonpos
    intro n hn
    exact not_lt.1 fun h' => h ⟨n, hn, h'⟩
  refine ⟨n, (mem_Ico.1 hn).1, (mem_Ico.1 hn).2, fun p hp hpK => ?_⟩
  have hj : rg p ∈ T := by
    rw [hT, mem_range]; exact Nat.lt_succ_of_le (rg_le hpK.le)
  have hpR : p ∈ R (rg p) := by
    simp only [hRdef, hP, mem_filter, mem_range, and_true]; exact ⟨hpK, hp⟩
  have hne : f Ω (R (rg p)) n ≠ 0 := (prod_ne_zero_iff.1 hpn.ne') _ hj
  unfold f at hne
  split_ifs at hne with hc
  · have := hc p hpR
    simp only [Ω, mem_insert, mem_singleton, not_or] at this
    exact this
  · exact (hne rfl).elim

end MolsParity.Sv

namespace MolsParity

/-- **Every parity vector at every large order, with no hypothesis**: for `k + 2 ≥ 2 ^ 512`,
every parity vector of `k` mutually orthogonal Latin squares occurs at every order
`N ≥ 32 (k + 2) ^ 1085`. -/
theorem parity_pow {k N : ℕ} (hk : 2 ≤ k) (hk₀ : 2 ^ 512 ≤ k + 2)
    (hN : 32 * ((k : ℝ) + 2) ^ (1085 : ℝ) ≤ N) (v : Pairs k → ZMod 2) :
    ∃ A : OA k N, A.parityVector = v := by
  refine parity_of_sieve_rpow (β := 361) (by norm_num) (K₀ := 2 ^ 512) (fun K hK => ⟨K ^ 361, ?_, Sv.sieve_pow K hK⟩)
    hk hk₀ (by rw [show (3 : ℝ) * 361 + 2 = 1085 by norm_num]; exact hN) v
  rw [show ((361 : ℝ)) = ((361 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, Nat.cast_pow]

end MolsParity

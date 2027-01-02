/-
Primes in ranges `log₂ log₂ p = j`: their reciprocal sum is at most 8.
-/
import Mathlib

open Finset

namespace MolsParity.Sv

/-- The primes `p` with `log₂ p = i` number at most `2^(i+2) / i`. -/
theorem card_block (i : ℕ) :
    i * ((range (2 ^ (i + 1))).filter (fun p => p.Prime ∧ Nat.log 2 p = i)).card ≤ 2 ^ (i + 2) := by
  set C := (range (2 ^ (i + 1))).filter (fun p => p.Prime ∧ Nat.log 2 p = i)
  have h1 : (2 ^ i) ^ C.card ≤ ∏ p ∈ C, p := by
    apply pow_card_le_prod
    intro p hp
    have hp' := (mem_filter.1 hp).2
    rw [← hp'.2]; exact Nat.pow_log_le_self 2 hp'.1.ne_zero
  have h2 : ∏ p ∈ C, p ≤ primorial (2 ^ (i + 1)) := by
    unfold primorial
    apply prod_le_prod_of_subset_of_one_le'
    · intro p hp
      simp only [C, mem_filter, mem_range] at hp ⊢
      exact ⟨by omega, hp.2.1⟩
    · intro p hp _
      exact (mem_filter.1 hp).2.one_lt.le
  have h3 := primorial_le_four_pow (2 ^ (i + 1))
  have h4 : (2 : ℕ) ^ (i * C.card) ≤ 2 ^ (2 ^ (i + 2)) := by
    calc (2 : ℕ) ^ (i * C.card) = (2 ^ i) ^ C.card := by rw [pow_mul]
      _ ≤ 4 ^ (2 ^ (i + 1)) := h1.trans (h2.trans h3)
      _ = 2 ^ (2 ^ (i + 2)) := by rw [show (4 : ℕ) = 2 ^ 2 by rfl, ← pow_mul, pow_succ 2 (i + 1)]; ring_nf
  exact (Nat.pow_le_pow_iff_right (by norm_num)).1 h4

/-- The range of a prime. -/
def rg (p : ℕ) : ℕ := Nat.log 2 (Nat.log 2 p)

theorem lt_of_rg {p j : ℕ} (hp : p.Prime) (h : rg p = j) : p < 2 ^ (2 ^ (j + 1)) := by
  have h1 : Nat.log 2 p < 2 ^ (j + 1) := by
    rw [← h]; exact Nat.lt_pow_succ_log_self (by norm_num) _
  calc p < 2 ^ (Nat.log 2 p + 1) := Nat.lt_pow_succ_log_self (by norm_num) _
    _ ≤ 2 ^ (2 ^ (j + 1)) := Nat.pow_le_pow_right (by norm_num) h1

theorem card_rg {R : Finset ℕ} {j : ℕ} (h : ∀ p ∈ R, p.Prime ∧ rg p = j) : R.card ≤ 2 ^ (2 ^ (j + 1)) := by
  calc R.card ≤ (range (2 ^ (2 ^ (j + 1)))).card :=
        card_le_card fun p hp => mem_range.2 (lt_of_rg (h p hp).1 (h p hp).2)
    _ = _ := card_range _

theorem sum_rg {R : Finset ℕ} {j : ℕ} (h : ∀ p ∈ R, p.Prime ∧ rg p = j) :
    ∑ p ∈ R, (2 : ℝ) / p ≤ 8 := by
  have hmap : ∀ p ∈ R, Nat.log 2 p ∈ Ico (2 ^ j) (2 ^ (j + 1)) := by
    intro p hp
    obtain ⟨hp, hj⟩ := h p hp
    have hl : Nat.log 2 p ≠ 0 := by
      have := Nat.log_pos (b := 2) (n := p) (by norm_num) hp.two_le
      omega
    rw [mem_Ico, ← hj]
    exact ⟨Nat.pow_log_le_self 2 hl, Nat.lt_pow_succ_log_self (by norm_num) _⟩
  rw [← sum_fiberwise_of_maps_to hmap]
  have hj : (0 : ℝ) < 2 ^ j := by positivity
  calc ∑ i ∈ Ico (2 ^ j) (2 ^ (j + 1)), ∑ p ∈ R with Nat.log 2 p = i, (2 : ℝ) / p
      ≤ ∑ i ∈ Ico (2 ^ j) (2 ^ (j + 1)), (8 : ℝ) / 2 ^ j := by
        refine sum_le_sum fun i hi => ?_
        rw [mem_Ico] at hi
        set C := (range (2 ^ (i + 1))).filter (fun p => p.Prime ∧ Nat.log 2 p = i)
        have hsub : R.filter (fun p => Nat.log 2 p = i) ⊆ C := by
          intro p hp
          rw [mem_filter] at hp
          simp only [C, mem_filter, mem_range]
          refine ⟨?_, (h p hp.1).1, hp.2⟩
          rw [← hp.2]; exact Nat.lt_pow_succ_log_self (by norm_num) _
        have hi0 : (0 : ℝ) < i := by
          have : 0 < 2 ^ j := by positivity
          exact_mod_cast (show 0 < i by omega)
        have hc := card_block i
        calc ∑ p ∈ R with Nat.log 2 p = i, (2 : ℝ) / p ≤ ∑ p ∈ R with Nat.log 2 p = i, (2 : ℝ) / 2 ^ i := by
              refine sum_le_sum fun p hp => ?_
              rw [mem_filter] at hp
              have : (2 : ℝ) ^ i ≤ p := by
                rw [← hp.2]; exact_mod_cast Nat.pow_log_le_self 2 (h p hp.1).1.ne_zero
              exact div_le_div_of_nonneg_left (by norm_num) (by positivity) this
          _ ≤ C.card * ((2 : ℝ) / 2 ^ i) := by
              rw [sum_const, nsmul_eq_mul]
              exact mul_le_mul_of_nonneg_right (by exact_mod_cast card_le_card hsub) (by positivity)
          _ ≤ 8 / i := by
              rw [le_div_iff₀ hi0]
              have : (i : ℝ) * C.card ≤ 2 ^ (i + 2) := by exact_mod_cast hc
              have e : (C.card : ℝ) * (2 / 2 ^ i) * i = i * C.card * 2 / 2 ^ i := by ring
              rw [e, div_le_iff₀ (by positivity)]
              calc (i : ℝ) * C.card * 2 ≤ 2 ^ (i + 2) * 2 := by linarith
                _ = 8 * 2 ^ i := by ring
          _ ≤ 8 / 2 ^ j := by
              apply div_le_div_of_nonneg_left (by norm_num) hj
              exact_mod_cast hi.1
    _ = 8 := by
        rw [sum_const, Nat.card_Ico, nsmul_eq_mul, pow_succ]
        rw [show 2 ^ j * 2 - 2 ^ j = 2 ^ j by omega]
        push_cast; field_simp

theorem rg_le {p K : ℕ} (h : p ≤ K) : rg p ≤ rg K :=
  Nat.log_mono_right (Nat.log_mono_right h)

end MolsParity.Sv

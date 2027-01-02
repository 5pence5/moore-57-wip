import Mathlib

/-!
# Hitting every set with few random choices
-/

open Finset

namespace Covers

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- If every pair `u ≠ v` has a set `P u v` with at least a share `q` of all vertices and
`n² (1 - q)^m ≤ 1`, then some `m` vertices meet all these sets. -/
lemma exists_hitting [Nonempty V] (P : V → V → Finset V) (q : ℝ) (m : ℕ) (hq1 : q ≤ 1)
    (hP : ∀ u v, u ≠ v → q * Fintype.card V ≤ (P u v).card)
    (hm : (Fintype.card V : ℝ) ^ 2 * (1 - q) ^ m ≤ 1) :
    ∃ S : Finset V, S.card ≤ m ∧ ∀ u v, u ≠ v → ∃ s ∈ S, s ∈ P u v := by
  classical
  set n := Fintype.card V with hn
  have hn0 : 0 < n := Fintype.card_pos
  by_contra hcon
  push Not at hcon
  let bad : V × V → Finset (Fin m → V) := fun p => Fintype.piFinset (fun _ => (P p.1 p.2)ᶜ)
  have hcov : (univ : Finset (Fin m → V)) ⊆ (univ : Finset V).offDiag.biUnion bad := by
    intro f _
    obtain ⟨u, v, huv, hs⟩ := hcon (univ.image f) (by simpa using card_image_le (s := univ) (f := f))
    simp only [mem_biUnion, bad, Fintype.mem_piFinset, mem_compl]
    exact ⟨(u, v), by simpa using huv, fun i => hs _ (mem_image_of_mem _ (mem_univ i))⟩
  have h1 := (card_le_card hcov).trans card_biUnion_le
  have h2 : ∀ p ∈ (univ : Finset V).offDiag, ((bad p).card : ℝ) ≤ ((1 - q) * n) ^ m := by
    intro p hp
    simp only [mem_offDiag] at hp
    have h3 := hP p.1 p.2 hp.2.2
    have h4 : ((P p.1 p.2)ᶜ.card : ℝ) ≤ (1 - q) * n := by
      have := card_add_card_compl (P p.1 p.2)
      have : ((P p.1 p.2).card : ℝ) + (P p.1 p.2)ᶜ.card = n := by exact_mod_cast this
      linarith
    simp only [bad, Fintype.card_piFinset_const]
    push_cast
    exact pow_le_pow_left₀ (by positivity) h4 m
  have h5 : ((n : ℝ)) ^ m ≤ ((n : ℝ) ^ 2 - n) * ((1 - q) * n) ^ m := by
    have h6 : ((univ : Finset (Fin m → V)).card : ℝ) ≤ ∑ p ∈ (univ : Finset V).offDiag, ((bad p).card : ℝ) := by
      exact_mod_cast h1
    have h7 := h6.trans (sum_le_sum h2)
    rw [sum_const, offDiag_card, nsmul_eq_mul] at h7
    simp only [card_univ, Fintype.card_fun, Fintype.card_fin, ← hn] at h7
    rw [Nat.cast_sub (Nat.le_mul_self n)] at h7
    push_cast at h7
    calc (n : ℝ) ^ m ≤ _ := h7
      _ = _ := by ring
  have hnr : (0 : ℝ) < n := by exact_mod_cast hn0
  have h8 : (0 : ℝ) < (n : ℝ) ^ m := by positivity
  have h9 : (0 : ℝ) ≤ (1 - q) ^ m := pow_nonneg (by linarith) m
  rw [mul_pow] at h5
  by_cases h0 : (1 - q) ^ m = 0
  · rw [h0] at h5; simp at h5; linarith
  have h10 : (0 : ℝ) < (1 - q) ^ m := lt_of_le_of_ne h9 (Ne.symm h0)
  nlinarith [mul_pos hnr h10, mul_pos (mul_pos hnr h10) h8]

/-- The number of choices needed when each set has share at least `2 / (3 r)`. -/
lemma exists_hitting_log [Nonempty V] (P : V → V → Finset V) (r : ℕ) (hr : 1 ≤ r)
    (hP : ∀ u v, u ≠ v → 2 * Fintype.card V ≤ 3 * r * (P u v).card) :
    ∃ S : Finset V, (S.card : ℝ) < 3 * r * Real.log (Fintype.card V) + 1 ∧
      ∀ u v, u ≠ v → ∃ s ∈ S, s ∈ P u v := by
  set n := Fintype.card V with hn
  have hn0 : 0 < n := Fintype.card_pos
  have hnr : (1 : ℝ) ≤ n := by exact_mod_cast hn0
  have hrr : (1 : ℝ) ≤ r := by exact_mod_cast hr
  have hlog : 0 ≤ Real.log n := Real.log_nonneg hnr
  set m := ⌈3 * r * Real.log n⌉₊ with hmd
  have hm : 3 * r * Real.log n ≤ m := Nat.le_ceil _
  have hq : (2 : ℝ) / (3 * r) ≤ 1 := by rw [div_le_one (by positivity)]; linarith
  obtain ⟨S, h1, h2⟩ := exists_hitting P (2 / (3 * r)) m hq (by
      intro u v huv
      have : (2 * n : ℝ) ≤ 3 * r * (P u v).card := by exact_mod_cast hP u v huv
      rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
      linarith) (by
      have h3 : 1 - (2 : ℝ) / (3 * r) ≤ Real.exp (-(2 / (3 * r))) := by
        have := Real.add_one_le_exp (-((2 : ℝ) / (3 * r))); linarith
      have h4 : (1 - (2 : ℝ) / (3 * r)) ^ m ≤ Real.exp (-(2 * Real.log n)) := by
        refine (pow_le_pow_left₀ (by linarith) h3 m).trans ?_
        rw [← Real.exp_natCast_mul, Real.exp_le_exp]
        have : 2 / (3 * r) * (3 * r * Real.log n) ≤ 2 / (3 * r) * (m : ℝ) :=
          mul_le_mul_of_nonneg_left hm (by positivity)
        have e : 2 / (3 * r) * (3 * r * Real.log n) = 2 * Real.log n := by field_simp
        linarith
      have h5 : Real.exp (-(2 * Real.log n)) = ((n : ℝ) ^ 2)⁻¹ := by
        rw [Real.exp_neg, two_mul, Real.exp_add, Real.exp_log (by linarith), sq]
      rw [h5] at h4
      calc (n : ℝ) ^ 2 * (1 - 2 / (3 * r)) ^ m ≤ (n : ℝ) ^ 2 * ((n : ℝ) ^ 2)⁻¹ :=
            mul_le_mul_of_nonneg_left h4 (by positivity)
        _ = 1 := mul_inv_cancel₀ (by positivity))
  refine ⟨S, ?_, h2⟩
  have : (S.card : ℝ) ≤ m := by exact_mod_cast h1
  exact this.trans_lt (Nat.ceil_lt_add_one (by positivity))

end Covers

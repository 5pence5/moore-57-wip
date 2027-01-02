import Halving.Random

/-! # Theorem 1.1 with no condition on the sizes

If `3k > 10mμ`, each set has more points of its own than points it shares, and a colouring with
differences at most one exists. So a slightly larger logarithm covers every case. -/

namespace Halving.General
open Finset Real

variable {V ι : Type*} [Fintype V] [DecidableEq V] [Fintype ι] [DecidableEq ι]
  {E : ι → Finset V} {k μ : ℕ}

/-- Sets with few shared points can be balanced exactly. -/
theorem split_private (hk : ∀ i, #(E i) = k) (hμ : ∀ i j, i ≠ j → #(E i ∩ E j) ≤ μ)
    (h : 2 * (Fintype.card ι * μ) ≤ k) : ∃ S : Finset V, ∀ i, #(E i ∩ S) = k / 2 := by
  have big : ∀ i, k / 2 ≤ #(E i \ (univ.erase i).biUnion E) := by
    intro i
    have h1 : #(E i ∩ (univ.erase i).biUnion E) ≤ Fintype.card ι * μ := by
      rw [inter_biUnion]
      refine card_biUnion_le.trans ((sum_le_card_nsmul _ _ μ fun j hj => hμ i j (ne_of_mem_erase hj).symm).trans ?_)
      rw [smul_eq_mul]
      exact Nat.mul_le_mul_right _ ((card_erase_le).trans card_univ.le)
    have h2 := card_inter_add_card_sdiff (E i) ((univ.erase i).biUnion E)
    rw [hk] at h2; omega
  choose A hA cA using fun i => exists_subset_card_eq (big i)
  refine ⟨univ.biUnion A, fun i => ?_⟩
  rw [← cA i]; congr 1
  ext x
  simp only [mem_inter, mem_biUnion, mem_univ, true_and]
  constructor
  · rintro ⟨h1, j, h2⟩
    by_cases hij : i = j
    · exact hij ▸ h2
    · exact absurd (mem_biUnion.2 ⟨i, mem_erase.2 ⟨hij, mem_univ _⟩, h1⟩) (mem_sdiff.1 (hA j h2)).2
  · exact fun h1 => ⟨(mem_sdiff.1 (hA i h1)).1, i, h1⟩

/-- **Theorem 1.1 for all sizes.** -/
theorem explicit_any (hk : ∀ i, #(E i) = k) (hk0 : 0 < k)
    (hμ : ∀ i j, i ≠ j → #(E i ∩ E j) ≤ μ) :
    ∃ S : Finset V, ∀ i, |(#(E i ∩ S) : ℝ) - #(E i \ S)| <
      √(2 * k * log (1 + 5 * (Fintype.card ι * μ) / k)) + 2 := by
  have hkr : (0 : ℝ) < k := by exact_mod_cast hk0
  by_cases h3 : 3 * (k : ℝ) ≤ 10 * (Fintype.card ι * μ)
  · obtain ⟨S, hS⟩ := explicit_free hk hk0 hμ h3
    refine ⟨S, fun i => (hS i).trans_le ?_⟩
    have : (0 : ℝ) < Fintype.card ι * μ := by linarith
    gcongr
    linarith
  · obtain ⟨S, hS⟩ := split_private (E := E) hk hμ (by
      push Not at h3
      have : 2 * ((Fintype.card ι : ℝ) * μ) ≤ k := by linarith
      exact_mod_cast this)
    refine ⟨S, fun i => ?_⟩
    have h1 := card_inter_add_card_sdiff (E i) S
    rw [hS i, hk] at h1
    have h2 : #(E i \ S) = k / 2 ∨ #(E i \ S) = k / 2 + 1 := by omega
    have h4 := Real.sqrt_nonneg (2 * k * log (1 + 5 * (Fintype.card ι * μ) / k))
    rw [hS i]
    rcases h2 with h2 | h2 <;> rw [h2] <;> push_cast <;> rw [abs_lt] <;> constructor <;> linarith

end Halving.General

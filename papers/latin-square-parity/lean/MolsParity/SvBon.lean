/-
Truncated inclusion–exclusion, pointwise.
-/
import MolsParity.SvExp

open Finset

namespace MolsParity.Sv

variable (Ω : ∀ p : ℕ, Finset (ZMod p))

/-- Inclusion–exclusion over `R`, cut after sets of size `2r`. -/
noncomputable def U (R : Finset ℕ) (r : ℕ) (n : ℕ) : ℝ :=
  ∑ S ∈ R.powerset.filter (fun S => S.card ≤ 2 * r), (-1 : ℝ) ^ S.card * ind Ω S n

/-- The first omitted layer. -/
noncomputable def N (R : Finset ℕ) (r : ℕ) (n : ℕ) : ℝ :=
  ∑ S ∈ R.powersetCard (2 * r + 1), ind Ω S n

/-- `n` avoids every chosen class modulo every prime of `R`. -/
noncomputable def f (R : Finset ℕ) (n : ℕ) : ℝ := if ∀ p ∈ R, (n : ZMod p) ∉ Ω p then 1 else 0

theorem alt_sum (a m : ℕ) :
    ∑ k ∈ range (a + 1), (if k ≤ m then (-1 : ℝ) ^ k * a.choose k else 0) =
      ∑ k ∈ range (m + 1), (-1 : ℝ) ^ k * a.choose k := by
  rw [← sum_filter]
  apply sum_subset
  · intro k; simp only [mem_filter, mem_range]; omega
  · intro k hk hk'
    simp only [mem_filter, mem_range, not_and, not_le] at hk hk'
    rw [Nat.choose_eq_zero_of_lt (by by_contra h; exact absurd (hk' (by omega)) (by omega))]; simp

theorem alt_sum' (a m : ℕ) :
    ∑ k ∈ range (m + 1), (-1 : ℝ) ^ k * (a + 1).choose k = (-1) ^ m * a.choose m := by
  have := Int.alternating_sum_range_choose_eq_choose (n := a) (m := m)
  exact_mod_cast this

variable {Ω}

theorem bonf (R : Finset ℕ) (r n : ℕ) :
    0 ≤ f Ω R n ∧ f Ω R n ≤ U Ω R r n ∧ U Ω R r n ≤ f Ω R n + N Ω R r n ∧ 0 ≤ N Ω R r n := by
  classical
  set A := R.filter (fun p => (n : ZMod p) ∈ Ω p) with hA
  have hind : ∀ S ⊆ R, ind Ω S n = if S ⊆ A then 1 else 0 := by
    intro S hS
    unfold ind hit
    congr 1
    apply propext
    constructor
    · intro h p hp; exact mem_filter.2 ⟨hS hp, h p hp⟩
    · intro h p hp; exact (mem_filter.1 (h hp)).2
  have hU : U Ω R r n = ∑ k ∈ range (A.card + 1), (A.card.choose k : ℝ) * (if k ≤ 2 * r then (-1 : ℝ) ^ k else 0) := by
    unfold U
    rw [sum_congr rfl fun S hS => by rw [hind S (mem_powerset.1 (mem_filter.1 hS).1)]]
    simp only [mul_ite, mul_one, mul_zero]
    rw [← sum_filter, filter_filter]
    have : (R.powerset.filter fun S => S.card ≤ 2 * r ∧ S ⊆ A) = A.powerset.filter (fun S => S.card ≤ 2 * r) := by
      ext S; simp only [mem_filter, mem_powerset]
      constructor
      · rintro ⟨_, h1, h2⟩; exact ⟨h2, h1⟩
      · rintro ⟨h2, h1⟩; exact ⟨h2.trans (filter_subset _ _), h1, h2⟩
    rw [this, sum_filter, sum_powerset_apply_card (fun k => if k ≤ 2 * r then (-1 : ℝ) ^ k else 0)]
    simp only [nsmul_eq_mul, mul_ite, mul_zero]
  have hN : N Ω R r n = (A.card.choose (2 * r + 1) : ℝ) := by
    unfold N
    rw [sum_congr rfl fun S hS => by rw [hind S (mem_powersetCard.1 hS).1]]
    rw [sum_boole, ← card_powersetCard]
    congr 2
    ext S; simp only [mem_filter, mem_powersetCard]
    constructor
    · rintro ⟨⟨_, h1⟩, h2⟩; exact ⟨h2, h1⟩
    · rintro ⟨h2, h1⟩; exact ⟨⟨h2.trans (filter_subset _ _), h1⟩, h2⟩
  have hf : f Ω R n = if A.card = 0 then 1 else 0 := by
    unfold f
    congr 1
    apply propext
    rw [card_eq_zero, filter_eq_empty_iff]
  have hU' : U Ω R r n = ∑ k ∈ range (2 * r + 1), (-1 : ℝ) ^ k * A.card.choose k := by
    rw [hU, ← alt_sum]
    refine sum_congr rfl fun k _ => ?_
    split_ifs <;> ring
  rw [hU', hN, hf]
  rcases Nat.eq_zero_or_pos A.card with h | h
  · rw [h]
    simp only [ite_true, Nat.choose_zero_succ, Nat.cast_zero, add_zero]
    rw [sum_range_succ', sum_eq_zero fun k _ => by simp]
    norm_num
  · obtain ⟨a, ha⟩ := Nat.exists_eq_add_of_lt h
    rw [show A.card = a + 1 by omega, alt_sum', if_neg (by omega)]
    rw [pow_mul, neg_one_sq, one_pow, one_mul, Nat.choose_succ_succ']
    push_cast
    refine ⟨le_refl _, by positivity, by linarith [(Nat.cast_nonneg (a.choose (2 * r + 1)) : (0 : ℝ) ≤ _)], by positivity⟩

end MolsParity.Sv

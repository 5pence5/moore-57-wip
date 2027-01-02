/-
The count of survivors in an interval.
-/
import MolsParity.SvModel

open Finset

namespace MolsParity.Sv

variable {Ω : ∀ p : ℕ, Finset (ZMod p)}

theorem survivors (hΩ : ∀ p, (Ω p).card ≤ 2) (T : Finset ℕ) (R : ℕ → Finset ℕ) (r : ℕ → ℕ)
    (hR : ∀ j ∈ T, ∀ p ∈ R j, p.Prime) (hd : (T : Set ℕ).PairwiseDisjoint R) (x L : ℕ) :
    (L : ℝ) * (∏ j ∈ T, uμ Ω (R j) (r j) - ∑ j ∈ T, ∏ i ∈ T,
        (if i = j then esymm (R i) (gg Ω) (2 * r i + 1) else uμ Ω (R i) (r i)))
      - (T.card + 1) * ∏ j ∈ T, ((2 * (R j).card + 1 : ℝ) ^ (2 * r j + 1))
      ≤ ∑ n ∈ Ico x (x + L), ∏ j ∈ T, f Ω (R j) n := by
  set W := ∏ j ∈ T, ((2 * (R j).card + 1 : ℝ) ^ (2 * r j + 1))
  have hQ : ∀ p ∈ T.biUnion R, p.Prime := by
    intro p hp; obtain ⟨j, hj, hp⟩ := mem_biUnion.1 hp; exact hR j hj p hp
  -- pointwise
  have hpt : ∀ n, ∏ j ∈ T, U Ω (R j) (r j) n - ∑ j ∈ T, ∏ i ∈ T,
      (if i = j then N Ω (R i) (r i) n else U Ω (R i) (r i) n) ≤ ∏ j ∈ T, f Ω (R j) n := fun n =>
    prod_lower T (fun j => f Ω (R j) n) (fun j => U Ω (R j) (r j) n) (fun j => N Ω (R j) (r j) n)
      (fun j _ => (bonf _ (r j) n).1) (fun j _ => (bonf _ _ n).2.1) (fun j _ => (bonf _ _ n).2.2.1)
  have hsum := sum_le_sum fun n (_ : n ∈ Ico x (x + L)) => hpt n
  rw [sum_sub_distrib, sum_comm] at hsum
  -- the main product
  have e1 := ((IsExp.prod T (fun j _ => expU (Ω := Ω) (R j) (r j)) hd).count hΩ hQ x L)
  -- each product with one layer omitted
  have e2 : ∀ j ∈ T, ∑ n ∈ Ico x (x + L), ∏ i ∈ T, (if i = j then N Ω (R i) (r i) n else U Ω (R i) (r i) n)
      ≤ L * ∏ i ∈ T, (if i = j then esymm (R i) (gg Ω) (2 * r i + 1) else uμ Ω (R i) (r i)) + W := by
    intro j _
    have h : ∀ i ∈ T, IsExp Ω (fun n => if i = j then N Ω (R i) (r i) n else U Ω (R i) (r i) n)
        (if i = j then esymm (R i) (gg Ω) (2 * r i + 1) else uμ Ω (R i) (r i))
        ((2 * (R i).card + 1 : ℝ) ^ (2 * r i + 1)) (R i) := by
      intro i _
      by_cases hij : i = j
      · simp only [hij, if_true]; exact expN _ _
      · simp only [hij, if_false]; exact expU _ _
    have := (IsExp.prod T h hd).count hΩ hQ x L
    rw [abs_le] at this
    linarith [this.2]
  have e3 := sum_le_sum e2
  rw [sum_add_distrib, sum_const, nsmul_eq_mul, ← mul_sum] at e3
  rw [abs_le] at e1
  have : (T.card : ℝ) * W + W = (T.card + 1) * W := by ring
  nlinarith [e1.1]

end MolsParity.Sv

import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-!
# Correcting one labelled line type by adjacent pairs
The boundary vertices have zero exterior coefficients. An edge coefficient at
cut i contributes to vertices i-1 and i. The graph here is the path 0,...,n-1.
This is the linear algebra step. No existence of reserved arrays is assumed or proved.
-/

open Finset
namespace LineCorrection
abbrev Bit := ZMod 2

def leftSum (d : ℕ → Bit) (i : ℕ) : Bit := ∑ j ∈ range i, d j

private theorem twice (x : Bit) : x + x = 0 := by
  have h : (2 : Bit) = 0 := by decide
  rw [← two_mul, h, zero_mul]

theorem pathCoefficients (n : ℕ) (d : ℕ → Bit) (hd : ∑ j ∈ range n, d j = 0) :
    ∃ c : ℕ → Bit, c 0 = 0 ∧ c n = 0 ∧ (∀ i < n, c i + c (i+1) = d i) ∧
      ∀ b : ℕ → Bit, b 0 = 0 → (∀ i < n, b i + b (i+1) = d i) →
        ∀ i ≤ n, b i = c i := by
  have hstep (i : ℕ) : leftSum d i + leftSum d (i+1) = d i := by
    unfold leftSum
    rw [sum_range_succ, ← add_assoc, twice, zero_add]
  refine ⟨leftSum d, by simp [leftSum], hd, fun i _ => hstep i, ?_⟩
  intro b hb he i
  induction i with
  | zero => intro; simp [hb, leftSum]
  | succ i ih =>
    intro hi
    have h : i < n := hi
    have eq := he i h
    rw [ih h.le, ← hstep i] at eq
    exact add_left_cancel eq

/-- A solution cannot change the total parity. -/
theorem pathNecessary (n : ℕ) (d c : ℕ → Bit) (hl : c 0 = 0) (hr : c n = 0)
    (he : ∀ i < n, c i + c (i+1) = d i) : ∑ j ∈ range n, d j = 0 := by
  have partialSum : ∀ i ≤ n, ∑ j ∈ range i, d j = c i := by
    intro i
    induction i with
    | zero => intro; simp [hl]
    | succ i ih =>
      intro hi
      have h : i < n := hi
      rw [sum_range_succ, ih h.le, ← he i h, ← add_assoc, twice, zero_add]
  exact (partialSum n le_rfl).trans hr

end LineCorrection
#print axioms LineCorrection.pathCoefficients
#print axioms LineCorrection.pathNecessary

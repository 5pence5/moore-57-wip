import Halving.Majority
import Halving.Pair

/-! # The numerical inequality -/

open Finset

namespace Halving

def base : ℕ := 2 ^ 3264
def dig (x : ℕ) : ℕ := x / base ^ 1625 % base

/-- Number of 1,625-sets `S` for which a given vertex has `j` neighbours in `maj G S`. -/
def N (j : ℕ) : ℕ := dig (Nat.choose 57 j *
  (A 0 base ^ (57-j) * B 0 base ^ j + base * (A 1 base ^ (57-j) * B 1 base ^ j)))

def cost (j : ℕ) : ℕ := phi j + 41250 * ((2 * j - 57) ^ 2 + (57 - 2 * j) ^ 2)

theorem numbers : 3250 * ∑ j ∈ range 58, cost j * N j + 41250 * 185250 * 2 * dig (pairSum base) <
    (304000000 + 41250 * (182000 + 185250)) * ∑ j ∈ range 58, N j := by decide +kernel

end Halving

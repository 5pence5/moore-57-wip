/-
The arithmetic behind `SpaceSets/Main.lean`: which overlaps are possible.
`i` is the overlap, `a` the part of it in a plane, `b = (i + 56 - 8a) / 7`.
-/
import Mathlib

open Finset

namespace SpaceSets

/-- The overlaps left by the first round. -/
def S : List ℤ := [0, 8, 16, 24, 32, 40, 48, 50, 56, 64, 72, 75, 80, 88, 91, 96, 99, 100, 104, 107,
  108, 112, 116, 120, 124, 125, 128, 132, 133, 136, 140, 141, 144, 148, 149, 150, 152, 158, 160,
  168, 175, 343]

def bb (i a : ℤ) : ℤ := (i + 56 - 8 * a) / 7

def ok1 (i a : ℤ) : Bool :=
  decide (7 * bb i a + 8 * a = i + 56) && decide (0 ≤ bb i a) &&
    (List.range 9).all fun t => decide (0 ≤ bb i a * (bb i a + 7) - 8 * (2 * (t : ℤ) + 1) * bb i a
      + t * (t + 1) * (57 - a))

def ok2 (i a : ℤ) : Bool :=
  ok1 i a && (S.contains (i - a + bb i a) || decide (i - a + bb i a = 400))

def val (c : ℤ × ℤ × ℤ) (a : ℤ) : ℤ := c.1 + c.2.1 * a + c.2.2 * a ^ 2
def tot (c : ℤ × ℤ × ℤ) (i : ℤ) : ℤ := 400 * c.1 + c.2.1 * (57 * i) + c.2.2 * (i * (8 * i + 49))

/-- `c` shows that no list of 400 plane parts `a` passing `ok` has the right sums. -/
def good (ok : ℤ → ℤ → Bool) (i : ℤ) (c : ℤ × ℤ × ℤ) : Bool :=
  decide (tot c i < 0) && (List.range 58).all fun a => !ok i a || decide (0 ≤ val c a)

/-- Candidates: `-1`, `a - lo`, `hi - a`, `(hi - a)(a - lo)` and `(a - lo)(a - hi)`. -/
def cands (ok : ℤ → ℤ → Bool) (i : ℤ) : List (ℤ × ℤ × ℤ) :=
  let A : List ℤ := ((List.range 58).map fun a => (a : ℤ)).filter (ok i)
  match A with
  | [] => [(-1, 0, 0)]
  | x :: l =>
    let y := (x :: l).getLastD 0
    (-x, 1, 0) :: (y, -1, 0) :: (-(x * y), x + y, -1) ::
      ((x :: l).zip l).map fun p => (p.1 * p.2, -(p.1 + p.2), 1)

theorem round1 : ∀ n ∈ List.range 344,
    S.contains (n : ℤ) = true ∨ (cands ok1 n).any (good ok1 n) = true := by decide +kernel

theorem round2 : ∀ n ∈ List.range 344,
    n = 0 ∨ n = 160 ∨ (cands ok2 n).any (good ok2 n) = true := by decide +kernel

theorem last : ∀ a ∈ List.range 58, ok2 160 a = true → a = 20 ∨ a = 27 := by decide +kernel

theorem absurd_of_good {ι : Type*} (I : Finset ι) (f : ι → ℕ) {ok : ℤ → ℤ → Bool} {i : ℤ}
    (h400 : #I = 400) (h1 : ∑ d ∈ I, (f d : ℤ) = 57 * i)
    (h2 : ∑ d ∈ I, (f d : ℤ) ^ 2 = i * (8 * i + 49)) (hf : ∀ d ∈ I, f d < 58 ∧ ok i (f d) = true)
    (h : (cands ok i).any (good ok i) = true) : False := by
  obtain ⟨c, -, hc⟩ := List.any_eq_true.1 h
  rw [good, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hc
  have h3 : 0 ≤ ∑ d ∈ I, val c (f d) := sum_nonneg fun d hd => by
    have := hc.2 (f d) (List.mem_range.2 (hf d hd).1)
    simpa [(hf d hd).2] using this
  have h4 : ∑ d ∈ I, val c (f d) = tot c i := by
    simp only [val, tot, sum_add_distrib, ← mul_sum, h1, h2, sum_const, h400, nsmul_eq_mul]
    push_cast; ring
  omega

end SpaceSets

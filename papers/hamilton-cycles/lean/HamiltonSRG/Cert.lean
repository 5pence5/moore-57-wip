import Mathlib

/-! # The finite check behind (162,21,0,3) with `b = 21` or `22` -/

namespace HamSRG

/-- tries every way to add at most `n` places above the head `h` of `xs` -/
def ok (f : ℕ → ℤ) (C Q w : ℤ) (b : ℕ) : ℕ → ℕ → List ℕ → ℤ → Bool
  | 0, _, _, _ => true
  | n + 1, h, xs, a => (List.range b).all fun x => Nat.ble x h ||
      (let a' := a + C + (xs.map fun y => f (x - y)).sum
       decide (a' ≤ Q + w * x) && ok f C Q w b n x (x :: xs) a')

/-! ### The two certificates -/

def f21 (d : ℕ) : ℤ := - ([0, 29723, 26389, 23056, 19723, 18056, 16389, 14723, 13056, 11389, 11389,
  11389, 11389, 13056, 14723, 16389, 18056, 19723, 23056, 26389, 29723].getD d 0 : ℕ)

def f22 (d : ℕ) : ℤ := - ([0, 22491, 19685, 17560, 15349, 13903, 13138, 11777, 11182, 9600, 9600,
  9600, 9600, 9600, 11182, 11777, 13138, 13903, 15349, 17560, 19685, 22491].getD d 0 : ℕ)

set_option maxRecDepth 100000 in
theorem ok21 : ok f21 64166 100000 5000 21 5 0 [0] 64166 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem ok22 : ok f22 57568 101786 4762 22 5 0 [0] 57568 = true := by decide +kernel

end HamSRG

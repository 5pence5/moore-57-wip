import Countable.Meet
/-! # The Heawood graph is not countable -/
set_option linter.unusedSectionVars false
set_option maxRecDepth 10000
namespace Countable
open Finset

/-- The Heawood graph: points are 0 to 6, and line `7 + i` has the points `i, i + 1, i + 3`. -/
def heawood : SimpleGraph (Fin 14) := ofList [(0,7),(1,7),(3,7),(1,8),(2,8),(4,8),(2,9),(3,9),(5,9),(3,10),(4,10),(6,10),(4,11),(5,11),(0,11),
  (5,12),(6,12),(1,12),(6,13),(0,13),(2,13)] (by decide)
instance : DecidableRel heawood.Adj := inferInstanceAs (DecidableRel (ofList _ _).Adj)
theorem heawood_noFour : NoFour heawood := ofList_noFour (by decide +kernel)

/-- Three points that are not on a line. -/
theorem corner {K : Type*} [Field K] {x y x' y' x'' y'' m k m' k' : K} (h1 : y + k = x * m) (h2 : y' + k = x' * m) (h3 : y' + k' = x' * m') (h4 : y'' + k' = x'' * m')
    (n1 : x' - x ≠ 0) (n2 : x'' - x' ≠ 0) (n3 : m' - m ≠ 0) : (x' - x) * (y'' - y) - (x'' - x) * (y' - y) ≠ 0 := by
  have : (x' - x) * (y'' - y) - (x'' - x) * (y' - y) = (x' - x) * (x'' - x') * (m' - m) := by
    linear_combination (x'' - x') * h1 + (x' - x'') * h2 + (x - x') * h3 + (x' - x) * h4
  rw [this]; exact mul_ne_zero (mul_ne_zero n1 n2) n3

/-- There is no Fano plane over `ℤ/p` for odd `p`, if the points and lines have different values of `a`. -/
theorem fano {p : ℕ} (pp : p.Prime) (hp : 3 ≤ p) (a b : Fin 14 → ZMod p) (inj : Function.Injective a) (e : ∀ i j, heawood.Adj i j → b i + b j = a i * a j) : False := by
  have := Fact.mk pp
  have n : ∀ i j, i ≠ j → a i - a j ≠ 0 := fun i j h => sub_ne_zero.2 (inj.ne h)
  have two : (2 : ZMod p) ≠ 0 := by
    intro h
    have : ((2 : ℕ) : ZMod p) = 0 := by exact_mod_cast h
    have := Nat.le_of_dvd (by norm_num) ((ZMod.natCast_eq_zero_iff 2 p).1 this)
    omega
  obtain ⟨p1, q1, _⟩ := meet (e 0 7 (by decide)) (e 1 7 (by decide)) (e 2 9 (by decide)) (e 5 9 (by decide)) (e 3 7 (by decide)) (e 3 9 (by decide))
  obtain ⟨p2, q2, _⟩ := meet (e 1 8 (by decide)) (e 2 8 (by decide)) (e 0 11 (by decide)) (e 5 11 (by decide)) (e 4 8 (by decide)) (e 4 11 (by decide))
  obtain ⟨p3, q3, _⟩ := meet (e 0 13 (by decide)) (e 2 13 (by decide)) (e 1 12 (by decide)) (e 5 12 (by decide)) (e 6 13 (by decide)) (e 6 12 (by decide))
  have line : (a 4 - a 3) * (b 6 - b 3) - (a 6 - a 3) * (b 4 - b 3) = 0 := by
    linear_combination (a 4 - a 6) * (e 3 10 (by decide)) * (-1) - (a 6 - a 3) * (e 4 10 (by decide)) + (a 4 - a 3) * (e 6 10 (by decide))
  have c1 := corner (e 0 7 (by decide)) (e 1 7 (by decide)) (e 1 8 (by decide)) (e 2 8 (by decide)) (n 1 0 (by decide)) (n 2 1 (by decide)) (n 8 7 (by decide))
  have c2 := corner (e 0 7 (by decide)) (e 1 7 (by decide)) (e 1 12 (by decide)) (e 5 12 (by decide)) (n 1 0 (by decide)) (n 5 1 (by decide)) (n 12 7 (by decide))
  have c3 := corner (e 0 13 (by decide)) (e 2 13 (by decide)) (e 2 9 (by decide)) (e 5 9 (by decide)) (n 2 0 (by decide)) (n 5 2 (by decide)) (n 9 13 (by decide))
  have c4 := corner (e 1 8 (by decide)) (e 2 8 (by decide)) (e 2 9 (by decide)) (e 5 9 (by decide)) (n 2 1 (by decide)) (n 5 2 (by decide)) (n 9 8 (by decide))
  refine mul_ne_zero two (mul_ne_zero (mul_ne_zero c1 c2) (mul_ne_zero c3 c4)) ?_
  generalize h1 : (a 0 - a 1) * (b 2 - b 5) - (a 2 - a 5) * (b 0 - b 1) = d1 at p1 q1
  generalize h2 : (a 1 - a 2) * (b 0 - b 5) - (a 0 - a 5) * (b 1 - b 2) = d2 at p2 q2
  generalize h3 : (a 0 - a 2) * (b 1 - b 5) - (a 1 - a 5) * (b 0 - b 2) = d3 at p3 q3
  have k : d1 * ((d2 * a 4) * (d3 * b 6) - (d3 * a 6) * (d2 * b 4)) - d2 * ((d1 * a 3) * (d3 * b 6) - (d3 * a 6) * (d1 * b 3)) +
      d3 * ((d1 * a 3) * (d2 * b 4) - (d2 * a 4) * (d1 * b 3)) = 0 := by linear_combination d1 * d2 * d3 * line
  rw [p1, q1, p2, q2, p3, q3, ← h1, ← h2, ← h3] at k
  first | linear_combination k | linear_combination -k

theorem heawood_forced : Forced heawood 0 7 := by
  refine ⟨3, fun p pp hp => ⟨0, fun a b inj e l => fano pp hp a b inj fun i j ij => ?_⟩⟩
  rw [add_zero] at l
  by_cases h : (i = 0 ∧ j = 7) ∨ (i = 7 ∧ j = 0)
  · rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact l
    · rw [add_comm, mul_comm]; exact l
  · exact e i j ij h

/-- **The Heawood graph is not countable.** -/
theorem heawood_not_countable : ¬ IsCountable heawood := forced_not_countable heawood_noFour ⟨SimpleGraph.Copy.id _⟩ (by decide) heawood_forced
end Countable

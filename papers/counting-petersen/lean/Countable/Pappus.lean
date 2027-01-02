import Countable.Meet
/-! # The incidence graph of the configuration of Pappus is not countable -/
set_option linter.unusedSectionVars false
set_option maxRecDepth 10000
namespace Countable
open Finset

/-- The incidence graph of the configuration of Pappus. Points are 0 to 8, lines are 9 to 17. -/
def pappus : SimpleGraph (Fin 18) := ofList [(0,9),(1,9),(2,9),(3,10),(4,10),(5,10),(1,11),(5,11),(6,11),(2,12),(4,12),(6,12),(0,13),(5,13),(7,13),
  (2,14),(3,14),(7,14),(0,15),(4,15),(8,15),(1,16),(3,16),(8,16),(6,17),(7,17),(8,17)] (by decide)
instance : DecidableRel pappus.Adj := inferInstanceAs (DecidableRel (ofList _ _).Adj)
theorem pappus_noFour : NoFour pappus := ofList_noFour (by decide +kernel)

theorem pappus_forced : Forced pappus 8 17 := by
  refine forced_of fun p pp a b inj e => ?_
  have := Fact.mk pp
  have n : ∀ i j, i ≠ j → a i - a j ≠ 0 := fun i j h => sub_ne_zero.2 (inj.ne h)
  have e' : ∀ i j, pappus.Adj i j → ¬ ((i = 8 ∧ j = 17) ∨ (i = 17 ∧ j = 8)) → b i + b j = a i * a j := e
  obtain ⟨p1, q1, d1⟩ := meet (e' 1 11 (by decide) (by decide)) (e' 5 11 (by decide) (by decide)) (e' 2 12 (by decide) (by decide)) (e' 4 12 (by decide) (by decide)) (e' 6 11 (by decide) (by decide)) (e' 6 12 (by decide) (by decide))
  obtain ⟨p2, q2, d2⟩ := meet (e' 0 13 (by decide) (by decide)) (e' 5 13 (by decide) (by decide)) (e' 2 14 (by decide) (by decide)) (e' 3 14 (by decide) (by decide)) (e' 7 13 (by decide) (by decide)) (e' 7 14 (by decide) (by decide))
  obtain ⟨p3, q3, d3⟩ := meet (e' 0 15 (by decide) (by decide)) (e' 4 15 (by decide) (by decide)) (e' 1 16 (by decide) (by decide)) (e' 3 16 (by decide) (by decide)) (e' 8 15 (by decide) (by decide)) (e' 8 16 (by decide) (by decide))
  refine last (e' 6 17 (by decide) (by decide)) (e' 7 17 (by decide) (by decide)) (inj.ne (by decide)) (triple ?_ ?_ ?_ p1 q1 p2 q2 p3 q3 ?_)
  · rw [d1]; exact mul_ne_zero (mul_ne_zero (n _ _ (by decide)) (n _ _ (by decide))) (n _ _ (by decide))
  · rw [d2]; exact mul_ne_zero (mul_ne_zero (n _ _ (by decide)) (n _ _ (by decide))) (n _ _ (by decide))
  · rw [d3]; exact mul_ne_zero (mul_ne_zero (n _ _ (by decide)) (n _ _ (by decide))) (n _ _ (by decide))
  · rw [show b 0 = a 0 * a 9 - b 9 by linear_combination e' 0 9 (by decide) (by decide), show b 1 = a 1 * a 9 - b 9 by linear_combination e' 1 9 (by decide) (by decide),
      show b 2 = a 2 * a 9 - b 9 by linear_combination e' 2 9 (by decide) (by decide), show b 3 = a 3 * a 10 - b 10 by linear_combination e' 3 10 (by decide) (by decide),
      show b 4 = a 4 * a 10 - b 10 by linear_combination e' 4 10 (by decide) (by decide), show b 5 = a 5 * a 10 - b 10 by linear_combination e' 5 10 (by decide) (by decide)]
    ring

/-- **The incidence graph of the configuration of Pappus is not countable.** -/
theorem pappus_not_countable : ¬ IsCountable pappus := forced_not_countable pappus_noFour ⟨SimpleGraph.Copy.id _⟩ (by decide) pappus_forced
end Countable

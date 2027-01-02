import Countable.Meet
/-! # The incidence graph of the configuration of Desargues is not countable -/
set_option linter.unusedSectionVars false
set_option maxRecDepth 10000
namespace Countable
open Finset

/-- The identity behind the theorem of Desargues. The centre is the origin, and `1`, `4` are on a line of slope `m`, and so on. -/
theorem desargues_identity {K : Type*} [Field K] (x₁ x₄ m x₂ x₅ n x₃ x₆ r : K) :
    ((x₂ - x₃) * (x₅ * n - x₆ * r) - (x₅ - x₆) * (x₂ * n - x₃ * r)) *
      (((x₃ * (x₁ * m) - x₁ * (x₃ * r)) * (x₆ - x₄) - (x₆ * (x₄ * m) - x₄ * (x₆ * r)) * (x₃ - x₁)) * ((x₁ * (x₂ * n) - x₂ * (x₁ * m)) * (x₄ * m - x₅ * n) - (x₄ * (x₅ * n) - x₅ * (x₄ * m)) * (x₁ * m - x₂ * n)) -
       ((x₁ * (x₂ * n) - x₂ * (x₁ * m)) * (x₄ - x₅) - (x₄ * (x₅ * n) - x₅ * (x₄ * m)) * (x₁ - x₂)) * ((x₃ * (x₁ * m) - x₁ * (x₃ * r)) * (x₆ * r - x₄ * m) - (x₆ * (x₄ * m) - x₄ * (x₆ * r)) * (x₃ * r - x₁ * m))) -
    ((x₃ - x₁) * (x₆ * r - x₄ * m) - (x₆ - x₄) * (x₃ * r - x₁ * m)) *
      (((x₂ * (x₃ * r) - x₃ * (x₂ * n)) * (x₅ - x₆) - (x₅ * (x₆ * r) - x₆ * (x₅ * n)) * (x₂ - x₃)) * ((x₁ * (x₂ * n) - x₂ * (x₁ * m)) * (x₄ * m - x₅ * n) - (x₄ * (x₅ * n) - x₅ * (x₄ * m)) * (x₁ * m - x₂ * n)) -
       ((x₁ * (x₂ * n) - x₂ * (x₁ * m)) * (x₄ - x₅) - (x₄ * (x₅ * n) - x₅ * (x₄ * m)) * (x₁ - x₂)) * ((x₂ * (x₃ * r) - x₃ * (x₂ * n)) * (x₅ * n - x₆ * r) - (x₅ * (x₆ * r) - x₆ * (x₅ * n)) * (x₂ * n - x₃ * r))) +
    ((x₁ - x₂) * (x₄ * m - x₅ * n) - (x₄ - x₅) * (x₁ * m - x₂ * n)) *
      (((x₂ * (x₃ * r) - x₃ * (x₂ * n)) * (x₅ - x₆) - (x₅ * (x₆ * r) - x₆ * (x₅ * n)) * (x₂ - x₃)) * ((x₃ * (x₁ * m) - x₁ * (x₃ * r)) * (x₆ * r - x₄ * m) - (x₆ * (x₄ * m) - x₄ * (x₆ * r)) * (x₃ * r - x₁ * m)) -
       ((x₃ * (x₁ * m) - x₁ * (x₃ * r)) * (x₆ - x₄) - (x₆ * (x₄ * m) - x₄ * (x₆ * r)) * (x₃ - x₁)) * ((x₂ * (x₃ * r) - x₃ * (x₂ * n)) * (x₅ * n - x₆ * r) - (x₅ * (x₆ * r) - x₆ * (x₅ * n)) * (x₂ * n - x₃ * r))) = 0 := by
  ring

/-- The incidence graph of the configuration of Desargues. Points are 0 (the centre), 1 to 3 and 4 to 6 (the triangles), 7 to 9 (on the axis). Lines are 10 to 19. -/
def desargues : SimpleGraph (Fin 20) := ofList [(0,10),(1,10),(4,10),(0,11),(2,11),(5,11),(0,12),(3,12),(6,12),(2,13),(3,13),(7,13),(5,14),(6,14),(7,14),
  (3,15),(1,15),(8,15),(6,16),(4,16),(8,16),(1,17),(2,17),(9,17),(4,18),(5,18),(9,18),(7,19),(8,19),(9,19)] (by decide)
instance : DecidableRel desargues.Adj := inferInstanceAs (DecidableRel (ofList _ _).Adj)
theorem desargues_noFour : NoFour desargues := ofList_noFour (by decide +kernel)

/-- The theorem of Desargues, with the centre at the origin. -/
theorem desargues_origin {K : Type*} [Field K] (a b : Fin 20 → K) (n : ∀ i j : Fin 20, i ≠ j → (i.val < 10 ↔ j.val < 10) → a i - a j ≠ 0) (o1 : a 0 = 0) (o2 : b 0 = 0)
    (e' : ∀ i j, desargues.Adj i j → ¬ ((i = 9 ∧ j = 19) ∨ (i = 19 ∧ j = 9)) → b i + b j = a i * a j) : b 9 + b 19 = a 9 * a 19 := by
  obtain ⟨p1, q1, d1⟩ := meet (e' 2 13 (by decide) (by decide)) (e' 3 13 (by decide) (by decide)) (e' 5 14 (by decide) (by decide)) (e' 6 14 (by decide) (by decide)) (e' 7 13 (by decide) (by decide)) (e' 7 14 (by decide) (by decide))
  obtain ⟨p2, q2, d2⟩ := meet (e' 3 15 (by decide) (by decide)) (e' 1 15 (by decide) (by decide)) (e' 6 16 (by decide) (by decide)) (e' 4 16 (by decide) (by decide)) (e' 8 15 (by decide) (by decide)) (e' 8 16 (by decide) (by decide))
  obtain ⟨p3, q3, d3⟩ := meet (e' 1 17 (by decide) (by decide)) (e' 2 17 (by decide) (by decide)) (e' 4 18 (by decide) (by decide)) (e' 5 18 (by decide) (by decide)) (e' 9 17 (by decide) (by decide)) (e' 9 18 (by decide) (by decide))
  refine last (e' 7 19 (by decide) (by decide)) (e' 8 19 (by decide) (by decide)) (fun h => n 7 8 (by decide) (by decide) (sub_eq_zero.2 h)) (triple ?_ ?_ ?_ p1 q1 p2 q2 p3 q3 ?_)
  · rw [d1]; exact mul_ne_zero (mul_ne_zero (n _ _ (by decide) (by decide)) (n _ _ (by decide) (by decide))) (n _ _ (by decide) (by decide))
  · rw [d2]; exact mul_ne_zero (mul_ne_zero (n _ _ (by decide) (by decide)) (n _ _ (by decide) (by decide))) (n _ _ (by decide) (by decide))
  · rw [d3]; exact mul_ne_zero (mul_ne_zero (n _ _ (by decide) (by decide)) (n _ _ (by decide) (by decide))) (n _ _ (by decide) (by decide))
  · have t : ∀ i j, desargues.Adj 0 j → desargues.Adj i j → j ≠ 19 → b i = a i * a j := fun i j h h' hj => by
      have hj' : j ≠ 9 := by rintro rfl; revert h; decide
      linear_combination e' i j h' (by simp [hj, hj']) - e' 0 j h (by simp [hj, hj']) + o2 - a j * o1
    rw [t 1 10 (by decide) (by decide) (by decide), t 4 10 (by decide) (by decide) (by decide), t 2 11 (by decide) (by decide) (by decide), t 5 11 (by decide) (by decide) (by decide),
      t 3 12 (by decide) (by decide) (by decide), t 6 12 (by decide) (by decide) (by decide)]
    exact desargues_identity _ _ _ _ _ _ _ _ _

theorem desargues_forced : Forced desargues 9 19 := by
  refine forced_of fun p pp a b inj e => ?_
  have := Fact.mk pp
  have side : ∀ i j, desargues.Adj i j → (i.val < 10 ∧ ¬ j.val < 10) ∨ (¬ i.val < 10 ∧ j.val < 10) := by decide
  have := desargues_origin (fun i => if i.val < 10 then a i - a 0 else a i) (fun i => if i.val < 10 then b i - b 0 else b i + b 0 - a 0 * a i)
    (fun i j h h' => by
      by_cases hj : j.val < 10
      · simp only [ite_eq_left (h'.2 hj), ite_eq_left hj]; intro l; exact h (inj (by linear_combination l))
      · simp only [ite_eq_right (mt h'.1 hj), ite_eq_right hj]; intro l; exact h (inj (by linear_combination l)))
    (by simp) (by simp) (fun i j h h' => by
      rcases side i j h with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · simp only [ite_eq_left h1, ite_eq_right h2]; linear_combination e i j h h'
      · simp only [ite_eq_right h1, ite_eq_left h2]; linear_combination e i j h h')
  simp only [show (9 : Fin 20).val < 10 by decide, ite_true, show ¬ (19 : Fin 20).val < 10 by decide, ite_false] at this
  linear_combination this

/-- **The incidence graph of the configuration of Desargues is not countable.** -/
theorem desargues_not_countable : ¬ IsCountable desargues := forced_not_countable desargues_noFour ⟨SimpleGraph.Copy.id _⟩ (by decide) desargues_forced
end Countable

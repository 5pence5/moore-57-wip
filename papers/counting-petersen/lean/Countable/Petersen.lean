import Countable.Meet
/-! # The Petersen graph is not countable -/
set_option linter.unusedSectionVars false
namespace Countable
open Finset

/-- The last line of a Petersen graph in coordinates. -/
theorem closing {K : Type*} [Field K] {u v β β' γ γ' x b c r u' v' β₁ β₁' γ₁ γ₁' x' b' c' r' : K}
    (h1 : u' + β₁ = u * β) (h2 : β₁ + γ₁ = β * γ) (h3 : γ₁ + v' = γ * v) (h4 : v' + β₁' = v * β') (h5 : β₁' + γ₁' = β' * γ') (h6 : γ₁' + u' = γ' * u)
    (x1 : x' + u' = x * u) (x2 : x' + v' = x * v) (b1 : b' + β₁ = b * β) (b2 : b' + β₁' = b * β') (c1 : c' + γ₁ = c * γ) (c2 : c' + γ₁' = c * γ')
    (r1 : r' + b' = r * b) (r2 : r' + c' = r * c) (n1 : γ ≠ β') (n2 : u ≠ v) : x' + r' = x * r := by
  have hβ : β₁ = u * β - u' := by linear_combination h1
  have hγ' : γ₁' = γ' * u - u' := by linear_combination h6
  have hγ : γ₁ = β * γ - u * β + u' := by linear_combination h2 - h1
  have hβ' : β₁' = β' * γ' - γ' * u + u' := by linear_combination h5 - h6
  have hv : v' = γ * v - β * γ + u * β - u' := by linear_combination h3 - h2 + h1
  subst hβ hγ' hγ hβ' hv
  have hx : x' = x * u - u' := by linear_combination x1
  have hb : b' = b * β - u * β + u' := by linear_combination b1
  have hc : c' = c * γ - β * γ + u * β - u' := by linear_combination c1
  subst hx hb hc
  have key : (γ - β') * (u - v) * (x * u - u' + r' - x * r) = 0 := by
    grind
  have := (mul_eq_zero.1 key).resolve_left (mul_ne_zero (sub_ne_zero.2 n1) (sub_ne_zero.2 n2))
  linear_combination this

/-- The Petersen graph. The points 1 to 6 form a 6-cycle, 0 is joined to 1 and 4, 7 to 2 and 5, 8 to 3 and 6, and 9 to 0, 7 and 8. -/
def petersen : SimpleGraph (Fin 10) := ofList [(1, 2), (2, 3), (3, 4), (4, 5), (5, 6), (6, 1), (0, 1), (0, 4), (7, 2), (7, 5), (8, 3), (8, 6), (9, 7), (9, 8), (0, 9)] (by decide)

instance : DecidableRel petersen.Adj := inferInstanceAs (DecidableRel (ofList _ _).Adj)
theorem petersen_noFour : NoFour petersen := ofList_noFour (by decide +kernel)

/-- A check of the definition: any two different points that are not joined have exactly one common neighbour, and every point has three neighbours. -/
theorem petersen_check : (∀ x, (univ.filter fun y => petersen.Adj x y).card = 3) ∧ ∀ x y, x ≠ y → ¬ petersen.Adj x y → (univ.filter fun z => petersen.Adj x z ∧ petersen.Adj y z).card = 1 := by
  decide +kernel

theorem petersen_forced : Forced petersen 0 9 := by
  refine forced_of fun p pp a b inj e => ?_
  have := Fact.mk pp
  have a0 : ∀ i j, petersen.Adj i j → ¬ ((i = 0 ∧ j = 9) ∨ (i = 9 ∧ j = 0)) → b i + b j = a i * a j := e
  exact closing (a0 1 2 (by decide) (by decide)) (a0 2 3 (by decide) (by decide)) (a0 3 4 (by decide) (by decide)) (a0 4 5 (by decide) (by decide)) (a0 5 6 (by decide) (by decide)) (a0 6 1 (by decide) (by decide))
    (a0 0 1 (by decide) (by decide)) (a0 0 4 (by decide) (by decide)) (a0 7 2 (by decide) (by decide)) (a0 7 5 (by decide) (by decide)) (a0 8 3 (by decide) (by decide)) (a0 8 6 (by decide) (by decide))
    (a0 9 7 (by decide) (by decide)) (a0 9 8 (by decide) (by decide)) (inj.ne (by decide)) (inj.ne (by decide))

/-- **No graph without 4-cycles that contains the Petersen graph is countable.** -/
theorem not_countable {W : Type} [Fintype W] {F : SimpleGraph W} (hF : NoFour F) (hP : petersen.IsContained F) : ¬ IsCountable F :=
  forced_not_countable hF hP (by decide) petersen_forced

/-- **The Petersen graph is not countable.** This answers half of Open Problem 2.17 of Conlon, Fox, Sudakov and Zhao. -/
theorem petersen_not_countable : ¬ IsCountable petersen := not_countable petersen_noFour ⟨SimpleGraph.Copy.id _⟩
end Countable

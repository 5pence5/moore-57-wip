import Countable.Forced
/-! # Meeting points of lines in coordinates -/
set_option linter.unusedSectionVars false
namespace Countable
open Finset

section
variable {K : Type*} [Field K]

/-- The point where the line `m, k` through `A`, `B` meets the line `m', k'` through `C`, `D`. -/
theorem meet {xA yA xB yB xC yC xD yD p q m k m' k' : K} (hA : yA + k = xA * m) (hB : yB + k = xB * m) (hC : yC + k' = xC * m') (hD : yD + k' = xD * m')
    (h : q + k = p * m) (h' : q + k' = p * m') :
    ((xA - xB) * (yC - yD) - (xC - xD) * (yA - yB)) * p = (xA * yB - xB * yA) * (xC - xD) - (xC * yD - xD * yC) * (xA - xB) ∧
    ((xA - xB) * (yC - yD) - (xC - xD) * (yA - yB)) * q = (xA * yB - xB * yA) * (yC - yD) - (xC * yD - xD * yC) * (yA - yB) ∧
    ((xA - xB) * (yC - yD) - (xC - xD) * (yA - yB)) = (xA - xB) * (xC - xD) * (m' - m) := by
  have a : yA = xA * m - k := by linear_combination hA
  have b : yB = xB * m - k := by linear_combination hB
  have c : yC = xC * m' - k' := by linear_combination hC
  have d : yD = xD * m' - k' := by linear_combination hD
  have e : q = p * m - k := by linear_combination h
  subst a b c d e
  refine ⟨?_, ?_, by ring⟩
  · linear_combination (-(xA - xB) * (xC - xD)) * h'
  · linear_combination (-(xA - xB) * (xC - xD) * m) * h'

/-- A point on the line through two others. -/
theorem last {x₁ y₁ x₂ y₂ x₃ y₃ m k : K} (h₁ : y₁ + k = x₁ * m) (h₂ : y₂ + k = x₂ * m) (n : x₁ ≠ x₂)
    (h : (x₂ - x₁) * (y₃ - y₁) - (x₃ - x₁) * (y₂ - y₁) = 0) : y₃ + k = x₃ * m := by
  have : (x₂ - x₁) * (y₃ + k - x₃ * m) = 0 := by linear_combination h + (x₂ - x₃) * h₁ + (x₃ - x₁) * h₂
  exact sub_eq_zero.1 ((mul_eq_zero.1 this).resolve_left (sub_ne_zero.2 n.symm))

/-- Three points given by homogeneous coordinates. -/
theorem triple {d₁ d₂ d₃ p₁ q₁ p₂ q₂ p₃ q₃ P₁ Q₁ P₂ Q₂ P₃ Q₃ : K} (n₁ : d₁ ≠ 0) (n₂ : d₂ ≠ 0) (n₃ : d₃ ≠ 0) (h₁ : d₁ * p₁ = P₁) (k₁ : d₁ * q₁ = Q₁)
    (h₂ : d₂ * p₂ = P₂) (k₂ : d₂ * q₂ = Q₂) (h₃ : d₃ * p₃ = P₃) (k₃ : d₃ * q₃ = Q₃) (h : d₁ * (P₂ * Q₃ - P₃ * Q₂) - d₂ * (P₁ * Q₃ - P₃ * Q₁) + d₃ * (P₁ * Q₂ - P₂ * Q₁) = 0) :
    (p₂ - p₁) * (q₃ - q₁) - (p₃ - p₁) * (q₂ - q₁) = 0 := by
  subst h₁ k₁ h₂ k₂ h₃ k₃
  have : d₁ * d₂ * d₃ * ((p₂ - p₁) * (q₃ - q₁) - (p₃ - p₁) * (q₂ - q₁)) = 0 := by linear_combination h
  exact (mul_eq_zero.1 this).resolve_left (mul_ne_zero (mul_ne_zero n₁ n₂) n₃)
end

end Countable

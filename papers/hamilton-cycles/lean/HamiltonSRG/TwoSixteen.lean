import HamiltonSRG.TwoWeight

/-! # The weights for 16 vertices -/

namespace HamSRG
open Finset

/-- The weights for 16 vertices: distance less three. -/
theorem weight_16 (B : Finset ℕ) (ne : B.Nonempty) (lt : ∀ x ∈ B, x < 5) :
    S 5 (fun g => (g : ℤ) - 3) B + 2 * 4 * #B ≤ 2 * (4 + ((sp B ne : ℤ) + 1)) := by
  have all : ∀ B ∈ (range 5).powerset, ∀ ne : B.Nonempty,
      S 5 (fun g => (g : ℤ) - 3) B + 2 * 4 * #B ≤ 2 * (4 + ((sp B ne : ℤ) + 1)) := by
    decide +kernel
  exact all B (mem_powerset.2 fun x hx => mem_range.2 (lt x hx)) ne

theorem S_W5 : S 5 (fun g => (g : ℤ) - 3) (range 5) = -30 := by decide +kernel

end HamSRG

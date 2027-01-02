import MooreWindows.SurgeryMiddle
import MooreWindows.ShortLarge

/-! # Unconditional cycle lengths through 3,195 under the Moore graph axioms -/

namespace MooreWindows.Short.Moore
open Finset
variable {V : Type} [Fintype V] [DecidableEq V] (G : Moore V)

/-- One choice of root and one 56-branch cycle cover the entire middle
range. No different order or partition is needed for a different length. -/
theorem shortAndMiddle (n : ℕ) (lo : 5 ≤ n) (hi : n ≤ 3195) : HasCycle G n := by
  by_cases h : n ≤ 1430
  · exact G.shortCycles n lo h
  obtain ⟨r,_⟩ := card_pos.mp (show 0 < #(univ : Finset V) by rw [card_univ,G.order]; decide)
  obtain ⟨C,hc,_,ha,hN⟩ := G.largeCycle r 0
  exact C.middle _ ha hN hc n (by omega) hi

end MooreWindows.Short.Moore

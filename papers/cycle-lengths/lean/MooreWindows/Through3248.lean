import MooreWindows.TopMany
import MooreWindows.SurgerySingle
import MooreWindows.SurgeryCoverage

/-! # All lengths through 3248 from the graph alone -/
namespace MooreWindows.Short.Moore
open Finset
variable {V : Type} [Fintype V] [DecidableEq V] (G : Moore V)

theorem through3248 (n : ℕ) (lo : 5 ≤ n) (hi : n ≤ 3248) : HasCycle G n := by
  by_cases h : n ≤ 3195
  · exact G.shortAndMiddle _ lo h
  obtain ⟨r,_⟩ := card_pos.mp (show 0 < #(univ : Finset V) by rw [card_univ,G.order]; decide)
  obtain ⟨R⟩ := Route.exists_route G r (S := univ) (by rw [card_univ,Fintype.card_fin]; decide)
  obtain ⟨L,sys⟩ := R.system
  match L with
  | [] => exact absurd (R.limit sys).1 (by simp)
  | [C] => exact R.topSingle sys n (by omega) hi
  | C::D::L => exact R.topMany sys n (by omega) hi

end MooreWindows.Short.Moore

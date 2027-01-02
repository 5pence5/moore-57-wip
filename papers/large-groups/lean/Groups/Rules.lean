import Mathlib

/-! # The rules of the game -/

namespace Chase
open Finset

section
variable {V I : Type} (M : V → V → Prop)

/-- The cops, at `c` and about to move, can catch the robber at `x` within `t` rounds. In a round
the cops move, then the robber. The game stops as soon as a cop and the robber share a vertex. -/
def Win : ℕ → (I → V) → V → Prop
  | 0, c, x => ∃ i, c i = x
  | t + 1, c, x => (∃ i, c i = x) ∨ ∃ c' : I → V, (∀ i, M (c i) (c' i)) ∧
      ((∃ i, c' i = x) ∨ ∀ y, M x y → Win t c' y)

/-- The cops `I` choose starting vertices, then the robber chooses one, and the cops win. -/
def CopsWin (I : Type) : Prop := ∃ c : I → V, ∀ x, ∃ t, Win M t c x

end

/-- A move on a hypergraph: stay, or go to a vertex of a common hyperedge. -/
def HMove {V : Type} (H : Set (Finset V)) (a b : V) : Prop := a = b ∨ ∃ e ∈ H, a ∈ e ∧ b ∈ e

end Chase

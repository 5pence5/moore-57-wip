import HamiltonSRG.MooreMain

/-! # The conjecture of Brouwer and Haemers (2008), up to the case `μ = 2` -/

namespace HamSRG
open SimpleGraph

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
variable {v k l μ : ℕ}

/-- A connected strongly regular graph on at least three vertices has a Hamilton cycle exactly when
it is not the Petersen graph, provided this holds for `μ = 2`. -/
theorem isHamiltonian_iff_of_two (two : G.IsSRGWith v k l 2 → G.IsHamiltonian)
    (hs : G.IsSRGWith v k l μ) (hc : G.Connected) (hv : 3 ≤ v) :
    G.IsHamiltonian ↔ ¬ Nonempty (Petersen ≃g G) := by
  refine ⟨fun h ⟨e⟩ => petersen_not e h, fun h => ?_⟩
  rcases (by omega : μ = 0 ∨ μ = 1 ∨ μ = 2 ∨ 3 ≤ μ) with rfl | rfl | rfl | h3
  · exact isHamiltonian_of_three_le (v := v) (k := k) (l := l) (μ := 3)
      ⟨hs.card, hs.regular, hs.of_adj,
        fun x z ne na => absurd (complete_of_zero hs hc x z ne) na⟩ le_rfl hv
  · exact (isHamiltonian_or_petersen hs hv).resolve_right h
  · exact two hs
  · exact isHamiltonian_of_three_le hs h3 hv

end HamSRG

import HamiltonSRG.All
import HamiltonSRG.Two352

/-! # The conjecture of Brouwer and Haemers (2008) -/

namespace HamSRG
open SimpleGraph

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
variable {v k l μ : ℕ}

/-- **Theorem.** A connected strongly regular graph on at least three vertices has a Hamilton
cycle exactly when it is not the Petersen graph. -/
theorem isHamiltonian_iff (hs : G.IsSRGWith v k l μ) (hc : G.Connected) (hv : 3 ≤ v) :
    G.IsHamiltonian ↔ ¬ Nonempty (Petersen ≃g G) :=
  isHamiltonian_iff_of_two (fun h => isHamiltonian_two h hv) hs hc hv

end HamSRG

#print axioms HamSRG.isHamiltonian_iff

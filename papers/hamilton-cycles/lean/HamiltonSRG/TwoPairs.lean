import HamiltonSRG.TwoTight

/-! # μ = 2, part 10: what no loss means on 352 vertices -/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace HamSRG
open SimpleGraph Finset

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

namespace Setup
variable (m : Setup G 26)

/-- An empty position that loses nothing: after an occupied position it starts at rank `0` and,
if the next position is occupied too, it is a restart; after an empty one the next is occupied. -/
theorem zs {t : ℕ} (hz : m.loss 1 t = 0) (nt : ¬ m.N t) (nS : ¬ m.IsS t) :
    (m.N (pv m.L t) → m.lo (pv m.L t) = 0 ∧ (m.N (nx m.L t) → m.IsZ1 t)) ∧
      (¬ m.N (pv m.L t) → m.N (nx m.L t)) := by
  have l0 := m.lo_nonneg (pv m.L t)
  have l1 := m.hi_le (nx m.L t) (by norm_num)
  have l2 := m.lo_nonneg (nx m.L t)
  unfold loss cap step move at hz
  rw [if_neg nt, if_neg nt, if_neg nt] at hz
  push_cast at hz l1
  refine ⟨fun a => ?_, fun a => ?_⟩
  · rw [if_pos a, if_pos a] at hz
    by_cases b : m.N (nx m.L t)
    · rw [if_pos b, if_pos b] at hz
      by_cases z : m.lo (pv m.L t) < m.hi (nx m.L t)
      · have Z : m.IsZ1 t := ⟨nt, nS, a, b, z⟩
        rw [if_pos (Or.inr Z)] at hz
        exact ⟨by omega, fun _ => Z⟩
      · have Z : ¬ m.IsZ1 t := fun h => z h.2.2.2.2
        rw [if_neg (by tauto)] at hz
        omega
    · rw [if_neg b, if_neg b] at hz
      have Z : ¬ m.IsZ1 t := fun h => b h.2.2.2.1
      rw [if_neg (by tauto)] at hz
      exact ⟨by omega, fun h => absurd h b⟩
  · rw [if_neg a, if_neg a] at hz
    have Z : ¬ m.IsZ1 t := fun h => a h.2.2.1
    rw [if_neg (by tauto)] at hz
    by_contra b
    rw [if_neg b, if_neg b] at hz
    omega

end Setup
end HamSRG

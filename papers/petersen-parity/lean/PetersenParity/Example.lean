import PetersenParity.Main
/-! # The hypotheses of Theorem 1.1 are satisfied by the Petersen graph -/
namespace PetersenParity

set_option synthInstance.maxHeartbeats 400000 in
set_option synthInstance.maxSize 2000 in
theorem petersen_moore : Moore petersen 3 where
  regular := by unfold SimpleGraph.IsRegularOfDegree; decide +kernel
  tri := by
    have : ∀ x y z, petersen.Adj x y → petersen.Adj y z → petersen.Adj z x → False := by
      decide +kernel
    exact fun {x y z} => this x y z
  ex := by
    have : ∀ p q, p ≠ q → ¬ petersen.Adj p q → ∃ w, petersen.Adj w p ∧ petersen.Adj w q := by
      decide +kernel
    exact fun {p q} => this p q
  uniq := by
    have : ∀ p q, p ≠ q → ∀ w, petersen.Adj w p → petersen.Adj w q → ∀ w', petersen.Adj w' p →
        petersen.Adj w' q → w = w' := by decide +kernel
    exact fun {p q w w'} h h1 h2 h3 h4 => this p q h w h1 h2 w' h3 h4

theorem petersen_six_cycles : SixCyclesInPetersen petersen := fun c _ _ =>
  ⟨SimpleGraph.Hom.id, Function.injective_id, fun i => ⟨c i, rfl⟩⟩

end PetersenParity

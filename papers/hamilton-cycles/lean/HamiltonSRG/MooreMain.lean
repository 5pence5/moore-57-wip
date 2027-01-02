import HamiltonSRG.OneMain
import HamiltonSRG.MoorePetersen

/-! # All strongly regular graphs with `μ = 1` -/

namespace HamSRG
open SimpleGraph Finset

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
variable {v k l : ℕ}

/-- **`μ = 1`.** A strongly regular graph with `μ = 1` has a Hamilton cycle, unless it is the
Petersen graph. -/
theorem isHamiltonian_or_petersen (hs : G.IsSRGWith v k l 1) (hv : 3 ≤ v) :
    G.IsHamiltonian ∨ Nonempty (Petersen ≃g G) := by
  rcases Nat.eq_zero_or_pos l with rfl | hl
  swap
  · exact Or.inl (isHamiltonian_one hs hl hv)
  by_cases h : ∃ x z, x ≠ z ∧ ¬ G.Adj x z
  swap
  · push Not at h
    exact Or.inl (isHamiltonian_of_three_le (v := v) (k := k) (l := 0) (μ := 3)
      ⟨hs.card, hs.regular, hs.of_adj, fun x z ne na => absurd (h x z ne) na⟩ le_rfl hv)
  obtain ⟨x, z, ne, na⟩ := h
  obtain ⟨w, wx, wz⟩ := one_ex hs ne na
  have k2 : 2 ≤ k := by
    rw [← hs.regular.degree_eq w, ← G.card_neighborFinset_eq_degree]
    exact one_lt_card.2 ⟨x, by simpa using wx, z, by simpa using wz, ne⟩
  have M := moore_of hs
  obtain ⟨hv', rfl | rfl | rfl | rfl⟩ := moore_degrees hs k2 (by omega)
  · exact Or.inl (ham_two M (hs.card.trans hv'))
  · exact Or.inr (petersen_unique M (hs.card.trans hv'))
  · exact Or.inl (ham_seven M (hs.card.trans hv'))
  · exact Or.inl (ham_57 M (hs.card.trans hv'))

/-- A connected strongly regular graph with `μ = 0` is complete. -/
theorem complete_of_zero (hs : G.IsSRGWith v k l 0) (hc : G.Connected) (x z : V) (ne : x ≠ z) :
    G.Adj x z := by
  have key : ∀ {a b : V} (p : G.Walk a b), a = b ∨ G.Adj a b := by
    intro a b p
    induction p with
    | nil => exact Or.inl rfl
    | @cons a c b h p ih =>
      rcases ih with rfl | ih
      · exact Or.inr h
      by_cases e : a = b
      · exact Or.inl e
      by_contra na
      have := hs.of_not_adj e (fun h => na (Or.inr h))
      rw [Fintype.card_eq_zero_iff] at this
      exact this.false ⟨c, h, ih.symm⟩
  obtain ⟨p⟩ := hc.preconnected x z
  exact (key p).resolve_left ne

end HamSRG

#print axioms HamSRG.isHamiltonian_or_petersen
#print axioms HamSRG.petersen_not

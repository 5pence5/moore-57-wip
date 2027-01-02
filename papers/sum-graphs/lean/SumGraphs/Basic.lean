import Mathlib
/-! # Sum graphs

Let `S` be a set in a finite abelian group. In the sum graph of `S`, two different elements `x` and `y` are joined if `x + y` is in `S`. -/
set_option linter.unusedSectionVars false
namespace SumGraphs
open Finset

variable {Γ : Type*} [AddCommGroup Γ]

/-- Two different elements are joined if their sum is in `S`. -/
def sumGraph (S : Finset Γ) : SimpleGraph Γ where
  Adj x y := x ≠ y ∧ x + y ∈ S
  symm := ⟨fun x y h => ⟨h.1.symm, by rw [add_comm]; exact h.2⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

variable [Fintype Γ] [DecidableEq Γ]

theorem double_bijective (odd : Odd (Fintype.card Γ)) : Function.Bijective fun x : Γ => x + x := by
  have := (Nat.card_eq_fintype_card (α := Γ) ▸ odd : Odd (Nat.card Γ))
  have h := (nsmulCoprime (G := Γ) (n := 2) (Nat.Coprime.symm (Nat.coprime_two_left.2 this))).bijective
  convert h using 2 with x
  simp [two_nsmul]

end SumGraphs

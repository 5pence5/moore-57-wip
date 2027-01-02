import MooreWindows.Walk

/-!
# A lower bound for the proportion of good cyclic orders

Fix one branch as the origin. An order is good if at most three leaves
return in one lap. The expectation estimate and the fact that a bad
order costs at least four returns give a proportion of at least 17/500.
-/

namespace MooreWindows.Laps
open Finset
noncomputable section
variable {I : Type} [DecidableEq I] (G : Fibres I)

def goodOrders (i : I) (R : Finset I) :=
  (orders R).filter (fun l => singles G i l ≤ 3)

/-- The exact 3.4 percent bound with the denominator cleared. -/
theorem good_proportion {R : Finset I} (hr : 53 ≤ #R) {i : I} (hi : i ∉ R) :
    17 * #(orders R) ≤ 500 * #(goodOrders G i R) := by
  have h := sum_le_sum (s := orders R) (f := fun _ => (4 : ℚ))
    (g := fun l => (singles G i l : ℚ) + if singles G i l ≤ 3 then 4 else 0)
    (fun l _ => by
      split
      · exact le_add_of_nonneg_left (by positivity)
      · rw [add_zero]
        exact_mod_cast (show 4 ≤ singles G i l by omega))
  rw [sum_const,nsmul_eq_mul,sum_add_distrib,← sum_filter,sum_const,nsmul_eq_mul] at h
  have h' : 17 * ((orders R).card : ℚ) ≤ 500 * ((goodOrders G i R).card : ℚ) := by
    unfold goodOrders
    linarith only [h,expectation G hr hi]
  exact_mod_cast h'

/-- Among all cyclic orders of 57 branches with fixed origin, at least
3.4 percent qualify. The orders here still distinguish direction. -/
theorem good_57 [Fintype I] (hI : Fintype.card I = 57) (i : I) :
    17 * Nat.factorial 56 ≤ 500 * #(goodOrders G i (univ.erase i)) := by
  have n : #(univ.erase i) = 56 := by rw [card_erase_of_mem (mem_univ i),card_univ,hI]
  have h := good_proportion G (R := univ.erase i) (by omega) (notMem_erase i _)
  rwa [order_size,n] at h

end
end MooreWindows.Laps

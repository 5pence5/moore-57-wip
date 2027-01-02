import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
# Degree parities on connected switch graphs

Here 'R' is the set of reachable parity differences. Addition corresponds to
symmetric difference of choices in independent slots. Reachability is proved
on a graph supplied with walks to a root, without a spanning tree algorithm.
-/
namespace ConnectedSwitches
open Finset
abbrev Bit := ZMod 2

variable {V : Type*} [DecidableEq V]

def unitAt (x : V) : V → Bit := fun y => if y = x then 1 else 0

inductive Walk (E : V → V → Prop) (root : V) : V → Prop where
  | start : Walk E root root
  | step {x y} : Walk E root x → E x y → Walk E root y

private theorem twice (a : Bit) : a + a = 0 := by
  have h : (2 : Bit) = 0 := by decide
  rw [← two_mul, h, zero_mul]

theorem pathPair (R : Set (V → Bit)) (zero : 0 ∈ R)
    (plus : ∀ a ∈ R, ∀ b ∈ R, a + b ∈ R)
    (E : V → V → Prop) (flip : ∀ x y, E x y → unitAt x + unitAt y ∈ R)
    (root x : V) (p : Walk E root x) : unitAt root + unitAt x ∈ R := by
  induction p with
  | start =>
    have eq : unitAt root + unitAt root = 0 := by
      funext v
      exact twice _
    rw [eq]
    exact zero
  | @step a b _ e ih =>
    have eq : unitAt a + unitAt a = 0 := by
      funext v
      exact twice _
    have h := plus _ ih _ (flip _ _ e)
    rw [← add_assoc, add_assoc (unitAt root), eq, add_zero] at h
    exact h

theorem connectedSums [Fintype V] (R : Set (V → Bit)) (zero : 0 ∈ R)
    (plus : ∀ a ∈ R, ∀ b ∈ R, a + b ∈ R)
    (E : V → V → Prop) (flip : ∀ x y, E x y → unitAt x + unitAt y ∈ R)
    (root : V) (connected : ∀ x, Walk E root x)
    (d : V → Bit) (even : ∑ x, d x = 0) : d ∈ R := by
  let f : V → V → Bit := fun x y => d x * (unitAt root y + unitAt x y)
  have hmem (x : V) : f x ∈ R := by
    have bitCases : ∀ z : Bit, z = 0 ∨ z = 1 := by decide
    rcases bitCases (d x) with h | h
    · have eq : f x = 0 := by funext y; simp [f, h]
      rw [eq]
      exact zero
    · have eq : f x = unitAt root + unitAt x := by funext y; simp [f, h]
      rw [eq]
      exact pathPair R zero plus E flip root x (connected x)
  have sums (S : Finset V) : (∑ x ∈ S, f x) ∈ R := by
    induction S using Finset.induction_on with
    | empty => simpa only [Finset.sum_empty] using zero
    | @insert a s ha ih =>
      rw [Finset.sum_insert ha]
      exact plus _ (hmem a) _ ih
  have eq : (∑ x, f x) = d := by
    funext y
    have evaluate (S : Finset V) : (∑ x ∈ S, f x) y = ∑ x ∈ S, f x y := by
      induction S using Finset.induction_on with
      | empty => simp
      | @insert a s ha ih =>
        rw [Finset.sum_insert ha, Finset.sum_insert ha, Pi.add_apply, ih]
    rw [evaluate]
    simp only [f, mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, even, zero_mul, zero_add]
    simp [unitAt, mul_ite]
  rw [← eq]
  exact sums univ

end ConnectedSwitches
#print axioms ConnectedSwitches.pathPair
#print axioms ConnectedSwitches.connectedSums

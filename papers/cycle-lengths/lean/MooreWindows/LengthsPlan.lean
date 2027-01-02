import MooreWindows.Base

/-!
# Number of cycles in a lap partition

A cycle going round h times consumes h leaves of the first branch.
At most three cycles cost only one leaf, all the others cost at least two.
-/
namespace MooreWindows.Lengths

structure Partition (hs : List ℕ) : Prop where
  positive : ∀ h ∈ hs, 1 ≤ h
  total : hs.sum = 56
  few : hs.count 1 ≤ 3

namespace Partition
variable {hs : List ℕ} (P : Partition hs)

theorem separate (xs : List ℕ) (hp : ∀ h ∈ xs, 1 ≤ h) :
    ∃ ys : List ℕ, (∀ h ∈ ys, 2 ≤ h) ∧ xs.Perm (ys ++ List.replicate (xs.count 1) 1) := by
  induction xs with
  | nil => exact ⟨[],by simp,by simp⟩
  | cons h t ih =>
    obtain ⟨y,hy,he⟩ := ih (fun x hx => hp x (by simp [hx]))
    by_cases hh : h = 1
    · subst h
      rw [List.count_cons_self,List.replicate_succ]
      exact ⟨y,hy,(he.cons 1).trans List.perm_middle.symm⟩
    · have h1 := hp h (by simp)
      rw [List.count_cons,ite_eq_right (by simpa using hh),Nat.add_zero]
      exact ⟨h::y,List.forall_mem_cons.mpr ⟨by omega,hy⟩,he.cons h⟩

theorem lower (xs : List ℕ) (n : ℕ) (hm : ∀ h ∈ xs, n ≤ h) :
    n*xs.length ≤ xs.sum := by
  induction xs with
  | nil => simp
  | cons h t ih =>
    obtain ⟨hh,ht⟩ := List.forall_mem_cons.mp hm
    rw [List.sum_cons, List.length_cons,Nat.mul_add,Nat.mul_one]
    have := ih ht
    omega

include P

theorem count : 2 * hs.length ≤ 56 + hs.count 1 := by
  obtain ⟨ys,hy,he⟩ := separate hs P.positive
  have hl := lower ys 2 hy
  have ht := he.sum_eq
  have hn := he.length_eq
  simp [P.total,List.sum_replicate] at ht hn
  omega

theorem limit : hs.length ≤ 29 := by
  have := P.count
  have := P.few
  omega

end Partition
end MooreWindows.Lengths

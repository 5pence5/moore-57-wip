import Mathlib

/-!
# Counting red sets by size

`∑ S, b ^ #S * F S` is a product when `F` is a product over disjoint blocks. For a large base `b`
the base-`b` digits of the sum are the counts for each size of `S`.
-/

open Finset

namespace Halving

variable {V : Type*} [DecidableEq V] {R : Type*} [CommSemiring R]

lemma sum_split {A B C : Finset V} (h : Disjoint A B) (hC : C = A ∪ B) (F H : Finset V → R) :
    ∑ S ∈ C.powerset, F (S ∩ A) * H (S ∩ B) =
      (∑ S ∈ A.powerset, F S) * ∑ S ∈ B.powerset, H S := by
  subst hC
  rw [sum_mul_sum, ← sum_product']
  refine sum_nbij' (fun S => (S ∩ A, S ∩ B)) (fun P => P.1 ∪ P.2) ?_ ?_ ?_ ?_ ?_
  · intro S _; simp
  · intro P hP
    simp only [mem_product, mem_powerset] at hP ⊢
    exact union_subset_union hP.1 hP.2
  · intro S hS
    simp only [mem_powerset] at hS
    rw [← inter_union_distrib_left]; exact inter_eq_left.2 hS
  · rintro ⟨P, Q⟩ hP
    simp only [mem_product, mem_powerset] at hP
    have h1 : Q ∩ A = ∅ := disjoint_iff_inter_eq_empty.1 (h.symm.mono_left hP.2)
    have h2 : P ∩ B = ∅ := disjoint_iff_inter_eq_empty.1 (h.mono_left hP.1)
    simp only [union_inter_distrib_right, h1, h2, union_empty, empty_union]
    rw [inter_eq_left.2 hP.1, inter_eq_left.2 hP.2]
  · intro S _; rfl

lemma sum_blocks {ι : Type*} [DecidableEq ι] (I : Finset ι) (D : ι → Finset V)
    (hD : ∀ i ∈ I, ∀ j ∈ I, i ≠ j → Disjoint (D i) (D j)) (F : ι → Finset V → R) :
    ∑ S ∈ (I.biUnion D).powerset, ∏ i ∈ I, F i (S ∩ D i) =
      ∏ i ∈ I, ∑ S ∈ (D i).powerset, F i S := by
  induction I using Finset.induction_on with
  | empty => simp
  | insert a I ha ih =>
    have hd : Disjoint (D a) (I.biUnion D) := by
      rw [disjoint_biUnion_right]
      exact fun j hj => hD a (mem_insert_self _ _) j (mem_insert_of_mem hj) fun e => ha (e ▸ hj)
    rw [prod_insert ha, ← ih fun i hi j hj => hD i (mem_insert_of_mem hi) j (mem_insert_of_mem hj),
      ← sum_split hd biUnion_insert (F a) fun S => ∏ i ∈ I, F i (S ∩ D i)]
    refine sum_congr rfl fun S _ => ?_
    rw [prod_insert ha]; congr 1
    refine prod_congr rfl fun i hi => ?_
    rw [inter_assoc, inter_eq_right.2 (subset_biUnion_of_mem D hi)]

/-- Sum over subsets of one vertex together with a block. -/
lemma sum_point {u : V} {C : Finset V} (hu : u ∉ C) (F : Finset V → R) :
    ∑ S ∈ (insert u C).powerset, F S =
      ∑ S ∈ C.powerset, F S + ∑ S ∈ C.powerset, F (insert u S) := sum_powerset_insert hu F

omit [DecidableEq V] in
lemma sum_size (C : Finset V) (g : ℕ → R) :
    ∑ S ∈ C.powerset, g #S = ∑ r ∈ range (#C + 1), (#C).choose r • g r :=
  sum_powerset_apply_card g

/-- Base-`b` digits. -/
lemma digit_sum (b : ℕ) (c : ℕ → ℕ) (hc : ∀ i, c i < b) (m k : ℕ) (hk : k < m) :
    (∑ i ∈ range m, c i * b ^ i) / b ^ k % b = c k := by
  have hb : 0 < b := (Nat.zero_le _).trans_lt (hc 0)
  have small : ∀ k, ∑ i ∈ range k, c i * b ^ i < b ^ k := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [sum_range_succ, pow_succ]
      have := Nat.mul_le_mul_right (b^k) (Nat.succ_le_of_lt (hc k))
      rw [Nat.succ_mul] at this
      nlinarith
  obtain ⟨d, rfl⟩ : ∃ d, m = k + 1 + d := ⟨m - (k+1), by omega⟩
  rw [sum_range_add, sum_range_succ]
  have e : ∑ i ∈ range d, c (k+1+i) * b ^ (k+1+i) =
      b ^ k * (b * ∑ i ∈ range d, c (k+1+i) * b ^ i) := by
    rw [mul_sum, mul_sum]; exact sum_congr rfl fun i _ => by rw [pow_add, pow_succ]; ring
  rw [e, show ∑ i ∈ range k, c i * b ^ i + c k * b ^ k + b ^ k * (b * ∑ i ∈ range d, c (k+1+i) * b ^ i)
      = ∑ i ∈ range k, c i * b ^ i + b ^ k * (c k + b * ∑ i ∈ range d, c (k+1+i) * b ^ i) by ring,
    Nat.add_mul_div_left _ _ (pow_pos hb k), Nat.div_eq_of_lt (small k), zero_add,
    Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (hc k)]

omit [DecidableEq V] in
/-- The digit of a weighted sum over all subsets. -/
theorem count_digit [Fintype V] (b K : ℕ) (F : Finset V → ℕ) (hF : ∀ S, F S ≤ 1)
    (hb : 2 ^ Fintype.card V < b) (hK : K ≤ Fintype.card V) :
    ∑ S ∈ powersetCard K (univ : Finset V), F S =
      (∑ S : Finset V, b ^ #S * F S) / b ^ K % b := by
  set c : ℕ → ℕ := fun i => ∑ S ∈ powersetCard i (univ : Finset V), F S with hc
  have h1 : ∑ S : Finset V, b ^ #S * F S = ∑ i ∈ range (Fintype.card V + 1), c i * b ^ i := by
    rw [← powerset_univ, sum_powerset, card_univ]
    refine sum_congr rfl fun i _ => ?_
    rw [hc, sum_mul]
    exact sum_congr rfl fun S hS => by rw [(mem_powersetCard.1 hS).2, mul_comm]
  rw [h1, digit_sum b c (fun i => ?_) _ K (by omega)]
  refine lt_of_le_of_lt ?_ hb
  calc c i ≤ ∑ S ∈ powersetCard i (univ : Finset V), 1 := sum_le_sum fun S _ => hF S
    _ ≤ ∑ S ∈ (univ : Finset V).powerset, 1 :=
        sum_le_sum_of_subset fun S hS => mem_powerset.2 (mem_powersetCard.1 hS).1
    _ = 2 ^ Fintype.card V := by simp

end Halving

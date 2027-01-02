import MooreWindows.Selection

/-!
# Pentagon incidence

Work with actual objects, each with a five-element support. Different
pentagons with the same support are allowed. The only design input for the
extension formula is 672 completions of each four-set.
-/
namespace MooreWindows
open Finset
variable {I X : Type} [DecidableEq I]

structure Family (I X : Type) where
  items : Finset X
  supp : X → Finset I
  size : ∀ x ∈ items, (supp x).card = 5

namespace Family
variable (F : Family I X)

def num (S : Finset I) : ℤ := ∑ x ∈ F.items, if F.supp x ⊆ S then (1:ℤ) else 0

theorem num_nonneg (S : Finset I) : 0 ≤ F.num S :=
  sum_nonneg fun _ _ => by split <;> decide

theorem num_mono {S T : Finset I} (h : S ⊆ T) : F.num S ≤ F.num T := by
  apply sum_le_sum
  intro x _
  by_cases hx : F.supp x ⊆ S
  · simp [hx,hx.trans h]
  · simp [hx]; split <;> decide

theorem remove (T : Finset I) :
    ∑ a ∈ T, F.num (T.erase a) = ((T.card : ℤ)-5) * F.num T := by
  unfold num
  rw [sum_comm, mul_sum]
  apply sum_congr rfl
  intro x hx
  by_cases h : F.supp x ⊆ T
  · have he : T.filter (fun a => F.supp x ⊆ T.erase a) = T \ F.supp x := by
      ext a; simp [subset_erase,h]
    rw [sum_boole, he, ite_eq_left h, mul_one]
    have := card_sdiff_add_card_eq_card h
    have := F.size x hx
    omega
  · rw [ite_eq_right h, mul_zero]
    exact sum_eq_zero fun a _ => ite_eq_right fun h' => h (h'.trans (erase_subset _ _))

theorem sparsePair {T : Finset I} (ht : #T = 7) (h : F.num T ≤ 7) :
    ∃ a ∈ T, F.num (T.erase a) ≤ 2 ∧ ∃ b ∈ T.erase a, F.num ((T.erase a).erase b) = 0 := by
  obtain ⟨a,ha,h2⟩ : ∃ a ∈ T, F.num (T.erase a) ≤ 2 := by
    by_contra! hn
    have hh := Counts.floorSum (S := T) (f := fun a => F.num (T.erase a)) (n := 3)
      fun a ha => by have := hn a ha; omega
    rw [F.remove, ht] at hh
    omega
  refine ⟨a,ha,h2,?_⟩
  by_contra! hn
  have hh := Counts.floorSum (S := T.erase a) (f := fun b => F.num ((T.erase a).erase b)) (n := 1)
    fun b hb => by have := hn b hb; have := F.num_nonneg ((T.erase a).erase b); omega
  rw [F.remove, card_erase_of_mem ha, ht] at hh
  norm_num at hh
  omega

variable [Fintype I]

def Design := ∀ A : Finset I, #A = 4 →
  ∑ x ∈ F.items, (if A ⊆ F.supp x then (1:ℤ) else 0) = 672

private theorem localCount (S R : Finset I) (hR : #R = 5) :
    (∑ b ∈ outside S, if R ⊆ insert b S then (1:ℤ) else 0) =
      ((outside S).card - (5:ℤ)) * (if R ⊆ S then 1 else 0) +
      ∑ A ∈ S.powersetCard 4, if A ⊆ R then (1:ℤ) else 0 := by
  have he : (S.powersetCard 4).filter (· ⊆ R) = (R ∩ S).powersetCard 4 := by
    ext A
    simp only [mem_filter, mem_powersetCard, subset_inter_iff]
    tauto
  rw [sum_boole, sum_boole, he, card_powersetCard]
  by_cases h : R ⊆ S
  · have ht : (outside S).filter (fun b => R ⊆ insert b S) = outside S :=
      filter_true_of_mem fun b _ => h.trans (subset_insert _ _)
    rw [ht, ite_eq_left h, inter_eq_left.mpr h, hR]
    norm_num [Nat.choose]
  rw [ite_eq_right h, mul_zero, zero_add]
  have hsd : #(R \ S) + #(R ∩ S) = 5 := by rw [card_sdiff_add_card_inter, hR]
  have hn : #(R \ S) ≠ 0 := by
    intro hh
    exact h (sdiff_eq_empty_iff_subset.mp (card_eq_zero.mp hh))
  by_cases h4 : #(R ∩ S) = 4
  · obtain ⟨b,hb⟩ := card_eq_one.mp (show #(R \ S) = 1 by omega)
    have hmem : b ∈ R \ S := by simp [hb]
    have hsub : R ⊆ insert b S := by
      intro a ha
      by_cases hh : a ∈ S
      · exact mem_insert_of_mem hh
      · have hx : a ∈ R \ S := mem_sdiff.mpr ⟨ha, hh⟩
        rw [hb, mem_singleton] at hx
        simp [hx]
    have hd : (outside S).filter (fun i => R ⊆ insert i S) = {b} := by
      ext i
      rw [mem_filter, mem_singleton]
      constructor
      · intro hi
        exact ((mem_insert.mp (hi.2 (mem_sdiff.mp hmem).1)).resolve_right
          (mem_sdiff.mp hmem).2).symm
      · rintro rfl
        exact ⟨out.mpr (mem_sdiff.mp hmem).2,hsub⟩
    simp [hd,h4]
  · have hd : (outside S).filter (fun i => R ⊆ insert i S) = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro i hi
      have hsub : R \ S ⊆ {i} := by
        intro a ha
        exact mem_singleton.mpr ((mem_insert.mp ((mem_filter.mp hi).2
          (mem_sdiff.mp ha).1)).resolve_right (mem_sdiff.mp ha).2)
      have := card_le_card hsub
      rw [card_singleton] at this
      omega
    rw [hd, card_empty, Nat.choose_eq_zero_of_lt (by omega)]

theorem extend (d : F.Design) (S : Finset I) :
    ∑ b ∈ outside S, F.num (insert b S) =
      ((outside S).card - (5:ℤ))*F.num S + (S.card.choose 4 : ℤ)*672 := by
  unfold num
  rw [sum_comm, mul_sum]
  calc
    _ = ∑ x ∈ F.items, (((outside S).card - (5:ℤ)) * (if F.supp x ⊆ S then 1 else 0) +
        ∑ A ∈ S.powersetCard 4, if A ⊆ F.supp x then (1:ℤ) else 0) :=
      sum_congr rfl fun x hx => localCount S _ (F.size x hx)
    _ = _ := by
      rw [sum_add_distrib, sum_comm (s := F.items) (t := S.powersetCard 4)]
      congr 1
      exact (sum_congr rfl (fun A hA => d A (mem_powersetCard.mp hA).2)).trans
        (by rw [sum_const, nsmul_eq_mul, card_powersetCard])

theorem extensionCounts (n : Fintype.card I = 57) (d : F.Design) :
    (∀ S, #S = 4 → ∑ b ∈ outside S, F.num (insert b S) = 672) ∧
    (∀ S, #S = 5 → ∑ b ∈ outside S, F.num (insert b S) = 47 * F.num S + 3360) ∧
    (∀ S, #S = 6 → ∑ b ∈ outside S, F.num (insert b S) = 46 * F.num S + 10080) ∧
    (∀ T, #T = 7 → ∑ a ∈ T, F.num (T.erase a) = 2 * F.num T) := by
  have size (S : Finset I) : #(outside S) = 57 - #S := by
    rw [outside, card_sdiff_of_subset (subset_univ _), card_univ, n]
  refine ⟨?_,?_,?_,?_⟩
  · intro S hs
    have hz : F.num S = 0 := by
      apply sum_eq_zero
      intro x hx
      apply ite_eq_right
      intro h
      have := card_le_card h
      have := F.size x hx
      omega
    rw [F.extend d, hz, hs]
    norm_num
  · intro S hs
    rw [F.extend d, size, hs]
    norm_num [Nat.choose]
  · intro S hs
    rw [F.extend d, size, hs]
    norm_num [Nat.choose]
  · intro T ht
    rw [F.remove, ht]
    norm_num

end Family
end MooreWindows

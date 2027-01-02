import PairCounts.Unique

/-!
# The second list may have any number of sets
-/

set_option linter.unusedSectionVars false

namespace PairCounts

open Finset
open scoped Classical

variable {X ι κ : Type*} [Fintype X] [Fintype ι] [Fintype κ]

theorem match_free {N : ι → Finset X} {N' : κ → Finset X} {M n : ℕ}
    (hM : ∀ i j, i ≠ j → #(N i ∩ N j) ≤ M) (hn : ∀ i, n ≤ #(N i)) (h0 : ∀ j, (N' j).Nonempty) :
    ∀ (m : ℕ) (S : Finset ι) (S' : Finset κ), #S = m →
      (∀ x y, #{i ∈ S | x ∈ N i ∧ y ∈ N i} = #{j ∈ S' | x ∈ N' j ∧ y ∈ N' j}) →
      M * (m + 2) < 2 * n → S.val.map N = S'.val.map N' := by
  intro m
  induction m with
  | zero =>
    intro S S' h1 h _
    have h2 : S' = ∅ := by
      by_contra hc
      obtain ⟨j, hj⟩ := Finset.nonempty_iff_ne_empty.2 hc
      obtain ⟨x, hx⟩ := h0 j
      have h3 := h x x
      rw [card_eq_zero.1 h1, filter_empty, card_empty] at h3
      have h4 : j ∈ ({j ∈ S' | x ∈ N' j ∧ x ∈ N' j} : Finset κ) := mem_filter.2 ⟨hj, hx, hx⟩
      rw [card_eq_zero.1 h3.symm] at h4; simp at h4
    rw [card_eq_zero.1 h1, h2]; rfl
  | succ m ih =>
    intro S S' h1 h hm
    obtain ⟨i, hi, j, hj, hij⟩ : ∃ i ∈ S, ∃ j ∈ S', N i = N' j := by
      by_contra hc; push Not at hc
      have : Nonempty S := by
        obtain ⟨i, hi⟩ := card_pos.1 (by omega : 0 < #S); exact ⟨⟨i, hi⟩⟩
      have h3 := two_mul_le (N := fun i : S => N i) (N' := fun j : S' => N' j) (M := M) (n := n)
        (fun x y => by rw [card_T_sub, card_T_sub, h]) (fun i j => hc i i.2 j j.2)
        (fun i j hij => hM i j (fun h => hij (Subtype.ext h))) (fun i => hn i)
      rw [Fintype.card_coe, h1] at h3; omega
    have e := ih (S.erase i) (S'.erase j) (by rw [card_erase_of_mem hi]; omega) (fun x y => by
        have := h x y
        rw [← insert_erase hi, ← insert_erase hj, filter_insert, filter_insert, hij] at this
        split_ifs at this
        · rw [card_insert_of_notMem (by simp), card_insert_of_notMem (by simp)] at this; omega
        · exact this) (lt_of_le_of_lt (Nat.mul_le_mul_left _ (by omega)) hm)
    rw [← insert_erase hi, ← insert_erase hj, insert_val_of_notMem (notMem_erase _ _),
      insert_val_of_notMem (notMem_erase _ _), Multiset.map_cons, Multiset.map_cons, e, hij]

/-- **The number of sets need not be given.** The second list may have any number of nonempty
sets, of any sizes; equal pair counts already force it to be the first list. -/
theorem unique_free {N : ι → Finset X} {N' : κ → Finset X} {M n : ℕ} (h : SamePairs N N')
    (hM : ∀ i j, i ≠ j → #(N i ∩ N j) ≤ M) (hn : ∀ i, n ≤ #(N i)) (h0 : ∀ j, (N' j).Nonempty)
    (hm : M * (Fintype.card ι + 2) < 2 * n) : ∃ σ : κ ≃ ι, ∀ j, N' j = N (σ j) := by
  have e := match_free hM hn h0 _ univ univ card_univ
    (fun x y => by have := h x y; simpa [T, ← filter_and] using this) hm
  have hc : Fintype.card κ = Fintype.card ι := by
    have := congrArg Multiset.card e; simpa using this.symm
  let τ := Fintype.equivOfCardEq hc
  have h' : ∀ c, #{x | N' (τ.symm x) = c} = #{x | N x = c} := by
    intro c
    have e := congrArg (Multiset.count c) e
    rw [Multiset.count_map, Multiset.count_map] at e
    have e2 : #{x | N' (τ.symm x) = c} = #{j | N' j = c} :=
      card_bij (fun x _ => τ.symm x) (by simp) (by simp) (fun j hj => ⟨τ j, by simpa using hj, by simp⟩)
    rw [e2]
    simpa [card_def, eq_comm] using e.symm
  obtain ⟨σ, hσ⟩ := exists_match (fun i => N' (τ.symm i)) N (fun c => by convert h' c)
  exact ⟨τ.trans σ, fun j => by simp [hσ]⟩

end PairCounts

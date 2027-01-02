import Forced.Graphs

/-!
# Every second family of blocks is a second graph

`S` is a set of pairwise unlinked vertices of a Moore graph of diameter two. Replace the neighbourhoods
of the vertices of `S` by any other sets of the same size that contain every vertex and every pair of
vertices equally often. The result is again a Moore graph.
-/

namespace Few

open Finset Forced
open scoped Classical

variable {V : Type*} [Fintype V] {A B : SimpleGraph V} {S : Finset V} {k m : ℕ}

theorem one (hA : Reg A k 0 1 m) (hm : 1 ≤ m) {x y : V} (h : x ≠ y) (h' : ¬ A.Adj x y) :
    #{u | A.Adj u x ∧ A.Adj u y} = 1 :=
  (hA.non x y h h').resolve_right (by omega)

theorem le_one (hA : Reg A k 0 1 m) (hm : 1 ≤ m) {x y : V} (h : x ≠ y) :
    #{u | A.Adj u x ∧ A.Adj u y} ≤ 1 := by
  by_cases h' : A.Adj x y
  · rw [hA.adj x y h']; omega
  · exact (one hA hm h h').le

/-- A Moore graph has `k² + 1` vertices. -/
theorem order (hA : Reg A k 0 1 m) (hm : 1 ≤ m) (a : V) : Fintype.card V = k ^ 2 + 1 := by
  have h1 : ∑ y ∈ univ.erase a, #{u | A.Adj u a ∧ A.Adj u y} = ∑ u ∈ ({u | A.Adj u a} : Finset V), (k - 1) := by
    have : ∀ y, #{u | A.Adj u a ∧ A.Adj u y} = #{u ∈ ({u | A.Adj u a} : Finset V) | A.Adj u y} := fun y => by
      rw [filter_filter]
    simp only [this]
    refine (sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow (fun u y => A.Adj u y)).symm.trans ?_
    refine sum_congr rfl fun u hu => ?_
    rw [← hA.deg u]
    have e : ({y | A.Adj y u} : Finset V).erase a = bipartiteAbove (fun u y => A.Adj u y) (univ.erase a) u := by
      ext y; simp [bipartiteAbove, A.adj_comm]
    rw [← e, card_erase_of_mem (by simpa [A.adj_comm] using hu)]
  have h2 : ∑ y ∈ univ.erase a, #{u | A.Adj u a ∧ A.Adj u y} = #{y ∈ univ.erase a | ¬ A.Adj y a} := by
    rw [card_filter]
    refine sum_congr rfl fun y hy => ?_
    by_cases h : A.Adj y a
    · rw [hA.adj a y h.symm]; simp [h]
    · rw [one hA hm (ne_of_mem_erase hy).symm (fun h' => h h'.symm)]; simp [h]
  have h3 : #{y ∈ univ.erase a | A.Adj y a} = k := by
    rw [← hA.deg a]; congr 1; ext y; simpa using fun h => h.ne
  have h4 := card_filter_add_card_filter_not (s := univ.erase a) (fun y => A.Adj y a)
  rw [card_erase_of_mem (mem_univ a), card_univ, h3, ← h2, h1, sum_const, hA.deg, smul_eq_mul] at h4
  have h5 := Fintype.card_pos_iff.2 ⟨a⟩
  have h6 : k + k * (k - 1) = k ^ 2 := by
    rcases k with _ | k
    · rfl
    · simp only [Nat.add_sub_cancel]; ring
  omega

/-- **Every second family of blocks is a second graph.** -/
theorem swap (hA : Reg A k 0 1 m) (hm : 1 ≤ m)
    (h : ∀ u v, u ∉ S → v ∉ S → (A.Adj u v ↔ B.Adj u v))
    (iB : ∀ x ∈ S, ∀ y ∈ S, ¬ B.Adj x y) (size : ∀ a ∈ S, #{u | B.Adj u a} = k)
    (pair : ∀ x ∉ S, ∀ y ∉ S, #{a ∈ S | A.Adj a x ∧ A.Adj a y} = #{a ∈ S | B.Adj a x ∧ B.Adj a y}) :
    Reg B k 0 1 m := by
  -- neighbours of erased vertices are kept
  have nb : ∀ {a u}, a ∈ S → B.Adj u a → u ∉ S := fun ha hu hS => iB _ hS _ ha hu
  have both : ∀ x ∉ S, ∀ y ∉ S, #{u | B.Adj u x ∧ B.Adj u y} = #{u | A.Adj u x ∧ A.Adj u y} := by
    intro x hx y hy
    rw [split (S := S), split (S := S) (p := fun u => A.Adj u x ∧ A.Adj u y), pair x hx y hy]
    congr 2; ext u; simp only [mem_filter, mem_univ, true_and]
    exact and_congr_right fun hu => by rw [h u x hu hx, h u y hu hy]
  have degB : ∀ x, #{u | B.Adj u x} = k := by
    intro x
    by_cases hx : x ∈ S
    · exact size x hx
    · have := both x hx x hx
      simp only [and_self] at this
      rw [this, hA.deg]
  -- two vertices of a new block have their common old neighbour in `S`
  have inS : ∀ {a u v x}, a ∈ S → B.Adj u a → B.Adj v a → u ≠ v → A.Adj x u → A.Adj x v → x ∈ S := by
    intro a u v x ha hu hv huv hxu hxv
    have p : 0 < #{b ∈ S | B.Adj b u ∧ B.Adj b v} := card_pos.2 ⟨a, by simp [ha, hu.symm, hv.symm]⟩
    rw [← pair u (nb ha hu) v (nb ha hv)] at p
    obtain ⟨b, hb⟩ := card_pos.1 p
    rw [mem_filter] at hb
    have := card_le_one.1 (le_one hA hm huv) x (by simp [hxu, hxv]) b (by simp [hb.2])
    exact this ▸ hb.1
  have nonadj : ∀ {a u v}, a ∈ S → B.Adj u a → B.Adj v a → ¬ A.Adj u v := by
    intro a u v ha hu hv huv
    have p : 0 < #{b ∈ S | B.Adj b u ∧ B.Adj b v} := card_pos.2 ⟨a, by simp [ha, hu.symm, hv.symm]⟩
    rw [← pair u (nb ha hu) v (nb ha hv)] at p
    have := (card_le_card (filter_subset_filter _ (subset_univ S))).trans (hA.adj u v huv).le
    omega
  have c1 : ∀ a ∈ S, ∀ x ∉ S, #{u | B.Adj u a ∧ B.Adj u x} ≤ 1 := by
    intro a ha x hx
    refine card_le_one.2 fun u hu v hv => ?_
    simp only [mem_filter, mem_univ, true_and] at hu hv
    by_contra huv
    exact hx (inS ha hu.1 hv.1 huv ((h u x (nb ha hu.1) hx).2 hu.2).symm ((h v x (nb ha hv.1) hx).2 hv.2).symm)
  have c0 : ∀ a ∈ S, ∀ x, B.Adj x a → #{u | B.Adj u a ∧ B.Adj u x} = 0 := by
    intro a ha x hx
    rw [card_eq_zero, filter_eq_empty_iff]
    rintro u - ⟨h1, h2⟩
    exact nonadj ha h1 hx ((h u x (nb ha h1) (nb ha hx)).2 h2)
  have c2 : ∀ a ∈ S, ∀ b ∈ S, a ≠ b → #{u | B.Adj u a ∧ B.Adj u b} ≤ 1 := by
    intro a ha b hb hab
    refine card_le_one.2 fun u hu v hv => ?_
    simp only [mem_filter, mem_univ, true_and] at hu hv
    by_contra huv
    have p : 1 < #{b ∈ S | B.Adj b u ∧ B.Adj b v} :=
      one_lt_card.2 ⟨a, by simp [ha, hu.1.symm, hv.1.symm], b, by simp [hb, hu.2.symm, hv.2.symm], hab⟩
    rw [← pair u (nb ha hu.1) v (nb ha hv.1)] at p
    have := (card_le_card (filter_subset_filter _ (subset_univ S))).trans (le_one hA hm huv)
    omega
  -- count paths of length two from `a`
  have key : ∀ a ∈ S, ∀ x, x ≠ a → ¬ B.Adj x a → #{u | B.Adj u a ∧ B.Adj u x} = 1 := by
    intro a ha
    have le : ∀ x ∈ ({x ∈ univ.erase a | ¬ B.Adj x a} : Finset V), #{u | B.Adj u a ∧ B.Adj u x} ≤ 1 := by
      intro x hx
      by_cases hS : x ∈ S
      · exact c2 a ha x hS (by rintro rfl; simp at hx)
      · exact c1 a ha x hS
    have h1 : ∑ y ∈ univ.erase a, #{u | B.Adj u a ∧ B.Adj u y} = k * (k - 1) := by
      have : ∀ y, #{u | B.Adj u a ∧ B.Adj u y} = #{u ∈ ({u | B.Adj u a} : Finset V) | B.Adj u y} := fun y => by
        rw [filter_filter]
      simp only [this]
      refine (sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow (fun u y => B.Adj u y)).symm.trans ?_
      have sc : ∑ u ∈ ({u | B.Adj u a} : Finset V), (k - 1) = k * (k - 1) := by
        rw [sum_const, size a ha, smul_eq_mul]
      rw [← sc]
      refine sum_congr rfl fun u hu => ?_
      rw [← degB u]
      have e : ({y | B.Adj y u} : Finset V).erase a = bipartiteAbove (fun u y => B.Adj u y) (univ.erase a) u := by
        ext y; simp [bipartiteAbove, B.adj_comm]
      rw [← e, card_erase_of_mem (by simpa [B.adj_comm] using hu)]
    have h3 : #{y ∈ univ.erase a | B.Adj y a} = k := by
      rw [← size a ha]; congr 1; ext y; simpa using fun h => h.ne
    have h4 := card_filter_add_card_filter_not (s := univ.erase a) (fun y => B.Adj y a)
    rw [card_erase_of_mem (mem_univ a), card_univ, h3, order hA hm a] at h4
    have h6 : k + k * (k - 1) = k ^ 2 := by
      rcases k with _ | k
      · rfl
      · simp only [Nat.add_sub_cancel]; ring
    rw [← sum_filter_add_sum_filter_not _ (fun y => B.Adj y a),
      sum_eq_zero (fun y hy => c0 a ha y (mem_filter.1 hy).2), zero_add] at h1
    have eq : ∑ y ∈ univ.erase a with ¬ B.Adj y a, #{u | B.Adj u a ∧ B.Adj u y} =
        ∑ y ∈ univ.erase a with ¬ B.Adj y a, 1 := by rw [h1, ← card_eq_sum_ones]; omega
    intro x hx hx'
    exact (sum_eq_sum_iff_of_le le).1 eq x (by simp [hx, hx'])
  have comm : ∀ x y, #{u | B.Adj u x ∧ B.Adj u y} = #{u | B.Adj u y ∧ B.Adj u x} := fun x y => by
    simp only [and_comm]
  refine ⟨degB, fun x y hxy => ?_, fun x y hne hxy => .inl ?_⟩
  · by_cases hx : x ∈ S
    · exact c0 x hx y hxy.symm
    by_cases hy : y ∈ S
    · rw [comm]; exact c0 y hy x hxy
    · rw [both x hx y hy]; exact hA.adj x y ((h x y hx hy).2 hxy)
  · by_cases hx : x ∈ S
    · exact key x hx y hne.symm fun h => hxy h.symm
    by_cases hy : y ∈ S
    · rw [comm]; exact key y hy x hne hxy
    · rw [both x hx y hy]; exact one hA hm hne fun h' => hxy ((h x y hx hy).1 h')

end Few

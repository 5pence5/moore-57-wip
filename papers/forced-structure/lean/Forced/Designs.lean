import Forced.Trace

/-!
# Designs and nets

`design_eq`: two designs on the same points are equal if few blocks are missing at each point.
`net_bound`: Bruck's bound, for blocks that fall into parallel classes.
-/

namespace Forced

open Finset

variable {α ι : Type*} [DecidableEq α] [DecidableEq ι]

/-- Blocks of size `n`, any two points in exactly `l` of them, any two blocks sharing at most `M`. -/
structure Design (D : Finset (Finset α)) (n l M : ℕ) : Prop where
  size : ∀ b ∈ D, #b = n
  pair : ∀ x y, x ≠ y → #{b ∈ D | x ∈ b ∧ y ∈ b} = l
  share : ∀ b ∈ D, ∀ c ∈ D, b ≠ c → #(b ∩ c) ≤ M

variable {D D' : Finset (Finset α)} {n l M m : ℕ}

theorem pair_diff (h : Design D n l M) (h' : Design D' n l M) {x y : α} (hxy : x ≠ y) :
    #{b ∈ D \ D' | x ∈ b ∧ y ∈ b} = #{b ∈ D' \ D | x ∈ b ∧ y ∈ b} := by
  have key : ∀ E F : Finset (Finset α), #{b ∈ E | x ∈ b ∧ y ∈ b} =
      #{b ∈ E ∩ F | x ∈ b ∧ y ∈ b} + #{b ∈ E \ F | x ∈ b ∧ y ∈ b} := fun E F => by
    have e : E = E ∩ F ∪ E \ F := by ext b; simp only [mem_union, mem_inter, mem_sdiff]; tauto
    rw [← card_union_of_disjoint (disjoint_filter_filter (disjoint_sdiff_inter E F).symm),
      ← filter_union, ← e]
  have a := key D D'
  have b := key D' D
  rw [h.pair x y hxy] at a
  rw [h'.pair x y hxy, inter_comm] at b
  omega

/-- **Two designs on the same points are equal if at most `m` blocks are missing at each point and
the blocks have more than `M (m (m - 1) + 1)` points.** -/
theorem design_eq (h : Design D n l M) (h' : Design D' n l M) (hn2 : 2 ≤ n)
    (hm : ∀ x, #{b ∈ D \ D' | x ∈ b} ≤ m) (hn : M * (m * (m - 1) + 1) < n) : D = D' := by
  have other : ∀ b : Finset α, #b = n → ∀ x ∈ b, ∃ y ∈ b, x ≠ y := fun b hb x hx => by
    obtain ⟨y, hy, hne⟩ := exists_mem_ne (show 1 < #b by omega) x
    exact ⟨y, hy, hne.symm⟩
  have e1 : D' \ D = ∅ := by
    refine eq_empty_of_forall_notMem fun K hK => ?_
    have hK1 := mem_sdiff.1 hK
    have jn : ∀ x ∈ K, ∀ y ∈ K, x ≠ y → ∃ b ∈ D \ D', x ∈ b ∧ y ∈ b := fun x hx y hy hxy => by
      have : 0 < #{b ∈ D' \ D | x ∈ b ∧ y ∈ b} := card_pos.2 ⟨K, by simp [hK1.1, hK1.2, hx, hy]⟩
      rw [← pair_diff h h' hxy] at this
      obtain ⟨b, hb⟩ := card_pos.1 this
      exact ⟨b, (mem_filter.1 hb).1, (mem_filter.1 hb).2⟩
    have := trace_bound (fun b : Finset α => b) (D \ D') K m M (fun x _ => hm x)
      (fun a ha b hb hab => (card_le_card fun x hx => mem_inter.2 (mem_filter.1 hx).2).trans
        (h.share a (mem_sdiff.1 ha).1 b (mem_sdiff.1 hb).1 hab))
      (fun x hx y hy => by
        by_cases hxy : x = y
        · obtain ⟨z, hz, hxz⟩ := other K (h'.size K hK1.1) x hx
          obtain ⟨b, hb, h1, -⟩ := jn x hx z hz hxz
          exact ⟨b, hb, h1, hxy ▸ h1⟩
        · exact jn x hx y hy hxy)
      (fun b hb hsub => hK1.2 (by
        rw [eq_of_subset_of_card_le hsub (by rw [h.size b (mem_sdiff.1 hb).1, h'.size K hK1.1])]
        exact (mem_sdiff.1 hb).1))
    rw [h'.size K hK1.1] at this
    omega
  have e2 : D \ D' = ∅ := by
    refine eq_empty_of_forall_notMem fun K hK => ?_
    obtain ⟨x, hx⟩ := card_pos.1 (show 0 < #K by rw [h.size K (mem_sdiff.1 hK).1]; omega)
    obtain ⟨y, hy, hxy⟩ := other K (h.size K (mem_sdiff.1 hK).1) x hx
    have : 0 < #{b ∈ D \ D' | x ∈ b ∧ y ∈ b} := card_pos.2 ⟨K, mem_filter.2 ⟨hK, hx, hy⟩⟩
    rw [pair_diff h h' hxy, e1] at this
    simp at this
  exact (sdiff_eq_empty_iff_subset.1 e2).antisymm (sdiff_eq_empty_iff_subset.1 e1)

/-- **Projective planes** of order `N` on the same points: `m (m - 1) + 1 ≤ N` is enough. -/
theorem plane_eq {N : ℕ} (h : Design D (N + 1) 1 1) (h' : Design D' (N + 1) 1 1)
    (hm : ∀ x, #{b ∈ D \ D' | x ∈ b} ≤ m) (hN : m * (m - 1) + 1 ≤ N) : D = D' :=
  design_eq h h' (by omega) hm (by omega)

/-- **Nets.** If the blocks `T i` have a colour such that blocks of one colour cover each point
exactly once, and there are `m` colours, then `(m - 1)²` bounds a pairwise joined set. -/
theorem net_bound {κ : Type*} [DecidableEq κ] (T : ι → Finset α) (I : Finset ι) (c : ι → κ)
    (C : Finset κ) (K : Finset α) (m : ℕ) (hC : #C = m) (hc : ∀ i ∈ I, c i ∈ C)
    (hcls : ∀ k ∈ C, ∀ x, #{i ∈ I | c i = k ∧ x ∈ T i} = 1)
    (hM : ∀ i ∈ I, ∀ j ∈ I, i ≠ j → #(T i ∩ T j) ≤ 1)
    (hp : ∀ x ∈ K, ∀ y ∈ K, ∃ i ∈ I, x ∈ T i ∧ y ∈ T i)
    (hn : ∀ i ∈ I, ¬ K ⊆ T i) : #K ≤ (m - 1) ^ 2 := by
  have deg : ∀ x, #{i ∈ I | x ∈ T i} ≤ m := fun x => by
    rw [← hC]
    refine card_le_card_of_injOn c (fun i hi => hc i (mem_filter.1 hi).1) fun i hi j hj e => ?_
    have hi := mem_filter.1 hi
    have hj := mem_filter.1 hj
    exact card_le_one.1 (hcls (c i) (hc i hi.1) x).le i (by simp [hi.1, hi.2]) j
      (by simp [hj.1, hj.2, e])
  have le : ∀ j ∈ I, #(K ∩ T j) ≤ m - 1 := by
    intro j hj
    obtain ⟨z, hzK, hz⟩ := not_subset.1 (hn j hj)
    have : Nonempty ι := ⟨j⟩
    choose! f hf using (fun y hy => hp z hzK y (mem_inter.1 hy).1 :
      ∀ y ∈ K ∩ T j, ∃ a ∈ I, z ∈ T a ∧ y ∈ T a)
    obtain ⟨p, hp'⟩ := card_pos.1 (show 0 < #{i ∈ I | c i = c j ∧ z ∈ T i} by
      rw [hcls _ (hc j hj)]; exact one_pos)
    rw [mem_filter] at hp'
    have hpm : p ∈ ({i ∈ I | z ∈ T i} : Finset ι) := by simp [hp'.1, hp'.2.2]
    refine (card_le_card_of_injOn f (t := {i ∈ I | z ∈ T i}.erase p) (fun y hy => ?_) ?_).trans
      (by rw [card_erase_of_mem hpm]; exact Nat.sub_le_sub_right (deg z) 1)
    · have a := hf y hy
      refine mem_erase.2 ⟨fun e => ?_, by simp [a.1, a.2.1]⟩
      -- the block on `z` in the class of `T j` does not meet `T j`
      have hyj := (mem_inter.1 hy).2
      have : f y = j := card_le_one.1 (hcls (c j) (hc j hj) y).le (f y)
        (mem_filter.2 ⟨a.1, by rw [e]; exact hp'.2.1, a.2.2⟩) j (by simp [hj, hyj])
      exact hz (this ▸ a.2.1)
    · intro y hy y' hy' e
      have a := hf y hy
      have b := hf y' hy'
      rw [← e] at b
      have hne : f y ≠ j := fun h => hz (h ▸ a.2.1)
      exact card_le_one.1 (hM _ a.1 j hj hne) y (mem_inter.2 ⟨a.2.2, (mem_inter.1 hy).2⟩) y'
        (mem_inter.2 ⟨b.2.2, (mem_inter.1 hy').2⟩)
  rcases K.eq_empty_or_nonempty with rfl | ⟨x, hx⟩
  · simp
  have cov : K.erase x ⊆ {j ∈ I | x ∈ T j}.biUnion fun j => (K ∩ T j).erase x := by
    intro y hy
    obtain ⟨j, hj, h1, h2⟩ := hp x hx y (mem_of_mem_erase hy)
    exact mem_biUnion.2 ⟨j, by simp [hj, h1], by simp_all⟩
  have e := (card_le_card cov).trans (card_biUnion_le_card_mul _ _ (m - 2) fun j hj => by
    have hj := mem_filter.1 hj
    rw [card_erase_of_mem (mem_inter.2 ⟨hx, hj.2⟩)]
    have := le j hj.1
    omega)
  rw [card_erase_of_mem hx] at e
  have e' := e.trans (Nat.mul_le_mul_right _ (deg x))
  obtain ⟨i, hi, hxi, -⟩ := hp x hx x hx
  have h1 := le i hi
  have h2 : 0 < #(K ∩ T i) := card_pos.2 ⟨x, mem_inter.2 ⟨hx, hxi⟩⟩
  obtain ⟨k, rfl⟩ : ∃ k, m = k + 2 := ⟨m - 2, by omega⟩
  simp only [Nat.add_sub_cancel, show k + 2 - 1 = k + 1 by omega] at *
  have h3 := e'
  have h4 : (k + 1) ^ 2 = (k + 2) * k + 1 := by ring
  omega

end Forced

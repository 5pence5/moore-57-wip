import Forced.Trace

/-!
# The extremal case

Blocks of size exactly `m (m - 1) + 1` with at most `m` at each point can be replaced. Then they
behave like the points of a projective space: `meet_trans` says that "the blocks meet" is transitive.
This is the step that turns a smallest ambiguous configuration into the points, lines and planes of
a projective space.
-/

namespace Forced

open Finset

variable {α ι κ : Type*} [DecidableEq α] [DecidableEq ι] [DecidableEq κ]

/-- A block `K` of size `m (m - 1) + 1`, joined by a family of blocks with at most `m` at each point,
none of them containing `K` and no two sharing two points: every block that meets `K` does so in
exactly `m` points. -/
theorem trace_eq (T : ι → Finset α) (I : Finset ι) (K : Finset α) (m : ℕ)
    (hm : ∀ x ∈ K, #{i ∈ I | x ∈ T i} ≤ m)
    (hM : ∀ i ∈ I, ∀ j ∈ I, i ≠ j → #(T i ∩ T j) ≤ 1)
    (hp : ∀ x ∈ K, ∀ y ∈ K, ∃ i ∈ I, x ∈ T i ∧ y ∈ T i)
    (hn : ∀ i ∈ I, ¬ K ⊆ T i) (hK : #K = m * (m - 1) + 1) {i : ι} (hi : i ∈ I) {x : α} (hx : x ∈ K)
    (hxi : x ∈ T i) : #(K ∩ T i) = m := by
  have le : ∀ j ∈ I, #(K ∩ T j) ≤ m := by
    intro j hj
    obtain ⟨z, hzK, hz⟩ := not_subset.1 (hn j hj)
    have : Nonempty ι := ⟨j⟩
    choose! f hf using (fun y hy => hp z hzK y (mem_inter.1 hy).1 : ∀ y ∈ K ∩ T j, ∃ a ∈ I, z ∈ T a ∧ y ∈ T a)
    refine (card_le_card_of_injOn f (t := {i ∈ I | z ∈ T i}) (fun y hy => ?_) ?_).trans (hm z hzK)
    · have := hf y hy; simp [this.1, this.2.1]
    · intro y hy y' hy' e
      have a := hf y hy
      have b := hf y' hy'
      rw [← e] at b
      have hne : f y ≠ j := fun h => hz (h ▸ a.2.1)
      exact card_le_one.1 (hM _ a.1 j hj hne) y (mem_inter.2 ⟨a.2.2, (mem_inter.1 hy).2⟩) y'
        (mem_inter.2 ⟨b.2.2, (mem_inter.1 hy').2⟩)
  have cov : K.erase x ⊆ {j ∈ I | x ∈ T j}.biUnion fun j => (K ∩ T j).erase x := by
    intro y hy
    obtain ⟨j, hj, h1, h2⟩ := hp x hx y (mem_of_mem_erase hy)
    exact mem_biUnion.2 ⟨j, by simp [hj, h1], by simp_all⟩
  have c := (card_le_card cov).trans card_biUnion_le
  rw [card_erase_of_mem hx, hK, Nat.add_sub_cancel] at c
  have him : i ∈ ({j ∈ I | x ∈ T j} : Finset ι) := by simp [hi, hxi]
  rw [← add_sum_erase _ _ him] at c
  have c2 : ∑ j ∈ {j ∈ I | x ∈ T j}.erase i, #((K ∩ T j).erase x) ≤
      #({j ∈ I | x ∈ T j}.erase i) * (m - 1) := by
    refine (sum_le_card_nsmul _ _ (m - 1) fun j hj => ?_).trans (by simp)
    have hj := mem_filter.1 (mem_of_mem_erase hj)
    rw [card_erase_of_mem (mem_inter.2 ⟨hx, hj.2⟩)]
    have := le j hj.1
    omega
  rw [card_erase_of_mem him, card_erase_of_mem (mem_inter.2 ⟨hx, hxi⟩)] at *
  have h1 := hm x hx
  have h2 := le i hi
  have h3 : 0 < #(K ∩ T i) := card_pos.2 ⟨x, mem_inter.2 ⟨hx, hxi⟩⟩
  have h4 : (#{j ∈ I | x ∈ T j} - 1) * (m - 1) ≤ (m - 1) * (m - 1) := Nat.mul_le_mul_right _ (by omega)
  have h5 : m * (m - 1) = (m - 1) * (m - 1) + (m - 1) := by
    obtain ⟨n, rfl⟩ : ∃ n, m = n + 1 := ⟨m - 1, by omega⟩
    simp only [Nat.add_sub_cancel]; ring
  omega

/-- In the extremal case, if `T i` meets `T j` and `T j` meets `T k`, then `T i` meets `T k`. -/
theorem meet_trans (T : ι → Finset α) (T' : κ → Finset α) (I : Finset ι) (I' : Finset κ) (m : ℕ)
    (hm : ∀ x, #{i ∈ I | x ∈ T i} ≤ m)
    (hM : ∀ i ∈ I, ∀ j ∈ I, i ≠ j → #(T i ∩ T j) ≤ 1)
    (hp : ∀ x y, (∃ i ∈ I, x ∈ T i ∧ y ∈ T i) ↔ ∃ i ∈ I', x ∈ T' i ∧ y ∈ T' i)
    (hn : ∀ j ∈ I', ∀ i ∈ I, ¬ T' j ⊆ T i) (hK : ∀ j ∈ I', #(T' j) = m * (m - 1) + 1)
    {i j k : ι} (hi : i ∈ I) (hj : j ∈ I) (hk : k ∈ I)
    (hij : (T i ∩ T j).Nonempty) (hjk : (T j ∩ T k).Nonempty) : (T i ∩ T k).Nonempty := by
  obtain ⟨x, hx⟩ := hij
  obtain ⟨y, hy⟩ := hjk
  rw [mem_inter] at hx hy
  obtain ⟨b, hb, hxb, hyb⟩ := (hp x y).1 ⟨j, hj, hx.2, hy.1⟩
  have hpb : ∀ u ∈ T' b, ∀ v ∈ T' b, ∃ i ∈ I, u ∈ T i ∧ v ∈ T i := fun u hu v hv =>
    (hp u v).2 ⟨b, hb, hu, hv⟩
  by_cases hxk : x ∈ T k
  · exact ⟨x, mem_inter.2 ⟨hx.1, hxk⟩⟩
  have hc := trace_eq T I (T' b) m (fun x _ => hm x) hM hpb (hn b hb) (hK b hb) hk hyb hy.2
  -- the `m` blocks that join `x` to the points of `T k` are all the blocks on `x`
  have : Nonempty ι := ⟨i⟩
  choose! f hf using (fun v hv => hpb x hxb v (mem_inter.1 hv).1 :
    ∀ v ∈ T' b ∩ T k, ∃ a ∈ I, x ∈ T a ∧ v ∈ T a)
  have hinj : Set.InjOn f (T' b ∩ T k : Finset α) := by
    intro v hv v' hv' e
    have a := hf v hv
    have b' := hf v' hv'
    rw [← e] at b'
    have hne : f v ≠ k := fun h => hxk (h ▸ a.2.1)
    exact card_le_one.1 (hM _ a.1 k hk hne) v (mem_inter.2 ⟨a.2.2, (mem_inter.1 hv).2⟩) v'
      (mem_inter.2 ⟨b'.2.2, (mem_inter.1 hv').2⟩)
  have himg : (T' b ∩ T k).image f = {a ∈ I | x ∈ T a} := by
    refine eq_of_subset_of_card_le (fun a ha => ?_) ?_
    · obtain ⟨v, hv, rfl⟩ := mem_image.1 ha
      have := hf v hv; simp [this.1, this.2.1]
    · rw [card_image_of_injOn hinj, hc]; exact hm x
  have : i ∈ (T' b ∩ T k).image f := by rw [himg]; simp [hi, hx.1]
  obtain ⟨v, hv, rfl⟩ := mem_image.1 this
  exact ⟨v, mem_inter.2 ⟨(hf v hv).2.2, (mem_inter.1 hv).2⟩⟩

end Forced

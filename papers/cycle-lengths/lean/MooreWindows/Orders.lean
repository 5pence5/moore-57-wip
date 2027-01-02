import MooreWindows.Base

/-! # Uniform branch orders

Split an order after a fixed number of steps and group by the *set*
of branches already visited. Within each part the first order and the
reversed second order range over a Cartesian product. -/
namespace MooreWindows.Laps
open Finset
variable {I : Type} [DecidableEq I]

noncomputable def orders (R : Finset I) : Finset (List I) := R.toList.permutations.toFinset

theorem mem_orders {R : Finset I} {l : List I} :
    l ∈ orders R ↔ l.Nodup ∧ l.toFinset = R := by
  rw [orders, List.mem_toFinset, List.mem_permutations]
  constructor
  · intro h
    refine ⟨h.nodup_iff.mpr (nodup_toList _),?_⟩
    ext a
    simp [h.mem_iff]
  · rintro ⟨h,rfl⟩
    exact (List.perm_ext_iff_of_nodup h (nodup_toList _)).mpr (by simp)

theorem order_size (R : Finset I) : #(orders R) = R.card.factorial := by
  rw [orders, List.toFinset_card_of_nodup (List.nodup_permutations _ (nodup_toList _)),
    List.length_permutations, length_toList]

theorem order_length {R : Finset I} {l : List I} (hl : l ∈ orders R) : l.length = #R := by
  obtain ⟨hn,rfl⟩ := mem_orders.mp hl
  exact (List.toFinset_card_of_nodup hn).symm

theorem order_mem {R : Finset I} {l : List I} (hl : l ∈ orders R) {a : I} :
    a ∈ l ↔ a ∈ R := by
  rw [← (mem_orders.mp hl).2, List.mem_toFinset]

theorem order_split {R S : Finset I} {l k : List I} (hs : S ⊆ R) (hl : l.toFinset = S) :
    l ++ k ∈ orders R ↔ l ∈ orders S ∧ k ∈ orders (R \ S) := by
  simp only [mem_orders, List.nodup_append, List.toFinset_append, hl, and_true]
  constructor
  · rintro ⟨⟨hn,hk,hd⟩,he⟩
    refine ⟨hn,hk,?_⟩
    ext a
    rw [mem_sdiff, ← he, mem_union]
    have : a ∈ k.toFinset → a ∉ S := by
      intro h1 h2
      rw [← hl, List.mem_toFinset] at h2
      exact hd a h2 a (List.mem_toFinset.mp h1) rfl
    tauto
  · rintro ⟨hn,hk,he⟩
    refine ⟨⟨hn,hk,?_⟩,?_⟩
    · intro a ha b hb hab
      have h1 := List.mem_toFinset.mpr ha
      have h2 := List.mem_toFinset.mpr hb
      rw [hl,hab] at h1
      rw [he] at h2
      exact (mem_sdiff.mp h2).2 h1
    · rw [he, union_sdiff_of_subset hs]

theorem order_rev {S : Finset I} {l : List I} : l.reverse ∈ orders S ↔ l ∈ orders S := by
  simp [mem_orders]

private theorem join_order {R S : Finset I} {j : ℕ} (hs : S ∈ R.powersetCard j)
    {l k : List I} (hl : l ∈ orders S) (hk : k ∈ orders (R \ S)) :
    l ++ k.reverse ∈ orders R ∧ ((l ++ k.reverse).take j).toFinset = S := by
  have ht : l.length = j := (order_length hl).trans (mem_powersetCard.mp hs).2
  have hp := (mem_orders.mp hl).2
  refine ⟨(order_split (mem_powersetCard.mp hs).1 hp).mpr ⟨hl,order_rev.mpr hk⟩,?_⟩
  rw [List.take_append_of_le_length ht.ge, ← ht, List.take_length, hp]


theorem cutSum (R : Finset I) {j : ℕ} (hj : j ≤ #R) (f : List I → ℚ) :
    ∑ l ∈ orders R, f l =
      ∑ S ∈ R.powersetCard j, ∑ l ∈ orders S, ∑ k ∈ orders (R \ S), f (l ++ k.reverse) := by
  let key := fun l : List I => (l.take j).toFinset
  have key_mem : ∀ l ∈ orders R, key l ∈ R.powersetCard j := by
    intro l hl
    have hd := (mem_orders.mp hl).1
    rw [← List.take_append_drop j l, List.nodup_append] at hd
    rw [mem_powersetCard]
    refine ⟨fun a ha => (order_mem hl).mp (List.mem_of_mem_take (List.mem_toFinset.mp ha)),?_⟩
    rw [show key l = _ from rfl, List.toFinset_card_of_nodup hd.1,
      List.length_take, order_length hl, min_eq_left hj]
  rw [← sum_fiberwise_of_maps_to key_mem]
  apply sum_congr rfl
  intro S hs
  rw [← sum_product' (orders S) (orders (R \ S))]
  symm
  refine sum_bij' (fun p _ => p.1 ++ p.2.reverse)
    (fun l _ => (l.take j,(l.drop j).reverse)) ?_ ?_ ?_ ?_ ?_
  · intro p hp
    exact mem_filter.mpr (join_order hs (mem_product.mp hp).1 (mem_product.mp hp).2)
  · intro l hl
    obtain ⟨ho,hk⟩ := mem_filter.mp hl
    have h := (order_split (k := l.drop j) (mem_powersetCard.mp hs).1
      (show (l.take j).toFinset = S from hk)).mp (by rwa [List.take_append_drop])
    exact mem_product.mpr ⟨h.1,order_rev.mpr h.2⟩
  · intro p hp
    have hlen := (order_length (mem_product.mp hp).1).trans (mem_powersetCard.mp hs).2
    rw [List.take_append_of_le_length hlen.ge, List.drop_append_of_le_length hlen.ge,
      ← hlen, List.take_length, List.drop_length, List.nil_append, List.reverse_reverse]
  · intro l _
    rw [List.reverse_reverse, List.take_append_drop]
  · intro _ _
    rfl

end MooreWindows.Laps

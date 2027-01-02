import OrderTwo.FixedCount
/-! # A moved vertex is adjacent to its image exactly when its number of fixed neighbours is `≡ l` mod 2 -/
namespace OrderTwo
open Finset
variable {V : Type*} [Fintype V] [DecidableEq V]

/-- For an automorphism of order two of a strongly regular graph and a moved vertex `v`, the number
of fixed neighbours of `v` is at most `l` and `≡ l` mod 2 if `v` is adjacent to its image, and at most
`m` and `≡ m` mod 2 if not. -/
theorem moved_parity (G : SimpleGraph V) [DecidableRel G.Adj] {n k l m : ℕ}
    (h : G.IsSRGWith n k l m) (σ : G ≃g G) (h2 : ∀ v, σ (σ v) = v) {v : V} (hv : σ v ≠ v) :
    ∃ t : ℕ, dg G (fixed σ) v + 2 * t = if G.Adj v (σ v) then (l : ℤ) else m := by
  have inv : ∀ x y, ad G (σ x) (σ y) = ad G x y := fun x y => by
    unfold ad; exact if_congr σ.map_rel_iff rfl rfl
  have inv1 : ∀ x y, ad G (σ x) y = ad G x (σ y) := fun x y => by rw [← inv, h2]
  have h1 := srg_sq h v (σ v)
  rw [sum_parts h2, ite_eq_right hv.symm] at h1
  have e1 : ∀ z : Half σ, ad G v (σ z) * ad G (σ z) (σ v) = ad G v z * ad G z (σ v) := fun z => by
    rw [inv, ← inv1, ad_comm (σ v) z, ad_comm (z : V) v, mul_comm]
  have e2 : ∑ x : fixed σ, ad G v x * ad G x (σ v) = dg G (fixed σ) v := by
    rw [dg, ← sum_coe_sort (fixed σ)]
    refine sum_congr rfl fun z _ => ?_
    rw [← inv1, (mem_filter.1 z.2).2, ad_comm (z : V) v, ad_sq]
  simp_rw [e1, e2, ← two_mul, ← mul_sum] at h1
  have h3 : 0 ≤ ∑ z : Half σ, ad G v z * ad G z (σ v) := sum_nonneg fun z _ => by
    unfold ad; split_ifs <;> simp
  refine ⟨(∑ z : Half σ, ad G v z * ad G z (σ v)).toNat, ?_⟩
  rw [Int.toNat_of_nonneg h3, h1]
  unfold ad; split_ifs <;> ring

end OrderTwo

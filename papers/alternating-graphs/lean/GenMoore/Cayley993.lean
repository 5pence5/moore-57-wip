import GenMoore.Solvable993

/-! # Degree 993: groups of order twice an odd number, from the Feit–Thompson theorem

Mathlib has no proof of the Feit–Thompson theorem, so it is a hypothesis here. -/

set_option autoImplicit false

namespace GenMoore

open Matrix Finset

/-- The statement of the Feit–Thompson theorem. -/
def FeitThompson.{u} : Prop := ∀ (H : Type u) [Group H] [Finite H], Odd (Nat.card H) → Group.IsSolvable H

/-- A group of order twice an odd number has a normal subgroup of index 2, so it is solvable. -/
theorem solvable_two_odd.{u} (FT : FeitThompson.{u}) {G : Type u} [Group G] [Finite G] {m : ℕ} (hm : Odd m)
    (hG : Nat.card G = 2 * m) : Group.IsSolvable G := by
  classical
  have := Fintype.ofFinite G
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let f : G →* ℤˣ := (Equiv.Perm.sign (α := G)).comp (MulAction.toPermHom G G)
  obtain ⟨t, ht⟩ := exists_prime_orderOf_dvd_card' (G := G) 2 (hG ▸ dvd_mul_right 2 m)
  have ht2 : t ^ 2 = 1 := by rw [← ht]; exact pow_orderOf_eq_one t
  have hft : f t = -1 := by
    change Equiv.Perm.sign (MulAction.toPermHom G G t) = -1
    have h1 : (MulAction.toPermHom G G t) ^ 2 = 1 := by rw [← map_pow, ht2, map_one]
    have h2 : Function.fixedPoints (MulAction.toPermHom G G t) = ∅ := by
      rw [Set.eq_empty_iff_forall_notMem]
      intro x hx
      have h3 : t * x = x := hx
      have h4 : t = 1 := by simpa using h3
      rw [h4, orderOf_one] at ht
      omega
    have h5 : Fintype.card (Function.fixedPoints (MulAction.toPermHom G G t)) = 0 := by
      rw [Fintype.card_eq_zero_iff, h2]; infer_instance
    rw [Equiv.Perm.sign_of_pow_two_eq_one h1, h5, ← Nat.card_eq_fintype_card, hG, Nat.sub_zero,
      Nat.mul_div_cancel_left _ two_pos]
    exact hm.neg_one_pow
  have hr : f.range = ⊤ := by
    rw [MonoidHom.range_eq_top]
    intro u
    rcases Int.units_eq_one_or u with rfl | rfl
    · exact ⟨1, map_one f⟩
    · exact ⟨t, hft⟩
  have hk : Nat.card f.ker = m := by
    have h1 := Subgroup.card_mul_index f.ker
    rw [Subgroup.index_ker, hr, Subgroup.card_top, Nat.card_eq_fintype_card (α := ℤˣ), Fintype.card_units_int,
      hG] at h1
    omega
  have : Group.IsSolvable f.ker := FT _ (by rw [hk]; exact hm)
  exact Group.isSolvable_of_ker_le_range f.ker.subtype f (by rw [Subgroup.range_subtype])

/-- **Degree 993 has no solution that is a Cayley graph** (a group of order `k² + 1` moving each vertex to
each other). More generally none has a vertex-transitive group of order twice an odd number. -/
theorem no_cayley.{u, v} (FT : FeitThompson.{u}) {V : Type v} [Fintype V] [DecidableEq V] {A B : Matrix V V ℤ}
    (h : Pair 993 A B) {G : Type u} [Group G] [Finite G] [MulAction G V] [FaithfulSMul G V]
    [MulAction.IsPretransitive G V] (hA : ∀ (g : G) x y, A (g • x) (g • y) = A x y) {m : ℕ} (hm : Odd m)
    (hG : Nat.card G = 2 * m) : False :=
  have := solvable_two_odd FT hm hG
  no_solvable h hA

end GenMoore


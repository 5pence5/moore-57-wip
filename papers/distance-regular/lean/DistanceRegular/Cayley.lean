import DistanceRegular.FreeInvolution
/-! # Partial difference sets in groups of even order -/
namespace DistanceRegular
open Finset

variable {H : Type*} [Group H] [Fintype H] [DecidableEq H]

/-- `D` is a regular partial difference set with parameters `(|H|, k, l, m)`: it is closed under
inverses, does not contain `1`, has `k` elements, and each `g ≠ 1` is a quotient `a b⁻¹` of two
elements of `D` in exactly `l` ways if `g ∈ D`, and in exactly `m` ways if not. -/
structure IsPDS (D : Finset H) (k l m : ℕ) : Prop where
  one : (1 : H) ∉ D
  inv : ∀ g ∈ D, g⁻¹ ∈ D
  card : #D = k
  quot : ∀ g : H, g ≠ 1 → #{p ∈ D ×ˢ D | p.1 * p.2⁻¹ = g} = if g ∈ D then l else m

/-- the Cayley graph: `x` is joined to `y` when `x y⁻¹ ∈ D` -/
def cayley (D : Finset H) (h1 : (1 : H) ∉ D) (hi : ∀ g ∈ D, g⁻¹ ∈ D) : SimpleGraph H where
  Adj x y := x * y⁻¹ ∈ D
  symm := ⟨fun x y h => by simpa using hi _ h⟩
  loopless := ⟨fun x h => h1 (by simpa using h)⟩

instance (D : Finset H) (h1 hi) : DecidableRel (cayley D h1 hi).Adj :=
  fun x y => inferInstanceAs (Decidable (x * y⁻¹ ∈ D))

theorem IsPDS.srg {D : Finset H} {k l m : ℕ} (h : IsPDS D k l m) :
    (cayley D h.one h.inv).IsSRGWith (Fintype.card H) k l m := by
  have common : ∀ x y : H, x ≠ y → Fintype.card ((cayley D h.one h.inv).commonNeighbors x y) =
      if x * y⁻¹ ∈ D then l else m := by
    intro x y hxy
    rw [← h.quot (x * y⁻¹) (fun e => hxy (mul_inv_eq_one.1 e)), ← Set.toFinset_card]
    refine card_bij (fun z _ => (x * z⁻¹, y * z⁻¹)) ?_ ?_ ?_
    · intro z hz
      rw [Set.mem_toFinset, SimpleGraph.mem_commonNeighbors] at hz
      simp only [mem_filter, mem_product]
      exact ⟨hz, by group⟩
    · intro z _ w _ e
      simpa using congrArg Prod.fst e
    · rintro ⟨a, b⟩ hp
      simp only [mem_filter, mem_product] at hp
      obtain ⟨⟨ha, hb⟩, e⟩ := hp
      have e' : y⁻¹ * b = x⁻¹ * a := by
        have : a = x * y⁻¹ * b := by rw [← e]; group
        rw [this]; group
      refine ⟨a⁻¹ * x, ?_, ?_⟩
      · rw [Set.mem_toFinset, SimpleGraph.mem_commonNeighbors]
        refine ⟨show x * (a⁻¹ * x)⁻¹ ∈ D by simpa using ha, show y * (a⁻¹ * x)⁻¹ ∈ D from ?_⟩
        have : y * (a⁻¹ * x)⁻¹ = b := by
          rw [mul_inv_rev, inv_inv, ← e']; group
        rwa [this]
      · have : y * (a⁻¹ * x)⁻¹ = b := by
          rw [mul_inv_rev, inv_inv, ← e']; group
        simp only [this]; simp
  refine ⟨rfl, fun x => ?_, fun x y hxy => ?_, fun x y hne hxy => ?_⟩
  · refine Eq.trans ?_ h.card
    rw [← SimpleGraph.card_neighborFinset_eq_degree]
    refine card_bij (fun y _ => x * y⁻¹) (fun y hy => (SimpleGraph.mem_neighborFinset _ _ _).1 hy)
      (fun a _ b _ e => by simpa using e) fun d hd => ⟨d⁻¹ * x, ?_, by simp⟩
    rw [SimpleGraph.mem_neighborFinset]
    change x * (d⁻¹ * x)⁻¹ ∈ D
    simpa using hd
  · rw [common x y (SimpleGraph.ne_of_adj _ hxy)]; exact ite_eq_left hxy
  · rw [common x y hne]; exact ite_eq_right hxy

/-- **A group of even order contains no regular partial difference set with `l + m` odd**
and `0 < m < k`, `k + 1 < |H|`. -/
theorem IsPDS.odd_card {D : Finset H} {k l m : ℕ} (h : IsPDS D k l m) (hodd : Odd (l + m))
    (hm : 0 < m) (hmk : m < k) (hn : k + 1 < Fintype.card H) : Odd (Fintype.card H) := by
  rw [← Nat.not_even_iff_odd, even_iff_two_dvd]
  intro hd
  obtain ⟨g, hg⟩ := exists_prime_orderOf_dvd_card 2 hd
  have hgg : g * g = 1 := by rw [← pow_two, ← hg, pow_orderOf_eq_one]
  have hg1 : g ≠ 1 := fun e => by rw [e, orderOf_one] at hg; exact absurd hg (by decide)
  let σ : cayley D h.one h.inv ≃g cayley D h.one h.inv :=
    { Equiv.mulRight g with
      map_rel_iff' := fun {x y} => by
        change x * g * (y * g)⁻¹ ∈ D ↔ x * y⁻¹ ∈ D
        simp [mul_assoc] }
  exact no_free_involution _ h.srg hodd hm hmk hn σ
    (fun v => by change v * g * g = v; rw [mul_assoc, hgg, mul_one])
    (fun v e => hg1 (by simpa using (show v * g = v from e)))

/-- No group of order 216 contains a (216, 90, 39, 36) partial difference set.
This covers SmallGroup(216, j) for j = 86, 87, 88, 153. -/
theorem no_pds_216 (hH : Fintype.card H = 216) (D : Finset H) : ¬ IsPDS D 90 39 36 := fun h => by
  have := h.odd_card (by decide) (by decide) (by decide) (by rw [hH]; decide)
  rw [hH] at this; exact absurd this (by decide)

/-- No group of order 250 contains a (250, 81, 24, 27) partial difference set.
This covers SmallGroup(250, j) for j = 5, 6, 8. -/
theorem no_pds_250 (hH : Fintype.card H = 250) (D : Finset H) : ¬ IsPDS D 81 24 27 := fun h => by
  have := h.odd_card (by decide) (by decide) (by decide) (by rw [hH]; decide)
  rw [hH] at this; exact absurd this (by decide)

end DistanceRegular

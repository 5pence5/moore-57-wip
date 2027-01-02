import Lax983985Proofs.Conclusion

/-! # Hamilton cycles in uniform graphs and in distance-regular graphs

The main step, `Lax983985Proofs.hamilton_cycles`, is Bucić's proof with symmetry replaced by
coherent configurations. Nothing is assumed in `uniform_hamiltonian`. The last theorem takes one
published theorem, `FinitelyManyOfDegree`, as a hypothesis. -/

open Finset
open scoped Classical

namespace Cfg

open Lax983985Proofs (Regular HasTour)

theorem hamiltonian_of_tour {V : Type} [Fintype V] {G : SimpleGraph V} (h : HasTour G) :
    G.IsHamiltonian := fun _ => Lax983985Proofs.hasTour_iff.mp h

/-- **Theorem 1.** There is a degree `d₀` such that every connected graph of degree at least `d₀`
whose edges are a union of relations of a homogeneous coherent configuration has a Hamilton
cycle. -/
theorem uniform_hamiltonian : ∃ d₀ : ℕ, ∀ (V : Type) [Fintype V] (G : SimpleGraph V) (d : ℕ),
    d₀ ≤ d → G.Connected → (∀ v, (G.neighborSet v).ncard = d) → IsUniform G →
      G.IsHamiltonian := by
  obtain ⟨d₀, h⟩ := Lax983985Proofs.hamilton_cycles
  exact ⟨d₀, fun V _ G d hd hG hr hU => hamiltonian_of_tour (h V G d hG hU hr hd)⟩

variable {V : Type} [Fintype V]

/-- Connected, and the number of `z` at distances `i`, `j` from `x`, `y` depends only on `i`, `j`
and the distance of `x` and `y`. -/
def DistanceRegular {V : Type} [Fintype V] (G : SimpleGraph V) : Prop :=
  G.Connected ∧ ∀ x y x' y', G.dist x y = G.dist x' y' → ∀ i j,
    (univ.filter fun z => G.dist x z = i ∧ G.dist z y = j).card =
      (univ.filter fun z => G.dist x' z = i ∧ G.dist z y' = j).card

theorem DistanceRegular.isUniform {G : SimpleGraph V} (h : DistanceRegular G) : IsUniform G := by
  refine ⟨ℕ, G.dist, ⟨fun x y => by simp, fun x y z e => ?_, fun x y x' y' e => ?_,
    fun x y x' y' e i j => by convert h.2 x y x' y' e i j⟩, ?_⟩
  · rw [SimpleGraph.dist_self] at e
    exact (h.1.dist_eq_zero_iff).1 e
  · rw [SimpleGraph.dist_comm, e, SimpleGraph.dist_comm]
  · intro x y x' y' e
    rw [← SimpleGraph.dist_eq_one_iff_adj, ← SimpleGraph.dist_eq_one_iff_adj, e]

/-- Vertex-transitive graphs are uniform: the relations are the orbits on ordered pairs. -/
theorem isUniform_of_transitive {G : SimpleGraph V} (h : ∀ x y : V, ∃ φ : G ≃g G, φ x = y) :
    IsUniform G := by
  let s : Setoid (V × V) :=
    { r := fun p q => ∃ φ : G ≃g G, φ p.1 = q.1 ∧ φ p.2 = q.2
      iseqv := ⟨fun p => ⟨RelIso.refl _, rfl, rfl⟩,
        fun ⟨φ, a, b⟩ => ⟨φ.symm, by rw [← a]; simp, by rw [← b]; simp⟩,
        fun ⟨φ, a, b⟩ ⟨χ, a', b'⟩ => ⟨φ.trans χ, by simp [a, a'], by simp [b, b']⟩⟩ }
  have ex : ∀ {x y x' y'}, (Quotient.mk s (x, y) = Quotient.mk s (x', y')) ↔
      ∃ φ : G ≃g G, φ x = x' ∧ φ y = y' := fun {x y x' y'} => Quotient.eq (r := s)
  refine ⟨Quotient s, fun x y => Quotient.mk s (x, y), ⟨fun x y => ?_, fun x y z e => ?_,
    fun x y x' y' e => ?_, fun x y x' y' e i j => ?_⟩, fun x y x' y' e => ?_⟩
  · obtain ⟨φ, hφ⟩ := h x y; exact ex.2 ⟨φ, hφ, hφ⟩
  · obtain ⟨φ, a, b⟩ := ex.1 e; exact φ.injective (a.trans b.symm)
  · obtain ⟨φ, a, b⟩ := ex.1 e; exact ex.2 ⟨φ, b, a⟩
  · obtain ⟨φ, a, b⟩ := ex.1 e
    refine card_bij (fun z _ => φ z) ?_ (fun _ _ _ _ h => φ.injective h) ?_
    · intro z hz
      simp only [mem_filter, mem_univ, true_and] at hz ⊢
      exact ⟨(ex.2 ⟨φ, a, rfl⟩).symm.trans hz.1, (ex.2 ⟨φ, rfl, b⟩).symm.trans hz.2⟩
    · intro z hz
      simp only [mem_filter, mem_univ, true_and] at hz
      refine ⟨φ.symm z, ?_, by simp⟩
      simp only [mem_filter, mem_univ, true_and]
      exact ⟨(ex.2 ⟨φ, a, by simp⟩).trans hz.1, (ex.2 ⟨φ, by simp, b⟩).trans hz.2⟩
  · obtain ⟨φ, a, b⟩ := ex.1 e
    rw [← a, ← b]; exact φ.map_adj_iff.symm

/-- Bucić's theorem, and Ma and Zhao's, is the special case of vertex-transitive graphs. -/
theorem transitive_hamiltonian : ∃ d₀ : ℕ, ∀ (V : Type) [Fintype V] (G : SimpleGraph V) (d : ℕ),
    d₀ ≤ d → G.Connected → (∀ v, (G.neighborSet v).ncard = d) →
      (∀ x y : V, ∃ φ : G ≃g G, φ x = y) → G.IsHamiltonian := by
  obtain ⟨d₀, h⟩ := uniform_hamiltonian
  exact ⟨d₀, fun V _ G d hd hG hr ht => h V G d hd hG hr (isUniform_of_transitive ht)⟩

/-- The theorem of Bang, Dubickas, Koolen and Moulton (Adv. Math. 269 (2015), arXiv 0909.5253):
for each degree at least three there are only finitely many distance-regular graphs. It is used
below as a HYPOTHESIS and is not proved here. -/
def FinitelyManyOfDegree : Prop :=
  ∀ k : ℕ, 3 ≤ k → ∃ N : ℕ, ∀ (V : Type) [Fintype V] (G : SimpleGraph V),
    DistanceRegular G → (∀ v, (G.neighborSet v).ncard = k) → Fintype.card V ≤ N

/-- **Pyber's conjecture**, from the theorem of Bang, Dubickas, Koolen and Moulton: all but
finitely many distance-regular graphs have a Hamilton cycle. -/
theorem distanceRegular_hamiltonian (hF : FinitelyManyOfDegree) :
    ∃ N : ℕ, ∀ (V : Type) [Fintype V] (G : SimpleGraph V), DistanceRegular G →
      N < Fintype.card V → G.IsHamiltonian := by
  obtain ⟨d₀, h⟩ := uniform_hamiltonian
  choose! N hN using hF
  refine ⟨(range d₀).sup N + 2, fun V _ G hG hV => ?_⟩
  obtain ⟨x⟩ := hG.1.nonempty
  have hr : Regular G (G.neighborSet x).ncard :=
    Lax983985Proofs.uniform_regular hG.isUniform x
  obtain ⟨d, hd⟩ : ∃ d, d = (G.neighborSet x).ncard := ⟨_, rfl⟩
  rw [← hd] at hr
  rcases lt_trichotomy d 2 with h2 | h2 | h2
  · exfalso
    have e1 := hr.edge_count
    have e2 := hG.1.card_vert_le_card_edgeSet_add_one
    rw [Nat.card_eq_fintype_card, Nat.card_coe_set_eq] at e2
    have : Fintype.card V * d ≤ Fintype.card V * 1 := Nat.mul_le_mul_left _ (by omega)
    omega
  · subst h2
    exact hamiltonian_of_tour (Lax983985Proofs.tour_of_connected_two_factor le_rfl hr hG.1)
  · by_cases hdd : d₀ ≤ d
    · exact h V G d hdd hG.1 hr hG.isUniform
    · have h1 := hN d h2 V G hG hr
      have h3 : N d ≤ (range d₀).sup N := le_sup (mem_range.2 (not_le.1 hdd))
      omega

end Cfg

#print axioms Cfg.uniform_hamiltonian
#print axioms Cfg.transitive_hamiltonian
#print axioms Cfg.distanceRegular_hamiltonian

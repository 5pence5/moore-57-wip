import GenMoore.Main

/-! # Triangles and symmetric solutions of even degree -/

namespace GenMoore

open Matrix Finset

variable {κ : ℕ} {S : Matrix (Fin (κ ^ 2 + 1)) (Fin (κ ^ 2 + 1)) ℤ}

/-- the number of triangles through a vertex -/
def tri {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] (x : V) : ℕ :=
  ((G.cliqueFinset 3).filter fun T => x ∈ T).card

theorem sum_tri {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] :
    ∑ x, tri G x = 3 * (G.cliqueFinset 3).card := by
  have h := sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow (s := (univ : Finset V))
    (t := G.cliqueFinset 3) (fun x T => x ∈ T)
  simp only [bipartiteAbove, bipartiteBelow] at h
  unfold tri
  rw [h, mul_comm]
  refine sum_const_nat fun T hT => ?_
  rw [filter_univ_mem]
  exact ((SimpleGraph.mem_cliqueFinset_iff).1 hT).2

/-- A common divisor of `k² + 1` and the sum of the triangle numbers divides 65 and `10 k + 15`. -/
theorem dvd_of_dvd_sum (hκ : Even κ) (h0 : 0 < κ) (h : IsSolution κ 2 S) {d : ℕ}
    (h1 : d ∣ κ ^ 2 + 1) (h2 : d ∣ ∑ x, tri (graph S) x) : d ∣ 65 ∧ d ∣ 10 * κ + 15 := by
  have h3 := (counts_even hκ h0 h).1
  rw [sum_tri] at h2
  have h1' : (d : ℤ) ∣ (κ : ℤ) ^ 2 + 1 := by exact_mod_cast h1
  have h2' : (d : ℤ) ∣ 3 * (((graph S).cliqueFinset 3).card : ℤ) := by exact_mod_cast h2
  have h4 : (d : ℤ) ∣ 10 * κ + 15 := by
    have := (h2'.mul_left 8).sub (h1'.mul_left (4 * κ - 15))
    rwa [show 8 * (3 * (((graph S).cliqueFinset 3).card : ℤ)) - (4 * κ - 15) * ((κ : ℤ) ^ 2 + 1) =
      10 * κ + 15 by linear_combination h3] at this
  have h5 : (d : ℤ) ∣ 65 := by
    have := (h1'.mul_left 20).sub (h4.mul_left (2 * κ - 3))
    rwa [show 20 * ((κ : ℤ) ^ 2 + 1) - (2 * κ - 3) * (10 * κ + 15) = 65 by ring] at this
  exact ⟨by exact_mod_cast h5, by exact_mod_cast h4⟩

/-- **If every vertex lies in the same number of triangles, an even degree is 2.** -/
theorem eq_two_of_const (hκ : Even κ) (h0 : 0 < κ) (h : IsSolution κ 2 S) {c : ℕ}
    (hc : ∀ x, tri (graph S) x = c) : κ = 2 := by
  have h1 : κ ^ 2 + 1 ∣ ∑ x, tri (graph S) x := by simp [hc]
  obtain ⟨h2, h3⟩ := dvd_of_dvd_sum hκ h0 h dvd_rfl h1
  have h4 := Nat.le_of_dvd (by norm_num) h2
  have h5 : κ ≤ 8 := by nlinarith
  interval_cases κ <;> revert hκ h2 h3 <;> decide

/-- Symmetries preserve the number of triangles through a vertex. -/
theorem tri_smul {V : Type*} [Fintype V] [DecidableEq V] {A : Matrix V V ℤ} {G : Type*} [Group G]
    [MulAction G V] (hG : ∀ (g : G) x y, A (g • x) (g • y) = A x y) (g : G) (x : V) :
    tri (graph A) (g • x) = tri (graph A) x := by
  classical
  have hadj : ∀ (g : G) x y, (graph A).Adj (g • x) (g • y) ↔ (graph A).Adj x y := fun g x y => by
    simp only [graph, hG, ne_eq, smul_left_cancel_iff]
  unfold tri
  symm
  refine card_bij (fun T _ => T.map (MulAction.toPerm g).toEmbedding) ?_ ?_ ?_
  · intro T hT
    rw [mem_filter, SimpleGraph.mem_cliqueFinset_iff, SimpleGraph.is3Clique_iff] at hT ⊢
    obtain ⟨⟨a, b, c, hab, hac, hbc, rfl⟩, hx⟩ := hT
    refine ⟨⟨g • a, g • b, g • c, (hadj _ _ _).2 hab, (hadj _ _ _).2 hac, (hadj _ _ _).2 hbc, by
      simp [map_insert]⟩, mem_map_of_mem _ hx⟩
  · intro T _ T' _ e; exact map_injective _ e
  · intro T hT
    rw [mem_filter, SimpleGraph.mem_cliqueFinset_iff, SimpleGraph.is3Clique_iff] at hT
    obtain ⟨⟨a, b, c, hab, hac, hbc, rfl⟩, hx⟩ := hT
    refine ⟨{g⁻¹ • a, g⁻¹ • b, g⁻¹ • c}, ?_, by simp [map_insert]⟩
    rw [mem_filter, SimpleGraph.mem_cliqueFinset_iff, SimpleGraph.is3Clique_iff]
    refine ⟨⟨_, _, _, (hadj _ _ _).2 hab, (hadj _ _ _).2 hac, (hadj _ _ _).2 hbc, rfl⟩, ?_⟩
    simp only [mem_insert, mem_singleton] at hx ⊢
    rcases hx with e | e | e <;> simp [← e]

/-- **If every orbit of a group of symmetries has length divisible by `d`, then `d` divides 65.** -/
theorem orbits_dvd (hκ : Even κ) (h0 : 0 < κ) (h : IsSolution κ 2 S) {G : Type*} [Group G]
    [MulAction G (Fin (κ ^ 2 + 1))] (hG : ∀ (g : G) x y, S (g • x) (g • y) = S x y) {d : ℕ}
    (hd : ∀ x : Fin (κ ^ 2 + 1), d ∣ Nat.card (MulAction.orbit G x)) : d ∣ 65 ∧ d ∣ 10 * κ + 15 := by
  classical
  have key : ∀ f : Fin (κ ^ 2 + 1) → ℕ, (∀ (g : G) x, f (g • x) = f x) → d ∣ ∑ x, f x := by
    intro f hf
    rw [← sum_fiberwise univ (fun x => (Quotient.mk (MulAction.orbitRel G _) x)) f]
    refine dvd_sum fun q _ => ?_
    induction q using Quotient.inductionOn with
    | h y =>
      have h1 : ∀ x ∈ univ.filter (fun x => Quotient.mk (MulAction.orbitRel G _) x = Quotient.mk _ y),
          f x = f y := by
        intro x hx
        obtain ⟨g, rfl⟩ := Quotient.exact (mem_filter.1 hx).2
        exact hf g y
      rw [sum_congr rfl h1, sum_const, smul_eq_mul]
      refine Dvd.dvd.mul_right ?_ _
      have h2 : (univ.filter fun x => Quotient.mk (MulAction.orbitRel G _) x = Quotient.mk _ y).card =
          Nat.card (MulAction.orbit G y) := by
        rw [Nat.card_eq_fintype_card, ← Set.toFinset_card]
        congr 1; ext x
        simp only [mem_filter, mem_univ, true_and, Set.mem_toFinset]
        exact Quotient.eq
      rw [h2]; exact hd y
  refine dvd_of_dvd_sum hκ h0 h ?_ (key _ fun g x => tri_smul hG g x)
  simpa using key (fun _ => 1) fun _ _ => rfl

/-- **No solution of even degree above 2 has a symmetry group that is transitive on vertices.** -/
theorem not_transitive (hκ : Even κ) (h2 : 2 < κ) (h : IsSolution κ 2 S) {G : Type*} [Group G]
    [MulAction G (Fin (κ ^ 2 + 1))] (hG : ∀ (g : G) x y, S (g • x) (g • y) = S x y) :
    ¬ MulAction.IsPretransitive G (Fin (κ ^ 2 + 1)) := by
  intro ht
  have hd : ∀ x : Fin (κ ^ 2 + 1), κ ^ 2 + 1 ∣ Nat.card (MulAction.orbit G x) := fun x => by
    rw [MulAction.orbit_eq_univ]; simp
  obtain ⟨h3, h4⟩ := orbits_dvd hκ (by omega) h hG hd
  have h5 := Nat.le_of_dvd (by norm_num) h3
  have h6 : κ ≤ 8 := by nlinarith
  interval_cases κ <;> revert hκ h3 h4 <;> decide

end GenMoore

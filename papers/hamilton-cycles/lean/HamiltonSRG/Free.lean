import HamiltonSRG.CommonNbrs

/-! # The version with connectivity, without the limits `κ ≤ d` and `μ ≤ d` -/

set_option linter.unusedSectionVars false

namespace HamSRG
open SimpleGraph Finset

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {d μ : ℕ}

/-- **The version with connectivity, and no other condition.** Every degree is at least `d`, any two
unjoined vertices have at most `μ` common neighbours, and removing fewer than `κ` vertices never
disconnects `G`. Nothing is asked about the sizes of `κ` and `μ`. -/
theorem isHamiltonian_of_connected_free {κ : ℕ} (hv : 3 ≤ Fintype.card V)
    (hd : ∀ x, d ≤ G.degree x)
    (hκ : ∀ K : Finset V, ¬ (G.induce ((K : Set V)ᶜ)).Preconnected → κ ≤ #K)
    (hμ : ∀ x z, x ≠ z → ¬ G.Adj x z → #(G.neighborFinset x ∩ G.neighborFinset z) ≤ μ)
    (h : ((Fintype.card V : ℤ) - 1) * (3 * d * κ + μ * ((2 * κ - 1) * (κ - 1))) <
      3 * (d : ℤ) ^ 2 * κ ^ 2) : G.IsHamiltonian := by
  classical
  have n0 : (2 : ℤ) ≤ (Fintype.card V : ℤ) - 1 := by omega
  by_cases hc : ∀ x y, x ≠ y → G.Adj x y
  · -- every two vertices are joined
    have e : ∀ x, G.degree x = Fintype.card V - 1 := fun x => by
      rw [← G.card_neighborFinset_eq_degree, ← card_univ, ← card_erase_of_mem (mem_univ x)]
      congr 1; ext y; simp only [mem_neighborFinset, mem_erase, mem_univ, and_true]
      exact ⟨fun h => h.ne', fun h => hc _ _ h.symm⟩
    refine isHamiltonian_of_common_le_of_connected (d := Fintype.card V - 1) (μ := 0) (κ := 2)
      hv (fun x => (e x).ge) (fun K hK => ?_) (fun x z h1 h2 => absurd (hc x z h1) h2) (by omega)
      (by omega) ?_
    · exfalso; refine hK fun a b => ?_
      by_cases hab : a = b
      · rw [hab]
      · exact Adj.reachable (show (G.induce _).Adj a b from hc _ _ fun h => hab (Subtype.ext h))
    · rw [Nat.cast_sub (by omega)]; push_cast; nlinarith
  push Not at hc
  obtain ⟨x, y, hxy, nxy⟩ := hc
  -- removing the neighbours of any vertex that is not joined to everything disconnects the graph
  have iso : ∀ x y, x ≠ y → ¬ G.Adj x y → κ ≤ G.degree x := fun x y hxy nxy => by
    rw [← G.card_neighborFinset_eq_degree]
    refine hκ _ fun pc => ?_
    have xK : x ∈ ((G.neighborFinset x : Set V)ᶜ) := by simp
    have yK : y ∈ ((G.neighborFinset x : Set V)ᶜ) := by simpa using nxy
    obtain ⟨w⟩ := pc ⟨x, xK⟩ ⟨y, yK⟩
    cases w with
    | nil => exact hxy rfl
    | cons a _ =>
      rename_i v _
      exact v.2 (by simpa using (show G.Adj x v.1 from a))
  have deg : ∀ x, κ ≤ G.degree x := fun x => by
    by_cases q : ∃ y, x ≠ y ∧ ¬ G.Adj x y
    · obtain ⟨y, h1, h2⟩ := q; exact iso x y h1 h2
    · push Not at q
      have h1 := iso _ _ hxy nxy
      have h2 : G.degree x = Fintype.card V - 1 := by
        rw [← G.card_neighborFinset_eq_degree, ← card_univ, ← card_erase_of_mem (mem_univ x)]
        congr 1; ext z; simp only [mem_neighborFinset, mem_erase, mem_univ, and_true]
        exact ⟨fun h => h.ne', fun h => q _ h.symm⟩
      have h3 := G.degree_lt_card_verts
      have h4 := G.card_neighborFinset_eq_degree
      have h5 := iso _ _ hxy nxy
      refine h5.trans (le_trans (Nat.le_sub_one_of_lt (G.degree_lt_card_verts _)) h2.ge)
  have N0 : (0 : ℤ) < (Fintype.card V : ℤ) - 1 := by linarith
  have κ1 : 1 ≤ κ := by
    by_contra q
    obtain rfl : κ = 0 := by omega
    have : (0 : ℤ) ≤ ((Fintype.card V : ℤ) - 1) * μ := mul_nonneg N0.le (by positivity)
    norm_num at h; linarith
  have κ1' : (1 : ℤ) ≤ κ := by exact_mod_cast κ1
  set Y : ℤ := μ * ((2 * κ - 1) * (κ - 1)) with hY
  have Y0 : 0 ≤ Y := mul_nonneg (by positivity) (mul_nonneg (by linarith) (by linarith))
  have d1 : 1 ≤ d := by
    by_contra q
    obtain rfl : d = 0 := by omega
    have := mul_nonneg N0.le Y0
    norm_num at h; linarith
  have d1' : (1 : ℤ) ≤ d := by exact_mod_cast d1
  -- the lower limit on the degrees may be raised to `κ`
  obtain ⟨D, hD, κD, D1, hh⟩ : ∃ D : ℕ, (∀ x, D ≤ G.degree x) ∧ κ ≤ D ∧ 1 ≤ D ∧
      ((Fintype.card V : ℤ) - 1) * (3 * D * κ + Y) < 3 * (D : ℤ) ^ 2 * κ ^ 2 := by
    by_cases q : κ ≤ d
    · exact ⟨d, hd, q, d1, h⟩
    refine ⟨κ, deg, le_rfl, κ1, ?_⟩
    have q' : (d : ℤ) ≤ κ := by exact_mod_cast (not_le.1 q).le
    have a1 := mul_lt_mul_of_pos_left h (by positivity : (0 : ℤ) < κ ^ 2)
    have a2 : (d : ℤ) ^ 2 * (3 * κ * κ + Y) ≤ κ ^ 2 * (3 * d * κ + Y) := by
      have b1 : (d : ℤ) ^ 2 * Y ≤ κ ^ 2 * Y := mul_le_mul_of_nonneg_right (by nlinarith) Y0
      have b2 : 0 ≤ (d : ℤ) * κ ^ 2 * (κ - d) := mul_nonneg (by positivity) (by linarith)
      nlinarith
    have a3 := mul_le_mul_of_nonneg_left a2 N0.le
    refine lt_of_mul_lt_mul_left (a := (d : ℤ) ^ 2) ?_ (by positivity)
    linarith
  by_cases μD : μ ≤ D
  · exact isHamiltonian_of_common_le_of_connected hv hD hκ hμ κD μD hh
  -- otherwise the degrees exceed half the number of vertices
  have big : Fintype.card V < 2 * D + 1 := by
    by_contra q
    have q' : 2 * (D : ℤ) ≤ (Fintype.card V : ℤ) - 1 := by omega
    have D0 : (1 : ℤ) ≤ D := by exact_mod_cast D1
    have μD' : (D : ℤ) ≤ μ := by exact_mod_cast (not_le.1 μD).le
    have c0 : (0 : ℤ) ≤ (2 * κ - 1) * (κ - 1) := mul_nonneg (by linarith) (by linarith)
    have c1 : (D : ℤ) * (2 * κ ^ 2 + 1) ≤ 3 * D * κ + Y := by
      have := mul_le_mul_of_nonneg_right μD' c0; rw [hY]; nlinarith
    have c2 := mul_le_mul q' c1 (by positivity) N0.le
    have c3 : (0 : ℤ) < D ^ 2 * (κ ^ 2 + 2) := by positivity
    nlinarith
  have : Nonempty V := ⟨x⟩
  obtain ⟨c, L, hc⟩ := exists_cycle_of_two_le (G := G) fun x => (show 2 ≤ D by omega).trans (hD x)
  refine hc.isHamiltonian fun x => ?_
  by_contra hx
  push Not at hx
  obtain ⟨b, ⟨m⟩⟩ := hc.exists_miss hx
  have := m.size hD
  omega

end HamSRG

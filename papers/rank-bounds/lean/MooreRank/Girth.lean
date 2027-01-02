import MooreRank.Sign.Odd
import MooreRank.Five.Main
/-! # The limits stated for graphs given by degree, number of vertices and girth -/
set_option linter.unusedSectionVars false
namespace MooreRank
variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj] {k : ℕ}

/-- A `k`-regular graph on `k² + 1` vertices with girth at least five is a Moore graph in the
working form. -/
theorem Moore.of_girth (hreg : G.IsRegularOfDegree k) (hcard : Fintype.card V = k ^ 2 + 1)
    (hgirth : 5 ≤ G.egirth) : Moore G k := by
  have tri : ∀ {x y z}, G.Adj x y → G.Adj y z → G.Adj z x → False := by
    intro x y z xy yz zx
    have hc : (SimpleGraph.Walk.cons xy (.cons yz (.cons zx .nil))).IsCycle := by
      rw [SimpleGraph.Walk.isCycle_def]
      have := xy.ne; have := yz.ne; have := zx.ne
      simp_all [eq_comm]
    have := hgirth.trans hc.egirth_le_length
    simp at this; exact absurd this (by decide)
  have uniq : ∀ {p q w w'}, p ≠ q → G.Adj w p → G.Adj w q → G.Adj w' p → G.Adj w' q → w = w' := by
    intro p q w w' hpq h1 h2 h3 h4
    by_contra hw
    have hc : (SimpleGraph.Walk.cons h1 (.cons h3.symm (.cons h4 (.cons h2.symm .nil)))).IsCycle := by
      rw [SimpleGraph.Walk.isCycle_def]
      have := h1.ne; have := h2.ne; have := h3.ne; have := h4.ne
      simp_all [eq_comm]
    have := hgirth.trans hc.egirth_le_length
    simp at this; exact absurd this (by decide)
  refine ⟨hreg, tri, ?_, uniq⟩
  intro p q hpq hadj
  let S := (G.neighborFinset p).sigma (fun w => (G.neighborFinset w).erase p)
  have hS : S.card = k * (k - 1) := by
    rw [Finset.card_sigma, Finset.sum_congr rfl (g := fun _ => k - 1)]
    · rw [Finset.sum_const, G.card_neighborFinset_eq_degree, hreg p, smul_eq_mul]
    · intro w hw
      rw [Finset.card_erase_of_mem (by simpa using (G.mem_neighborFinset _ _ |>.1 hw).symm),
        G.card_neighborFinset_eq_degree, hreg w]
  let T := Finset.univ \ insert p (G.neighborFinset p)
  have hT : T.card = k * (k - 1) := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, hcard,
      Finset.card_insert_of_notMem (by simp), G.card_neighborFinset_eq_degree, hreg p]
    rcases k with _ | k
    · simp
    · simp only [Nat.add_sub_cancel]; rw [Nat.sub_eq_iff_eq_add] <;> nlinarith
  have hmap : ∀ t ∈ S, t.2 ∈ T := by
    rintro ⟨w, x⟩ h
    simp only [S, Finset.mem_sigma, Finset.mem_erase, G.mem_neighborFinset] at h
    simp only [T, Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_insert,
      G.mem_neighborFinset, not_or]
    exact ⟨h.2.1, fun e => tri h.1 h.2.2 e.symm⟩
  have hinj : Set.InjOn (fun t : (_ : V) × V => t.2) S := by
    rintro ⟨w, x⟩ h ⟨w', x'⟩ h' (rfl : x = x')
    simp only [S, Finset.coe_sigma, Set.mem_sigma_iff, Finset.mem_coe, Finset.mem_erase,
      G.mem_neighborFinset] at h h'
    obtain rfl := uniq h.2.1.symm h.1.symm h.2.2 h'.1.symm h'.2.2
    rfl
  have hsurj := Finset.surjOn_of_injOn_of_card_le _ hmap hinj (by rw [hS, hT])
  have hq : q ∈ T := by simp [T, hpq.symm, hadj]
  obtain ⟨⟨w, x⟩, hx, rfl⟩ := hsurj hq
  simp only [S, Finset.coe_sigma, Set.mem_sigma_iff, Finset.mem_coe, Finset.mem_erase,
      G.mem_neighborFinset] at hx
  exact ⟨w, hx.1.symm, hx.2.2⟩

/-- **`q₃ ≤ 1299`**, where `q₃ = 1730 - rank₃ (A - I)`. -/
theorem q3_le (hreg : G.IsRegularOfDegree 57) (hcard : Fintype.card V = 57 ^ 2 + 1)
    (hgirth : 5 ≤ G.egirth) : 1730 - (G.adjMatrix (ZMod 3) - 1).rank ≤ 1299 := by
  have : Nonempty V := Fintype.card_pos_iff.1 (by omega)
  have := rank_ge_431 (Moore.of_girth hreg hcard hgirth)
  omega

/-- **`q₃` is odd.** -/
theorem q3_odd (hreg : G.IsRegularOfDegree 57) (hcard : Fintype.card V = 57 ^ 2 + 1)
    (hgirth : 5 ≤ G.egirth) : Odd (G.adjMatrix (ZMod 3) - 1).rank := by
  have : Nonempty V := Fintype.card_pos_iff.1 (by omega)
  have hG := Moore.of_girth hreg hcard hgirth
  rw [show G.adjMatrix (ZMod 3) - 1 = A G - 1 from rfl, rank_eq hG (by decide)]
  exact (N_even hG).add_one

/-- **`q₅` is odd.** -/
theorem q5_odd (hreg : G.IsRegularOfDegree 57) (hcard : Fintype.card V = 57 ^ 2 + 1)
    (hgirth : 5 ≤ G.egirth) : Odd (G.adjMatrix (ZMod 5) - 2).rank := by
  have : Nonempty V := Fintype.card_pos_iff.1 (by omega)
  exact five_odd (Moore.of_girth hreg hcard hgirth)

/-- **`q₅ ≤ 1289`**, where `q₅ = 1730 - rank₅ (A - 2 I)`. -/
theorem q5_le (hreg : G.IsRegularOfDegree 57) (hcard : Fintype.card V = 57 ^ 2 + 1)
    (hgirth : 5 ≤ G.egirth) : 1730 - (G.adjMatrix (ZMod 5) - 2).rank ≤ 1289 := by
  have : Nonempty V := Fintype.card_pos_iff.1 (by omega)
  have h := Five.rank_ge (Moore.of_girth hreg hcard hgirth)
  obtain ⟨t, ht⟩ := q5_odd hreg hcard hgirth
  omega

end MooreRank

import MooreRank.Joint.Limit
/-! # The joint limits, from the degree, the number of vertices and the girth -/
namespace MooreRank
open Matrix
variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

/-- **`q₃ + q₅ ≤ 2318`**, where `q₃ = 1730 - rank₃ (A - I)` and `q₅ = 1730 - rank₅ (A - 2 I)`. -/
theorem q3_add_q5_le (hreg : G.IsRegularOfDegree 57) (hcard : Fintype.card V = 57 ^ 2 + 1)
    (hgirth : 5 ≤ G.egirth) : (1730 - (G.adjMatrix (ZMod 3) - 1).rank) +
      (1730 - (G.adjMatrix (ZMod 5) - 2).rank) ≤ 2318 := by
  have : Nonempty V := Fintype.card_pos_iff.1 (by omega)
  have hG := Moore.of_girth hreg hcard hgirth
  have h1 := rank_ge_431 hG
  have h3 := q3_le hreg hcard hgirth
  have h5 := q5_le hreg hcard hgirth
  rw [show G.adjMatrix (ZMod 3) - 1 = A G - 1 from rfl, rank_eq hG (by decide)] at *
  have h2 : 1140 ≤ (N G).rank + (G.adjMatrix (ZMod 5) - 2).rank := ranks_sum hG (by omega)
  obtain ⟨a, ha⟩ := N_even hG
  obtain ⟨b, hb⟩ := q5_odd hreg hcard hgirth
  omega

/-- **The smaller of `q₃` and `q₅` is at most 1131.** -/
theorem min_q3_q5_le (hreg : G.IsRegularOfDegree 57) (hcard : Fintype.card V = 57 ^ 2 + 1)
    (hgirth : 5 ≤ G.egirth) : min (1730 - (G.adjMatrix (ZMod 3) - 1).rank)
      (1730 - (G.adjMatrix (ZMod 5) - 2).rank) ≤ 1131 := by
  have : Nonempty V := Fintype.card_pos_iff.1 (by omega)
  have hG := Moore.of_girth hreg hcard hgirth
  rw [show G.adjMatrix (ZMod 3) - 1 = A G - 1 from rfl, rank_eq hG (by decide)]
  have h2 : 597 ≤ (N G).rank ∨ 598 ≤ (G.adjMatrix (ZMod 5) - 2).rank := ranks_max hG
  obtain ⟨a, ha⟩ := N_even hG
  obtain ⟨b, hb⟩ := q5_odd hreg hcard hgirth
  omega

end MooreRank

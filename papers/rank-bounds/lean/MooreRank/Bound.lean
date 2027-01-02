import MooreRank.Main
/-! # Degree 57: the rank of `A - I` modulo three is at least 430 -/
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
namespace MooreRank
open Matrix Finset
variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj] {k : ℕ}

theorem rank_eq (hG : Moore G k) [Nonempty V] (hk : (k : K3) = 0) :
    (A G - 1).rank = (N G).rank + 1 := by
  apply le_antisymm
  · have h := rank_add_le' (N G) (-J V)
    have h1 : (J V).rank ≤ 1 := by
      have : J V = vecMulVec (fun _ => 1) (fun _ => 1) := by ext; simp [vecMulVec_apply]
      rw [this]; exact rank_vecMulVec_le _ _
    rw [rank_neg', show N G + -J V = A G - 1 by unfold N; abel] at h
    omega
  · rw [Nat.succ_le_iff, ← finrank_range_mulVecLin, ← finrank_range_mulVecLin]
    have h1 : (A G - 1) *ᵥ (1 : V → K3) = -1 := by
      rw [sub_mulVec, A_1 hG hk, one_mulVec, zero_sub]
    have h2 : A G - 1 = N G - J V := by unfold N; abel
    have h3 : N G = (A G - 1) * (1 - J V) := by
      rw [Matrix.mul_sub, Matrix.mul_one, Matrix.sub_mul, AJ hG hk, Matrix.one_mul, zero_sub]; unfold N; abel
    apply Submodule.finrank_lt_finrank_of_lt
    refine lt_of_le_of_ne ?_ ?_
    · conv_lhs => rw [h3, mulVecLin_mul]
      exact LinearMap.range_comp_le_range _ _
    · intro h
      have : (-1 : V → K3) ∈ LinearMap.range (A G - 1).mulVecLin := ⟨1, h1⟩
      rw [← h] at this
      obtain ⟨y, hy⟩ := this
      have h4 := one_dot_N hG hk y
      rw [← mulVecLin_apply, hy, dotProduct_neg, one_dot_one hG hk] at h4
      exact absurd h4 (by decide)

/-- **The rank of `A - I` modulo three is at least 430** for a Moore graph of degree 57. -/
theorem rank_ge (hG : Moore G 57) [Nonempty V] : 430 ≤ (G.adjMatrix (ZMod 3) - 1).rank := by
  have hk : ((57 : ℕ) : K3) = 0 := by decide
  rw [show G.adjMatrix (ZMod 3) - 1 = A G - 1 from rfl, rank_eq hG hk]
  obtain ⟨w, h, h1, h2, h3⟩ := summary hG hk (by norm_num)
  rw [hG.card] at h3
  norm_num at h2 h3
  generalize (N G).rank = d at *
  by_contra hd
  have hd' : d ≤ 428 := by omega
  have h5 : 423 < d := by
    by_contra h6
    have : d * (d - 1) ≤ 423 * 422 := Nat.mul_le_mul (by omega) (by omega)
    norm_num at this
    linarith
  have h7 : ∀ C w0 : ℕ, h ≤ C → w0 ≤ w → (C + 3080) * w0 + 3080 * C < 56 * w0 ^ 2 →
      C + 3080 ≤ 112 * w0 → False := fun C w0 c1 c2 c3 c4 => by
    obtain ⟨x, rfl⟩ := Nat.exists_eq_add_of_le c2
    have c5 : (h + (w0 + x)) * (w0 + x + 3080) ≤ (C + (w0 + x)) * (w0 + x + 3080) :=
      Nat.mul_le_mul_right _ (by omega)
    have c6 := Nat.mul_le_mul_right x c4
    nlinarith
  interval_cases d <;> norm_num at h3
  · exact h7 193 367 (by omega) (by omega) (by norm_num) (by norm_num)
  · exact h7 617 368 (by omega) (by omega) (by norm_num) (by norm_num)
  · exact h7 1042 369 (by omega) (by omega) (by norm_num) (by norm_num)
  · exact h7 1468 370 (by omega) (by omega) (by norm_num) (by norm_num)
  · exact h7 1895 371 (by omega) (by omega) (by norm_num) (by norm_num)

end MooreRank

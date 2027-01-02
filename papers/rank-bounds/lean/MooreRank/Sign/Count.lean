import MooreRank.Sign.Det8
/-! # The only place where the sign step uses the graph: closed walks of length four -/
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
namespace MooreRank
open Matrix Finset
variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

/-- edges written from the smaller to the larger end -/
def Up (G : SimpleGraph V) [DecidableRel G.Adj] (o : V → ℕ) : Matrix V V ℤ :=
  of fun p q => if G.Adj p q ∧ o p < o q then 1 else 0

theorem up_cases (o : V → ℕ) (p q : V) : (Up G o p q = 0 ∨ Up G o p q = 1) ∧
    (Up G o p q = 1 → G.Adj p q) ∧ Up G o p q * Up G o p q = Up G o p q ∧
    G.adjMatrix ℤ p q * Up G o p q = Up G o p q ∧
    G.adjMatrix ℤ q p * Up G o p q = Up G o p q := by
  by_cases h : G.Adj p q <;> by_cases h' : o p < o q <;>
    simp [Up, h, h', G.adj_comm q p]

theorem up_add (o : V → ℕ) (ho : Function.Injective o) (p q : V) :
    G.adjMatrix ℤ p q = Up G o p q + Up G o q p := by
  by_cases h : G.Adj p q
  · rcases lt_trichotomy (o p) (o q) with h1 | h1 | h1
    · simp [Up, h, h.symm, h1, h1.le, not_lt.2 h1.le]
    · exact absurd (ho h1) h.ne
    · simp [Up, h, h.symm, h1, not_lt.2 h1.le]
  · simp [Up, h, G.adj_comm q p]

/-- `e₂ (A Uᵀ)` is even: this uses that two vertices have at most one common neighbour. -/
theorem e2_even (hG : Moore G 57) [Nonempty V] (o : V → ℕ) (ho : Function.Injective o) :
    Even (e2 (G.adjMatrix ℤ * (Up G o)ᵀ)) := by
  set A := G.adjMatrix ℤ with hA
  set U := Up G o with hU
  set dp : V → ℤ := fun p => ∑ q, U p q with hdp
  set dm : V → ℤ := fun q => ∑ p, U p q with hdm
  set e : ℤ := ∑ p, dp p with he
  have he' : ∑ q, dm q = e := sum_comm
  have hd : ∀ p, dp p + dm p = 57 := fun p => by
    have := int_row hG p
    rw [← hA] at this
    simp only [hdp, hdm]
    rw [← sum_add_distrib, ← sum_congr rfl fun q _ => up_add o ho p q]
    exact_mod_cast this
  have h2e : 2 * e = 57 * 3250 := by
    have h1 : ∑ p, (dp p + dm p) = 57 * 3250 := by
      rw [sum_congr rfl fun p _ => hd p, sum_const, card_univ, hG.card]; norm_num
    rw [sum_add_distrib, he'] at h1
    linarith
  have ht : (A * Uᵀ).trace = e := by
    simp only [Matrix.trace, diag_apply, Matrix.mul_apply, transpose_apply, he, hdp]
    exact sum_congr rfl fun p _ => sum_congr rfl fun q _ => (up_cases o p q).2.2.2.1
  have key : ∀ p q r s, A p q * U r q * (A r s * U p s) =
      (if p = r then U p q * U p s else 0) + (if q = s then U r q * U p q else 0) -
        (if p = r then (if q = s then U p q else 0) else 0) := fun p q r s => by
    by_cases h1 : p = r
    · subst h1
      have a1 := (up_cases (G := G) o p q).2.2.2.1
      have a2 := (up_cases (G := G) o p s).2.2.2.1
      have a3 := (up_cases (G := G) o p q).2.2.1
      rw [← hA, ← hU] at a1 a2
      rw [← hU] at a3
      rw [a1, a2, ite_eq_left rfl, ite_eq_left rfl]
      by_cases h2 : q = s
      · subst h2; simp [a3]
      · simp [h2]
    · by_cases h2 : q = s
      · subst h2
        have a1 := (up_cases (G := G) o r q).2.2.2.1
        have a2 := (up_cases (G := G) o p q).2.2.2.1
        rw [← hA, ← hU] at a1 a2
        simp only [h1, ite_false, ite_true, zero_add, sub_zero]
        linear_combination (U r q) * (A r q) * a2 + U p q * a1
      · simp only [h1, h2, ite_false, add_zero, sub_zero]
        by_cases g1 : G.Adj p q
        swap; · simp [hA, g1]
        by_cases g2 : G.Adj r s
        swap; · simp [hA, g2]
        have b1 := up_cases (G := G) o r q
        have b2 := up_cases (G := G) o p s
        rw [← hU] at b1 b2
        rcases b1.1 with c1 | c1
        · simp [c1]
        rcases b2.1 with c2 | c2
        · simp [c2]
        exact absurd (hG.uniq h1 g1.symm (b1.2.1 c1).symm (b2.2.1 c2).symm g2.symm) h2
  have htt : (A * Uᵀ * (A * Uᵀ)).trace = ∑ p, (dp p ^ 2 + dm p ^ 2) - e := by
    have h1 : (A * Uᵀ * (A * Uᵀ)).trace =
        ∑ p, ∑ r, ∑ q, ∑ s, A p q * U r q * (A r s * U p s) := by
      simp only [Matrix.trace, diag_apply, Matrix.mul_apply, transpose_apply, sum_mul_sum]
    rw [h1]
    simp only [key, sum_add_distrib, sum_sub_distrib]
    congr 1
    · congr 1
      · refine sum_congr rfl fun p _ => ?_
        rw [sum_eq_single p (fun r _ hr => by simp [hr.symm]) (by simp)]
        simp only [ite_true, hdp, sq, sum_mul_sum]
      · have h2 : ∀ p r, (∑ q, ∑ s, if q = s then U r q * U p q else 0) = ∑ q, U r q * U p q :=
          fun p r => sum_congr rfl fun q _ => by simp
        simp only [h2]
        rw [sum_congr rfl fun p _ => sum_comm, sum_comm]
        refine sum_congr rfl fun q _ => ?_
        rw [sum_comm]
        simp only [hdm, sq, sum_mul_sum]
    · rw [he]
      refine sum_congr rfl fun p _ => ?_
      rw [sum_eq_single p (fun r _ hr => by simp [hr.symm]) (by simp)]
      simp [hdp]
  have h4 : ∀ p, ∃ c, dp p ^ 2 + dm p ^ 2 = 1 + 4 * c := fun p => by
    have h5 : dm p = 57 - dp p := by linarith [hd p]
    obtain ⟨c, hc⟩ := Int.even_mul_succ_self (dp p)
    exact ⟨812 - 29 * dp p + c, by rw [h5]; linear_combination 2 * hc⟩
  choose c hc using h4
  have h5 := two_e2 (A * Uᵀ)
  rw [ht, htt, sum_congr rfl fun p _ => hc p, sum_add_distrib, ← mul_sum, sum_const, card_univ,
    hG.card] at h5
  have h6 : e = 92625 := by linarith
  rw [h6] at h5
  norm_num at h5
  rw [Int.even_iff]; omega

end MooreRank

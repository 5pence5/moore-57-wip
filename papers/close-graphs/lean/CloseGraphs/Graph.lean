import CloseGraphs.Zero

/-!
# How close two strongly regular graphs can be
-/

namespace CloseGraphs

open Matrix Finset

variable {V : Type*} [Fintype V] [DecidableEq V]

/-! ### Complements -/

def co (A : Matrix V V ℤ) : Matrix V V ℤ := fun x y => 1 - (if x = y then 1 else 0) - A x y

theorem IsSRG.co {k c e μ : ℤ} {A : Matrix V V ℤ} (h : IsSRG k c e μ A) :
    IsSRG (Fintype.card V - k - 1) (-c - 2) (e - c - 1) (Fintype.card V - 2 * k + μ + c) (co A) where
  zo x y := by
    unfold CloseGraphs.co
    by_cases hxy : x = y
    · subst hxy; simp [h.diag]
    · rcases h.zo x y with h1 | h1 <;> simp [hxy, h1]
  symm x y := by unfold CloseGraphs.co; rw [h.symm x y]; simp only [eq_comm]
  diag x := by simp [CloseGraphs.co, h.diag]
  row x := by
    simp only [CloseGraphs.co, sum_sub_distrib, h.row]; simp; ring
  sq x y := by
    have h1 : ∀ z, CloseGraphs.co A x z * CloseGraphs.co A z y = 1 - (if x = z then 1 else 0) -
        (if z = y then 1 else 0) + (if x = z then (if z = y then 1 else 0) else 0) - A x z - A z y +
        (if x = z then A z y else 0) + (if z = y then A x z else 0) + A x z * A z y := fun z => by
      unfold CloseGraphs.co; split_ifs <;> ring
    have h2 : ∑ z, A z y = k := by rw [← h.row y]; exact sum_congr rfl fun z _ => h.symm z y
    rw [sum_congr rfl fun z _ => h1 z]
    simp only [sum_add_distrib, sum_sub_distrib, h.row, h2, h.sq, sum_ite_eq, sum_ite_eq', mem_univ,
      if_true]
    simp only [CloseGraphs.co, sum_const, card_univ, nsmul_eq_mul, mul_one]
    split_ifs <;> ring

theorem tot_co {k c e μ : ℤ} {A B : Matrix V V ℤ} (hA : IsSRG k c e μ A) (hB : IsSRG k c e μ B) :
    tot (co A) (co B) = tot A B := by
  refine sum_congr rfl fun x _ => ?_
  rw [← p_swap hA hB]
  refine sum_congr rfl fun y _ => ?_
  unfold co
  by_cases hxy : x = y
  · subst hxy; simp [hA.diag, hB.diag]
  · simp [hxy]; ring

theorem co_ne {A B : Matrix V V ℤ} (h : A ≠ B) : co A ≠ co B := fun h' => h <| by
  ext x y
  have := congrFun (congrFun h' x) y
  unfold co at this
  linarith

/-! ### Graphs -/

variable {G H : SimpleGraph V} [DecidableRel G.Adj] [DecidableRel H.Adj] {v k l m : ℕ}

theorem isSRG_adjMatrix (h : G.IsSRGWith v k l m) :
    IsSRG (k : ℤ) ((l : ℤ) - m) ((k : ℤ) - m) m (G.adjMatrix ℤ) where
  zo x y := by rw [SimpleGraph.adjMatrix_apply]; split_ifs <;> simp
  symm x y := by simp only [SimpleGraph.adjMatrix_apply, G.adj_comm]
  diag x := by simp
  row x := by
    rw [← h.regular x, ← SimpleGraph.card_neighborFinset_eq_degree, SimpleGraph.neighborFinset_eq_filter,
      card_filter]
    push_cast; simp only [SimpleGraph.adjMatrix_apply]
  sq x y := by
    have h1 := congrFun (congrFun (h.matrix_eq (α := ℤ)) x) y
    rw [pow_two, Matrix.mul_apply] at h1
    rw [h1]
    simp only [Matrix.add_apply, Matrix.smul_apply]
    simp only [SimpleGraph.adjMatrix_apply, Matrix.one_apply, SimpleGraph.compl_adj, nsmul_eq_mul]
    by_cases hxy : x = y
    · subst hxy; simp
    · by_cases ha : G.Adj x y <;> simp [hxy, ha]

theorem tot_eq : tot (G.adjMatrix ℤ) (H.adjMatrix ℤ) = 2 * ((G.edgeFinset \ H.edgeFinset).card : ℤ) := by
  rw [← SimpleGraph.edgeFinset_sdiff]
  have h1 : ∑ x, ((G \ H).degree x : ℤ) = 2 * ((G \ H).edgeFinset.card : ℤ) := by
    have h := (G \ H).sum_degrees_eq_twice_card_edges
    rw [← Nat.cast_sum, h]; push_cast; congr!
  rw [← h1]
  refine sum_congr rfl fun x _ => ?_
  rw [← SimpleGraph.card_neighborFinset_eq_degree, SimpleGraph.neighborFinset_eq_filter, card_filter]
  push_cast
  refine sum_congr rfl fun y _ => ?_
  simp only [SimpleGraph.adjMatrix_apply, SimpleGraph.sdiff_adj]
  by_cases h1 : G.Adj x y <;> by_cases h2 : H.Adj x y <;> simp [h1, h2]

theorem adjMatrix_ne (h : G ≠ H) : G.adjMatrix ℤ ≠ H.adjMatrix ℤ := fun h' => h <| by
  ext x y
  have := congrFun (congrFun h' x) y
  simp only [SimpleGraph.adjMatrix_apply] at this
  by_cases h1 : G.Adj x y <;> by_cases h2 : H.Adj x y <;> simp [h1, h2] at this ⊢

/-- The bound up to one edge, Section 2 of the paper. Two different strongly regular graphs with parameters `(v, k, l, m)` on the same
vertices: at least `max(k - m, k - l - 1) + 1` edges of the first are missing from the second.
There is no condition on the parameters. -/
theorem lost_edges_ge (hG : G.IsSRGWith v k l m) (hH : H.IsSRGWith v k l m) (hne : G ≠ H) :
    max ((k : ℤ) - m) ((k : ℤ) - l - 1) + 1 ≤ ((G.edgeFinset \ H.edgeFinset).card : ℤ) := by
  have hA := isSRG_adjMatrix hG
  have hB := isSRG_adjMatrix hH
  have h1 := tot_ge hA hB (adjMatrix_ne hne)
  have h2 := tot_ge hA.co hB.co (co_ne (adjMatrix_ne hne))
  rw [tot_co hA hB] at h2
  rw [tot_eq] at h1 h2
  rcases max_cases ((k : ℤ) - m) ((k : ℤ) - l - 1) with h | h <;> omega

/-- **Theorem 1.1 of the paper.** With `0 < m < k` and `l < k - 1`, the bound improves by one, except for the
pentagon. -/
theorem lost_edges_ge_sharp (hG : G.IsSRGWith v k l m) (hH : H.IsSRGWith v k l m) (hne : G ≠ H)
    (hm : 0 < m) (hmk : m < k) (hlk : l + 1 < k) (h5 : v ≠ 5) :
    max ((k : ℤ) - m) ((k : ℤ) - l - 1) + 2 ≤ ((G.edgeFinset \ H.edgeFinset).card : ℤ) := by
  have hA := isSRG_adjMatrix hG
  have hB := isSRG_adjMatrix hH
  have hAB := adjMatrix_ne hne
  have hbase := lost_edges_ge hG hH hne
  by_cases h0 : (l : ℤ) - m = 0
  · by_contra hlt
    rw [h0] at hA hB
    have he := tight_zero hA hB hAB (by
      rw [tot_eq]
      rcases max_cases ((k : ℤ) - m) ((k : ℤ) - l - 1) with h | h <;> omega)
    omega
  by_cases h2 : (l : ℤ) - m = -2
  · by_contra hlt
    rw [h2] at hA hB
    have he := tight_zero hA.co hB.co (co_ne hAB) (by
      rw [tot_co hA hB, tot_eq]
      rcases max_cases ((k : ℤ) - m) ((k : ℤ) - l - 1) with h | h <;> omega)
    omega
  rcases lt_trichotomy ((l : ℤ) - m) (-1) with hc | hc | hc
  · have h3 := tot_ge_of_pos hA.co hB.co (co_ne hAB) (by omega)
    rw [tot_co hA hB, tot_eq] at h3
    rcases max_cases ((k : ℤ) - m) ((k : ℤ) - l - 1) with h | h <;> omega
  · by_contra hlt
    rw [hc] at hA hB
    have h3 : tot (G.adjMatrix ℤ) (H.adjMatrix ℤ) = 2 * ((k : ℤ) - m) + 2 := by
      rw [tot_eq]
      rcases max_cases ((k : ℤ) - m) ((k : ℤ) - l - 1) with h | h <;> omega
    have he := tight_neg_one hA hB hAB h3
    have hv : 0 < v := by
      obtain ⟨x, -⟩ := exists_p_pos hA hB hAB
      rw [← hG.card]; exact Fintype.card_pos_iff.2 ⟨x⟩
    have hpar := SimpleGraph.IsSRGWith.param_eq G hG hv
    obtain rfl : k = l + 2 := by omega
    obtain rfl : m = l + 1 := by omega
    have h6 : l + 2 - l - 1 = 1 := by omega
    rw [h6, mul_one] at hpar
    obtain ⟨t, ht⟩ : ∃ t, t = v - (l + 2) - 1 := ⟨_, rfl⟩
    rw [← ht] at hpar
    have ht2 : t = 2 := by
      have : 1 < t := by
        by_contra hh
        have : t = 0 ∨ t = 1 := by omega
        rcases this with rfl | rfl <;> omega
      have : t < 3 := by
        by_contra hh
        have : 3 * (l + 1) ≤ t * (l + 1) := Nat.mul_le_mul_right _ (by omega)
        omega
      omega
    subst ht2
    omega
  · have h3 := tot_ge_of_pos hA hB hAB (by omega)
    rw [tot_eq] at h3
    rcases max_cases ((k : ℤ) - m) ((k : ℤ) - l - 1) with h | h <;> omega

/-- Theorem 1.1 again, with the maximum written as a minimum plus a correction. -/
theorem lost_edges_ge_min (hG : G.IsSRGWith v k l m) (hH : H.IsSRGWith v k l m) (hne : G ≠ H)
    (hm : 0 < m) (hmk : m < k) (hlk : l + 1 < k) (h5 : v ≠ 5) :
    min ((k : ℤ) - m) ((k : ℤ) - l - 1) + |(l : ℤ) - m + 1| + 2 ≤
      ((G.edgeFinset \ H.edgeFinset).card : ℤ) := by
  have h1 := lost_edges_ge_sharp hG hH hne hm hmk hlk h5
  rcases abs_cases ((l : ℤ) - m + 1) with h | h <;> omega

end CloseGraphs

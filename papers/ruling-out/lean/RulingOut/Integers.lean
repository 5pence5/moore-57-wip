import Mathlib

/-!
# Proposition 2.2, for every degree
-/

open Matrix

namespace RulingOut
variable {n : Type*} [Fintype n] [DecidableEq n]

/-- The graph of a symmetric matrix with entries 0 and 1 and zero diagonal. -/
theorem exists_graph {R : Type*} [CommRing R] [Nontrivial R] [DecidableEq R] {M : Matrix n n R}
    (hs : M.IsSymm) (hd : ∀ i, M i i = 0) (h01 : ∀ i j, M i j = 0 ∨ M i j = 1) :
    ∃ (G : SimpleGraph n) (_ : DecidableRel G.Adj), M = G.adjMatrix R := by
  let G : SimpleGraph n :=
    { Adj := fun i j => M i j = 1
      symm := ⟨fun i j h => by rw [← h]; exact congrFun (congrFun hs i) j⟩
      loopless := ⟨fun i h => zero_ne_one ((hd i).symm.trans h)⟩ }
  refine ⟨G, fun i j => inferInstanceAs (Decidable (M i j = 1)), ?_⟩
  ext i j
  rw [SimpleGraph.adjMatrix_apply]
  change _ = if M i j = 1 then 1 else 0
  rcases h01 i j with h | h
  · rw [h, ite_eq_right zero_ne_one]
  · rw [h, ite_eq_left rfl]

theorem diag_sum {R : Type*} [CommRing R] {M : Matrix n n R} {k : R} (hs : M.IsSymm)
    (hq : M * M + M = (k - 1) • 1 + of fun _ _ => 1) (i : n) : ∑ j, M i j * M i j + M i i = k := by
  have h := congrFun (congrFun hq i) i
  rw [Matrix.add_apply, Matrix.mul_apply, Matrix.add_apply, Matrix.smul_apply, one_apply_eq, of_apply,
    smul_eq_mul, mul_one, sub_add_cancel] at h
  rw [← h]; congr 1
  exact Finset.sum_congr rfl fun j _ => by rw [show M j i = M i j from congrFun (congrFun hs i) j]

/-- **True integers**: an integer matrix with the Moore equation and row sums `k` is a graph. -/
theorem graph_of_integers {M : Matrix n n ℤ} {k : ℤ} (hs : M.IsSymm)
    (hq : M * M + M = (k - 1) • 1 + of fun _ _ => 1) (hr : ∀ i, ∑ j, M i j = k) :
    ∃ (G : SimpleGraph n) (_ : DecidableRel G.Adj), M = G.adjMatrix ℤ := by
  have key : ∀ i, (∀ j, M i j * (M i j - 1) = 0) ∧ M i i = 0 := by
    intro i
    have h1 := diag_sum hs hq i
    have h2 : ∑ j, M i j * (M i j - 1) = -M i i := by
      simp only [mul_sub, mul_one, Finset.sum_sub_distrib, hr]; linarith
    have nn : ∀ a : ℤ, 0 ≤ a * (a - 1) := fun a => by
      rcases le_or_gt a 0 with h | h
      · nlinarith
      · exact mul_nonneg h.le (by omega)
    have h3 := Finset.single_le_sum (f := fun j => M i j * (M i j - 1)) (fun j _ => nn _) (Finset.mem_univ i)
    simp only [h2] at h3
    have h4 : M i i = 0 := by nlinarith [mul_self_nonneg (M i i)]
    rw [h4, neg_zero] at h2
    exact ⟨fun j => (Finset.sum_eq_zero_iff_of_nonneg fun j _ => nn _).1 h2 j (Finset.mem_univ j), h4⟩
  refine exists_graph hs (fun i => (key i).2) fun i j => ?_
  rcases mul_eq_zero.1 ((key i).1 j) with h | h
  · exact Or.inl h
  · exact Or.inr (by linarith)

/-- **No negative entries**: a matrix over an ordered field with the Moore equation, row sums `k`, trace
zero and no negative entry is a graph. -/
theorem graph_of_nonneg {R : Type*} [Field R] [LinearOrder R] [IsStrictOrderedRing R] {M : Matrix n n R}
    {k : R} (hs : M.IsSymm) (hq : M * M + M = (k - 1) • 1 + of fun _ _ => 1) (hr : ∀ i, ∑ j, M i j = k)
    (ht : M.trace = 0) (hn : ∀ i j, 0 ≤ M i j) :
    ∃ (G : SimpleGraph n) (_ : DecidableRel G.Adj), M = G.adjMatrix R := by
  have hd : ∀ i, M i i = 0 := fun i =>
    (Finset.sum_eq_zero_iff_of_nonneg fun i _ => hn i i).1 ht i (Finset.mem_univ i)
  have le1 : ∀ i j, M i j ≤ 1 := by
    intro i j
    by_cases hij : i = j
    · subst hij; rw [hd]; exact zero_le_one
    have h := congrFun (congrFun hq i) j
    rw [Matrix.add_apply, Matrix.mul_apply, Matrix.add_apply, Matrix.smul_apply, one_apply_ne hij, of_apply,
      smul_zero, zero_add] at h
    have : 0 ≤ ∑ l, M i l * M l j := Finset.sum_nonneg fun l _ => mul_nonneg (hn _ _) (hn _ _)
    linarith
  refine exists_graph hs hd fun i j => ?_
  have h1 := diag_sum hs hq i
  have h2 : ∑ j, M i j * (1 - M i j) = 0 := by
    simp only [mul_sub, mul_one, Finset.sum_sub_distrib, hr]; rw [hd] at h1; linarith
  have h3 := (Finset.sum_eq_zero_iff_of_nonneg fun j _ =>
    mul_nonneg (hn i j) (sub_nonneg.2 (le1 i j))).1 h2 j (Finset.mem_univ j)
  rcases mul_eq_zero.1 h3 with h | h
  · exact Or.inl h
  · exact Or.inr (by linarith)

end RulingOut

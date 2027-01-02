import ExtremalCovers.Graph
import ExtremalCovers.Levels
import ExtremalCovers.Fib

/-! **Theorem 1** (the floor) and the final statements for graphs. -/

open Finset Polynomial

namespace ExtremalCovers

lemma ev_neg (q x : ℝ) (j : ℕ) : ev q (-x) j = (-1) ^ j * ev q x j := by
  induction j using Nat.strong_induction_on with
  | _ j ih =>
    match j with
    | 0 => simp [ev_zero]
    | 1 => simp [ev_one]
    | j + 2 => rw [ev_succ, ev_succ, ih (j + 1) (by omega), ih j (by omega)]; ring

/-- **Theorem 1.** If the numbers `l a` have the same low moments as the tree, and all lie in `[-θ, θ]`
for a positive root `θ` of `F_{m+1}`, then every `l a` is a root of `F_{m+1}`. -/
theorem floor_rigid {ι : Type*} [Fintype ι] {q : ℝ} (hq : 0 < q) {m : ℕ} {N : ℝ} (l : ι → ℝ)
    (ho : ∀ i j, i ≤ m → j ≤ m →
      ∑ a, ev q (l a) i * ev q (l a) j = if i = j then N * hh q j else 0)
    {θ : ℝ} (hθ : 0 < θ) (hr : ev q θ (m + 1) = 0) (hl : ∀ a, |l a| ≤ θ) :
    ∀ a, ev q (l a) (m + 1) = 0 := by
  have hr' : ev q (-θ) (m + 1) = 0 := by rw [ev_neg, hr, mul_zero]
  have d1 : ∀ x, (x - θ) * (ker q θ (m + 1)).eval x = 1 / hh q m * (ev q θ m * ev q x (m + 1)) := by
    intro x
    have := congrArg (eval x) (darboux hq θ m)
    rw [hr] at this
    simpa [ev] using this
  have d2 : ∀ x, (x + θ) * (ker q (-θ) (m + 1)).eval x = 1 / hh q m * (ev q (-θ) m * ev q x (m + 1)) := by
    intro x
    have := congrArg (eval x) (darboux hq (-θ) m)
    rw [hr'] at this
    simpa [ev] using this
  have hh0 := hh_pos hq m
  have ne : ev q θ m ≠ 0 := by
    intro h
    have h1 := darboux hq θ m
    rw [hr, h, C_0, zero_mul, zero_mul, sub_zero, mul_zero] at h1
    have h2 := (mul_eq_zero.1 h1).resolve_left (X_sub_C_ne_zero θ)
    have := ker_pos hq θ m
    rw [h2, eval_zero] at this
    exact lt_irrefl _ this
  have kz : (ker q θ (m + 1)).eval (-θ) = 0 := by
    have := d1 (-θ)
    rw [hr', mul_zero, mul_zero] at this
    exact (mul_eq_zero.1 this).resolve_left (by linarith)
  have kz' : (ker q (-θ) (m + 1)).eval θ = 0 := by
    have := d2 θ
    rw [hr, mul_zero, mul_zero] at this
    exact (mul_eq_zero.1 this).resolve_left (by linarith)
  have kev : ∀ s x, (ker q s (m + 1)).eval x = ∑ j ∈ range (m + 1), ev q s j / hh q j * ev q x j := by
    intro s x
    rw [ker, ← coe_evalRingHom, map_sum]
    exact Finset.sum_congr rfl fun j _ => by rw [coe_evalRingHom, eval_mul, eval_C, ← ev]
  have hsum : ∑ a, (ker q θ (m + 1)).eval (l a) * (ker q (-θ) (m + 1)).eval (l a) = 0 := by
    have : ∀ a, (ker q θ (m + 1)).eval (l a) * (ker q (-θ) (m + 1)).eval (l a)
        = ∑ i ∈ range (m + 1), ∑ j ∈ range (m + 1),
          ev q θ i / hh q i * (ev q (-θ) j / hh q j) * (ev q (l a) i * ev q (l a) j) := by
      intro a
      rw [kev, kev, Finset.sum_mul_sum]
      exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
    rw [Finset.sum_congr rfl fun a _ => this a, Finset.sum_comm]
    have h2 : ∀ i ∈ range (m + 1), ∑ a, ∑ j ∈ range (m + 1),
        ev q θ i / hh q i * (ev q (-θ) j / hh q j) * (ev q (l a) i * ev q (l a) j)
        = N * (ev q θ i / hh q i * ev q (-θ) i) := by
      intro i hi
      rw [Finset.sum_comm]
      have h3 : ∀ j ∈ range (m + 1), ∑ a, ev q θ i / hh q i * (ev q (-θ) j / hh q j) *
          (ev q (l a) i * ev q (l a) j)
          = if i = j then N * (ev q θ i / hh q i * ev q (-θ) i) else 0 := by
        intro j hj
        rw [← Finset.mul_sum, ho i j (by have := mem_range.1 hi; omega) (by have := mem_range.1 hj; omega)]
        by_cases h : i = j
        · subst h
          have := (hh_pos hq i).ne'
          simp only [if_true]; field_simp
        · simp [h]
      rw [Finset.sum_congr rfl h3, Finset.sum_ite_eq, if_pos hi]
    rw [Finset.sum_congr rfl h2, ← Finset.mul_sum, ← kev, kz, mul_zero]
  set s : ℝ := (-1) ^ m with hs
  have hs2 : s * s = 1 := by rw [hs, ← mul_pow]; norm_num
  have prod : ∀ x, (θ ^ 2 - x ^ 2) * (s * ((ker q θ (m + 1)).eval x * (ker q (-θ) (m + 1)).eval x))
      = - (1 / hh q m * (ev q θ m * ev q x (m + 1))) ^ 2 := by
    intro x
    have a := d1 x
    have b := d2 x
    rw [ev_neg, ← hs] at b
    have : (θ ^ 2 - x ^ 2) * (s * ((ker q θ (m + 1)).eval x * (ker q (-θ) (m + 1)).eval x))
      = - s * (((x - θ) * (ker q θ (m + 1)).eval x) * ((x + θ) * (ker q (-θ) (m + 1)).eval x)) := by ring
    rw [this, a, b]
    linear_combination (-(1 / hh q m * (ev q θ m * ev q x (m + 1))) ^ 2) * hs2
  have sgn : ∀ a, s * ((ker q θ (m + 1)).eval (l a) * (ker q (-θ) (m + 1)).eval (l a)) ≤ 0 := by
    intro a
    obtain ⟨h1, h2⟩ := abs_le.1 (hl a)
    rcases eq_or_lt_of_le h2 with h | h
    · rw [h, kz', mul_zero, mul_zero]
    rcases eq_or_lt_of_le h1 with h' | h'
    · rw [← h', kz, zero_mul, mul_zero]
    have hpos : 0 < θ ^ 2 - l a ^ 2 := by nlinarith
    by_contra hc
    push_neg at hc
    have := mul_pos hpos hc
    rw [prod] at this
    nlinarith [sq_nonneg (1 / hh q m * (ev q θ m * ev q (l a) (m + 1)))]
  have hz := (Finset.sum_eq_zero_iff_of_nonpos (fun a _ => sgn a)).1 (by rw [← Finset.mul_sum, hsum, mul_zero])
  intro a
  have h1 := prod (l a)
  rw [hz a (mem_univ a), mul_zero] at h1
  have h2 : 1 / hh q m * (ev q θ m * ev q (l a) (m + 1)) = 0 := by
    have : (1 / hh q m * (ev q θ m * ev q (l a) (m + 1))) ^ 2 = 0 := by linarith
    exact pow_eq_zero_iff (two_ne_zero) |>.1 this
  have h3 : 1 / hh q m ≠ 0 := by positivity
  exact ((mul_eq_zero.1 ((mul_eq_zero.1 h2).resolve_left h3))).resolve_left ne

/-- trace of a polynomial in a real symmetric matrix -/
lemma trace_poly {V : Type*} [Fintype V] [DecidableEq V] (A : Matrix V V ℝ) (hA : A.IsHermitian)
    (p : ℝ[X]) : (aeval A p).trace = (A.charpoly.roots.map (fun x => p.eval x)).sum := by
  have h1 : aeval A p = Unitary.conjStarAlgAut ℝ _ hA.eigenvectorUnitary
      (aeval (Matrix.diagonal hA.eigenvalues) p) := by
    conv_lhs => rw [hA.spectral_theorem]
    exact aeval_algHom_apply
      ((Unitary.conjStarAlgAut ℝ (Matrix V V ℝ) hA.eigenvectorUnitary).toAlgEquiv.toAlgHom) _ p
  have h2 : aeval (Matrix.diagonal hA.eigenvalues) p = Matrix.diagonal fun i => p.eval (hA.eigenvalues i) := by
    have := aeval_algHom_apply (Matrix.diagonalAlgHom ℝ (n := V) (α := ℝ)) hA.eigenvalues p
    simp only [Matrix.diagonalAlgHom_apply] at this
    rw [this]; congr 1; ext i; simp [aeval_def, aeval_pi_apply]
  rw [h1, h2, Unitary.conjStarAlgAut_apply, Matrix.trace_mul_cycle, hA.roots_charpoly_eq_eigenvalues]
  simp [Matrix.trace_diagonal]

/-- the numbers `l a` are the eigenvalues that `H` has in addition to those of `G` -/
def NewEigenvalues {V W ι : Type*} [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W] [Fintype ι]
    (G : SimpleGraph V) [DecidableRel G.Adj] (H : SimpleGraph W) [DecidableRel H.Adj] (l : ι → ℝ) : Prop :=
  (H.adjMatrix ℝ).charpoly = (G.adjMatrix ℝ).charpoly * ∏ a, (X - C (l a))

section
variable {V W ι : Type*} [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W] [Fintype ι]
  {G : SimpleGraph V} [DecidableRel G.Adj] {H : SimpleGraph W} [DecidableRel H.Adj] {l : ι → ℝ}

lemma new_trace (h : NewEigenvalues G H l) (p : ℝ[X]) :
    ∑ a, p.eval (l a) = (aeval (H.adjMatrix ℝ) p).trace - (aeval (G.adjMatrix ℝ) p).trace := by
  have hH : (H.adjMatrix ℝ).IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial, SimpleGraph.transpose_adjMatrix]
  have hG : (G.adjMatrix ℝ).IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial, SimpleGraph.transpose_adjMatrix]
  have hne : (∏ a, (X - C (l a))) ≠ 0 := Finset.prod_ne_zero_iff.2 fun a _ => X_sub_C_ne_zero _
  rw [trace_poly _ hH, trace_poly _ hG, h, roots_mul (mul_ne_zero (Matrix.charpoly_monic _).ne_zero hne),
    Multiset.map_add, Multiset.sum_add, roots_prod _ _ hne]
  simp

lemma new_orth (h : NewEigenvalues G H l) {q m : ℕ} (hGr : G.IsRegularOfDegree (q + 1))
    (hHr : H.IsRegularOfDegree (q + 1)) (hG : NoShortCycle G (2 * m + 1)) (hH : NoShortCycle H (2 * m + 1))
    {i j : ℕ} (hi : i ≤ m) (hj : j ≤ m) :
    ∑ a, ev q (l a) i * ev q (l a) j
      = if i = j then ((Fintype.card W : ℝ) - Fintype.card V) * hh q j else 0 := by
  have := new_trace h (treeP (q : ℝ) i * treeP (q : ℝ) j)
  rw [trace_orth G hGr hG hi hj, trace_orth H hHr hH hi hj] at this
  simp only [eval_mul] at this
  rw [show ∑ a, ev q (l a) i * ev q (l a) j
    = ∑ a, (treeP (q : ℝ) i).eval (l a) * (treeP (q : ℝ) j).eval (l a) from rfl, this]
  split_ifs <;> ring

/-- **Main theorem.** Let `G` and `H` be finite graphs, both regular of degree `q + 1 ≥ 3` and without
cycles shorter than `2m - 1`, such that the spectrum of `H` is that of `G` together with a nonempty list
of new eigenvalues (for example `H` a covering of `G`). Let `θ > 0` be a root of the tree polynomial `F_m`.
If all new eigenvalues lie in `[-θ, θ]` then every one of them is a root of `F_m`, `m ≤ 4`,
and `m = 4` forces `q = F_{2i} F_{2i+1}` with Fibonacci numbers. -/
theorem levels_of_graphs [Nonempty ι] {q m : ℕ} (hq : 2 ≤ q) (hm : 1 ≤ m)
    (hGr : G.IsRegularOfDegree (q + 1)) (hHr : H.IsRegularOfDegree (q + 1))
    (hG : NoShortCycle G (2 * m - 1)) (hH : NoShortCycle H (2 * m - 1))
    (h : NewEigenvalues G H l) {θ : ℝ} (hθ : 0 < θ) (hr : (treeP (q : ℝ) m).eval θ = 0)
    (hl : ∀ a, |l a| ≤ θ) :
    (∀ a, (treeP (q : ℝ) m).eval (l a) = 0) ∧ m ≤ 4 ∧
      (m = 4 → ∃ i, q = Nat.fib (2 * i) * Nat.fib (2 * i + 1)) := by
  classical
  obtain ⟨m, rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
  rw [show 2 * (m + 1) - 1 = 2 * m + 1 by omega] at hG hH
  have q0 : (0 : ℝ) < q := by exact_mod_cast (by omega : 0 < q)
  have orth := fun i j (hi : i ≤ m) (hj : j ≤ m) => new_orth h hGr hHr hG hH hi hj
  have A := floor_rigid q0 l orth hθ hr hl
  have dg : ∀ p : ℝ[X], aeval (Matrix.diagonal l) p = Matrix.diagonal fun a => p.eval (l a) := by
    intro p
    have := aeval_algHom_apply (Matrix.diagonalAlgHom ℝ (n := ι) (α := ℝ)) l p
    simp only [Matrix.diagonalAlgHom_apply] at this
    rw [this]; congr 1; ext i; simp [aeval_def, aeval_pi_apply]
  have E : ExtremalMatrix (q : ℝ) (m + 1) (Matrix.diagonal l) := by
    refine ⟨?_, fun j h1 h2 => ?_⟩
    · rw [dg, ← Matrix.diagonal_zero]; congr 1; ext a; exact A a
    · rw [dg, Matrix.trace_diagonal]
      have := orth 0 j (by omega) (by omega)
      rw [if_neg (by omega)] at this
      simp only [ev_zero, one_mul] at this
      exact this
  refine ⟨A, level_le_four hq _ E, fun h4 => ?_⟩
  rw [h4] at E
  exact (square_iff_fib q).1 (level_four_square hq _ E)

end

#print axioms levels_of_graphs

end ExtremalCovers

import Nearly.Core
import Nearly.Degree

/-!
# Regular graphs in which most vertices obey the strongly regular rule

`G` is `k`-regular on `n` vertices and `k (k - l - 1) = (n - k - 1) m`, the count every strongly
regular graph with parameters `(n, k, l, m)` satisfies. A vertex `x` is *right* if it has `l` common
neighbours with each of its neighbours and `m` with every other vertex. So `G` is strongly regular
exactly when no vertex is wrong.
-/

namespace Nearly
open Matrix Finset

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
  {k l m : ℕ}

/-- number of common neighbours -/
def cn (x y : V) : ℕ := (G.neighborFinset x ∩ G.neighborFinset y).card

/-- `x` obeys the rule -/
def Right (l m : ℕ) (x : V) : Prop := ∀ y, y ≠ x → cn G x y = if G.Adj x y then l else m

instance (l m : ℕ) : DecidablePred (Right G l m) := fun _ => by unfold Right; infer_instance

/-- the wrong vertices -/
def W (l m : ℕ) : Finset V := univ.filter fun x => ¬ Right G l m x

/-- number of wrong neighbours -/
def wd (l m : ℕ) (x : V) : ℕ := ((W G l m).filter fun y => G.Adj x y).card

/-- no vertex is wrong exactly when the graph is strongly regular -/
theorem srg_iff (hr : G.IsRegularOfDegree k) :
    W G l m = ∅ ↔ G.IsSRGWith (Fintype.card V) k l m := by
  have hc : ∀ x y, Fintype.card (G.commonNeighbors x y) = cn G x y := by
    intro x y
    rw [cn, ← Set.toFinset_card]; congr 1; ext z
    simp [SimpleGraph.mem_commonNeighbors]
  constructor
  · intro h
    have h' : ∀ x, Right G l m x := by
      intro x; by_contra hx
      have : x ∈ W G l m := by simp [W, hx]
      simp [h] at this
    exact ⟨rfl, hr, fun x y hxy => by rw [hc, h' x y hxy.ne', if_pos hxy],
      fun x y hne hxy => by rw [hc, h' x y hne.symm, if_neg hxy]⟩
  · intro h
    rw [W, filter_eq_empty_iff]
    intro x _ hx
    refine hx fun y hy => ?_
    rw [← hc]
    split_ifs with hxy
    · exact h.of_adj x y hxy
    · exact h.of_not_adj hy.symm hxy

/-- the error matrix of the graph -/
noncomputable abbrev Er (k l m : ℕ) : Matrix V V ℚ :=
  err (G.adjMatrix ℚ) ((l : ℚ) - m) ((k : ℚ) - m) m

variable {G}

theorem adj_J (hr : G.IsRegularOfDegree k) : G.adjMatrix ℚ * J V = (k : ℚ) • J V := by
  ext x y
  simp [J, SimpleGraph.adjMatrix_mul_apply, hr x]

theorem adj_sq (x y : V) : (G.adjMatrix ℚ * G.adjMatrix ℚ) x y = cn G x y := by
  rw [SimpleGraph.adjMatrix_mul_apply]
  simp only [SimpleGraph.adjMatrix_apply, sum_boole, cn]
  congr 2; ext z; simp [G.adj_comm]

theorem cn_self (hr : G.IsRegularOfDegree k) (x : V) : cn G x x = k := by
  rw [cn, inter_self, G.card_neighborFinset_eq_degree, hr x]

theorem Er_apply (x y : V) : Er G k l m x y = cn G x y - ((l : ℚ) - m) * (if G.Adj x y then 1 else 0)
    - ((k : ℚ) - m) * (if x = y then 1 else 0) - m := by
  simp only [Er, err, Matrix.sub_apply, adj_sq, Matrix.smul_apply, SimpleGraph.adjMatrix_apply,
    Matrix.one_apply, J, of_apply, smul_eq_mul, mul_one]

theorem Er_right (hr : G.IsRegularOfDegree k) {x : V} (hx : Right G l m x) (y : V) :
    Er G k l m x y = 0 := by
  rw [Er_apply]
  rcases eq_or_ne y x with rfl | h
  · rw [cn_self hr]; simp
  · rw [hx y h]; split_ifs with h1 h2 <;> simp_all

theorem Er_zero (hr : G.IsRegularOfDegree k) (x y : V) (hx : x ∉ W G l m) : Er G k l m x y = 0 :=
  Er_right hr (by simpa [W] using hx) y

theorem Er_trace (hr : G.IsRegularOfDegree k) : (Er G k l m).trace = 0 := by
  rw [trace]; refine sum_eq_zero fun x _ => ?_
  rw [Matrix.diag_apply, Er_apply, cn_self hr]; simp

theorem Er_J (hr : G.IsRegularOfDegree k)
    (hp : (k : ℤ) * (k - l - 1) = (Fintype.card V - k - 1) * m) : Er G k l m * J V = 0 := by
  have hp' : (k : ℚ) * (k - l - 1) = (Fintype.card V - k - 1) * m := by exact_mod_cast hp
  have hk := adj_J hr
  simp only [Er, err, Matrix.sub_mul, smul_mul_assoc, Matrix.mul_assoc, hk, mul_smul_comm,
    Matrix.one_mul, J_mul_J, smul_smul]
  rw [← sub_smul, ← sub_smul, ← sub_smul]
  have : ((k : ℚ) * k - (l - m) * k - (k - m) - m * Fintype.card V) = 0 := by linear_combination hp'
  rw [this, zero_smul]

/-- **Counting neighbours of wrong vertices.** -/
theorem squares (hr : G.IsRegularOfDegree k)
    (hp : (k : ℤ) * (k - l - 1) = (Fintype.card V - k - 1) * m) :
    (∑ x ∈ W G l m, (wd G l m x : ℚ)) ^ 2 ≤ (W G l m).card *
      (((l : ℚ) - m) * (∑ x ∈ W G l m, (wd G l m x : ℚ)) + (k - m) * (W G l m).card
        + m * (W G l m).card ^ 2) := by
  set B := W G l m with hB
  let A := G.adjMatrix ℚ
  have hwd : ∀ x, (wd G l m x : ℚ) = ∑ y ∈ B, A x y := by
    intro x; simp only [wd, A, SimpleGraph.adjMatrix_apply, sum_boole, ← hB]
  have hsy : ∀ x y, A x y = A y x := fun x y => by simp [A, G.adj_comm]
  have h1 : ∀ x, ∑ y ∈ B, Er G k l m x y = 0 := by
    intro x
    have h2 := congrFun (congrFun (Er_J hr hp) x) x
    have h3 : ∑ y, Er G k l m x y = 0 := by simpa [J, Matrix.mul_apply] using h2
    rw [← h3]
    refine sum_subset (subset_univ _) fun y _ hy => ?_
    have h4 := congrFun (congrFun (err_T (c := (l : ℚ) - m) (e := (k : ℚ) - m) (m := (m : ℚ))
      (A := G.adjMatrix ℚ) G.transpose_adjMatrix) y) x
    exact h4.trans (Er_zero hr y x hy)
  have h2 : ∑ g, (wd G l m g : ℚ) ^ 2 = ((l : ℚ) - m) * (∑ x ∈ B, (wd G l m x : ℚ))
      + (k - m) * B.card + m * B.card ^ 2 := by
    have e1 : ∑ g, (wd G l m g : ℚ) ^ 2 = ∑ x ∈ B, ∑ y ∈ B, (A * A) x y := by
      simp_rw [hwd, sq, sum_mul_sum, Matrix.mul_apply]
      rw [sum_comm]; refine sum_congr rfl fun x _ => ?_
      rw [sum_comm]; refine sum_congr rfl fun y _ => ?_
      exact sum_congr rfl fun g _ => by rw [hsy g x]
    have e2 : ∀ x y, (A * A) x y = Er G k l m x y + ((l : ℚ) - m) * A x y
        + (k - m) * (if x = y then 1 else 0) + m := by
      intro x y; rw [Er_apply, ← adj_sq]; simp only [A, SimpleGraph.adjMatrix_apply]; ring
    rw [e1]
    have e3 : ∀ x ∈ B, ∑ y ∈ B, (A * A) x y = ((l : ℚ) - m) * wd G l m x + (k - m) + m * B.card := by
      intro x hx
      simp_rw [e2, sum_add_distrib, h1, ← mul_sum, ← hwd]
      simp [hx]; ring
    rw [sum_congr rfl e3, sum_add_distrib, sum_add_distrib, ← mul_sum]; simp; ring
  rw [← h2]
  refine (sq_sum_le_card_mul_sum_sq).trans ?_
  exact mul_le_mul_of_nonneg_left
    (sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ => sq_nonneg _) (by positivity)

/-- **Main theorem.** Suppose `D = (l-m)^2 + 4(k-m)` is not a square. Then there is a number `r`
with `r < |W|`, `|2k + (n-1)(l-m)| ≤ r √D`, and the wrong vertices have many wrong neighbours. -/
theorem main [Nonempty V] (hr : G.IsRegularOfDegree k)
    (hp : (k : ℤ) * (k - l - 1) = (Fintype.card V - k - 1) * m) (hmk : m ≤ k)
    (hsq : ¬ IsSquare (((l : ℤ) - m) ^ 2 + 4 * (k - m)))
    (hs : 2 * (k : ℤ) + (Fintype.card V - 1) * (l - m) ≠ 0) :
    ∃ r : ℕ, r + 1 ≤ (W G l m).card ∧
      (2 * (k : ℤ) + (Fintype.card V - 1) * (l - m)) ^ 2
        ≤ r ^ 2 * (((l : ℤ) - m) ^ 2 + 4 * (k - m)) ∧
      (2 * ((l : ℤ) - m) ^ 2 + 4 * (k - m)) * r
        - 2 * (l - m) * (2 * k + (Fintype.card V - 1) * (l - m))
          ≤ 4 * ∑ x ∈ W G l m, (wd G l m x : ℤ) := by
  set A := G.adjMatrix ℚ with hAdef
  have hA : Aᵀ = A := G.transpose_adjMatrix
  have hk : A * J V = (k : ℚ) • J V := adj_J hr
  have h0 := Er_J hr hp
  have hmk' : (m : ℚ) ≤ k := by exact_mod_cast hmk
  have hD : 0 ≤ ((l : ℚ) - m) ^ 2 + 4 * (k - m) := by nlinarith [sq_nonneg ((l : ℚ) - m)]
  have hsq' : ¬ IsSquare (((l : ℚ) - m) ^ 2 + 4 * (k - m)) := by
    have : ((l : ℚ) - m) ^ 2 + 4 * (k - m) = (((l : ℤ) - m) ^ 2 + 4 * (k - m) : ℤ) := by push_cast; ring
    rw [this, Rat.isSquare_intCast_iff]; exact hsq
  have hAt : A.trace = 0 := G.trace_adjMatrix ℚ
  have h1 := rank_bound hA hk h0 hD hsq'
  rw [Er_trace hr, hAt] at h1
  obtain ⟨E, hE⟩ := proj hA hk h0
  have h2 := trace_sq_A hE hA hk h0 hD hsq'
  rw [Er_trace hr, hAt] at h2
  have h3 := inside hE hA (W G l m) (Er_zero hr)
  have h4 : ∑ x ∈ W G l m, ∑ y ∈ W G l m, A x y ^ 2 = ∑ x ∈ W G l m, (wd G l m x : ℚ) := by
    refine sum_congr rfl fun x _ => ?_
    simp only [hAdef, SimpleGraph.adjMatrix_apply, ite_pow, one_pow, zero_pow two_ne_zero, sum_boole, wd]
  rw [h4] at h3
  have hne : (W G l m).Nonempty := by
    rw [← not_not (a := (W G l m).Nonempty), not_nonempty_iff_eq_empty]; intro he
    have hz : Er G k l m = 0 := by
      ext x y; exact Er_zero hr x y (by simp [he])
    have hz' : err A ((l : ℚ) - m) ((k : ℚ) - m) m = 0 := hz
    rw [hz', Matrix.rank_zero] at h1
    have h5 : (2 * (k : ℚ) + (Fintype.card V - 1) * (l - m)) ^ 2 ≤ 0 := by
      have := h1; push_cast at this; nlinarith
    have h6 := pow_eq_zero_iff two_ne_zero |>.1 (le_antisymm h5 (sq_nonneg _))
    exact hs (by exact_mod_cast h6)
  refine ⟨(err A ((l : ℚ) - m) ((k : ℚ) - m) m).rank, rank_lt hE _ (Er_zero hr) hne, ?_, ?_⟩
  · have : (2 * (k : ℚ) + (Fintype.card V - 1) * (l - m)) ^ 2 ≤
      (err A ((l : ℚ) - m) ((k : ℚ) - m) m).rank ^ 2 * (((l : ℚ) - m) ^ 2 + 4 * (k - m)) := by
      nlinarith
    exact_mod_cast this
  · have : (2 * ((l : ℚ) - m) ^ 2 + 4 * (k - m)) * (err A ((l : ℚ) - m) ((k : ℚ) - m) m).rank
        - 2 * (l - m) * (2 * k + (Fintype.card V - 1) * (l - m))
          ≤ 4 * ∑ x ∈ W G l m, (wd G l m x : ℚ) := by nlinarith
    exact_mod_cast this

/-- **For every parameter set.** If some vertex is wrong, then some wrong vertex has `t` wrong
neighbours with `t (t + |l - m|) > k - m`. -/
theorem wrong_degree (hr : G.IsRegularOfDegree k)
    (hp : (k : ℤ) * (k - l - 1) = (Fintype.card V - k - 1) * m) (hne : (W G l m).Nonempty) :
    ∃ x ∈ W G l m, (k : ℤ) - m < wd G l m x * (wd G l m x + |(l : ℤ) - m|) := by
  obtain ⟨x, hx, hmax⟩ := exists_max_image (W G l m) (wd G l m) hne
  refine ⟨x, hx, ?_⟩
  let f : ℚ →+* ℝ := Rat.castHom ℝ
  let M : Matrix V V ℝ := (Er G k l m).map f
  let A : Matrix V V ℝ := (G.adjMatrix ℚ).map f
  have hAA : ∀ x y, A x y = if G.Adj x y then 1 else 0 := by
    intro x y; simp [A, f, SimpleGraph.adjMatrix_apply]; split_ifs <;> simp
  have hE : G.adjMatrix ℚ * G.adjMatrix ℚ = Er G k l m + ((l : ℚ) - m) • G.adjMatrix ℚ
      + ((k : ℚ) - m) • (1 : Matrix V V ℚ) + (m : ℚ) • J V := by simp only [Er, err]; abel
  have hM : A * A = M + ((l : ℝ) - m) • A + ((k : ℝ) - m) • (1 : Matrix V V ℝ)
      + (m : ℝ) • of fun _ _ => 1 := by
    have h1 : A * A = (G.adjMatrix ℚ * G.adjMatrix ℚ).map f := (Matrix.map_mul).symm
    rw [h1, hE]; ext x y
    by_cases hxy : x = y <;> by_cases h2 : G.Adj x y <;>
      simp_all [M, A, f, J, Matrix.one_apply]
  have hMne : M ≠ 0 := by
    intro h
    have hx' : ¬ Right G l m x := by simpa [W] using hx
    refine hx' fun y hy => ?_
    have h1 : f (Er G k l m x y) = 0 := congrFun (congrFun h x) y
    have h2 : Er G k l m x y = 0 := by simpa [f] using h1
    rw [Er_apply, if_neg (Ne.symm hy)] at h2
    split_ifs at h2 ⊢ with h3
    · have : (cn G x y : ℚ) = l := by linarith
      exact_mod_cast this
    · have : (cn G x y : ℚ) = m := by linarith
      exact_mod_cast this
  have h := row_large (A := A) (M := M) (c := (l : ℝ) - m) (e := (k : ℝ) - m) (m := m)
    (t := wd G l m x)
    (by rw [show Aᵀ = ((G.adjMatrix ℚ)ᵀ).map f from rfl, G.transpose_adjMatrix])
    (fun x y => by rw [hAA]; split_ifs <;> norm_num) hM
    (fun x => by
      have h2 := congrFun (congrFun (Er_J hr hp) x) x
      have h3 : ∑ y, Er G k l m x y = 0 := by simpa [J, Matrix.mul_apply] using h2
      have h4 := congrArg f h3
      rw [map_sum, map_zero] at h4; exact h4)
    (by
      have h1 := err_comm (c := (l : ℚ) - m) (e := (k : ℚ) - m) (m := m)
        (G.transpose_adjMatrix) (adj_J hr)
      have h2 := congrArg (fun X : Matrix V V ℚ => X.map f) h1
      simp only [Matrix.map_mul] at h2; exact h2)
    (by
      have h1 := congrArg f (Er_trace (l := l) (m := m) hr)
      rw [map_zero, trace, map_sum] at h1
      exact h1.ge)
    hMne (W G l m) (fun x y hx => by
      change f (Er G k l m x y) = 0
      rw [Er_zero hr x y hx, map_zero]) (by positivity)
    (fun y hy => by
      simp_rw [hAA]; rw [sum_boole]; exact_mod_cast hmax y hy)
  have h' : ((k : ℤ) - m : ℝ) < wd G l m x * (wd G l m x + |(l : ℝ) - m|) := by exact_mod_cast h
  exact_mod_cast h'

end Nearly

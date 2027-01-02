import Covers.Lines

/-!
# No graph has parameters in the family of `Three.family`

For `t ≥ 3` there is no distance-regular graph with intersection array
`{t²(2t-3), (t-1)(2t²-3t-1), t+1; 1, t-1, t(2t²-3t-1)}`.

Every edge lies in exactly one line (`Lines.exists_line`, `Lines.line_unique`).  The matrix of points
and lines shows that there are at least as many lines as the rank of `A + t`, and counting the lines
shows that there are fewer.
-/

open Finset Matrix

namespace Lines

set_option linter.unusedSectionVars false

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

/-- `G` is distance-regular of diameter at most three with intersection array
`{k, b₁, b₂; 1, c₂, c₃}`. -/
structure HasArray (G : SimpleGraph V) [DecidableRel G.Adj] (k b₁ b₂ c₂ c₃ : ℕ) : Prop where
  conn : G.Connected
  diam : ∀ x y, G.dist x y ≤ 3
  deg : ∀ x, (univ.filter fun z => G.Adj x z).card = k
  hb₁ : ∀ x y, G.dist x y = 1 → (univ.filter fun z => G.Adj x z ∧ G.dist z y = 2).card = b₁
  hb₂ : ∀ x y, G.dist x y = 2 → (univ.filter fun z => G.Adj x z ∧ G.dist z y = 3).card = b₂
  hc₂ : ∀ x y, G.dist x y = 2 → (univ.filter fun z => G.Adj x z ∧ G.dist z y = 1).card = c₂
  hc₃ : ∀ x y, G.dist x y = 3 → (univ.filter fun z => G.Adj x z ∧ G.dist z y = 2).card = c₃

/-! ### The matrix part -/

section matrix

/-- A real number `q` is an eigenvalue bound in this form: if `B` is symmetric and `B * B = q • B`,
then the quadratic form of `B` is the square of the length of `B w` divided by `q`. -/
lemma form_of_idem {B : Matrix V V ℝ} (hs : Bᵀ = B) {q : ℝ} (hB : B * B = q • B) (w : V → ℝ) :
    q * (w ⬝ᵥ B *ᵥ w) = (B *ᵥ w) ⬝ᵥ (B *ᵥ w) := by
  have : (B *ᵥ w) ⬝ᵥ (B *ᵥ w) = w ⬝ᵥ (B * B) *ᵥ w := by
    rw [← mulVec_mulVec, dotProduct_mulVec w B, ← mulVec_transpose, hs]
  rw [this, hB, smul_mulVec, dotProduct_smul, smul_eq_mul]

lemma trace_le {P : Matrix V V ℝ} (hP : P * P = P) {ι : Type*} [Fintype ι]
    (f : (V → ℝ) →ₗ[ℝ] (ι → ℝ)) (h : ∀ w, f w = 0 → P *ᵥ w = 0) :
    P.trace ≤ Fintype.card ι := by
  have e : IsIdempotentElem (P.mulVecLin) := by
    rw [IsIdempotentElem, Module.End.mul_eq_comp, ← mulVecLin_mul, hP]
  have t1 := (LinearMap.IsIdempotentElem.isProj_range _ e).trace
  rw [trace_mulVecLin_eq] at t1
  rw [t1]
  have h1 := LinearMap.finrank_range_add_finrank_ker f
  have h2 := LinearMap.finrank_range_add_finrank_ker (P.mulVecLin)
  have h3 : LinearMap.ker f ≤ LinearMap.ker (P.mulVecLin) := fun w hw => by
    rw [LinearMap.mem_ker] at hw ⊢; rw [mulVecLin_apply]; exact h w hw
  have h4 := Submodule.finrank_mono h3
  have h5 := Submodule.finrank_le (LinearMap.range f)
  rw [Module.finrank_fintype_fun_eq_card] at h5
  exact_mod_cast (by omega : Module.finrank ℝ (LinearMap.range (P.mulVecLin)) ≤ Fintype.card ι)

/-- The polynomial in `a` that vanishes at `p`, `q` and, on the all-ones vector, at `K`. -/
def pol (a j : Matrix V V ℝ) (p q g : ℝ) : Matrix V V ℝ := (a - p • 1) * (a - q • 1) - g • j

lemma mul_shift {M a : Matrix V V ℝ} {K : ℝ} (h : M * a = K • M) (p : ℝ) :
    M * (a - p • 1) = (K - p) • M := by rw [mul_sub, h, mul_smul_comm, mul_one, ← sub_smul]

lemma shift_mul {M a : Matrix V V ℝ} {K : ℝ} (h : a * M = K • M) (p : ℝ) :
    (a - p • 1) * M = (K - p) • M := by rw [sub_mul, h, smul_mul_assoc, one_mul, ← sub_smul]

lemma shift_vec {a : Matrix V V ℝ} {w : V → ℝ} {K : ℝ} (h : a *ᵥ w = K • w) (p : ℝ) :
    (a - p • 1) *ᵥ w = (K - p) • w := by rw [sub_mulVec, h, smul_mulVec, one_mulVec, ← sub_smul]

section pol

variable {a j : Matrix V V ℝ} {p q r K v g : ℝ} (h1 : a * j = K • j) (h2 : j * a = K • j)
  (h3 : j * j = v • j) (hg : g * v = (K - p) * (K - q))
  (hc : (a - r • 1) * ((a - p • 1) * (a - q • 1)) = (g * (K - r)) • j)

include h2 h3 hg in
lemma j_pol : j * pol a j p q g = 0 := by
  have : j * ((a - p • 1) * (a - q • 1)) = ((K - p) * (K - q)) • j := by
    rw [← mul_assoc, mul_shift h2, smul_mul_assoc, mul_shift h2, smul_smul]
  rw [pol, mul_sub, this, mul_smul_comm, h3, smul_smul, hg, sub_self]

include h1 hc in
lemma a_pol : a * pol a j p q g = r • pol a j p q g := by
  have : (a - r • 1) * pol a j p q g = 0 := by
    rw [pol, mul_sub, hc, mul_smul_comm, sub_mul, h1, smul_mul_assoc, one_mul, ← sub_smul, smul_smul,
      sub_self]
  rw [sub_mul, smul_mul_assoc, one_mul] at this
  exact sub_eq_zero.mp this

include h1 h2 h3 hg hc in
lemma pol_mul : pol a j p q g * pol a j p q g = ((r - p) * (r - q)) • pol a j p q g := by
  have e1 := a_pol h1 hc
  have e2 := j_pol h2 h3 hg
  have : (a - p • 1) * (a - q • 1) * pol a j p q g = ((r - p) * (r - q)) • pol a j p q g := by
    rw [mul_assoc, shift_mul e1, mul_smul_comm, shift_mul e1, smul_smul, mul_comm]
  calc pol a j p q g * pol a j p q g
      = (a - p • 1) * (a - q • 1) * pol a j p q g - g • (j * pol a j p q g) := by
        rw [← smul_mul_assoc, ← sub_mul]; rfl
    _ = _ := by rw [this, e2, smul_zero, sub_zero]

lemma pol_symm (ha : aᵀ = a) (hj : jᵀ = j) : (pol a j p q g)ᵀ = pol a j p q g := by
  have : (a - p • 1) * (a - q • 1) = (a - q • 1) * (a - p • 1) := by
    simp only [sub_mul, mul_sub, smul_mul_assoc, mul_smul_comm, one_mul, mul_one, smul_sub]
    rw [smul_comm p q]; abel
  rw [pol, transpose_sub, transpose_smul, hj, transpose_mul, transpose_sub, transpose_sub,
    transpose_smul, transpose_smul, transpose_one, ha, this]

end pol

end matrix

/-- What the matrix part needs from the graph: the degree and a cubic equation. -/
structure Spec (G : SimpleGraph V) [DecidableRel G.Adj] (k h t v : ℝ) : Prop where
  card : (Fintype.card V : ℝ) = v
  deg : ∀ x, ((G.neighborFinset x).card : ℝ) = k
  cubic : (G.adjMatrix ℝ + t • 1) * ((G.adjMatrix ℝ - h • 1) * (G.adjMatrix ℝ + 1)) =
    (t * (k - h)) • (Matrix.of fun _ _ => 1 : Matrix V V ℝ)
  hv : v * t = (k + 1) * (k + t)
  ht : 1 < t
  hk : 0 < k
  hh : 0 < h

section spec

variable {k h t v : ℝ}

/-- The all-ones matrix. -/
local notation "J" => (Matrix.of fun _ _ => 1 : Matrix V V ℝ)
local notation "A" => G.adjMatrix ℝ

lemma AJ (s : Spec G k h t v) : A * J = k • J := by
  ext x y
  have := s.deg x
  rw [SimpleGraph.card_neighborFinset_eq_degree] at this
  simp [this]

lemma Jt : (J)ᵀ = J := rfl

lemma JA (s : Spec G k h t v) : J * A = k • J := by
  have := congrArg transpose (AJ s)
  rwa [transpose_mul, SimpleGraph.transpose_adjMatrix, transpose_smul, Jt] at this

lemma JJ (s : Spec G k h t v) : J * J = v • J := by
  ext x y; simp [Matrix.mul_apply, ← s.card]

/-- The three multiples of projections on the eigenspaces of `-t`, `h` and `-1`. -/
lemma three (s : Spec G k h t v) :
    (pol A J h (-1) (t * (k - h) / (k + t)) * pol A J h (-1) (t * (k - h) / (k + t)) =
      ((-t - h) * (-t - -1)) • pol A J h (-1) (t * (k - h) / (k + t)) ∧
      J * pol A J h (-1) (t * (k - h) / (k + t)) = 0) ∧
    pol A J (-1) (-t) t * pol A J (-1) (-t) t = ((h - -1) * (h - -t)) • pol A J (-1) (-t) t ∧
    pol A J h (-t) (t * (k - h) / (k + 1)) * pol A J h (-t) (t * (k - h) / (k + 1)) =
      ((-1 - h) * (-1 - -t)) • pol A J h (-t) (t * (k - h) / (k + 1)) := by
  have c := s.cubic
  have hv := s.hv
  have ht := s.ht
  have hk := s.hk
  have n1 : k + t ≠ 0 := by linarith
  have n2 : k + 1 ≠ 0 := by linarith
  have n3 : t ≠ 0 := by linarith
  refine ⟨⟨pol_mul (AJ s) (JA s) (JJ s) ?_ ?_, j_pol (JA s) (JJ s) ?_⟩,
    pol_mul (AJ s) (JA s) (JJ s) ?_ ?_, pol_mul (AJ s) (JA s) (JJ s) ?_ ?_⟩
  · field_simp; linear_combination (k - h) * hv
  · rw [neg_smul, sub_neg_eq_add, neg_smul, sub_neg_eq_add, one_smul, c]
    congr 1; field_simp; ring
  · field_simp; linear_combination (k - h) * hv
  · linear_combination hv
  · rw [neg_smul, sub_neg_eq_add, neg_smul, sub_neg_eq_add, one_smul, ← c]
    simp only [sub_mul, mul_sub, add_mul, mul_add, smul_mul_assoc, mul_smul_comm, one_mul, mul_one,
      smul_sub, smul_add, mul_assoc, smul_smul]
    module
  · field_simp; linear_combination (k - h) * hv
  · rw [neg_smul, sub_neg_eq_add, neg_smul, sub_neg_eq_add, one_smul]
    have : t * (k - h) / (k + 1) * (k - -1) = t * (k - h) := by field_simp; ring
    rw [this, ← c]
    simp only [sub_mul, mul_sub, add_mul, mul_add, smul_mul_assoc, mul_smul_comm, one_mul, mul_one,
      smul_sub, smul_add, mul_assoc, smul_smul]
    module

/-- The form of `A + t` is not negative, and where it vanishes `A w = -t w` and `J w = 0`. -/
lemma form_nonneg (s : Spec G k h t v) (w : V → ℝ) :
    0 ≤ w ⬝ᵥ (A + t • 1) *ᵥ w ∧
      (w ⬝ᵥ (A + t • 1) *ᵥ w = 0 → (A + t • 1) *ᵥ w = 0 ∧ J *ᵥ w = 0) := by
  obtain ⟨-, b1, b2⟩ := three s
  have ht := s.ht
  have hk := s.hk
  have hh := s.hh
  have f1 := form_of_idem (pol_symm (SimpleGraph.transpose_adjMatrix (G := G)) Jt) b1 w
  have f2 := form_of_idem (pol_symm (SimpleGraph.transpose_adjMatrix (G := G)) Jt) b2 w
  set P := pol A J (-1) (-t) t with hP
  set Q := pol A J h (-t) (t * (k - h) / (k + 1)) with hQ
  have n2 : k + 1 ≠ 0 := by linarith
  have e : (h + 1) • (A + t • 1) = P - Q + (t * (h + 1) / (k + 1)) • J := by
    have : t * (h + 1) / (k + 1) = t - t * (k - h) / (k + 1) := by field_simp; ring
    rw [this, hP, hQ, pol, pol]
    simp only [sub_mul, mul_sub, add_mul, mul_add, smul_mul_assoc, mul_smul_comm, one_mul, mul_one,
      smul_sub, smul_add, mul_assoc, smul_smul]
    module
  have fJ : w ⬝ᵥ J *ᵥ w = (∑ x, w x) ^ 2 := by
    simp only [dotProduct, mulVec, of_apply, one_mul, ← sum_mul, sq]
  have e2 : (h + 1) * (w ⬝ᵥ (A + t • 1) *ᵥ w) =
      w ⬝ᵥ P *ᵥ w - w ⬝ᵥ Q *ᵥ w + (t * (h + 1) / (k + 1)) * (∑ x, w x) ^ 2 := by
    rw [← fJ, ← smul_eq_mul, ← dotProduct_smul, ← smul_mulVec, e, add_mulVec, sub_mulVec,
      dotProduct_add, dotProduct_sub, smul_mulVec, dotProduct_smul, smul_eq_mul]
  have g1 := dotProduct_self_star_nonneg (P *ᵥ w)
  have g2 := dotProduct_self_star_nonneg (Q *ᵥ w)
  simp only [star_trivial] at g1 g2
  have c1 : 0 < (h - -1) * (h - -t) := by apply mul_pos <;> linarith
  have c2 : 0 < (1 + h) * (t - 1) := by apply mul_pos <;> linarith
  have p1 : 0 ≤ w ⬝ᵥ P *ᵥ w := by
    by_contra q; push Not at q; nlinarith
  have p2 : w ⬝ᵥ Q *ᵥ w ≤ 0 := by
    by_contra q; push Not at q; nlinarith
  have p3 : 0 < t * (h + 1) / (k + 1) := by positivity
  have p4 := mul_nonneg p3.le (sq_nonneg (∑ x, w x))
  refine ⟨?_, fun z => ?_⟩
  · by_contra q; push Not at q; nlinarith
  · rw [z, mul_zero] at e2
    have q1 : w ⬝ᵥ P *ᵥ w = 0 := by linarith
    have q2 : w ⬝ᵥ Q *ᵥ w = 0 := by linarith
    have q3 : (t * (h + 1) / (k + 1)) * (∑ x, w x) ^ 2 = 0 := by linarith
    rw [q1, mul_zero] at f1
    rw [q2, mul_zero] at f2
    have r1 := dotProduct_self_eq_zero.mp f1.symm
    have r2 := dotProduct_self_eq_zero.mp f2.symm
    have r3 : ∑ x, w x = 0 := by
      rcases mul_eq_zero.mp q3 with q | q
      · exact absurd q p3.ne'
      · exact pow_eq_zero_iff (two_ne_zero) |>.mp q
    have r4 : J *ᵥ w = 0 := by
      ext x; simp only [mulVec, dotProduct, of_apply, one_mul, r3, Pi.zero_apply]
    refine ⟨?_, r4⟩
    have : (h + 1) • ((A + t • 1) *ᵥ w) = 0 := by
      rw [← smul_mulVec, e, add_mulVec, sub_mulVec, r1, r2, smul_mulVec, r4]; simp
    exact (smul_eq_zero.mp this).resolve_left (by linarith)

/-- The projection on the sum of the eigenspaces other than that of `-t`. -/
lemma exists_proj (s : Spec G k h t v) : ∃ P : Matrix V V ℝ, P * P = P ∧
    (∀ w : V → ℝ, w ⬝ᵥ (A + t • 1) *ᵥ w = 0 → P *ᵥ w = 0) ∧
    P.trace = v - v * k * (k - h) / ((k + t) * ((t + h) * (t - 1))) := by
  obtain ⟨⟨b, bJ⟩, -, -⟩ := three s
  have ht := s.ht
  have hk := s.hk
  have hh := s.hh
  have n1 : k + t ≠ 0 := by linarith
  have n2 : t + h ≠ 0 := by linarith
  have n3 : t - 1 ≠ 0 := by linarith
  set E := pol A J h (-1) (t * (k - h) / (k + t)) with hE
  have c : (-t - h) * (-t - -1) = (t + h) * (t - 1) := by ring
  rw [c] at b
  set q := (t + h) * (t - 1) with hq
  have nq : q ≠ 0 := mul_ne_zero n2 n3
  refine ⟨1 - q⁻¹ • E, ?_, ?_, ?_⟩
  · simp only [sub_mul, mul_sub, one_mul, mul_one, smul_mul_assoc, mul_smul_comm, b, smul_smul]
    rw [inv_mul_cancel₀ nq, one_smul]; simp
  · intro w hw
    obtain ⟨h1, h2⟩ := (form_nonneg s w).2 hw
    have h3 : A *ᵥ w = -t • w := by
      rw [add_mulVec, smul_mulVec, one_mulVec] at h1
      rw [neg_smul]; exact eq_neg_of_add_eq_zero_left h1
    have h4 : E *ᵥ w = q • w := by
      rw [hE, pol, sub_mulVec, smul_mulVec, h2, smul_zero, sub_zero, ← mulVec_mulVec, shift_vec h3,
        mulVec_smul, shift_vec h3, smul_smul]
      congr 1; rw [hq]; ring
    rw [sub_mulVec, one_mulVec, smul_mulVec, h4, smul_smul, inv_mul_cancel₀ nq, one_smul, sub_self]
  · have t1 : (A * A).trace = v * k := by
      rw [trace, ← s.card, ← nsmul_eq_mul, ← card_univ, ← sum_const]
      refine sum_congr rfl fun x _ => ?_
      have := s.deg x
      rw [SimpleGraph.card_neighborFinset_eq_degree] at this
      rw [diag_apply, SimpleGraph.adjMatrix_mul_self_apply_self, this]
    have t2 : (J).trace = v := by simp [trace, ← s.card]
    have t3 : E.trace = v * (k - h) - t * (k - h) / (k + t) * v := by
      have : E = A * A - (h - 1) • A - h • 1 - (t * (k - h) / (k + t)) • J := by
        rw [hE, pol]
        simp only [sub_mul, mul_sub, smul_mul_assoc, mul_smul_comm, one_mul, mul_one,
          smul_sub, smul_smul]
        module
      rw [this, trace_sub, trace_sub, trace_sub, trace_smul, trace_smul, trace_smul, t1, t2,
        SimpleGraph.trace_adjMatrix, trace_one, s.card]
      simp only [smul_eq_mul]; ring
    rw [trace_sub, trace_smul, trace_one, s.card, t3, smul_eq_mul]
    field_simp
    ring

/-- A clique has at most `1 + k / t` vertices. -/
lemma clique_bound (s : Spec G k h t v) (hl : ∀ x y, G.Adj x y →
      ((G.neighborFinset x ∩ G.neighborFinset y).card : ℝ) = h - 1) (hkh : h < k)
    {K : Finset V} (hK : ∀ x ∈ K, ∀ y ∈ K, x ≠ y → G.Adj x y) : t * ((K.card : ℝ) - 1) ≤ k := by
  obtain ⟨⟨b, -⟩, -, -⟩ := three s
  have ht := s.ht
  have hk := s.hk
  have hh := s.hh
  have n1 : 0 < k + t := by linarith
  set w : V → ℝ := fun x => if x ∈ K then 1 else 0 with hw
  have f := form_of_idem (pol_symm (SimpleGraph.transpose_adjMatrix (G := G)) Jt) b w
  have g1 := dotProduct_self_star_nonneg (pol A J h (-1) (t * (k - h) / (k + t)) *ᵥ w)
  simp only [star_trivial] at g1
  rw [← f] at g1
  have c : 0 < (-t - h) * (-t - -1) := by nlinarith
  have p := nonneg_of_mul_nonneg_right g1 c
  have e : ∀ x ∈ K, ∀ y ∈ K, pol A J h (-1) (t * (k - h) / (k + t)) x y =
      (if x = y then k - h else 0) - t * (k - h) / (k + t) := by
    intro x hx y hy
    have : pol A J h (-1) (t * (k - h) / (k + t)) =
        A * A - (h - 1) • A - h • 1 - (t * (k - h) / (k + t)) • J := by
      rw [pol]
      simp only [sub_mul, mul_sub, smul_mul_assoc, mul_smul_comm, one_mul, mul_one,
        smul_sub, smul_smul]
      module
    have aa : (A * A) x y = ((G.neighborFinset x ∩ G.neighborFinset y).card : ℝ) := by
      rw [SimpleGraph.adjMatrix_mul_apply]
      simp only [SimpleGraph.adjMatrix_apply]
      rw [sum_boole]; congr 2; ext z; simp [G.adj_comm]
    have e3 : pol A J h (-1) (t * (k - h) / (k + t)) x y = (A * A) x y - (h - 1) * (A x y) -
        h * ((1 : Matrix V V ℝ) x y) - t * (k - h) / (k + t) * 1 := by rw [this]; rfl
    have e4 : (1 : Matrix V V ℝ) x y = if x = y then 1 else 0 := Matrix.one_apply
    rw [e3, aa, SimpleGraph.adjMatrix_apply, e4]
    by_cases q : x = y
    · subst q; rw [inter_self, s.deg x]; simp
    · simp [q, hK x hx y hy q, hl x y (hK x hx y hy q)]
  have e2 : w ⬝ᵥ pol A J h (-1) (t * (k - h) / (k + t)) *ᵥ w =
      K.card * (k - h) - K.card * K.card * (t * (k - h) / (k + t)) := by
    have : w ⬝ᵥ pol A J h (-1) (t * (k - h) / (k + t)) *ᵥ w =
        ∑ x ∈ K, ∑ y ∈ K, ((if x = y then k - h else 0) - t * (k - h) / (k + t)) := by
      simp only [dotProduct, mulVec, hw, ite_mul, one_mul, zero_mul, mul_ite, mul_one, mul_zero]
      rw [← sum_filter]
      simp only [filter_mem_eq_inter, univ_inter]
      refine sum_congr rfl fun x hx => ?_
      rw [← sum_filter]
      simp only [filter_mem_eq_inter, univ_inter]
      exact sum_congr rfl fun y hy => e x hx y hy
    rw [this]
    simp only [sum_sub_distrib, sum_ite_eq, sum_const, nsmul_eq_mul]
    rw [sum_congr rfl (fun x hx => ite_eq_left hx), sum_const, nsmul_eq_mul]; ring
  rw [e2] at p
  rcases Nat.eq_zero_or_pos K.card with z | z
  · rw [z]; simp; linarith
  · have z' : (0 : ℝ) < K.card := by exact_mod_cast z
    have p' : 0 ≤ K.card * (k - h) * ((k + t) - K.card * t) := by
      have : K.card * (k - h) * ((k + t) - K.card * t) = (k + t) *
        (K.card * (k - h) - K.card * K.card * (t * (k - h) / (k + t))) := by field_simp
      rw [this]; positivity
    have := nonneg_of_mul_nonneg_right p' (mul_pos z' (by linarith))
    linarith

end spec

/-! ### Counting lines -/

section count

variable {k l m : ℕ} {h t v : ℝ}

/-- The lines. -/
noncomputable def lines (G : SimpleGraph V) (l m : ℕ) : Finset (Finset V) := by
  classical exact univ.filter (IsLine G l m)

lemma mem_lines {K : Finset V} : K ∈ lines G l m ↔ IsLine G l m K := by simp [lines]

/-- Number of lines on two vertices. -/
lemma lines_two (hc : Counts G k l m)
    (he : ∀ x z, G.Adj x z → ∃ K, IsLine G l m K ∧ x ∈ K ∧ z ∈ K) {x y : V} (hxy : x ≠ y) :
    ((lines G l m).filter fun K => x ∈ K ∧ y ∈ K).card = if G.Adj x y then 1 else 0 := by
  split_ifs with q
  · obtain ⟨K, hK, h1, h2⟩ := he x y q
    rw [card_eq_one]
    refine ⟨K, ?_⟩
    ext K'
    simp only [mem_filter, mem_lines, mem_singleton]
    constructor
    · rintro ⟨a, b, c⟩; exact line_unique hc a hK hxy b c h1 h2
    · rintro rfl; exact ⟨hK, h1, h2⟩
  · rw [card_eq_zero, filter_eq_empty_iff]
    rintro K hK ⟨a, b⟩
    exact q ((mem_lines.mp hK).1 x a y b hxy)

/-- The sum of squares of line sums. -/
lemma squares (hc : Counts G k l m)
    (he : ∀ x z, G.Adj x z → ∃ K, IsLine G l m K ∧ x ∈ K ∧ z ∈ K) (w : V → ℝ) :
    ∑ K ∈ lines G l m, (∑ x ∈ K, w x) ^ 2 = w ⬝ᵥ (G.adjMatrix ℝ + t • 1) *ᵥ w +
      ∑ x, ((((lines G l m).filter fun K => x ∈ K).card : ℝ) - t) * w x ^ 2 := by
  have h1 : ∀ K : Finset V, (∑ x ∈ K, w x) ^ 2 =
      ∑ x, ∑ y, if x ∈ K ∧ y ∈ K then w x * w y else 0 := by
    intro K
    have : ∑ x ∈ K, w x = ∑ x, if x ∈ K then w x else 0 := by simp
    rw [this, sq, sum_mul_sum]
    refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => ?_
    by_cases a : x ∈ K <;> by_cases b : y ∈ K <;> simp [a, b]
  have h2 : ∀ x y, (∑ K ∈ lines G l m, if x ∈ K ∧ y ∈ K then w x * w y else 0) =
      (if x = y then (((lines G l m).filter fun K => x ∈ K).card : ℝ) * w x ^ 2 else 0) +
        w x * ((if G.Adj x y then 1 else 0) * w y) := by
    intro x y
    rw [← sum_filter, sum_const, nsmul_eq_mul]
    by_cases q : x = y
    · subst q; simp [sq]
    · rw [lines_two hc he q]
      by_cases c : G.Adj x y <;> simp [q, c]
  simp_rw [h1]
  rw [sum_comm]
  have h3 : ∀ x, ∑ K ∈ lines G l m, ∑ y, (if x ∈ K ∧ y ∈ K then w x * w y else 0) =
      (((lines G l m).filter fun K => x ∈ K).card : ℝ) * w x ^ 2 +
        w x * (G.adjMatrix ℝ *ᵥ w) x := by
    intro x
    rw [sum_comm, sum_congr rfl (fun y _ => h2 x y), sum_add_distrib, sum_ite_eq, ← mul_sum]
    simp only [mem_univ, ite_true, mulVec, dotProduct, SimpleGraph.adjMatrix_apply]
  rw [sum_congr rfl (fun x _ => h3 x), add_mulVec, dotProduct_add, smul_mulVec, one_mulVec,
    sum_add_distrib]
  simp only [dotProduct, Pi.smul_apply, smul_eq_mul, sub_mul, sum_sub_distrib]
  have : ∑ x, w x * (t * w x) = ∑ x, t * w x ^ 2 := sum_congr rfl fun x _ => by ring
  rw [this]; ring

/-- The lines on a vertex cover each of its neighbours once. -/
lemma lines_cover (hc : Counts G k l m)
    (he : ∀ x z, G.Adj x z → ∃ K, IsLine G l m K ∧ x ∈ K ∧ z ∈ K) (x : V) :
    ∑ K ∈ (lines G l m).filter (fun K => x ∈ K), ((K.card : ℝ) - 1) = k := by
  have h1 : ∀ K ∈ (lines G l m).filter (fun K => x ∈ K), ((K.card : ℝ) - 1) =
      ∑ y ∈ univ.erase x, if y ∈ K then 1 else 0 := by
    intro K hK
    have hx := (mem_filter.mp hK).2
    have : (univ.erase x).filter (fun y => y ∈ K) = K.erase x := by ext y; simp
    rw [← sum_filter, this, sum_const, card_erase_of_mem hx, nsmul_eq_mul, mul_one,
      Nat.cast_sub (card_pos.mpr ⟨x, hx⟩), Nat.cast_one]
  rw [sum_congr rfl h1, sum_comm]
  have h2 : ∀ y ∈ univ.erase x, (∑ K ∈ (lines G l m).filter (fun K => x ∈ K),
      if y ∈ K then (1 : ℝ) else 0) = if G.Adj x y then 1 else 0 := by
    intro y hy
    rw [← sum_filter, filter_filter, sum_const, lines_two hc he (ne_of_mem_erase hy).symm]
    split_ifs <;> simp
  rw [sum_congr rfl h2, ← sum_filter, sum_const, nsmul_eq_mul, mul_one, ← hc.deg x]
  congr 2
  ext y; simp only [mem_filter, mem_erase, mem_univ, and_true, SimpleGraph.mem_neighborFinset]
  exact ⟨fun q => q.2, fun q => ⟨q.ne', q⟩⟩

/-- Counting lines through their vertices. -/
lemma lines_share (hp : ∀ K ∈ lines G l m, K.Nonempty) :
    ∑ x, ∑ K ∈ (lines G l m).filter (fun K => x ∈ K), (1 : ℝ) / K.card = (lines G l m).card := by
  simp_rw [sum_filter]
  rw [sum_comm, card_eq_sum_ones, Nat.cast_sum]
  refine sum_congr rfl fun K hK => ?_
  have : (K.card : ℝ) ≠ 0 := by exact_mod_cast (card_pos.mpr (hp K hK)).ne'
  rw [← sum_filter]; simp [this]

end count

/-- The main step. -/
theorem no_spec {k l m t : ℕ} {v : ℝ} (ht : 3 ≤ t) (hc : Counts G k l m)
    (hk : (k : ℝ) = t ^ 2 * (2 * t - 3)) (hl : (l : ℝ) = 2 * t ^ 2 - 2 * t - 2)
    (hm : (m : ℝ) = t - 1) (s : Spec G k (2 * t ^ 2 - 2 * t - 1) t v) : False := by
  have ht' : (3 : ℝ) ≤ t := by exact_mod_cast ht
  have he : ∀ x z, G.Adj x z → ∃ K, IsLine G l m K ∧ x ∈ K ∧ z ∈ K := by
    intro x z hxz
    refine exists_line hc ?_ ?_ ?_ hxz
    · have : (2 : ℝ) ≤ m := by rw [hm]; linarith
      exact_mod_cast this
    · have : (l : ℝ) + 1 ≤ k := by rw [hl, hk]; nlinarith [sq_nonneg ((t : ℝ) - 3)]
      exact_mod_cast this
    · have : (l : ℝ) * (l + 3 * (m - 2)) < 2 * l * (l - 1) - 2 * (k - 1 - l) * (m - 1) := by
        rw [hl, hk, hm]
        obtain ⟨x, hx, e⟩ : ∃ x : ℝ, 0 ≤ x ∧ (t : ℝ) = x + 3 := ⟨t - 3, by linarith, by ring⟩
        rw [e]; ring_nf; nlinarith [pow_nonneg hx 2, pow_nonneg hx 3]
      exact_mod_cast this
  have t0 : (0 : ℝ) < t := by linarith
  set R : V → ℕ := fun x => ((lines G l m).filter fun K => x ∈ K).card with hR
  set b := (lines G l m).card with hb
  -- sizes of lines
  have up : ∀ K ∈ lines G l m, (t : ℝ) * ((K.card : ℝ) - 1) ≤ k := fun K hK =>
    clique_bound s (fun x y q => by rw [hc.adj x y q, hl]; ring) (by rw [hk]; nlinarith)
      (mem_lines.mp hK).1
  have low : ∀ K ∈ lines G l m, (2 * t ^ 2 - t) / 2 ≤ (K.card : ℝ) := by
    intro K hK
    have h1 := (mem_lines.mp hK).2.2
    have h2 : (l : ℝ) + m + 3 ≤ 2 * K.card := by exact_mod_cast h1
    rw [hl, hm] at h2; linarith
  have m1 : (1 : ℝ) < (2 * t ^ 2 - t) / 2 := by nlinarith
  have hR1 : ∀ x, (t : ℝ) ≤ R x := by
    intro x
    have h1 := lines_cover hc he x
    have h2 : ∑ K ∈ (lines G l m).filter (fun K => x ∈ K), (t : ℝ) * ((K.card : ℝ) - 1) ≤
        R x * k := by
      rw [hR, ← nsmul_eq_mul]
      exact sum_le_card_nsmul _ _ _ fun K hK => up K (mem_filter.mp hK).1
    rw [← mul_sum, h1] at h2
    exact le_of_mul_le_mul_right h2 s.hk
  -- the number of lines is at least the rank and the number of bad vertices
  let f : (V → ℝ) →ₗ[ℝ] (lines G l m → ℝ) :=
    { toFun := fun w K => ∑ x ∈ K.1, w x
      map_add' := fun a c => by ext K; simp [sum_add_distrib]
      map_smul' := fun a c => by ext K; simp [mul_sum] }
  have hf : ∀ w, f w = 0 → w ⬝ᵥ (G.adjMatrix ℝ + (t : ℝ) • 1) *ᵥ w = 0 ∧
      ∀ x, (t : ℝ) < R x → w x = 0 := by
    intro w hw
    have h1 := squares (t := t) hc he w
    have h2 : ∑ K ∈ lines G l m, (∑ x ∈ K, w x) ^ 2 = 0 := by
      refine sum_eq_zero fun K hK => ?_
      have := congrFun hw ⟨K, hK⟩
      change ∑ x ∈ K, w x = 0 at this
      rw [this]; ring
    rw [h2] at h1
    have h3 := (form_nonneg s w).1
    have h4 : ∀ x ∈ univ, 0 ≤ ((R x : ℝ) - t) * w x ^ 2 := fun x _ =>
      mul_nonneg (sub_nonneg.mpr (hR1 x)) (sq_nonneg _)
    have h5 := sum_nonneg h4
    have h6 : ∑ x, ((R x : ℝ) - t) * w x ^ 2 = 0 := by linarith
    refine ⟨by linarith, fun x hx => ?_⟩
    have h7 := (sum_eq_zero_iff_of_nonneg h4).mp h6 x (mem_univ x)
    rcases mul_eq_zero.mp h7 with q | q
    · linarith
    · exact pow_eq_zero_iff two_ne_zero |>.mp q
  have cι : (Fintype.card (lines G l m) : ℝ) = b := by simp [hb]
  obtain ⟨P, hP, hP0, hPt⟩ := exists_proj s
  have b1 := trace_le hP f fun w hw => hP0 w (hf w hw).1
  rw [cι, hPt] at b1
  set bad := univ.filter (fun x => (t : ℝ) < R x) with hbad
  have b2 : (bad.card : ℝ) ≤ b := by
    have := trace_le (P := diagonal fun x => if (t : ℝ) < R x then (1 : ℝ) else 0)
      (by rw [diagonal_mul_diagonal]; congr 1; ext x; split_ifs <;> simp) f (fun w hw => by
        ext x
        rw [mulVec_diagonal]
        by_cases q : (t : ℝ) < R x
        · simp [(hf w hw).2 x q]
        · simp [q])
    rw [cι, trace_diagonal, sum_boole] at this
    exact this
  -- counting lines through vertices
  have b3 := lines_share (G := G) (l := l) (m := m) fun K hK => by
    rw [← card_pos]
    have := low K hK
    have h2 : (0 : ℝ) < K.card := by linarith
    exact_mod_cast h2
  set S : ℝ := 4 * t * (2 * t - 3) / ((2 * t - 1) * (2 * t ^ 2 - t - 2)) with hS
  set τ : ℝ := t / ((t - 1) * (2 * t - 1)) with hτ
  have p1 : (0 : ℝ) < 2 * t - 1 := by linarith
  have p2 : (0 : ℝ) < 2 * t ^ 2 - t - 2 := by nlinarith
  have p3 : (0 : ℝ) < t - 1 := by linarith
  have c1 : ∀ x ∈ univ, ∑ K ∈ (lines G l m).filter (fun K => x ∈ K), (1 : ℝ) / K.card ≤
      τ + if (t : ℝ) < R x then S - τ else 0 := by
    intro x _
    have cov := lines_cover hc he x
    by_cases q : (t : ℝ) < R x
    · rw [ite_eq_left q]
      have h1 : ∀ K ∈ (lines G l m).filter (fun K => x ∈ K), (1 : ℝ) / K.card ≤
          ((K.card : ℝ) - 1) * (4 / ((2 * t ^ 2 - t) * (2 * t ^ 2 - t - 2))) := by
        intro K hK
        have h2 := low K (mem_filter.mp hK).1
        have h3 : (0 : ℝ) < K.card := by linarith
        have h4 : (0 : ℝ) < 2 * t ^ 2 - t := by linarith
        rw [mul_div_assoc', div_le_div_iff₀ h3 (by positivity)]
        nlinarith
      refine (sum_le_sum h1).trans ?_
      rw [← sum_mul, cov, hk, hS]
      apply le_of_eq
      have : (2 * (t : ℝ) ^ 2 - t) = t * (2 * t - 1) := by ring
      have n := p2.ne'
      have n' := p1.ne'
      generalize hy : 2 * (t : ℝ) ^ 2 - t - 2 = y at *
      rw [this]
      generalize hz : 2 * (t : ℝ) - 1 = z at *
      field_simp
      ring
    · rw [ite_eq_right q, add_zero]
      have h0 : (R x : ℝ) = t := le_antisymm (not_lt.mp q) (hR1 x)
      have h1 : ∀ K ∈ (lines G l m).filter (fun K => x ∈ K), 0 ≤ (k : ℝ) - t * ((K.card : ℝ) - 1) :=
        fun K hK => sub_nonneg.mpr (up K (mem_filter.mp hK).1)
      have h2 : ∑ K ∈ (lines G l m).filter (fun K => x ∈ K), ((k : ℝ) - t * ((K.card : ℝ) - 1)) = 0 := by
        rw [sum_sub_distrib, ← mul_sum, cov, sum_const, nsmul_eq_mul]
        change (R x : ℝ) * k - t * k = 0
        rw [h0]; ring
      have h3 := (sum_eq_zero_iff_of_nonneg h1).mp h2
      have h4 : ∀ K ∈ (lines G l m).filter (fun K => x ∈ K),
          (1 : ℝ) / K.card = 1 / ((t - 1) * (2 * t - 1)) := by
        intro K hK
        have h5 := h3 K hK
        rw [hk] at h5
        have h6 : (t : ℝ) * (t * (2 * t - 3) - ((K.card : ℝ) - 1)) = 0 := by linarith
        have h7 := (mul_eq_zero.mp h6).resolve_left t0.ne'
        congr 1; linarith
      rw [sum_congr rfl h4, sum_const, nsmul_eq_mul]
      change (R x : ℝ) * _ ≤ _
      rw [h0, hτ, mul_one_div]
  have c2 := sum_le_sum c1
  rw [b3, sum_add_distrib, ← sum_filter, sum_const, sum_const, nsmul_eq_mul, nsmul_eq_mul,
    card_univ, s.card] at c2
  have hv : v = (t - 1) ^ 3 * (2 * t - 1) * (2 * t + 1) := by
    have h1 := s.hv
    rw [hk] at h1
    have : (t : ℝ) * (v - (t - 1) ^ 3 * (2 * t - 1) * (2 * t + 1)) = 0 := by linear_combination h1
    linarith [(mul_eq_zero.mp this).resolve_left t0.ne']
  have rho : v - v * k * (k - (2 * t ^ 2 - 2 * t - 1)) /
      ((k + t) * ((t + (2 * t ^ 2 - 2 * t - 1)) * (t - 1))) =
      (t - 1) * (4 * t ^ 3 - 4 * t ^ 2 - t - 1) := by
    have e1 : (k : ℝ) + t = t * ((t - 1) * (2 * t - 1)) := by rw [hk]; ring
    have e2 : (t : ℝ) + (2 * t ^ 2 - 2 * t - 1) = (2 * t + 1) * (t - 1) := by ring
    have p4 : (0 : ℝ) < 2 * t + 1 := by linarith
    have hne : ((k : ℝ) + t) * ((t + (2 * t ^ 2 - 2 * t - 1)) * (t - 1)) ≠ 0 := by
      rw [e1, e2]; positivity
    rw [sub_eq_iff_eq_add, ← sub_eq_iff_eq_add', eq_div_iff hne, hv, hk]
    ring
  rw [rho] at b1
  obtain ⟨x, hx, e⟩ : ∃ x : ℝ, 0 ≤ x ∧ (t : ℝ) = x + 3 := ⟨t - 3, by linarith, by ring⟩
  have g1 : 0 ≤ S - τ := by
    have : S - τ = t * (t - 2) * (6 * t - 7) / ((t - 1) * (2 * t - 1) * (2 * t ^ 2 - t - 2)) := by
      rw [hS, hτ]
      have n := p2.ne'
      have n' := p1.ne'
      have n'' := p3.ne'
      rw [div_sub_div _ _ (by positivity) (by positivity), div_eq_div_iff (by positivity) (by positivity)]
      ring
    rw [this]
    have a1 : (0 : ℝ) < t - 2 := by linarith
    have a2 : (0 : ℝ) < 6 * t - 7 := by linarith
    positivity
  have g2 : (b : ℝ) * (1 - S + τ) ≤ v * τ := by
    have := mul_le_mul_of_nonneg_right b2 g1
    linarith
  have g3 : 0 < 1 - S + τ := by
    have : 1 - S + τ = (4 * t ^ 4 - 14 * t ^ 3 + 20 * t ^ 2 - 9 * t - 2) /
        ((t - 1) * (2 * t - 1) * (2 * t ^ 2 - t - 2)) := by
      rw [hS, hτ, eq_div_iff (by positivity)]
      have n := p2.ne'
      have n' := p1.ne'
      have n'' := p3.ne'
      generalize hy : 2 * (t : ℝ) ^ 2 - t - 2 = y at *
      generalize hz : 2 * (t : ℝ) - 1 = z at *
      generalize hu : (t : ℝ) - 1 = u at *
      field_simp
      rw [← hy, ← hz, ← hu]; ring
    rw [this]
    have : (0 : ℝ) < 4 * t ^ 4 - 14 * t ^ 3 + 20 * t ^ 2 - 9 * t - 2 := by
      have : 4 * (t : ℝ) ^ 4 - 14 * t ^ 3 + 20 * t ^ 2 - 9 * t - 2 =
        4 * x ^ 4 + 34 * x ^ 3 + 110 * x ^ 2 + 165 * x + 97 := by rw [e]; ring
      rw [this]; positivity
    positivity
  have g4 := (mul_le_mul_of_nonneg_right b1 g3.le).trans g2
  have g5 : (t - 1) * (4 * t ^ 3 - 4 * t ^ 2 - t - 1) * (1 - S + τ) - v * τ =
      (8 * x ^ 7 + 116 * x ^ 6 + 702 * x ^ 5 + 2307 * x ^ 4 + 4496 * x ^ 3 + 5310 * x ^ 2 +
        3627 * x + 1136) / ((2 * t - 1) * (2 * t ^ 2 - t - 2)) := by
    have : (8 * x ^ 7 + 116 * x ^ 6 + 702 * x ^ 5 + 2307 * x ^ 4 + 4496 * x ^ 3 + 5310 * x ^ 2 +
        3627 * x + 1136) = 8 * (t : ℝ) ^ 7 - 52 * t ^ 6 + 126 * t ^ 5 - 123 * t ^ 4 + 32 * t ^ 3 +
          9 * t + 2 := by rw [e]; ring
    rw [this, hS, hτ, hv, eq_div_iff (by positivity)]
    have n := p2.ne'
    have n' := p1.ne'
    have n'' := p3.ne'
    generalize hy : 2 * (t : ℝ) ^ 2 - t - 2 = y at *
    generalize hz : 2 * (t : ℝ) - 1 = z at *
    generalize hu : (t : ℝ) - 1 = u at *
    field_simp
    rw [← hy, ← hz, ← hu]; ring
  have g6 : 0 < (8 * x ^ 7 + 116 * x ^ 6 + 702 * x ^ 5 + 2307 * x ^ 4 + 4496 * x ^ 3 + 5310 * x ^ 2 +
        3627 * x + 1136) / ((2 * t - 1) * (2 * t ^ 2 - t - 2)) := by positivity
  rw [← g5] at g6
  linarith

/-! ### From the intersection array -/

section array

variable {k b₁ b₂ c₂ c₃ : ℕ}

/-- The matrix of distance `i`. -/
noncomputable def D (G : SimpleGraph V) (i : ℕ) : Matrix V V ℝ :=
  Matrix.of fun x y => if G.dist x y = i then 1 else 0

lemma adj_eq_D : G.adjMatrix ℝ = D G 1 := by
  ext x y; simp [D, SimpleGraph.adjMatrix_apply, SimpleGraph.dist_eq_one_iff_adj]

lemma adj_mul_D (i : ℕ) (x y : V) : (G.adjMatrix ℝ * D G i) x y =
    (univ.filter fun z => G.Adj x z ∧ G.dist z y = i).card := by
  rw [Matrix.mul_apply, card_filter, Nat.cast_sum]
  refine sum_congr rfl fun z _ => ?_
  by_cases a : G.Adj x z <;> by_cases b : G.dist z y = i <;>
    simp [D, SimpleGraph.adjMatrix_apply, a, b]

/-- The neighbours of `x` split by their distance from `y`. -/
lemma split_four (h : HasArray G k b₁ b₂ c₂ c₃) (x y : V) :
    (univ.filter fun z => G.Adj x z ∧ G.dist z y = 0).card +
      (univ.filter fun z => G.Adj x z ∧ G.dist z y = 1).card +
      (univ.filter fun z => G.Adj x z ∧ G.dist z y = 2).card +
      (univ.filter fun z => G.Adj x z ∧ G.dist z y = 3).card = k := by
  rw [← h.deg x]
  simp only [card_filter, ← sum_add_distrib]
  refine sum_congr rfl fun z _ => ?_
  have := h.diam z y
  by_cases a : G.Adj x z
  · simp only [a, true_and]
    interval_cases G.dist z y <;> simp
  · simp [a]

lemma far_zero (h : HasArray G k b₁ b₂ c₂ c₃) {x y : V} {i : ℕ}
    (hi : i + 1 < G.dist x y ∨ G.dist x y + 1 < i) :
    (univ.filter fun z => G.Adj x z ∧ G.dist z y = i).card = 0 := by
  rw [card_eq_zero, filter_eq_empty_iff]
  rintro z - ⟨h1, h2⟩
  have h3 := h.conn.dist_triangle (u := x) (v := z) (w := y)
  have h4 := h.conn.dist_triangle (u := z) (v := x) (w := y)
  rw [SimpleGraph.dist_eq_one_iff_adj.mpr h1] at h3
  rw [SimpleGraph.dist_eq_one_iff_adj.mpr h1.symm] at h4
  omega

lemma at_zero (h : HasArray G k b₁ b₂ c₂ c₃) {x y : V} (hxy : G.dist x y = 1) :
    (univ.filter fun z => G.Adj x z ∧ G.dist z y = 0).card = 1 := by
  rw [card_eq_one]
  refine ⟨y, ?_⟩
  ext z
  simp only [mem_filter, mem_univ, true_and, mem_singleton, h.conn.dist_eq_zero_iff]
  exact ⟨fun q => q.2, fun q => ⟨by rw [q]; exact SimpleGraph.dist_eq_one_iff_adj.mp hxy, q⟩⟩

lemma near_self (h : HasArray G k b₁ b₂ c₂ c₃) {x y : V} (hxy : G.dist x y = 0) (i : ℕ) :
    (univ.filter fun z => G.Adj x z ∧ G.dist z y = i).card = if i = 1 then k else 0 := by
  obtain rfl := h.conn.dist_eq_zero_iff.mp hxy
  split_ifs with q
  · rw [← h.deg x, q]; congr 1; ext z
    simp only [mem_filter, mem_univ, true_and, and_iff_left_iff_imp]
    exact fun a => SimpleGraph.dist_eq_one_iff_adj.mpr a.symm
  · rw [card_eq_zero, filter_eq_empty_iff]
    rintro z - ⟨a, b⟩
    exact q (b ▸ SimpleGraph.dist_eq_one_iff_adj.mpr a.symm)

lemma counts_of (h : HasArray G k b₁ b₂ c₂ c₃) {l : ℕ} (hl : l + 1 + b₁ = k) :
    Counts G k l c₂ := by
  have key : ∀ x y, (nb G x ∩ nb G y) = univ.filter fun z => G.Adj x z ∧ G.dist z y = 1 := by
    intro x y; ext z
    simp [SimpleGraph.dist_eq_one_iff_adj, G.adj_comm z y]
  refine ⟨fun x => ?_, fun x y q => ?_, fun x y q q' => ?_⟩
  · rw [← h.deg x]; congr 1; ext z; simp
  · have d := SimpleGraph.dist_eq_one_iff_adj.mpr q
    have h1 := split_four h x y
    rw [at_zero h d, h.hb₁ x y d, far_zero h (i := 3) (by omega)] at h1
    rw [key]; omega
  · rw [key]
    have h0 : G.dist x y ≠ 0 := fun a => q (h.conn.dist_eq_zero_iff.mp a)
    have h1 : G.dist x y ≠ 1 := fun a => q' (SimpleGraph.dist_eq_one_iff_adj.mp a)
    have h3 := h.diam x y
    by_cases d : G.dist x y = 2
    · rw [h.hc₂ x y d]
    · rw [far_zero h (by omega)]; omega

lemma adj_sq (h : HasArray G k b₁ b₂ c₂ c₃) : G.adjMatrix ℝ * G.adjMatrix ℝ =
    (k : ℝ) • 1 + ((k : ℝ) - 1 - b₁) • G.adjMatrix ℝ + (c₂ : ℝ) • D G 2 := by
  ext x y
  have e1 := adj_mul_D (G := G) 1 x y
  rw [← adj_eq_D] at e1
  have e2 : (1 : Matrix V V ℝ) x y = if G.dist x y = 0 then 1 else 0 := by
    rw [Matrix.one_apply]; simp [h.conn.dist_eq_zero_iff]
  have e3 : ((k : ℝ) • (1 : Matrix V V ℝ) + ((k : ℝ) - 1 - b₁) • G.adjMatrix ℝ +
      (c₂ : ℝ) • D G 2) x y = k * (1 : Matrix V V ℝ) x y + (k - 1 - b₁) * (D G 1 x y) +
        c₂ * (D G 2 x y) := by rw [← adj_eq_D]; rfl
  rw [e1, e3, e2]
  simp only [D, of_apply]
  have h1 := split_four h x y
  have h3 := h.diam x y
  rcases (by omega : G.dist x y = 0 ∨ G.dist x y = 1 ∨ G.dist x y = 2 ∨ G.dist x y = 3) with
    d | d | d | d
  · rw [near_self h d]; simp [d]
  · rw [at_zero h d, h.hb₁ x y d, far_zero h (i := 3) (by omega)] at h1
    have : ((univ.filter fun z => G.Adj x z ∧ G.dist z y = 1).card : ℝ) = k - 1 - b₁ := by
      rw [← h1]; push_cast; ring
    rw [this]; simp [d]
  · rw [h.hc₂ x y d]; simp [d]
  · rw [far_zero h (by omega)]; simp [d]

lemma adj_D2 (h : HasArray G k b₁ b₂ c₂ c₃) : G.adjMatrix ℝ * D G 2 =
    (b₁ : ℝ) • G.adjMatrix ℝ + ((k : ℝ) - b₂ - c₂) • D G 2 + (c₃ : ℝ) • D G 3 := by
  ext x y
  have e3 : ((b₁ : ℝ) • G.adjMatrix ℝ + ((k : ℝ) - b₂ - c₂) • D G 2 + (c₃ : ℝ) • D G 3) x y =
      b₁ * (D G 1 x y) + (k - b₂ - c₂) * (D G 2 x y) + c₃ * (D G 3 x y) := by
    rw [← adj_eq_D]; rfl
  rw [adj_mul_D, e3]
  simp only [D, of_apply]
  have h1 := split_four h x y
  have h3 := h.diam x y
  rcases (by omega : G.dist x y = 0 ∨ G.dist x y = 1 ∨ G.dist x y = 2 ∨ G.dist x y = 3) with
    d | d | d | d
  · rw [near_self h d]; simp [d]
  · rw [h.hb₁ x y d]; simp [d]
  · rw [far_zero h (i := 0) (by omega), h.hc₂ x y d, h.hb₂ x y d] at h1
    have : ((univ.filter fun z => G.Adj x z ∧ G.dist z y = 2).card : ℝ) = k - b₂ - c₂ := by
      rw [← h1]; push_cast; ring
    rw [this]; simp [d]
  · rw [h.hc₃ x y d]; simp [d]

lemma sum_D (h : HasArray G k b₁ b₂ c₂ c₃) :
    (Matrix.of fun _ _ => 1 : Matrix V V ℝ) = 1 + G.adjMatrix ℝ + D G 2 + D G 3 := by
  ext x y
  have e2 : (1 : Matrix V V ℝ) x y = if G.dist x y = 0 then 1 else 0 := by
    rw [Matrix.one_apply]; simp [h.conn.dist_eq_zero_iff]
  have e3 : (1 + G.adjMatrix ℝ + D G 2 + D G 3) x y =
      (1 : Matrix V V ℝ) x y + D G 1 x y + D G 2 x y + D G 3 x y := by rw [← adj_eq_D]; rfl
  rw [e3, e2]
  simp only [D, of_apply]
  have h3 := h.diam x y
  interval_cases G.dist x y <;> simp

/-- **No distance-regular graph has these parameters.** -/
theorem no_graph (t : ℕ) (ht : 3 ≤ t) : ¬ HasArray G (t ^ 2 * (2 * t - 3))
    ((t - 1) * (2 * t ^ 2 - 3 * t - 1)) (t + 1) (t - 1) (t * (2 * t ^ 2 - 3 * t - 1)) := by
  intro H
  have ht' : (3 : ℝ) ≤ t := by exact_mod_cast ht
  have n1 : ((2 * t - 3 : ℕ) : ℝ) = 2 * t - 3 := by rw [Nat.cast_sub (by omega)]; push_cast; ring
  have n2 : ((t - 1 : ℕ) : ℝ) = t - 1 := by rw [Nat.cast_sub (by omega)]; push_cast; ring
  have n3 : ((2 * t ^ 2 - 3 * t - 1 : ℕ) : ℝ) = 2 * t ^ 2 - 3 * t - 1 := by
    have : 3 * t + 1 ≤ 2 * t ^ 2 := by nlinarith
    rw [Nat.sub_sub, Nat.cast_sub this]; push_cast; ring
  have n4 : ((2 * t ^ 2 - 2 * t - 2 : ℕ) : ℝ) = 2 * t ^ 2 - 2 * t - 2 := by
    have : 2 * t + 2 ≤ 2 * t ^ 2 := by nlinarith
    rw [Nat.sub_sub, Nat.cast_sub this]; push_cast; ring
  have hk : ((t ^ 2 * (2 * t - 3) : ℕ) : ℝ) = t ^ 2 * (2 * t - 3) := by
    rw [Nat.cast_mul, n1]; push_cast; ring
  have hb₁ : (((t - 1) * (2 * t ^ 2 - 3 * t - 1) : ℕ) : ℝ) = (t - 1) * (2 * t ^ 2 - 3 * t - 1) := by
    rw [Nat.cast_mul, n2, n3]
  have hc₃ : ((t * (2 * t ^ 2 - 3 * t - 1) : ℕ) : ℝ) = t * (2 * t ^ 2 - 3 * t - 1) := by
    rw [Nat.cast_mul, n3]
  have hC : Counts G (t ^ 2 * (2 * t - 3)) (2 * t ^ 2 - 2 * t - 2) (t - 1) := by
    refine counts_of H ?_
    have : (((2 * t ^ 2 - 2 * t - 2 : ℕ) : ℝ) + 1 + ((t - 1) * (2 * t ^ 2 - 3 * t - 1) : ℕ)) =
        ((t ^ 2 * (2 * t - 3) : ℕ) : ℝ) := by rw [hk, hb₁, n4]; ring
    exact_mod_cast this
  have sq := adj_sq H
  have d2 := adj_D2 H
  have sD := sum_D H
  have hdeg : ∀ x, ((G.neighborFinset x).card : ℝ) = (t ^ 2 * (2 * t - 3) : ℕ) := fun x => by
    rw [hC.deg x]
  have cub : (G.adjMatrix ℝ + (t : ℝ) • 1) * ((G.adjMatrix ℝ - (2 * (t : ℝ) ^ 2 - 2 * t - 1) • 1) *
      (G.adjMatrix ℝ + 1)) = ((t : ℝ) * ((t ^ 2 * (2 * t - 3) : ℕ) - (2 * (t : ℝ) ^ 2 - 2 * t - 1))) •
        (Matrix.of fun _ _ => 1 : Matrix V V ℝ) := by
    have e1 : (G.adjMatrix ℝ - (2 * (t : ℝ) ^ 2 - 2 * t - 1) • 1) * (G.adjMatrix ℝ + 1) =
        (((t ^ 2 * (2 * t - 3) : ℕ) : ℝ) - (2 * (t : ℝ) ^ 2 - 2 * t - 1)) • 1 +
          ((t - 1 : ℕ) : ℝ) • D G 2 := by
      rw [sub_mul, mul_add, sq, mul_one, smul_mul_assoc, one_mul, hk, hb₁]
      module
    rw [e1, add_mul, mul_add, mul_add, mul_smul_comm, mul_smul_comm, d2, mul_one, sD, hk, hb₁, hc₃,
      n2, smul_mul_assoc, smul_mul_assoc, one_mul, one_mul]
    push_cast
    module
  obtain ⟨x0⟩ := H.conn.nonempty
  have hv : (Fintype.card V : ℝ) * t = ((t ^ 2 * (2 * t - 3) : ℕ) + 1) *
      ((t ^ 2 * (2 * t - 3) : ℕ) + t) := by
    have row : ∀ M : Matrix V V ℝ, ∀ c d : ℝ, M *ᵥ (fun _ => 1) = (fun _ => c) →
        (M - d • 1) *ᵥ (fun _ => 1) = fun _ => c - d := by
      intro M c d hM
      rw [sub_mulVec, hM, smul_mulVec, one_mulVec]; ext; simp
    have rA : G.adjMatrix ℝ *ᵥ (fun _ => 1) = fun _ => ((t ^ 2 * (2 * t - 3) : ℕ) : ℝ) := by
      ext x
      have := hdeg x
      rw [SimpleGraph.card_neighborFinset_eq_degree] at this
      rw [← this]; simp [SimpleGraph.adjMatrix_mulVec_apply]
    have r1 := row _ _ (-1) rA
    have r2 := row _ _ (2 * (t : ℝ) ^ 2 - 2 * t - 1) rA
    have r3 := row _ _ (-t) rA
    have sc : ∀ M : Matrix V V ℝ, ∀ c d : ℝ, M *ᵥ (fun _ => 1) = (fun _ => c) →
        M *ᵥ (fun _ => d) = fun _ => d * c := by
      intro M c d hM
      have : (fun _ : V => d) = d • (fun _ : V => (1 : ℝ)) := by ext; simp
      rw [this, mulVec_smul, hM]; ext; simp
    have := congrFun (congrArg (· *ᵥ (fun _ : V => (1 : ℝ))) cub) x0
    simp only [← mulVec_mulVec] at this
    rw [neg_smul, sub_neg_eq_add, one_smul] at r1
    rw [neg_smul, sub_neg_eq_add] at r3
    rw [r1, sc _ _ _ r2, sc _ _ _ r3, smul_mulVec] at this
    simp only [Pi.smul_apply, mulVec, dotProduct, of_apply, mul_one, sum_const, card_univ,
      nsmul_eq_mul, smul_eq_mul] at this
    have pos : (0 : ℝ) < (t ^ 2 * (2 * t - 3) : ℕ) - (2 * (t : ℝ) ^ 2 - 2 * t - 1) := by
      rw [hk]; nlinarith [mul_nonneg (sub_nonneg.mpr ht') (sub_nonneg.mpr ht')]
    refine mul_left_cancel₀ pos.ne' ?_
    linarith
  exact no_spec ht hC hk n4 n2 ⟨rfl, hdeg, cub, hv, by linarith, by rw [hk]; nlinarith,
    by nlinarith⟩

end array

end Lines


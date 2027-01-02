import GenMoore.Even

/-!
# Period 2 and even degree: the spectrum, the triangles and the shared edges
-/

namespace GenMoore

open Matrix Finset

variable {V : Type*} [Fintype V] [DecidableEq V] {k : ℤ} {A B : Matrix V V ℤ}

/-- An eigenvector of `a` for an eigenvalue other than `k`. -/
theorem Alg.eigen {k θ : ℝ} {a b J : Matrix V V ℝ} (h : Alg k a b J) (hθ : θ ≠ k) {v : V → ℝ}
    (hv : a *ᵥ v = θ • v) : J *ᵥ v = 0 ∧ (a - b) *ᵥ v = (θ ^ 2 + θ - k + 1) • v := by
  have h1 : J *ᵥ v = 0 := by
    have h2 : J *ᵥ (a *ᵥ v) = k • (J *ᵥ v) := by rw [mulVec_mulVec, h.Ja, smul_mulVec]
    rw [hv, mulVec_smul] at h2
    have h3 : (θ - k) • (J *ᵥ v) = 0 := by rw [sub_smul, h2, sub_self]
    exact (smul_eq_zero.1 h3).resolve_left (sub_ne_zero.2 hθ)
  refine ⟨h1, ?_⟩
  have h2 : b = (k - 1) • (1 : Matrix V V ℝ) + J - a * a := by rw [h.aa]; abel
  rw [sub_mulVec, h2, sub_mulVec, add_mulVec, h1, smul_mulVec, one_mulVec, ← mulVec_mulVec, hv,
    mulVec_smul, hv]
  module

theorem Alg.P_mulVec {k : ℝ} {a b : Matrix V V ℝ} {v : V → ℝ} {δ : ℝ} (hv : (a - b) *ᵥ v = δ • v) :
    Alg.P k a b *ᵥ v = ((4 * k - 7)⁻¹ * δ ^ 2) • v := by
  rw [Alg.P, smul_mulVec, ← mulVec_mulVec, hv, mulVec_smul, hv]; module

theorem Alg.Q_mulVec {k : ℝ} {a b J : Matrix V V ℝ} {v : V → ℝ} (hJ : J *ᵥ v = 0)
    (hP : Alg.P k a b *ᵥ v = 0) : Alg.Q k a b J *ᵥ v = v := by
  rw [Alg.Q, sub_mulVec, sub_mulVec, one_mulVec, smul_mulVec, hJ, hP]; simp

/-! ### The trace of `(A - B)²` -/

theorem trace_A (h : Half k A B) : trace A = 0 := by simp [trace, h.diagA]

theorem trace_AA (h : Half k A B) : trace (A * A) = (k ^ 2 + 1) * k := by
  simp only [trace, diag_apply, Matrix.mul_apply, h.sqA, h.diagB, ite_true]
  rw [sum_const, card_univ, nsmul_eq_mul, h.card]; ring

theorem trace_allOne (h : Half k A B) : trace (allOne : Matrix V V ℝ) = (k : ℝ) ^ 2 + 1 := by
  have := congrArg (Int.cast : ℤ → ℝ) h.card
  push_cast at this
  simp [trace, allOne, this]

theorem trace_P : trace (Alg.P (k : ℝ) (re A) (re B)) =
    (4 * (k : ℝ) - 7)⁻¹ * ((trace ((A - B) * (A - B)) : ℤ) : ℝ) := by
  have : re A - re B = re (A - B) := by ext x y; simp [re]
  rw [Alg.P, trace_smul, this, ← re_mul, trace_re, smul_eq_mul]

theorem trace_Q (h : Pair k A B) : trace (Alg.Q (k : ℝ) (re A) (re B) allOne) =
    (k : ℝ) ^ 2 - (4 * (k : ℝ) - 7)⁻¹ * ((trace ((A - B) * (A - B)) : ℤ) : ℝ) := by
  have h1 := congrArg (Int.cast : ℤ → ℝ) h.card
  push_cast at h1
  rw [Alg.Q, trace_sub, trace_sub, trace_P, trace_smul, trace_allOne h.toHalf, trace_one, h1,
    smul_eq_mul, inv_mul_cancel₀ (Alg.hn _)]
  ring

/-- `tr(A Q)` -/
theorem trace_aQ (h : Pair k A B) (hk : 2 ≤ k) :
    trace (re A * Alg.P (k : ℝ) (re A) (re B)) =
      (4 * (k : ℝ) - 7)⁻¹ * ((trace ((A - B) * (A - B)) : ℤ) : ℝ) / 2 ∧
    trace (re A * Alg.Q (k : ℝ) (re A) (re B) allOne) =
      -(k : ℝ) - (4 * (k : ℝ) - 7)⁻¹ * ((trace ((A - B) * (A - B)) : ℤ) : ℝ) / 2 := by
  have hk' : (2 : ℝ) ≤ k := by exact_mod_cast hk
  have hq : 4 * (k : ℝ) - 7 ≠ 0 := by intro h; linarith
  have ha := h.alg
  have hform : ∀ M : Matrix V V ℤ, trace M = 0 → re M * allOne = (k : ℝ) • allOne →
      trace (re M * Alg.Q (k : ℝ) (re A) (re B) allOne) =
        -(k : ℝ) - trace (re M * Alg.P (k : ℝ) (re A) (re B)) := fun M h1 h2 => by
    rw [Alg.Q, mul_sub, mul_sub, mul_one, Matrix.mul_smul, h2, trace_sub, trace_sub, trace_re, h1,
      trace_smul, trace_smul, trace_allOne h.toHalf, smul_eq_mul, smul_eq_mul]
    have := Alg.hn (k : ℝ)
    field_simp
    simp
  have fa := hform A (trace_A h.toHalf) ha.aJ
  have fb := hform B (trace_A h.swap.toHalf) ha.bJ
  have h3 := ha.DQ hq
  rw [sub_mul, sub_eq_zero] at h3
  have h4 : trace (re B * Alg.P (k : ℝ) (re A) (re B)) = trace (Alg.P (k : ℝ) (re A) (re B)) -
      trace (re A * Alg.P (k : ℝ) (re A) (re B)) := by
    rw [← trace_sub]
    congr 1
    rw [Alg.P, Matrix.mul_smul, Matrix.mul_smul, ← mul_assoc, ← mul_assoc, ha.bD, sub_mul, smul_sub]
  rw [h3, fb, h4, trace_P] at fa
  have h5 : trace (re A * Alg.P (k : ℝ) (re A) (re B)) =
      (4 * (k : ℝ) - 7)⁻¹ * ((trace ((A - B) * (A - B)) : ℤ) : ℝ) / 2 := by linarith
  exact ⟨h5, by rw [hform A (trace_A h.toHalf) ha.aJ, h5]⟩

theorem ne_k {θ : ℝ} {k : ℝ} (h : θ ^ 2 + θ = k - 1 ∨ θ ^ 2 - θ = k - 2) : θ ≠ k := by
  rintro rfl
  rcases h with h | h <;> nlinarith [sq_nonneg (θ - 1), sq_nonneg θ]

/-- Dimension of an eigenspace of the first kind. -/
theorem first_kind (h : Pair k A B) (hk : 2 ≤ k) {θ : ℝ} (hθ : θ ^ 2 + θ = k - 1) :
    2 * (Module.finrank ℝ (Module.End.eigenspace (toLin' (re A)) θ) : ℝ) =
      trace (Alg.Q (k : ℝ) (re A) (re B) allOne) +
      (2 * trace (re A * Alg.Q (k : ℝ) (re A) (re B) allOne) +
        trace (Alg.Q (k : ℝ) (re A) (re B) allOne)) / (2 * θ + 1) := by
  have hk' : (2 : ℝ) ≤ k := by exact_mod_cast hk
  have hq : 4 * (k : ℝ) - 7 ≠ 0 := by intro h; linarith
  have ha := h.alg
  have hs : (2 * θ + 1) ^ 2 = 1 + 4 * ((k : ℝ) - 1) := by rw [← hθ]; ring
  have hθ' : (-1 + (2 * θ + 1)) / 2 = θ := by ring
  have := half_space (re A) (Alg.Q (k : ℝ) (re A) (re B) allOne) (-1) ((k : ℝ) - 1) (2 * θ + 1)
    (by norm_num) hs (by intro h0; rw [h0] at hs; nlinarith) (ha.QQ hq) ha.aQ_comm
    (by rw [ha.aaQ hq, neg_one_smul]) (fun v hv => by
      rw [hθ'] at hv
      obtain ⟨h1, h2⟩ := ha.eigen (ne_k (Or.inl hθ)) hv
      refine Alg.Q_mulVec h1 ?_
      rw [Alg.P_mulVec h2, show θ ^ 2 + θ - k + 1 = 0 by linarith]; simp)
  rw [hθ'] at this
  rw [this]; ring

/-- Dimension of an eigenspace of the second kind. -/
theorem second_kind (h : Pair k A B) (hk : 2 ≤ k) {θ : ℝ} (hθ : θ ^ 2 - θ = k - 2) :
    2 * (Module.finrank ℝ (Module.End.eigenspace (toLin' (re A)) θ) : ℝ) =
      (4 * (k : ℝ) - 7)⁻¹ * ((trace ((A - B) * (A - B)) : ℤ) : ℝ) := by
  have hk' : (2 : ℝ) ≤ k := by exact_mod_cast hk
  have hq : 4 * (k : ℝ) - 7 ≠ 0 := by intro h; linarith
  have ha := h.alg
  have hs : (2 * θ - 1) ^ 2 = 1 + 4 * ((k : ℝ) - 2) := by rw [← hθ]; ring
  have hθ' : (1 + (2 * θ - 1)) / 2 = θ := by ring
  have := half_space (re A) (Alg.P (k : ℝ) (re A) (re B)) 1 ((k : ℝ) - 2) (2 * θ - 1)
    (by norm_num) hs (by intro h0; rw [h0] at hs; nlinarith) (ha.PP hq) ha.aP_comm
    (by rw [ha.aaP, one_smul]) (fun v hv => by
      rw [hθ'] at hv
      obtain ⟨-, h2⟩ := ha.eigen (ne_k (Or.inr hθ)) hv
      rw [Alg.P_mulVec h2, show (θ ^ 2 + θ - k + 1) ^ 2 = 4 * (k : ℝ) - 7 by
        rw [show θ ^ 2 + θ - k + 1 = 2 * θ - 1 by linarith, hs]; ring, inv_mul_cancel₀ hq, one_smul])
  rw [hθ', (trace_aQ h hk).1, trace_P] at this
  rw [this]; ring

/-- The eigenvalue `k` is simple. -/
theorem eigen_k (h : Pair k A B) (hk : 2 ≤ k) :
    Module.finrank ℝ (Module.End.eigenspace (toLin' (re A)) (k : ℝ)) = 1 := by
  have hk' : (2 : ℝ) ≤ k := by exact_mod_cast hk
  have hq : 4 * (k : ℝ) - 7 ≠ 0 := by intro h; linarith
  have ha := h.alg
  have hn := Alg.hn (k : ℝ)
  have h1 := finrank_eigenspace (re A) (((k : ℝ) ^ 2 + 1)⁻¹ • allOne) k
    (by rw [Matrix.smul_mul, Matrix.mul_smul, ha.JJ, smul_smul, smul_smul, mul_assoc, inv_mul_cancel₀ hn,
      mul_one])
    (by rw [Matrix.mul_smul, ha.aJ, smul_comm]) (fun v hv => by
      have e1 : ∀ R : Matrix V V ℝ, R * re A = re A * R → re A *ᵥ (R *ᵥ v) = (k : ℝ) • (R *ᵥ v) :=
        fun R hR => by rw [mulVec_mulVec, ← hR, ← mulVec_mulVec, hv, mulVec_smul]
      have hP : Alg.P (k : ℝ) (re A) (re B) *ᵥ v = 0 := by
        have h2 := congrArg (· *ᵥ v) ha.aaP
        simp only [add_mulVec, smul_mulVec] at h2
        rw [← mulVec_mulVec, ← mulVec_mulVec, e1 _ ha.aP_comm, mulVec_smul, e1 _ ha.aP_comm] at h2
        have h3 : ((k : ℝ) * k - k - (k - 2)) • (Alg.P (k : ℝ) (re A) (re B) *ᵥ v) = 0 := by
          rw [sub_smul, sub_smul, mul_smul, h2]; module
        exact (smul_eq_zero.1 h3).resolve_left (by nlinarith)
      have hQ : Alg.Q (k : ℝ) (re A) (re B) allOne *ᵥ v = 0 := by
        have h2 := congrArg (· *ᵥ v) (ha.aaQ hq)
        simp only [add_mulVec, neg_mulVec, smul_mulVec] at h2
        rw [← mulVec_mulVec, ← mulVec_mulVec, e1 _ ha.aQ_comm, mulVec_smul, e1 _ ha.aQ_comm] at h2
        have h3 : ((k : ℝ) * k + k - (k - 1)) • (Alg.Q (k : ℝ) (re A) (re B) allOne *ᵥ v) = 0 := by
          rw [sub_smul, add_smul, mul_smul, h2]; module
        exact (smul_eq_zero.1 h3).resolve_left (by nlinarith)
      rw [Alg.Q, sub_mulVec, sub_mulVec, hP, one_mulVec, sub_zero, sub_eq_zero] at hQ
      exact hQ.symm)
  rw [trace_smul, trace_allOne h.toHalf, smul_eq_mul, inv_mul_cancel₀ hn] at h1
  exact_mod_cast h1

/-- **The trace of `(A - B)²`**, if `4 k - 3` is not a square. -/
theorem trace_DD (h : Pair k A B) (hk : 2 ≤ k) (hns : ¬ IsSquare (4 * k - 3)) :
    2 * trace ((A - B) * (A - B)) = (4 * k - 7) * (k * (k - 2)) := by
  have hk' : (2 : ℝ) ≤ k := by exact_mod_cast hk
  have hq : 4 * (k : ℝ) - 7 ≠ 0 := by intro h; linarith
  have hq' : 4 * (k : ℚ) - 7 ≠ 0 := by exact_mod_cast hq
  let s : ℝ := √(4 * k - 3)
  have hs : s ^ 2 = 4 * k - 3 := Real.sq_sqrt (by linarith)
  have h1 := first_kind h hk (θ := (s - 1) / 2) (by
    rw [show ((s - 1) / 2) ^ 2 + (s - 1) / 2 = (s ^ 2 - 1) / 4 by ring, hs]; ring)
  rw [(trace_aQ h hk).2, trace_Q h, show 2 * ((s - 1) / 2) + 1 = s by ring] at h1
  generalize Module.finrank ℝ (Module.End.eigenspace (toLin' (re A)) ((s - 1) / 2)) = m at h1
  generalize trace ((A - B) * (A - B)) = t at h1 ⊢
  have hs0 : s ≠ 0 := by intro h0; rw [h0] at hs; nlinarith
  let u : ℚ := (4 * (k : ℚ) - 7)⁻¹ * t
  have hu : (u : ℝ) = (4 * (k : ℝ) - 7)⁻¹ * t := by simp only [u]; push_cast; rfl
  have hu' : (4 * (k : ℚ) - 7) * u = t := by simp only [u]; rw [mul_inv_cancel_left₀ hq']
  let r₁ : ℚ := 2 * m - (k ^ 2 - u)
  let r₂ : ℚ := 2 * (-k - u / 2) + (k ^ 2 - u)
  rw [← hu] at h1
  clear_value u
  have h2 : (r₁ : ℝ) * s = r₂ := by
    simp only [r₁, r₂]; push_cast; rw [h1]; field_simp; ring
  have h3 : r₁ = 0 := by
    by_contra h0
    apply hns
    have h4 : s = ((r₂ / r₁ : ℚ) : ℝ) := by
      have : (r₁ : ℝ) ≠ 0 := by exact_mod_cast h0
      push_cast; rw [← h2]; field_simp
    rw [← Rat.isSquare_intCast_iff]
    refine ⟨r₂ / r₁, ?_⟩
    have h5 : ((r₂ / r₁ * (r₂ / r₁) : ℚ) : ℝ) = 4 * k - 3 := by
      rw [← hs, h4]; push_cast; ring
    have h6 : (r₂ / r₁ * (r₂ / r₁) : ℚ) = 4 * k - 3 := by exact_mod_cast h5
    rw [h6]; push_cast; ring
  rw [h3, Rat.cast_zero, zero_mul] at h2
  have h4 : r₂ = 0 := by exact_mod_cast h2.symm
  simp only [r₂] at h4
  have h5 : (2 * t : ℚ) = (4 * k - 7) * (k * (k - 2)) := by
    rw [← hu']; linear_combination -(4 * (k : ℚ) - 7) * h4
  exact_mod_cast h5

/-- **The spectrum for a nonsquare `4 k - 3`.** -/
theorem spectrum (h : Pair k A B) (hk : 2 ≤ k) (hns : ¬ IsSquare (4 * k - 3)) :
    Module.finrank ℝ (Module.End.eigenspace (toLin' (re A)) (k : ℝ)) = 1 ∧
    (∀ θ : ℝ, θ ^ 2 + θ = k - 1 →
      4 * (Module.finrank ℝ (Module.End.eigenspace (toLin' (re A)) θ) : ℤ) = k * (k + 2)) ∧
    ∀ θ : ℝ, θ ^ 2 - θ = k - 2 →
      4 * (Module.finrank ℝ (Module.End.eigenspace (toLin' (re A)) θ) : ℤ) = k * (k - 2) := by
  have hk' : (2 : ℝ) ≤ k := by exact_mod_cast hk
  have hq : 4 * (k : ℝ) - 7 ≠ 0 := by intro h; linarith
  have ht : 2 * ((trace ((A - B) * (A - B)) : ℤ) : ℝ) = (4 * k - 7) * (k * (k - 2)) := by
    exact_mod_cast trace_DD h hk hns
  have ht' : (4 * (k : ℝ) - 7)⁻¹ * ((trace ((A - B) * (A - B)) : ℤ) : ℝ) = k * (k - 2) / 2 := by
    field_simp; linarith
  refine ⟨eigen_k h hk, fun θ hθ => ?_, fun θ hθ => ?_⟩
  · have h1 := first_kind h hk hθ
    rw [(trace_aQ h hk).2, trace_Q h, ht'] at h1
    rw [show 2 * (-(k : ℝ) - k * (k - 2) / 2 / 2) + (k ^ 2 - k * (k - 2) / 2) = 0 by ring, zero_div] at h1
    have : 4 * (Module.finrank ℝ (Module.End.eigenspace (toLin' (re A)) θ) : ℝ) = k * (k + 2) := by
      linarith
    exact_mod_cast this
  · have h1 := second_kind h hk hθ
    rw [ht'] at h1
    have : 4 * (Module.finrank ℝ (Module.End.eigenspace (toLin' (re A)) θ) : ℝ) = k * (k - 2) := by
      linarith
    exact_mod_cast this

/-! ### Graphs -/

/-- the graph with adjacency matrix `A` -/
def graph (A : Matrix V V ℤ) : SimpleGraph V where
  Adj x y := x ≠ y ∧ A x y = 1 ∧ A y x = 1
  symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.2, h.2.1⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

instance (A : Matrix V V ℤ) : DecidableRel (graph A).Adj := fun x y =>
  inferInstanceAs (Decidable (x ≠ y ∧ A x y = 1 ∧ A y x = 1))

theorem graph_adj (h : Half k A B) {x y : V} : (graph A).Adj x y ↔ A x y = 1 := by
  refine ⟨fun h' => h'.2.1, fun h' => ⟨fun hxy => ?_, h', by rw [h.symA]; exact h'⟩⟩
  rw [hxy, h.diagA] at h'; omega

theorem entry (h : Half k A B) (x y : V) : A x y = if (graph A).Adj x y then 1 else 0 := by
  rw [ite_cond_congr (propext (graph_adj h))]
  rcases h.zoA x y with h1 | h1 <;> simp [h1]

/-- Ordered triangles are six times the triangles. -/
theorem sum_triangles (G : SimpleGraph V) [DecidableRel G.Adj] :
    (univ.filter fun t : V × V × V => G.Adj t.1 t.2.1 ∧ G.Adj t.2.1 t.2.2 ∧ G.Adj t.2.2 t.1).card =
      6 * (G.cliqueFinset 3).card := by
  rw [card_eq_sum_card_fiberwise (f := fun t => ({t.1, t.2.1, t.2.2} : Finset V))
    (t := G.cliqueFinset 3)]
  · rw [sum_const_nat (m := 6) fun T hT => ?_, mul_comm]
    rw [SimpleGraph.mem_cliqueFinset_iff, SimpleGraph.is3Clique_iff] at hT
    obtain ⟨a, b, c, hab, hac, hbc, rfl⟩ := hT
    have : ((univ.filter fun t : V × V × V => G.Adj t.1 t.2.1 ∧ G.Adj t.2.1 t.2.2 ∧
        G.Adj t.2.2 t.1).filter fun t => ({t.1, t.2.1, t.2.2} : Finset V) = {a, b, c}) =
        {(a, b, c), (a, c, b), (b, a, c), (b, c, a), (c, a, b), (c, b, a)} := by
      ext ⟨x, y, z⟩
      simp only [mem_filter, mem_univ, true_and, mem_insert, mem_singleton, Prod.mk.injEq]
      constructor
      · rintro ⟨⟨h1, h2, h3⟩, h4⟩
        have hx : x ∈ ({a, b, c} : Finset V) := by rw [← h4]; simp
        have hy : y ∈ ({a, b, c} : Finset V) := by rw [← h4]; simp
        have hz : z ∈ ({a, b, c} : Finset V) := by rw [← h4]; simp
        simp only [mem_insert, mem_singleton] at hx hy hz
        have := h1.ne; have := h2.ne; have := h3.ne
        rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl <;>
          rcases hz with rfl | rfl | rfl <;> simp_all
      · have := hab.symm; have := hac.symm; have := hbc.symm
        rintro (⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ |
          ⟨rfl, rfl, rfl⟩) <;> refine ⟨⟨by assumption, by assumption, by assumption⟩, ?_⟩ <;>
          ext u <;> simp only [mem_insert, mem_singleton] <;> tauto
    rw [this]
    have := hab.ne; have := hac.ne; have := hbc.ne
    have := hab.ne'; have := hac.ne'; have := hbc.ne'
    rw [card_insert_of_notMem, card_insert_of_notMem, card_insert_of_notMem, card_insert_of_notMem,
      card_insert_of_notMem, card_singleton] <;> simp_all
  · rintro ⟨x, y, z⟩ h
    simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq] at h
    simp only [mem_coe, SimpleGraph.mem_cliqueFinset_iff]
    exact SimpleGraph.is3Clique_triple_iff.2 ⟨h.1, h.2.2.symm, h.2.1⟩

/-- `tr(A³) = k n - tr(A B)` -/
theorem trace_AAA (h : Half k A B) :
    6 * ((graph A).cliqueFinset 3).card = k * (k ^ 2 + 1) - trace (A * B) := by
  have h1 : (6 * ((graph A).cliqueFinset 3).card : ℤ) = ∑ x, ∑ y, ∑ z, A x y * (A y z * A z x) := by
    have := congrArg (Nat.cast : ℕ → ℤ) (sum_triangles (graph A))
    push_cast at this
    rw [← this, card_filter]
    push_cast
    rw [Fintype.sum_prod_type]
    refine sum_congr rfl fun x _ => ?_
    rw [Fintype.sum_prod_type]
    refine sum_congr rfl fun y _ => sum_congr rfl fun z _ => ?_
    rw [entry h x y, entry h y z, entry h z x]
    by_cases a1 : (graph A).Adj x y <;> by_cases a2 : (graph A).Adj y z <;>
      by_cases a3 : (graph A).Adj z x <;> simp [a1, a2, a3]
  rw [h1]
  have h2 : ∀ x, ∑ y, ∑ z, A x y * (A y z * A z x) = k - ∑ y, A x y * B y x := fun x => by
    rw [← h.rowA x, ← sum_sub_distrib]
    refine sum_congr rfl fun y _ => ?_
    rw [← mul_sum, h.sqA]
    split_ifs with hyx
    · rw [hyx, h.diagA]; ring
    · ring
  rw [sum_congr rfl fun x _ => h2 x, sum_sub_distrib, sum_const, card_univ, nsmul_eq_mul, h.card]
  simp only [trace, diag_apply, Matrix.mul_apply]; ring

/-- `tr(A B)` counts each shared edge twice. -/
theorem trace_AB (h : Pair k A B) :
    trace (A * B) = 2 * ((graph A ⊓ graph B).edgeFinset.card : ℤ) := by
  have h1 : ∑ x, ((graph A ⊓ graph B).degree x : ℤ) = 2 * ((graph A ⊓ graph B).edgeFinset.card : ℤ) := by
    have h := (graph A ⊓ graph B).sum_degrees_eq_twice_card_edges
    rw [← Nat.cast_sum, h]; push_cast; congr!
  rw [← h1]
  refine sum_congr rfl fun x _ => ?_
  rw [← SimpleGraph.card_neighborFinset_eq_degree, SimpleGraph.neighborFinset_eq_filter, card_filter,
    diag_apply, Matrix.mul_apply]
  push_cast
  refine sum_congr rfl fun y _ => ?_
  rw [h.symB y x, entry h.toHalf x y, entry h.swap.toHalf x y]
  by_cases a1 : (graph A).Adj x y <;> by_cases a2 : (graph B).Adj x y <;> simp [a1, a2]

/-- **Triangles and shared edges for a nonsquare `4 k - 3`.** -/
theorem counts (h : Pair k A B) (hk : 2 ≤ k) (hns : ¬ IsSquare (4 * k - 3)) :
    24 * (((graph A).cliqueFinset 3).card : ℤ) = k * (k - 2) * (4 * k - 7) ∧
    8 * ((graph A ⊓ graph B).edgeFinset.card : ℤ) = 5 * k * (3 * k - 2) := by
  have h1 := trace_DD h hk hns
  have h2 : trace ((A - B) * (A - B)) = trace (A * A) + trace (B * B) - 2 * trace (A * B) := by
    rw [sub_mul, mul_sub, mul_sub, trace_sub, trace_sub, trace_sub, trace_mul_comm B A]; ring
  rw [h2, trace_AA h.toHalf, trace_AA h.swap.toHalf] at h1
  have h3 := trace_AAA h.toHalf
  have h4 := trace_AB h
  constructor
  · linarith
  · linarith

/-- **An edge of `A` lies in a triangle of `A` exactly when it is not an edge of `B`.** -/
theorem in_triangle_iff (h : Pair k A B) {x y : V} (hxy : (graph A).Adj x y) :
    (∃ z, (graph A).Adj x z ∧ (graph A).Adj z y) ↔ ¬ (graph B).Adj x y := by
  rw [graph_adj h.swap.toHalf]
  have h1 := h.sqA x y
  rw [ite_eq_right hxy.ne, zero_add] at h1
  constructor
  · rintro ⟨z, h2, h3⟩ h4
    rw [graph_adj h.toHalf] at h2 h3
    rw [h4, sub_self, sum_eq_zero_iff_of_nonneg fun z _ => by
      rcases h.zoA x z with h5 | h5 <;> rcases h.zoA z y with h' | h' <;> simp [h5, h']] at h1
    have := h1 z (mem_univ z)
    rw [h2, h3] at this; omega
  · intro h2
    have h3 : B x y = 0 := (h.zoB x y).resolve_right h2
    by_contra h4
    push Not at h4
    rw [h3, sum_eq_zero fun z _ => by
      rcases h.zoA x z with h5 | h5
      · rw [h5, zero_mul]
      · rcases h.zoA z y with h6 | h6
        · rw [h6, mul_zero]
        · exact absurd ((graph_adj h.toHalf).2 h6) (h4 z ((graph_adj h.toHalf).2 h5))] at h1
    omega

/-! ### The statements for solutions of even degree -/

theorem nonsquare {κ : ℕ} (hκ : Even κ) : ¬ IsSquare (4 * (κ : ℤ) - 3) := by
  rintro ⟨r, hr⟩
  obtain ⟨t, rfl⟩ := hκ
  rcases Int.even_or_odd r with ⟨u, rfl⟩ | ⟨u, rfl⟩
  · push_cast at hr; ring_nf at hr; omega
  · obtain ⟨v, hv⟩ := Int.even_mul_succ_self u
    have : (2 * u + 1) * (2 * u + 1) = 4 * (u * (u + 1)) + 1 := by ring
    rw [this, hv] at hr
    push_cast at hr; omega

variable {κ : ℕ} {S : Matrix (Fin (κ ^ 2 + 1)) (Fin (κ ^ 2 + 1)) ℤ}

/-- **Result 3.** For even degree the spectrum of a solution with period 2 is forced. -/
theorem spectrum_even (hκ : Even κ) (h0 : 0 < κ) (h : IsSolution κ 2 S) :
    Module.finrank ℝ (Module.End.eigenspace (toLin' (re S)) ((κ : ℤ) : ℝ)) = 1 ∧
    (∀ θ : ℝ, θ ^ 2 + θ = ((κ : ℤ) : ℝ) - 1 →
      4 * (Module.finrank ℝ (Module.End.eigenspace (toLin' (re S)) θ) : ℤ) = κ * (κ + 2)) ∧
    ∀ θ : ℝ, θ ^ 2 - θ = ((κ : ℤ) : ℝ) - 2 →
      4 * (Module.finrank ℝ (Module.End.eigenspace (toLin' (re S)) θ) : ℤ) = κ * (κ - 2) :=
  spectrum h.pair (by obtain ⟨t, rfl⟩ := hκ; push_cast; omega) (nonsquare hκ)

/-- `Θ(S)` has the same spectrum. -/
theorem spectrum_even_theta (hκ : Even κ) (h0 : 0 < κ) (h : IsSolution κ 2 S) :
    Module.finrank ℝ (Module.End.eigenspace (toLin' (re (Theta κ S))) ((κ : ℤ) : ℝ)) = 1 ∧
    (∀ θ : ℝ, θ ^ 2 + θ = ((κ : ℤ) : ℝ) - 1 →
      4 * (Module.finrank ℝ (Module.End.eigenspace (toLin' (re (Theta κ S))) θ) : ℤ) = κ * (κ + 2)) ∧
    ∀ θ : ℝ, θ ^ 2 - θ = ((κ : ℤ) : ℝ) - 2 →
      4 * (Module.finrank ℝ (Module.End.eigenspace (toLin' (re (Theta κ S))) θ) : ℤ) = κ * (κ - 2) :=
  spectrum h.pair.swap (by obtain ⟨t, rfl⟩ := hκ; push_cast; omega) (nonsquare hκ)

/-- **Result 4.** For even degree the numbers of triangles and of shared edges are forced. -/
theorem counts_even (hκ : Even κ) (h0 : 0 < κ) (h : IsSolution κ 2 S) :
    24 * (((graph S).cliqueFinset 3).card : ℤ) = κ * (κ - 2) * (4 * κ - 7) ∧
    24 * (((graph (Theta κ S)).cliqueFinset 3).card : ℤ) = κ * (κ - 2) * (4 * κ - 7) ∧
    8 * ((graph S ⊓ graph (Theta κ S)).edgeFinset.card : ℤ) = 5 * κ * (3 * κ - 2) := by
  have hk : (2 : ℤ) ≤ κ := by obtain ⟨t, rfl⟩ := hκ; push_cast; omega
  exact ⟨(counts h.pair hk (nonsquare hκ)).1, (counts h.pair.swap hk (nonsquare hκ)).1,
    (counts h.pair hk (nonsquare hκ)).2⟩

end GenMoore

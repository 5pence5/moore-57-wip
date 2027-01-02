import MooreRank.Parity
/-! # Hadamard's inequality with neighbours, for positive definite matrices built from a graph -/
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
namespace MooreRank
open Matrix Finset

/-- Removing one index from a positive definite matrix: the determinant drops by at most the value
of the form at any vector with coordinate one there. -/
theorem det_remove {n : Type*} [Fintype n] [DecidableEq n] (A : Matrix n n ℝ) (hA : A.PosDef)
    (b : n → ℝ) (c : ℝ) (x : n → ℝ) :
    (fromBlocks A (replicateCol Unit b) (replicateRow Unit b) (of fun _ _ => c)).det ≤
      A.det * (c + 2 * (x ⬝ᵥ b) + x ⬝ᵥ (A *ᵥ x)) := by
  have hu : IsUnit A := hA.isUnit
  let _ := hu.invertible
  rw [det_fromBlocks₁₁, det_unique (n := Unit)]
  refine mul_le_mul_of_nonneg_left ?_ hA.det_pos.le
  have hT : Aᵀ = A := by have := hA.1; rwa [IsHermitian, conjTranspose_eq_transpose_of_trivial] at this
  set y := A⁻¹ *ᵥ b with hy
  have h1 : A *ᵥ y = b := by
    rw [hy, mulVec_mulVec, mul_nonsing_inv _ ((isUnit_iff_isUnit_det _).1 hu), one_mulVec]
  have h2 : (replicateRow Unit b * ⅟A * replicateCol Unit b) default default = b ⬝ᵥ y := by
    rw [Matrix.mul_assoc, invOf_eq_nonsing_inv, Matrix.mul_apply]
    simp only [dotProduct, hy, replicateRow_apply]
    rfl
  rw [Matrix.sub_apply, h2, of_apply]
  have h3 : 0 ≤ (x + y) ⬝ᵥ (A *ᵥ (x + y)) := by
    simpa using hA.posSemidef.dotProduct_mulVec_nonneg (x + y)
  have h4 : y ⬝ᵥ (A *ᵥ x) = x ⬝ᵥ b := by
    rw [dotProduct_mulVec, ← mulVec_transpose, hT, h1, dotProduct_comm]
  rw [mulVec_add, dotProduct_add, add_dotProduct, add_dotProduct, h1, h4, dotProduct_comm y b] at h3
  linarith

/-- the bound for one vertex with `d` neighbours already present -/
noncomputable def phi (d : ℕ) : ℝ := (207480 - 3640 * d) / (455 + d)

noncomputable def Lam (d : ℕ) : ℝ := (∑ e ∈ range (d + 1), Real.log (phi e)) / (d + 1)

theorem Lam_succ (d : ℕ) : (d + 1) * Lam d = Real.log (phi d) + d * Lam (d - 1) := by
  rcases d with _ | d
  · simp [Lam]
  · have h1 : ((d : ℝ) + 1) ≠ 0 := by positivity
    have h2 : ((d : ℝ) + 1 + 1) ≠ 0 := by positivity
    rw [Nat.add_sub_cancel]
    unfold Lam
    rw [sum_range_succ _ (d + 1)]
    push_cast
    field_simp
    ring

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

/-- the matrix `455 I - 65 A + J` on a set of vertices -/
noncomputable def TS (G : SimpleGraph V) [DecidableRel G.Adj] (s : Finset V) : Matrix s s ℝ :=
  of fun i j => ((TT G i j : ℤ) : ℝ)

def dg (G : SimpleGraph V) [DecidableRel G.Adj] (s : Finset V) (i : V) : ℕ :=
  (s.filter fun j => G.Adj i j).card

theorem TT_val (p q : V) : TT G p q = 455 * (if p = q then 1 else 0) -
    65 * (if G.Adj p q then 1 else 0) + 1 := by
  simp only [TT, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply,
    of_apply, smul_eq_mul, SimpleGraph.adjMatrix_apply]

theorem TS_erase (hG : Moore G 57) {s : Finset V} {i : V} (hi : i ∈ s) (hs : (TS G s).PosDef) :
    (TS G (s.erase i)).PosDef ∧ (TS G s).det ≤ (TS G (s.erase i)).det * phi (dg G s i) := by
  let g : ↥(s.erase i) ⊕ Unit → s :=
    Sum.elim (fun x => ⟨x.1, mem_of_mem_erase x.2⟩) (fun _ => ⟨i, hi⟩)
  have hg : Function.Bijective g := by
    constructor
    · rintro (x | x) (y | y) h
      · exact congrArg _ (Subtype.ext (congrArg (fun z : s => z.1) h))
      · exact absurd (congrArg (fun z : s => z.1) h) (ne_of_mem_erase x.2)
      · exact absurd (congrArg (fun z : s => z.1) h).symm (ne_of_mem_erase y.2)
      · rfl
    · rintro ⟨x, hx⟩
      by_cases h : x = i
      · subst h; exact ⟨Sum.inr (), rfl⟩
      · exact ⟨Sum.inl ⟨x, mem_erase.2 ⟨h, hx⟩⟩, rfl⟩
  let e := Equiv.ofBijective g hg
  have hA : (TS G (s.erase i)).PosDef :=
    hs.submatrix (e := fun x : ↥(s.erase i) => (⟨x.1, mem_of_mem_erase x.2⟩ : s))
      (fun x y h => Subtype.ext (congrArg (fun z : s => z.1) h))
  refine ⟨hA, ?_⟩
  let d := dg G s i
  let b : ↥(s.erase i) → ℝ := fun x => ((TT G x i : ℤ) : ℝ)
  have hsym : ∀ p q, TT G p q = TT G q p := fun p q => by
    rw [TT_val, TT_val]; simp only [G.adj_comm p q, eq_comm]
  have hb : (TS G s).submatrix e e = fromBlocks (TS G (s.erase i)) (replicateCol Unit b)
      (replicateRow Unit b) (of fun _ _ => (456 : ℝ)) := by
    ext (x | x) (y | y)
    · rfl
    · rfl
    · change ((TT G i y : ℤ) : ℝ) = ((TT G y i : ℤ) : ℝ); rw [hsym]
    · change ((TT G i i : ℤ) : ℝ) = 456; rw [TT_val]; simp
  rw [← det_submatrix_equiv_self e, hb]
  set c : ℝ := 64 / (455 + d) with hc
  let x : ↥(s.erase i) → ℝ := fun j => if G.Adj i j then c else 0
  refine (det_remove _ hA b 456 x).trans (le_of_eq ?_)
  congr 1
  have hsum : ∀ f : V → ℝ, ∑ j : ↥(s.erase i), (if G.Adj i j then f j else 0) =
      ∑ j ∈ s.filter (fun j => G.Adj i j), f j := fun f => by
    rw [sum_coe_sort (s.erase i) (fun j => if G.Adj i j then f j else 0), ← sum_filter]
    refine sum_congr ?_ fun _ _ => rfl
    ext j; simp only [mem_filter, mem_erase]
    exact ⟨fun h => ⟨h.1.2, h.2⟩, fun h => ⟨⟨h.2.ne', h.1⟩, h.2⟩⟩
  have h1 : x ⬝ᵥ b = -64 * c * d := by
    have : x ⬝ᵥ b = ∑ j : ↥(s.erase i), (if G.Adj i j then c * -64 else 0) :=
      sum_congr rfl fun j _ => by
        simp only [x, b]
        by_cases h : G.Adj i j
        · rw [TT_val]; simp [h, h.symm, h.ne']
        · simp [h]
    rw [this, hsum fun _ => c * -64, sum_const, nsmul_eq_mul]
    change (d : ℝ) * _ = _; ring
  have h2 : x ⬝ᵥ (TS G (s.erase i) *ᵥ x) = c ^ 2 * (455 * d + d ^ 2) := by
    have a1 : ∀ j : ↥(s.erase i), x j * (TS G (s.erase i) *ᵥ x) j =
        if G.Adj i j then c ^ 2 * (455 + d) else 0 := fun j => by
      by_cases h : G.Adj i j
      · have a2 : (TS G (s.erase i) *ᵥ x) j = ∑ k : ↥(s.erase i),
            if G.Adj i k then (455 * (if (j : V) = k then 1 else 0) + 1) * c else 0 :=
          sum_congr rfl fun k _ => by
            by_cases h' : G.Adj i k
            · have : ¬ G.Adj (j : V) k := fun h'' => hG.tri h h'' h'.symm
              simp only [TS, of_apply, TT_val, x, h', this, ite_true, ite_false]
              push_cast; ring
            · simp [x, h']
        rw [a2, hsum fun k => (455 * (if (j : V) = k then 1 else 0) + 1) * c, ← sum_mul,
          sum_add_distrib, ← mul_sum, sum_ite_eq,
          ite_eq_left (mem_filter.2 ⟨mem_of_mem_erase j.2, h⟩), sum_const, nsmul_eq_mul]
        simp only [x, h, ite_true]
        change c * ((455 * 1 + (d : ℝ) * 1) * c) = _; ring
      · simp [x, h]
    rw [dotProduct, sum_congr rfl fun j _ => a1 j, hsum fun _ => c ^ 2 * (455 + d), sum_const,
      nsmul_eq_mul]
    change (d : ℝ) * _ = _; ring
  rw [h1, h2, phi, hc]
  change _ = (207480 - 3640 * (d : ℝ)) / (455 + d)
  have : (455 + (d : ℝ)) ≠ 0 := by positivity
  field_simp
  ring

/-- **The chain inequality**, averaged over all orders of the vertices. -/
theorem log_det_le (hG : Moore G 57) : ∀ (n : ℕ) (s : Finset V), s.card = n → (TS G s).PosDef →
    Real.log (TS G s).det ≤ ∑ i ∈ s, Lam (dg G s i) ∧ ∀ i ∈ s, dg G s i < 57 := by
  intro n
  induction n with
  | zero =>
    intro s hs _
    obtain rfl := card_eq_zero.1 hs
    simp
  | succ n ih =>
    intro s hs hp
    have step : ∀ i ∈ s, 0 < phi (dg G s i) ∧ Real.log (TS G s).det ≤
        Real.log (phi (dg G s i)) + ∑ j ∈ s.erase i, Lam (dg G (s.erase i) j) := fun i hi => by
      obtain ⟨h1, h2⟩ := TS_erase hG hi hp
      have h3 : 0 < phi (dg G s i) := pos_of_mul_pos_right (hp.det_pos.trans_le h2) h1.det_pos.le
      refine ⟨h3, ?_⟩
      have h4 := (ih (s.erase i) (by rw [card_erase_of_mem hi, hs]; rfl) h1).1
      have h5 := Real.log_le_log hp.det_pos h2
      rw [Real.log_mul h1.det_pos.ne' h3.ne'] at h5
      linarith
    refine ⟨?_, fun i hi => ?_⟩
    · have h1 : ((n : ℝ) + 1) * Real.log (TS G s).det ≤
          ∑ i ∈ s, (Real.log (phi (dg G s i)) + ∑ j ∈ s.erase i, Lam (dg G (s.erase i) j)) := by
        have := sum_le_sum fun i hi => (step i hi).2
        rw [sum_const, hs, nsmul_eq_mul] at this
        push_cast at this; exact this
      have h2 : ∑ i ∈ s, ∑ j ∈ s.erase i, Lam (dg G (s.erase i) j) =
          ∑ j ∈ s, (dg G s j * Lam (dg G s j - 1) + (n - dg G s j) * Lam (dg G s j)) := by
        rw [sum_comm' (t' := s) (s' := fun j => s.erase j) (by
          intro i j; simp only [mem_erase]; exact ⟨fun h => ⟨⟨h.2.1.symm, h.1⟩, h.2.2⟩,
            fun h => ⟨h.1.2, h.1.1.symm, h.2⟩⟩)]
        refine sum_congr rfl fun j hj => ?_
        have a1 : ∀ i ∈ s.erase j, Lam (dg G (s.erase i) j) =
            if G.Adj j i then Lam (dg G s j - 1) else Lam (dg G s j) := fun i hi => by
          have : (s.erase i).filter (fun k => G.Adj j k) =
              (s.filter fun k => G.Adj j k).erase i := by
            ext k; simp only [mem_filter, mem_erase]; tauto
          by_cases h : G.Adj j i
          · rw [ite_eq_left h, dg, this, card_erase_of_mem
              (mem_filter.2 ⟨mem_of_mem_erase hi, h⟩)]; rfl
          · rw [ite_eq_right h, dg, this, erase_eq_of_notMem (by simp [h])]; rfl
        rw [sum_congr rfl a1, sum_ite, sum_const, sum_const, nsmul_eq_mul, nsmul_eq_mul]
        have a2 : (s.erase j).filter (fun k => G.Adj j k) = s.filter fun k => G.Adj j k := by
          ext k; simp only [mem_filter, mem_erase]
          exact ⟨fun h => ⟨h.1.2, h.2⟩, fun h => ⟨⟨h.2.ne', h.1⟩, h.2⟩⟩
        have a3 := card_filter_add_card_filter_not (s := s.erase j) (fun k => G.Adj j k)
        rw [a2, card_erase_of_mem hj, hs, Nat.add_sub_cancel] at a3
        have a4 : (((s.erase j).filter fun k => ¬ G.Adj j k).card : ℝ) = n - dg G s j := by
          rw [← a3, dg]; push_cast; ring
        rw [a2, a4]; rfl
      rw [sum_add_distrib, h2, ← sum_add_distrib] at h1
      have h3 : ∑ i ∈ s, (Real.log (phi (dg G s i)) + ((dg G s i : ℝ) * Lam (dg G s i - 1) +
          (n - dg G s i) * Lam (dg G s i))) = ((n : ℝ) + 1) * ∑ i ∈ s, Lam (dg G s i) := by
        rw [mul_sum]
        refine sum_congr rfl fun i _ => ?_
        have := Lam_succ (dg G s i)
        linarith
      rw [h3] at h1
      exact le_of_mul_le_mul_left h1 (by positivity)
    · by_contra h
      have h1 := (step i hi).1
      have h2 : (57 : ℝ) ≤ dg G s i := by exact_mod_cast not_lt.1 h
      have h3 : phi (dg G s i) ≤ 0 :=
        div_nonpos_of_nonpos_of_nonneg (by linarith) (by positivity)
      linarith

end MooreRank

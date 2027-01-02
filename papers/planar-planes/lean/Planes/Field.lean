import Planes.Desargues

/-!
# Desargues' theorem holds in the plane over a field
-/

open Configuration Function Matrix
open scoped LinearAlgebra.Projectivization

namespace Planes
universe u
variable {K : Type u} [Field K]

theorem mem_rep (p l : ℙ K (Fin 3 → K)) : p ∈ l ↔ p.rep ⬝ᵥ l.rep = 0 := by
  conv_lhs => rw [← p.mk_rep, ← l.mk_rep]
  exact Projectivization.orthogonal_mk p.rep_nonzero l.rep_nonzero

theorem eq_of_smul {p q : ℙ K (Fin 3 → K)} {s : K} (h : p.rep = s • q.rep) : p = q := by
  have hs : s ≠ 0 := by
    rintro rfl; rw [zero_smul] at h; exact p.rep_nonzero h
  rw [← p.mk_rep, ← q.mk_rep, Projectivization.mk_eq_mk_iff']
  exact ⟨s, h.symm⟩

/-- Three different points on a line. -/
theorem relation {p q r l : ℙ K (Fin 3 → K)} (hp : p ∈ l) (hq : q ∈ l) (hr : r ∈ l) (hpq : q ≠ p) (hpr : r ≠ p)
    (hqr : q ≠ r) : ∃ s t : K, s ≠ 0 ∧ t ≠ 0 ∧ p.rep = s • q.rep + t • r.rep := by
  rw [mem_rep] at hp hq hr
  let M : Matrix (Fin 3) (Fin 3) K := ![p.rep, q.rep, r.rep]
  have h1 : ∃ v, v ≠ 0 ∧ M *ᵥ v = 0 := by
    refine ⟨l.rep, l.rep_nonzero, ?_⟩
    funext i
    fin_cases i
    exacts [hp, hq, hr]
  obtain ⟨v, hv, h2⟩ := Matrix.exists_vecMul_eq_zero_iff.2 (Matrix.exists_mulVec_eq_zero_iff.1 h1)
  have h3 : v 0 • p.rep + v 1 • q.rep + v 2 • r.rep = 0 := by
    funext j
    have := congrFun h2 j
    simpa [Matrix.vecMul, dotProduct, Fin.sum_univ_three, M] using this
  have h0 : v 0 ≠ 0 := by
    intro h0
    rw [h0, zero_smul, zero_add] at h3
    by_cases h1 : v 1 = 0
    · rw [h1, zero_smul, zero_add, smul_eq_zero] at h3
      refine hv (funext fun i => ?_)
      fin_cases i
      exacts [h0, h1, h3.resolve_right r.rep_nonzero]
    · refine hqr (eq_of_smul (s := -(v 1)⁻¹ * v 2) ?_)
      have := congrArg ((v 1)⁻¹ • ·) h3
      simp only [smul_add, smul_smul, inv_mul_cancel₀ h1, one_smul, smul_zero] at this
      rw [eq_neg_of_add_eq_zero_left this, neg_mul, neg_smul]
  have e : p.rep = (-(v 0)⁻¹ * v 1) • q.rep + (-(v 0)⁻¹ * v 2) • r.rep := by
    have := congrArg ((v 0)⁻¹ • ·) h3
    simp only [smul_add, smul_smul, inv_mul_cancel₀ h0, one_smul, smul_zero, add_assoc] at this
    rw [eq_neg_of_add_eq_zero_left this, neg_add, neg_mul, neg_mul, neg_smul, neg_smul]
  refine ⟨_, _, ?_, ?_, e⟩
  · intro h; rw [h, zero_smul, zero_add] at e; exact hpr (eq_of_smul e).symm
  · intro h; rw [h, zero_smul, add_zero] at e; exact hpq (eq_of_smul e).symm

/-- **Desargues' theorem** in the projective plane over a field. -/
theorem desarguesian_field [DecidableEq K] : Desarguesian (ℙ K (Fin 3 → K)) (ℙ K (Fin 3 → K)) := by
  intro T
  have h := fun i => relation (T.O_mem i) (T.A_mem i) (T.B_mem i) (T.A_ne i) (T.B_ne i) (T.AB_ne i)
  choose s t hs ht h using h
  have side : ∀ k, T.a k ≠ T.b k := by
    intro k e
    obtain ⟨i, j, hik, hjk, hij⟩ : ∃ i j : Fin 3, i ≠ k ∧ j ≠ k ∧ i ≠ j := by clear e; revert k; decide
    have e1 := ln_eq (T.AB_ne i) (T.A_side i k hik) (e ▸ T.B_side i k hik) (T.A_mem i) (T.B_mem i)
    have e2 := ln_eq (T.AB_ne j) (T.A_side j k hjk) (e ▸ T.B_side j k hjk) (T.A_mem j) (T.B_mem j)
    exact hij (T.m_inj (e1.symm.trans e2))
  have vert : ∀ i j, i ≠ j → T.A i ≠ T.A j := fun i j hij e =>
    hij (T.m_inj (ln_eq (T.A_ne j).symm (T.O_mem i) (e ▸ T.A_mem i) (T.O_mem j) (T.A_mem j)))
  -- the meeting point of the sides through `i` and `j`
  let γ : Fin 3 → Fin 3 → Fin 3 → K := fun i j => s i • (T.A i).rep - s j • (T.A j).rep
  have hγ : ∀ i j, γ i j = -(t i • (T.B i).rep - t j • (T.B j).rep) := fun i j => by
    have e : s i • (T.A i).rep + t i • (T.B i).rep = s j • (T.A j).rep + t j • (T.B j).rep := (h i).symm.trans (h j)
    linear_combination (norm := module) e
  have h0 : ∀ i j, i ≠ j → γ i j ≠ 0 := fun i j hij e => by
    refine vert i j hij (eq_of_smul (s := (s i)⁻¹ * s j) ?_)
    have := congrArg ((s i)⁻¹ • ·) (sub_eq_zero.1 e)
    simpa only [smul_smul, inv_mul_cancel₀ (hs i), one_smul] using this
  have hC : ∀ i j k, i ≠ j → i ≠ k → j ≠ k → ∃ c : K, c ≠ 0 ∧ γ i j = c • (T.C k).rep := by
    intro i j k hij hik hjk
    let q : ℙ K (Fin 3 → K) := Projectivization.mk K (γ i j) (h0 i j hij)
    have mem : ∀ l : ℙ K (Fin 3 → K), q ∈ l ↔ γ i j ⬝ᵥ l.rep = 0 := fun l => by
      conv_lhs => rw [← l.mk_rep]
      exact Projectivization.orthogonal_mk _ l.rep_nonzero
    have h1 : q ∈ T.a k := by
      rw [mem, sub_dotProduct, smul_dotProduct, smul_dotProduct, (mem_rep _ _).1 (T.A_side i k hik),
        (mem_rep _ _).1 (T.A_side j k hjk)]; simp
    have h2 : q ∈ T.b k := by
      rw [mem, hγ, neg_dotProduct, sub_dotProduct, smul_dotProduct, smul_dotProduct,
        (mem_rep _ _).1 (T.B_side i k hik), (mem_rep _ _).1 (T.B_side j k hjk)]; simp
    have e : q = T.C k := pt_eq (side k) h1 h2 (T.C_a k) (T.C_b k)
    rw [← (T.C k).mk_rep] at e
    obtain ⟨c, hc⟩ := (Projectivization.mk_eq_mk_iff' K _ _ _ _).1 e
    refine ⟨c, ?_, hc.symm⟩
    rintro rfl
    rw [zero_smul] at hc; exact h0 i j hij hc.symm
  obtain ⟨c0, n0, e0⟩ := hC 1 2 0 (by decide) (by decide) (by decide)
  obtain ⟨c1, n1, e1⟩ := hC 2 0 1 (by decide) (by decide) (by decide)
  obtain ⟨c2, n2, e2⟩ := hC 0 1 2 (by decide) (by decide) (by decide)
  have sum : c0 • (T.C 0).rep + c1 • (T.C 1).rep + c2 • (T.C 2).rep = 0 := by
    rw [← e0, ← e1, ← e2]; simp only [γ]; abel
  have fin : ∀ l : ℙ K (Fin 3 → K), T.C 0 ∈ l → T.C 1 ∈ l → T.C 2 ∈ l := by
    intro l h0 h1
    rw [mem_rep] at *
    have := congrArg (· ⬝ᵥ l.rep) sum
    simp only [add_dotProduct, smul_dotProduct, h0, h1, smul_zero, zero_add, zero_dotProduct, smul_eq_mul,
      mul_zero] at this
    exact (mul_eq_zero.1 this).resolve_left n2
  by_cases h01 : T.C 0 = T.C 1
  · by_cases h02 : T.C 0 = T.C 2
    · refine ⟨T.a 0, fun k => ?_⟩
      fin_cases k
      exacts [T.C_a 0, h01 ▸ T.C_a 0, h02 ▸ T.C_a 0]
    · obtain ⟨h1, h2⟩ := HasLines.mkLine_ax (L := ℙ K (Fin 3 → K)) h02
      refine ⟨HasLines.mkLine h02, fun k => ?_⟩
      fin_cases k
      exacts [h1, h01 ▸ h1, h2]
  · obtain ⟨h1, h2⟩ := HasLines.mkLine_ax (L := ℙ K (Fin 3 → K)) h01
    refine ⟨HasLines.mkLine h01, fun k => ?_⟩
    fin_cases k
    exacts [h1, h2, fin _ h1 h2]

end Planes

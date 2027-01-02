import Mathlib

/-!
# Counting form of the information inequalities

`Ω` is a finite set of robber walks with the uniform law. For a function `u` on `Ω`, `cs u ω` is the
number of `ω'` with the same value of `u`. Conditional entropies are sums of logarithms of these.
-/

open Finset
open scoped Classical

namespace Cops

variable {Ω : Type*} [Fintype Ω]

/-- The elements with the same value of `u` as `ω`. -/
noncomputable def cell {α : Type*} (u : Ω → α) (ω : Ω) : Finset Ω := univ.filter fun ω' => u ω' = u ω

/-- The size of the cell of `ω`. -/
noncomputable def cs {α : Type*} (u : Ω → α) (ω : Ω) : ℝ := #(cell u ω)

lemma mem_cell {α : Type*} {u : Ω → α} {ω ω' : Ω} : ω' ∈ cell u ω ↔ u ω' = u ω := by simp [cell]

lemma cs_pos {α : Type*} (u : Ω → α) (ω : Ω) : 0 < cs u ω := by
  have : ω ∈ cell u ω := mem_cell.2 rfl
  unfold cs
  exact_mod_cast card_pos.2 ⟨ω, this⟩

lemma cell_congr {α : Type*} {u : Ω → α} {ω ω' : Ω} (h : u ω = u ω') : cell u ω = cell u ω' := by
  simp [cell, h]

lemma cs_congr {α : Type*} {u : Ω → α} {ω ω' : Ω} (h : u ω = u ω') : cs u ω = cs u ω' := by
  simp [cs, cell_congr h]

lemma cs_le {α : Type*} (u : Ω → α) (ω : Ω) : cs u ω ≤ Fintype.card Ω := by
  unfold cs
  exact_mod_cast card_le_univ _

lemma sum_cell_inv {α : Type*} (u : Ω → α) (h : Ω → ℝ) :
    ∑ ω, (cs u ω)⁻¹ * ∑ ω' ∈ cell u ω, h ω' = ∑ ω, h ω := by
  have e : ∀ ω, (cs u ω)⁻¹ * ∑ ω' ∈ cell u ω, h ω' =
      ∑ ω', if u ω' = u ω then (cs u ω')⁻¹ * h ω' else 0 := by
    intro ω
    rw [mul_sum, cell, sum_filter]
    refine sum_congr rfl fun ω' _ => ?_
    split_ifs with H
    · rw [cs_congr H]
    · rfl
  simp_rw [e]
  rw [sum_comm]
  refine sum_congr rfl fun ω' _ => ?_
  rw [← sum_filter, sum_const]
  have : #(univ.filter fun ω => u ω' = u ω) = #(cell u ω') := by
    congr 1; ext ω; simp [cell, eq_comm]
  rw [this, nsmul_eq_mul]
  have := (cs_pos u ω').ne'
  change cs u ω' * _ = _
  field_simp

lemma jensen_log {ι : Type*} (s : Finset ι) (a : ι → ℝ) (ha : ∀ i ∈ s, 0 < a i) (hs : s.Nonempty) :
    (#s : ℝ)⁻¹ * ∑ i ∈ s, Real.log (a i) ≤ Real.log ((#s : ℝ)⁻¹ * ∑ i ∈ s, a i) := by
  have hc : (0 : ℝ) < #s := by exact_mod_cast hs.card_pos
  have := strictConcaveOn_log_Ioi.concaveOn.le_map_sum (t := s) (w := fun _ => (#s : ℝ)⁻¹) (p := a)
    (fun _ _ => by positivity) (by simp [hc.ne']) (fun i hi => ha i hi)
  simpa [smul_eq_mul, ← mul_sum] using this

/-- Data processing, in counting form. -/
lemma step_log {α β : Type*} (u : Ω → α) (v : Ω → β) (A : Ω → ℝ) (hA : ∀ ω, 0 < A ω) :
    ∑ ω, (Real.log (A ω) - Real.log (cs v ω) + Real.log (cs u ω)) ≤
      ∑ ω, Real.log (∑ ω' ∈ cell u ω, A ω' / cs v ω') := by
  have h1 : ∀ ω, (cs u ω)⁻¹ * ∑ ω' ∈ cell u ω, Real.log (A ω' / cs v ω') + Real.log (cs u ω) ≤
      Real.log (∑ ω' ∈ cell u ω, A ω' / cs v ω') := by
    intro ω
    have hne : (cell u ω).Nonempty := ⟨ω, mem_cell.2 rfl⟩
    have hp : ∀ ω' ∈ cell u ω, 0 < A ω' / cs v ω' := fun ω' _ => div_pos (hA _) (cs_pos _ _)
    have := jensen_log (cell u ω) (fun ω' => A ω' / cs v ω') hp hne
    change (cs u ω)⁻¹ * _ ≤ Real.log ((cs u ω)⁻¹ * _) at this
    rw [Real.log_mul (inv_pos.2 (cs_pos _ _)).ne' (sum_pos hp hne).ne', Real.log_inv] at this
    linarith
  calc _ = ∑ ω, ((cs u ω)⁻¹ * ∑ ω' ∈ cell u ω, Real.log (A ω' / cs v ω') + Real.log (cs u ω)) := by
        rw [sum_add_distrib, sum_add_distrib, sum_cell_inv]
        congr 1
        exact sum_congr rfl fun ω _ => (Real.log_div (hA _).ne' (cs_pos _ _).ne').symm
    _ ≤ _ := sum_le_sum fun ω _ => h1 ω

/-- Conditional mutual information of `Z` and `Y` given `P`, times the number of walks. -/
noncomputable def info {α β γ : Type*} (P : Ω → α) (Z : Ω → β) (Y : Ω → γ) : ℝ :=
  ∑ ω, (Real.log (cs (fun ω => (P ω, Z ω, Y ω)) ω) + Real.log (cs P ω)
    - Real.log (cs (fun ω => (P ω, Z ω)) ω) - Real.log (cs (fun ω => (P ω, Y ω)) ω))

lemma info_nonneg {α β γ : Type*} (P : Ω → α) (Z : Ω → β) (Y : Ω → γ) : 0 ≤ info P Z Y := by
  set a := fun ω => cs (fun ω => (P ω, Z ω, Y ω)) ω with ha
  set b := fun ω => cs (fun ω => (P ω, Z ω)) ω with hb
  set c := fun ω => cs (fun ω => (P ω, Y ω)) ω with hc
  have pa : ∀ ω, 0 < a ω := fun ω => cs_pos _ ω
  have pb : ∀ ω, 0 < b ω := fun ω => cs_pos _ ω
  have pc : ∀ ω, 0 < c ω := fun ω => cs_pos _ ω
  have pp : ∀ ω, 0 < cs P ω := fun ω => cs_pos _ ω
  have key : ∑ ω, b ω * c ω / (a ω * cs P ω) ≤ ∑ _ω : Ω, (1 : ℝ) := by
    have e1 : ∀ ω, b ω * c ω / (a ω * cs P ω) =
        ∑ ω₂, ∑ ω₁, if (P ω₁ = P ω ∧ Z ω₁ = Z ω) ∧ (P ω₂ = P ω ∧ Y ω₂ = Y ω)
          then (a ω)⁻¹ * (cs P ω)⁻¹ else 0 := by
      intro ω
      have hb' : b ω = ∑ ω₁, if P ω₁ = P ω ∧ Z ω₁ = Z ω then (1 : ℝ) else 0 := by
        simp [hb, cs, cell]
      have hc' : c ω = ∑ ω₁, if P ω₁ = P ω ∧ Y ω₁ = Y ω then (1 : ℝ) else 0 := by
        simp [hc, cs, cell]
      rw [div_eq_mul_inv, mul_inv, hb', hc', mul_comm (∑ ω₁, _) (∑ ω₁, _), sum_mul_sum, sum_mul]
      refine sum_congr rfl fun ω₂ _ => ?_
      rw [sum_mul]
      refine sum_congr rfl fun ω₁ _ => ?_
      by_cases h1 : P ω₁ = P ω ∧ Z ω₁ = Z ω <;> by_cases h2 : P ω₂ = P ω ∧ Y ω₂ = Y ω <;>
        simp [h1, h2]
    simp_rw [e1]
    rw [sum_comm]
    have e2 : ∀ ω₂, ∑ ω, ∑ ω₁, (if (P ω₁ = P ω ∧ Z ω₁ = Z ω) ∧ (P ω₂ = P ω ∧ Y ω₂ = Y ω)
          then (a ω)⁻¹ * (cs P ω)⁻¹ else 0) ≤ 1 := by
      intro ω₂
      rw [sum_comm]
      have e3 : ∀ ω₁, ∑ ω, (if (P ω₁ = P ω ∧ Z ω₁ = Z ω) ∧ (P ω₂ = P ω ∧ Y ω₂ = Y ω)
          then (a ω)⁻¹ * (cs P ω)⁻¹ else 0) ≤ if P ω₁ = P ω₂ then (cs P ω₂)⁻¹ else 0 := by
        intro ω₁
        by_cases hex : ∃ ω, (P ω₁ = P ω ∧ Z ω₁ = Z ω) ∧ (P ω₂ = P ω ∧ Y ω₂ = Y ω)
        · obtain ⟨ω₀, h0⟩ := hex
          rw [ite_eq_left (h0.1.1.trans h0.2.1.symm), ← sum_filter]
          have hsub : (univ.filter fun ω => (P ω₁ = P ω ∧ Z ω₁ = Z ω) ∧ (P ω₂ = P ω ∧ Y ω₂ = Y ω)) =
              cell (fun ω => (P ω, Z ω, Y ω)) ω₀ := by
            ext ω
            simp only [mem_filter, mem_univ, true_and, mem_cell, Prod.mk.injEq]
            rw [h0.1.1, h0.1.2, h0.2.1, h0.2.2]
            constructor
            · rintro ⟨⟨h1, h2⟩, _, h4⟩; exact ⟨h1.symm, h2.symm, h4.symm⟩
            · rintro ⟨h1, h2, h3⟩; exact ⟨⟨h1.symm, h2.symm⟩, h1.symm, h3.symm⟩
          rw [hsub]
          have : ∀ ω ∈ cell (fun ω => (P ω, Z ω, Y ω)) ω₀,
              (a ω)⁻¹ * (cs P ω)⁻¹ = (a ω₀)⁻¹ * (cs P ω₂)⁻¹ := by
            intro ω hω
            have h := mem_cell.1 hω
            rw [show a ω = a ω₀ from cs_congr h,
              cs_congr (u := P) (show P ω = P ω₂ from
                (congrArg Prod.fst h).trans h0.2.1.symm)]
          rw [sum_congr rfl this, sum_const, nsmul_eq_mul]
          change a ω₀ * _ ≤ _
          rw [← mul_assoc, mul_inv_cancel₀ (pa ω₀).ne', one_mul]
        · push Not at hex
          rw [sum_eq_zero fun ω _ => ite_eq_right fun h => hex ω h.1 h.2.1 h.2.2]
          split_ifs
          · exact (inv_pos.2 (pp _)).le
          · exact le_rfl
      refine (sum_le_sum fun ω₁ _ => e3 ω₁).trans ?_
      rw [← sum_filter, sum_const, nsmul_eq_mul]
      change cs P ω₂ * _ ≤ 1
      rw [mul_inv_cancel₀ (pp _).ne']
    exact sum_le_sum fun ω₂ _ => e2 ω₂
  have h2 : ∑ ω, (Real.log (b ω) + Real.log (c ω) - Real.log (a ω) - Real.log (cs P ω)) ≤ 0 := by
    calc _ ≤ ∑ ω, (b ω * c ω / (a ω * cs P ω) - 1) := by
          refine sum_le_sum fun ω _ => ?_
          have := Real.log_le_sub_one_of_pos (div_pos (mul_pos (pb ω) (pc ω)) (mul_pos (pa ω) (pp ω)))
          rw [Real.log_div (mul_pos (pb ω) (pc ω)).ne' (mul_pos (pa ω) (pp ω)).ne',
            Real.log_mul (pb ω).ne' (pc ω).ne', Real.log_mul (pa ω).ne' (pp ω).ne'] at this
          linarith
      _ ≤ 0 := by rw [sum_sub_distrib]; linarith
  have h3 : info P Z Y =
      -∑ ω, (Real.log (b ω) + Real.log (c ω) - Real.log (a ω) - Real.log (cs P ω)) := by
    rw [info, ← sum_neg_distrib]
    exact sum_congr rfl fun ω _ => by simp only [ha, hb, hc]; ring
  rw [h3]; linarith

/-- The entropy of a function with values in `V` is at most `log |V|`. -/
lemma entropy_le [Nonempty Ω] {V : Type*} [Fintype V] (Y : Ω → V) :
    ∑ ω, (Real.log (Fintype.card Ω) - Real.log (cs Y ω)) ≤
      Fintype.card Ω * Real.log (Fintype.card V) := by
  have hN : (0 : ℝ) < Fintype.card Ω := by exact_mod_cast Fintype.card_pos
  have h := jensen_log (univ : Finset Ω) (fun ω => Fintype.card Ω / cs Y ω)
    (fun ω _ => div_pos hN (cs_pos _ _)) univ_nonempty
  have h1 : ∑ ω, (Fintype.card Ω : ℝ) / cs Y ω ≤ Fintype.card Ω * Fintype.card V := by
    simp_rw [div_eq_mul_inv]
    rw [← mul_sum]
    refine mul_le_mul_of_nonneg_left ?_ hN.le
    rw [← sum_fiberwise (s := univ) (g := Y)]
    calc _ ≤ ∑ _v : V, (1 : ℝ) := by
          refine sum_le_sum fun v _ => ?_
          by_cases hv : ∃ ω, Y ω = v
          · obtain ⟨ω₀, rfl⟩ := hv
            have : ∀ ω ∈ univ.filter (fun ω => Y ω = Y ω₀), (cs Y ω)⁻¹ = (cs Y ω₀)⁻¹ :=
              fun ω hω => by rw [cs_congr (mem_filter.1 hω).2]
            rw [sum_congr rfl this, sum_const, nsmul_eq_mul]
            change cs Y ω₀ * _ ≤ 1
            rw [mul_inv_cancel₀ (cs_pos _ _).ne']
          · push Not at hv
            rw [filter_false_of_mem fun ω _ => hv ω]; simp
      _ = _ := by simp
  have hpos : 0 < ∑ ω, (Fintype.card Ω : ℝ) / cs Y ω :=
    sum_pos (fun ω _ => div_pos hN (cs_pos _ _)) univ_nonempty
  have h2 : Real.log ((Fintype.card Ω : ℝ)⁻¹ * ∑ ω, (Fintype.card Ω : ℝ) / cs Y ω) ≤
      Real.log (Fintype.card V) := by
    refine Real.log_le_log (by positivity) ?_
    rw [inv_mul_le_iff₀ hN]; exact h1
  rw [card_univ] at h
  have h3 := h.trans h2
  rw [inv_mul_le_iff₀ hN] at h3
  refine le_trans (le_of_eq ?_) h3
  exact sum_congr rfl fun ω _ => (Real.log_div hN.ne' (cs_pos _ _).ne').symm

end Cops

import Mathlib

/-! The matching theorem of Ehard, Glock and Joos, as a statement, and the simple form that we use.
It is not proved here. Every theorem that needs it has `MatchingTheorem` as a hypothesis. -/

open Finset Filter

namespace MetricDimension

/-- **Ehard, Glock and Joos, Pseudorandom hypergraph matchings, Theorem 1.2** (arXiv 1907.09946).
Let `H` be an `r`-uniform hypergraph with degrees at most `D` and codegrees at most `D ^ (1 - δ)`, and let
`ω` run over not too many weight functions on the edges, each with large total weight. Then some matching
has for each `ω` about the share `1 / D` of the total weight. -/
def MatchingTheorem : Prop :=
  ∀ (δ : ℝ) (r : ℕ), 0 < δ → δ < 1 → 2 ≤ r → ∃ D0 : ℝ, ∀ D : ℝ, D0 ≤ D →
    ∀ (V : Type) [Fintype V] [DecidableEq V] (H : Finset (Finset V)),
      (∀ e ∈ H, e.card = r) →
      (∀ v, ((H.filter fun e => v ∈ e).card : ℝ) ≤ D) →
      (∀ u v, u ≠ v → ((H.filter fun e => u ∈ e ∧ v ∈ e).card : ℝ) ≤ D ^ (1 - δ)) →
      (H.card : ℝ) ≤ Real.exp (D ^ (δ / (50 * r ^ 2)) ^ 2) →
      ∀ (k : ℕ) (ω : Fin k → Finset V → ℝ), (k : ℝ) ≤ Real.exp (D ^ (δ / (50 * r ^ 2)) ^ 2) →
        (∀ j, ∀ e ∈ H, 0 ≤ ω j e) →
        (∀ j, ∀ e ∈ H, ω j e * D ^ (1 + δ) ≤ ∑ f ∈ H, ω j f) →
        ∃ M ⊆ H, (∀ e ∈ M, ∀ f ∈ M, e ≠ f → Disjoint e f) ∧
          ∀ j, |∑ e ∈ M, ω j e - (∑ e ∈ H, ω j e) / D| ≤
            D ^ (-(δ / (50 * r ^ 2))) * ((∑ e ∈ H, ω j e) / D)

set_option maxHeartbeats 1000000 in
/-- The form that we use: at most `n ^ 2` edges, degrees at most `n`, codegrees at most `2`, and three sets
of edges that each have at least `α n ^ 2` edges. -/
lemma nibble (T : MatchingTheorem) (r : ℕ) (hr : 2 ≤ r) {α η : ℝ} (ha : 0 < α) (he : 0 < η) :
    ∃ n0 : ℕ, ∀ n, n0 ≤ n → ∀ (J V : Type) [Fintype J] [DecidableEq J] [Fintype V] [DecidableEq V]
      (f : J → Finset V), Function.Injective f → (∀ i, (f i).card = r) →
      (∀ v, (univ.filter fun i => v ∈ f i).card ≤ n) →
      (∀ u v, u ≠ v → (univ.filter fun i => u ∈ f i ∧ v ∈ f i).card ≤ 2) →
      Fintype.card J ≤ n ^ 2 → ∀ A : Fin 3 → Finset J, (∀ j, α * (n : ℝ) ^ 2 ≤ (A j).card) →
      ∃ M : Finset J, (∀ i ∈ M, ∀ j ∈ M, i ≠ j → Disjoint (f i) (f j)) ∧
        ∀ j, (1 - η) * ((A j).card / n) ≤ ((M ∩ A j).card : ℝ) := by
  obtain ⟨D0, hD⟩ := T (1 / 2) r (by norm_num) (by norm_num) hr
  set ε : ℝ := 1 / 2 / (50 * r ^ 2) with hε
  have r0 : (0 : ℝ) < r := by exact_mod_cast (by omega : 0 < r)
  have e0 : 0 < ε := by positivity
  have tn := tendsto_natCast_atTop_atTop (R := ℝ)
  have pw : ∀ s : ℝ, 0 < s → Tendsto (fun n : ℕ => (n : ℝ) ^ s) atTop atTop := fun s hs =>
    (tendsto_rpow_atTop hs).comp tn
  have l1 : ∀ᶠ n : ℕ in atTop, (n : ℝ) ^ (-ε) ≤ η :=
    ((tendsto_rpow_neg_atTop e0).comp tn).eventually (Iic_mem_nhds he)
  have l2 : ∀ᶠ n : ℕ in atTop, (2 : ℝ) ≤ (n : ℝ) ^ (1 - 1 / 2 : ℝ) := (pw _ (by norm_num)).eventually_ge_atTop 2
  have l3 : ∀ᶠ n : ℕ in atTop, α⁻¹ ≤ (n : ℝ) ^ (1 / 2 : ℝ) := (pw _ (by norm_num)).eventually_ge_atTop _
  have l4 : ∀ᶠ n : ℕ in atTop, (n : ℝ) ^ 2 ≤ Real.exp ((n : ℝ) ^ ε ^ 2) := by
    have s0 : 0 < ε ^ 2 := by positivity
    have := ((isLittleO_log_rpow_atTop s0).comp_tendsto tn).bound (show (0 : ℝ) < 1 / 2 by norm_num)
    filter_upwards [this, eventually_ge_atTop 1] with n hn n1
    have n1' : (1 : ℝ) ≤ n := by exact_mod_cast n1
    simp only [Function.comp, Real.norm_eq_abs] at hn
    rw [abs_of_nonneg (Real.log_nonneg n1'), abs_of_nonneg (by positivity)] at hn
    calc (n : ℝ) ^ 2 = Real.exp (2 * Real.log n) := by
          rw [two_mul, Real.exp_add, Real.exp_log (by linarith)]; ring
      _ ≤ _ := Real.exp_le_exp.mpr (by linarith)
  have l5 : ∀ᶠ n : ℕ in atTop, D0 ≤ n := tn.eventually_ge_atTop D0
  obtain ⟨n0, hn0⟩ := eventually_atTop.mp (l1.and (l2.and (l3.and (l4.and (l5.and (eventually_ge_atTop 2))))))
  refine ⟨n0, fun n hn J V _ _ _ _ f inj cf deg cod cJ A cA => ?_⟩
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hn0 n hn
  have n2 : (2 : ℝ) ≤ n := by exact_mod_cast h6
  let H : Finset (Finset V) := univ.image f
  have cH : ∀ p : Finset V → Prop, ∀ [DecidablePred p], (H.filter p).card = (univ.filter fun i => p (f i)).card := by
    intro p _
    rw [filter_image, card_image_of_injective _ inj]
  have sumA : ∀ j, ∑ e ∈ H, (if e ∈ (A j).image f then (1 : ℝ) else 0) = (A j).card := fun j => by
    rw [sum_image fun _ _ _ _ h => inj h, Finset.sum_boole]
    congr 2
    ext i; simp [inj.eq_iff]
  have n4 : (4 : ℝ) ≤ (n : ℝ) ^ 2 := by nlinarith
  have big : (n : ℝ) ^ (1 + 1 / 2 : ℝ) ≤ α * (n : ℝ) ^ 2 := by
    have : (n : ℝ) ^ 2 = (n : ℝ) ^ (1 + 1 / 2 : ℝ) * (n : ℝ) ^ (1 / 2 : ℝ) := by
      rw [← Real.rpow_add (by linarith), ← Real.rpow_natCast]; norm_num
    rw [this]
    have h7 : 1 ≤ α * (n : ℝ) ^ (1 / 2 : ℝ) := by
      calc 1 = α * α⁻¹ := (mul_inv_cancel₀ ha.ne').symm
        _ ≤ _ := by gcongr
    nlinarith [Real.rpow_pos_of_pos (show (0 : ℝ) < n by linarith) (1 + 1 / 2 : ℝ)]
  have cHn : (H.card : ℝ) ≤ (n : ℝ) ^ 2 := by exact_mod_cast card_image_le.trans cJ
  obtain ⟨M, MH, dis, hM⟩ := hD n h5 V H
    (fun e he => by obtain ⟨i, _, rfl⟩ := mem_image.mp he; exact cf i)
    (fun v => by rw [cH]; exact_mod_cast deg v)
    (fun u v uv => by rw [cH]; exact le_trans (by exact_mod_cast cod u v uv) h2)
    (cHn.trans h4)
    3 (fun j e => if e ∈ (A j).image f then 1 else 0)
    (le_trans (by push_cast; linarith) h4)
    (fun j e _ => by split_ifs <;> norm_num)
    (fun j e _ => by
      rw [sumA]
      have := big.trans (cA j)
      split_ifs
      · linarith
      · rw [zero_mul]; positivity)
  refine ⟨univ.filter fun i => f i ∈ M, fun i hi j hj ij =>
    dis _ (mem_filter.mp hi).2 _ (mem_filter.mp hj).2 fun h => ij (inj h), fun j => ?_⟩
  have h8 := (abs_le.mp (hM j)).1
  rw [sumA, Finset.sum_boole] at h8
  have h9 : (M.filter fun e => e ∈ (A j).image f).card = ((univ.filter fun i => f i ∈ M) ∩ A j).card := by
    rw [← card_image_of_injective _ inj]
    congr 1
    ext e
    simp only [mem_filter, mem_image, mem_inter, mem_univ, true_and]
    constructor
    · rintro ⟨a, i, b, rfl⟩; exact ⟨i, ⟨a, b⟩, rfl⟩
    · rintro ⟨i, ⟨a, b⟩, rfl⟩; exact ⟨a, i, b, rfl⟩
  rw [← h9]
  have q0 : (0 : ℝ) ≤ (A j).card / n := by positivity
  have : (n : ℝ) ^ (-ε) * ((A j).card / n) ≤ η * ((A j).card / n) := by gcongr
  nlinarith

end MetricDimension

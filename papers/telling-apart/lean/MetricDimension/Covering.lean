import MetricDimension.NibCover

/-! Almost perfect matchings with costs, from `NibCover`. -/

open Finset

namespace MetricDimension

theorem cost_matching {ε : ℝ} (hε : 0 < ε) (k : ℕ) : ∃ κ > (0 : ℝ),
    ∀ (V E : Type) [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
      (vs : E → Finset V) (w : E → ℝ), Nib.Hyp vs w k κ → ∀ (a : V → ℝ) (c : E → ℝ), (∀ v, 0 ≤ a v) →
      (∀ e, 0 ≤ c e) → ∃ M : Finset E, (∀ e ∈ M, ∀ f ∈ M, e ≠ f → Disjoint (vs e) (vs f)) ∧
        ∑ v with ∀ e ∈ M, v ∉ vs e, a v + ∑ e ∈ M, c e ≤ ε * ∑ v, a v + (1 + ε) * ∑ e, c e * w e := by
  obtain ⟨κ, h1, h2⟩ := Nib.exists_matching_cost (show 0 < min (1 / 2) (ε / 6) by positivity) (min_le_left _ _) k
  refine ⟨κ, h1, fun V E _ _ _ _ vs w H a c ha hc => ?_⟩
  obtain ⟨M, m1, m2⟩ := h2 V E vs w H a c ha hc
  refine ⟨M, m1, m2.trans ?_⟩
  have e1 : min (1 / 2) (ε / 6) ≤ ε / 6 := min_le_right _ _
  have s1 : 0 ≤ ∑ v, a v := sum_nonneg fun v _ => ha v
  have s2 : 0 ≤ ∑ e, w e * c e := sum_nonneg fun e _ => mul_nonneg (H.w0 e) (hc e)
  rw [sum_congr rfl fun e _ => mul_comm (c e) (w e)]
  have := mul_le_mul_of_nonneg_right e1 s1
  have := mul_le_mul_of_nonneg_right e1 s2
  nlinarith

end MetricDimension

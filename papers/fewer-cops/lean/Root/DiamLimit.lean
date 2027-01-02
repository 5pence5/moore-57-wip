import Root.Diam

/-!
# The limit: `(1 + o(1)) √n` cops
-/

open Finset Filter Topology
open scoped Classical

namespace Root

open Cops Nib

/-- All numerical conditions hold for large `s`. -/
lemma large_cond (L : ℕ) (hL1 : 1 ≤ L) {η ε κ₀ : ℝ} (hη : 0 < η) (hε : 0 < ε)
    (hεη : 24 * L * ε ≤ η / 2) (hκ₀ : 0 < κ₀) : ∀ᶠ s : ℝ in atTop, 2 ≤ s ∧ 1 ≤ ε * s ∧ 1 ≤ √s ∧
      s ^ 2 * Real.exp (-(ε ^ 2 / (L * (2 * L / s)))) + s ^ 2 * Real.exp (2 * (8 * L ^ 2) - √s) < 1 ∧
      L * √s * (2 * L / s) ≤ κ₀ ∧
      s + 3 + ((12 * ε + 4 * (L * √s * (2 * L / s))) * (2 * L * s)) ≤ (1 + η) * s := by
  have hL0 : (1 : ℝ) ≤ L := by exact_mod_cast hL1
  have hsq : Tendsto (fun s : ℝ => √s) atTop atTop := Real.tendsto_sqrt_atTop
  have hinv : Tendsto (fun s : ℝ => (√s)⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_zero.comp hsq
  have hκs : ∀ s : ℝ, 0 < s → L * √s * (2 * L / s) = 2 * L ^ 2 * (√s)⁻¹ := by
    intro s hs
    have h1 : √s ≠ 0 := (Real.sqrt_pos.2 hs).ne'
    have h2 : s = √s * √s := (Real.mul_self_sqrt hs.le).symm
    have h3 : (L : ℝ) * √s * (2 * L / s) = L * √s * (2 * L / (√s * √s)) := by rw [← h2]
    rw [h3]; field_simp
  have e1 : Tendsto (fun s : ℝ => s ^ 2 * Real.exp (-(ε ^ 2 / (L * (2 * L / s))))) atTop (𝓝 0) := by
    have h1 := tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero 2 (ε ^ 2 / (2 * L ^ 2)) (by positivity)
    refine h1.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with s hs
    have : -(ε ^ 2 / (2 * L ^ 2)) * s = -(ε ^ 2 / (L * (2 * L / s))) := by field_simp
    rw [this]; norm_cast
  have e2 : Tendsto (fun s : ℝ => s ^ 2 * Real.exp (2 * (8 * L ^ 2) - √s)) atTop (𝓝 0) := by
    have h1 := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero 4 1 one_pos).comp hsq
    have h2 := h1.const_mul (Real.exp (2 * (8 * L ^ 2)))
    rw [mul_zero] at h2
    refine h2.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with s hs
    have h3 : (√s) ^ (4 : ℝ) = s ^ 2 := by
      have h4 : (√s) ^ (4 : ℝ) = (√s) ^ (4 : ℕ) := by norm_cast
      rw [h4]
      calc (√s) ^ 4 = ((√s) ^ 2) ^ 2 := by ring
        _ = _ := by rw [Real.sq_sqrt hs.le]
    simp only [Function.comp, h3]
    rw [sub_eq_add_neg, Real.exp_add]; ring_nf
  have e3 := e1.add e2
  rw [add_zero] at e3
  have e4 : Tendsto (fun s : ℝ => 2 * (L : ℝ) ^ 2 * (√s)⁻¹) atTop (𝓝 0) := by
    simpa using hinv.const_mul (2 * (L : ℝ) ^ 2)
  filter_upwards [eventually_ge_atTop 2, eventually_ge_atTop (1 / ε), hsq.eventually_ge_atTop 1,
    e3.eventually_lt_const one_pos, e4.eventually_le_const hκ₀, eventually_ge_atTop (12 / η),
    e4.eventually_le_const (show 0 < η / (32 * L) by positivity)] with s h1 h2 h3 h4 h5 h6 h7
  have hs : 0 < s := by linarith
  rw [hκs s hs]
  refine ⟨h1, ?_, h3, h4, h5, ?_⟩
  · rwa [div_le_iff₀ hε, mul_comm] at h2
  · rw [div_le_iff₀ hη] at h6
    have h8 : 2 * (L : ℝ) ^ 2 * (√s)⁻¹ * (8 * L) ≤ η / 4 := by
      calc _ ≤ η / (32 * L) * (8 * L) := by gcongr
        _ = _ := by field_simp; norm_num
    have h9 : (12 * ε + 4 * (2 * (L : ℝ) ^ 2 * (√s)⁻¹)) * (2 * L * s)
        = (24 * L * ε + 2 * (L : ℝ) ^ 2 * (√s)⁻¹ * (8 * L)) * s := by ring
    rw [h9]
    have h10 : (24 * L * ε + 2 * (L : ℝ) ^ 2 * (√s)⁻¹ * (8 * L)) * s ≤ (η / 2 + η / 4) * s := by
      gcongr
    linarith

/-- **Square root of `n` cops.** For every `L` and `η > 0`, every large enough connected graph of
diameter at most two in which any two different vertices have at most `L` common neighbours is won
by any `k ≥ (1 + η) √n` cops. -/
theorem copsWin_sqrt (L : ℕ) (η : ℝ) (hη : 0 < η) : ∃ N₀ : ℕ,
    ∀ (V : Type*) [Fintype V] (G : SimpleGraph V), G.Connected →
      (∀ u v, G.dist u v ≤ 2) → (∀ u v, u ≠ v → (G.commonNeighbors u v).ncard ≤ L) →
      N₀ ≤ Fintype.card V →
      ∀ k : ℕ, (1 + η) * √(Fintype.card V) ≤ k → CopsWin G k := by
  set L' := max L 1 with hL'
  have hL1 : 1 ≤ L' := le_max_right _ _
  have hL0 : (1 : ℝ) ≤ L' := by exact_mod_cast hL1
  set ε := min (1 / 2) (η / (48 * L')) with hεd
  have hε : 0 < ε := by positivity
  have hεη : 24 * L' * ε ≤ η / 2 := by
    calc _ ≤ 24 * L' * (η / (48 * L')) := by gcongr; exact min_le_right _ _
      _ = _ := by field_simp; norm_num
  obtain ⟨κ₀, hκ₀, hfin⟩ := finite hε (min_le_left _ _) L' hL1
  have hev := (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop).eventually
    (large_cond L' hL1 hη hε hεη hκ₀)
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.1 hev
  refine ⟨max N₀ 2, fun V _ G hG hdist hcn hV k hk => ?_⟩
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hN₀ (Fintype.card V) ((le_max_left _ _).trans hV)
  simp only [Function.comp] at h1 h2 h3 h4 h5 h6
  have hcom : ∀ u v, ∃ w, Step G u w ∧ Step G w v := by
    intro u v
    obtain ⟨p, hp⟩ := hG.exists_walk_length_eq_dist u v
    have h7 := hdist u v
    rw [← hp] at h7
    match p, h7 with
    | .nil, _ => exact ⟨u, Or.inl rfl, Or.inl rfl⟩
    | .cons h .nil, _ => exact ⟨v, Or.inr h, Or.inl rfl⟩
    | .cons h (.cons h' .nil), _ => exact ⟨_, Or.inr h, Or.inr h'⟩
  by_cases hd : ∀ v, √(Fintype.card V) ≤ #(nb G v)
  · refine hfin V G (√(Fintype.card V)) _ hcom (fun u v huv => ?_)
      (Real.sq_sqrt (Nat.cast_nonneg _)).symm h1 h2 h3 hd h4 h5 k (h6.trans hk)
    refine le_trans (le_of_eq ?_) ((hcn u v huv).trans (le_max_left _ _))
    rw [← Set.ncard_coe_finset]
    congr 1
    ext w
    simp [SimpleGraph.mem_commonNeighbors, G.adj_comm]
  · push Not at hd
    obtain ⟨v, hv⟩ := hd
    refine win_small hG hcom v ((le_max_right _ _).trans hV) ?_
    have : (#(nb G v) : ℝ) ≤ k := by
      refine hv.le.trans (le_trans ?_ hk)
      have := Real.sqrt_nonneg (Fintype.card V : ℝ)
      nlinarith
    exact_mod_cast this

end Root

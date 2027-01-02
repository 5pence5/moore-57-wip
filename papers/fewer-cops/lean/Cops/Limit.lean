import Cops.Count

/-!
# The limit: `(2/√e + o(1)) √n` cops on connected bipartite graphs of diameter at most three
-/

open Finset Real Filter

namespace Cops

/-- The conditions on `n` used below hold for all large `n`. -/
lemma large (η : ℝ) (hη : 0 < η) : ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
    4 ≤ log N ∧ 10 / η ≤ log N ∧ 6 / η ≤ √N ∧ 2048 * log N ^ 18 ≤ √N ∧ 1 ≤ √N := by
  have t : Tendsto (fun N : ℕ => (N : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have h1 := (tendsto_log_atTop.comp t).eventually_ge_atTop 4
  have h2 := (tendsto_log_atTop.comp t).eventually_ge_atTop (10 / η)
  have h3 := (tendsto_sqrt_atTop.comp t).eventually_ge_atTop (6 / η)
  have h5 := (tendsto_sqrt_atTop.comp t).eventually_ge_atTop 1
  have h4 := t.eventually ((isLittleO_pow_log_id_atTop (n := 36)).bound
    (show (0 : ℝ) < 1 / 2048 ^ 2 by norm_num))
  obtain ⟨N₀, h⟩ := eventually_atTop.1 (h1.and (h2.and (h3.and (h4.and h5))))
  refine ⟨N₀, fun N hN => ?_⟩
  obtain ⟨a, b, c, d, e⟩ := h N hN
  refine ⟨a, b, c, ?_, e⟩
  simp only [Function.comp, id, norm_eq_abs] at a d
  rw [abs_of_nonneg (by positivity), abs_of_nonneg (Nat.cast_nonneg N)] at d
  refine le_sqrt_of_sq_le ?_
  rw [mul_pow, ← pow_mul]
  norm_num at d ⊢
  linarith

/-- **Main theorem.** For every `η > 0`, every large enough connected bipartite graph with all
distances at most three is won by any `k ≥ (2/√e + η) √n` cops. -/
theorem copsWin_bipartite (η : ℝ) (hη : 0 < η) : ∃ N₀ : ℕ,
    ∀ (V : Type*) [Fintype V] (G : SimpleGraph V), G.Connected → G.IsBipartite →
      (∀ u v, G.dist u v ≤ 3) → N₀ ≤ Fintype.card V →
      ∀ k : ℕ, (2 / √(exp 1) + η) * √(Fintype.card V) ≤ k → CopsWin G k := by
  obtain ⟨N₀, hN₀⟩ := large η hη
  refine ⟨N₀, fun V _ G hG hbip hdist hV k hk => ?_⟩
  obtain ⟨hL4, hLη, hRη, hLR, hR1⟩ := hN₀ _ hV
  obtain ⟨C⟩ : Nonempty (G.Coloring Bool) :=
    (SimpleGraph.Colorable.toColoring hbip (by simp)) |> Nonempty.intro
  have hcol : ∀ u v, G.Adj u v → C u ≠ C v := fun u v h => C.valid h
  have hcom : ∀ u v, C u = C v → u ≠ v → ∃ w, G.Adj u w ∧ G.Adj w v := by
    intro u v huv hne
    obtain ⟨p, hp⟩ := hG.exists_walk_length_eq_dist u v
    have h1 : Even p.length := (C.even_length_iff_congr p).2 (by rw [huv])
    have h2 := hdist u v
    rw [← hp] at h2
    match p, h1, h2 with
    | .nil, _, _ => exact absurd rfl hne
    | .cons _ .nil, h, _ => simp at h
    | .cons a (.cons b .nil), _, _ => exact ⟨_, a, b⟩
    | .cons _ (.cons _ (.cons _ .nil)), h, _ => simp [Nat.even_add_one] at h
    | .cons _ (.cons _ (.cons _ (.cons _ _))), _, h => simp at h; omega
  set N : ℝ := (Fintype.card V : ℝ) with hN
  set R := √N with hR
  set L := log N with hL
  have hR0 : 0 < R := by linarith
  have hL0 : 0 < L := by linarith
  have hNR : N = R ^ 2 := (sq_sqrt (Nat.cast_nonneg _)).symm
  have hN0 : 0 < N := by rw [hNR]; positivity
  set E := √(exp 1) with hE
  have hE0 : 0 < E := sqrt_pos.2 (exp_pos _)
  have hE2 : E ^ 2 = exp 1 := sq_sqrt (exp_pos _).le
  have hE1 : 1 ≤ E := by
    rw [hE]; exact one_le_sqrt.2 (by linarith [add_one_le_exp (1 : ℝ)])
  set T := ⌈L ^ 2⌉₊ with hT
  have hT1 : L ^ 2 ≤ T := Nat.le_ceil _
  have hT2 : (T : ℝ) ≤ 2 * L ^ 2 := by
    have := Nat.ceil_lt_add_one (sq_nonneg L)
    nlinarith
  have hT0 : (0 : ℝ) < T := lt_of_lt_of_le (by positivity) hT1
  set s := ⌈R / E⌉₊ with hs
  have hs1 : R / E ≤ s := Nat.le_ceil _
  have hs2 : (s : ℝ) < R / E + 1 := Nat.ceil_lt_add_one (by positivity)
  have hs3 : (s : ℝ) ≤ 2 * R := by
    have : R / E ≤ R := div_le_self hR0.le hE1
    linarith
  have hs0 : (0 : ℝ) < s := lt_of_lt_of_le (by positivity) hs1
  set s₀ := ⌈R / L⌉₊ with hs₀
  have hs₀1 : R / L ≤ s₀ := Nat.le_ceil _
  have hs₀2 : (s₀ : ℝ) < R / L + 1 := Nat.ceil_lt_add_one (by positivity)
  set m := ⌊R / E * exp (2 / L)⌋₊ with hm
  have hm1 : R / E * exp (2 / L) < m + 1 := Nat.lt_floor_add_one _
  have hm2 : (m : ℝ) ≤ R / E * exp (2 / L) := Nat.floor_le (by positivity)
  set D := 2 * R * L ^ 2 with hD
  set κ := R / (T : ℝ) ^ 2 with hκ
  set θ := 2 * (T : ℝ) ^ 3 * D ^ 2 / (κ * N) with hθ
  have hD0 : 0 < D := by positivity
  have hκ0 : 0 < κ := by positivity
  refine copsWin_finite hG C hcol hcom (T := T) (s₀ := s₀) (s := s) (m := m) (D := D) (κ := κ)
    (θ := θ) (M := R / E) (by exact_mod_cast hT0) hD0 hκ0 (by positivity) ?_ ?_ ?_ ?_ ?_
  · refine le_of_eq ?_
    rw [← hN, hθ]; field_simp
  · rw [← hN]
    have h1 : 2 * L ≤ s₀ * (D / N) := by
      calc 2 * L = R / L * (D / N) := by rw [hD, hNR]; field_simp
        _ ≤ _ := by gcongr
    calc N * exp (-(s₀ * (D / N))) ≤ N * exp (-(2 * L)) := by gcongr
      _ = exp L * exp (-(2 * L)) := by rw [hL, exp_log hN0]
      _ = exp (-L) := by rw [← exp_add]; congr 1; ring
      _ < 1 := exp_lt_one_iff.2 (by linarith)
  · intro d
    rw [← hN]
    have h1 := add_one_le_exp ((s : ℝ) / N * d - 1)
    have h2 : (s : ℝ) / N * d ≤ exp (s / N * d) / E ^ 2 := by
      rw [hE2, ← exp_sub]; linarith
    have h3 : 1 / (R * E) ≤ s / N := by
      calc 1 / (R * E) = R / E / N := by rw [hNR]; field_simp
        _ ≤ _ := by gcongr
    have h4 : 1 / (R * E) * d ≤ exp (s / N * d) / E ^ 2 :=
      (mul_le_mul_of_nonneg_right h3 (Nat.cast_nonneg d)).trans h2
    rw [exp_neg, ← div_eq_mul_inv, div_le_iff₀ (exp_pos _)]
    calc (d : ℝ) = R * E * (1 / (R * E) * d) := by field_simp
      _ ≤ R * E * (exp (s / N * d) / E ^ 2) := by gcongr
      _ = _ := by field_simp
  · rw [← hN]
    have h1 : s * (T ^ 2 * κ / N) ≤ 2 := by
      calc s * (T ^ 2 * κ / N) = s / R := by rw [hκ, hNR]; field_simp
        _ ≤ 2 := by rw [div_le_iff₀ hR0]; exact hs3
    have h2 : s * (θ * (T * D / N)) ≤ 1 := by
      calc s * (θ * (T * D / N)) = s * (16 * T ^ 6 * L ^ 6 / R ^ 2) := by
            rw [hθ, hκ, hD, hNR]; field_simp; ring
        _ ≤ 2 * R * (16 * (2 * L ^ 2) ^ 6 * L ^ 6 / R ^ 2) := by gcongr
        _ = 2048 * L ^ 18 / R := by field_simp; ring
        _ ≤ 1 := by rw [div_le_one hR0]; exact hLR
    have h3 : 3 + L < 2 / L * T := by
      calc 3 + L < 2 * L := by linarith
        _ = 2 / L * L ^ 2 := by field_simp
        _ ≤ _ := by gcongr
    calc _ ≤ exp 3 * (N * (R / E) ^ T) := by gcongr; linarith
      _ = exp (3 + L) * (R / E) ^ T := by rw [exp_add, hL, exp_log hN0]; ring
      _ < exp (2 / L * T) * (R / E) ^ T := by gcongr
      _ = (R / E * exp (2 / L)) ^ T := by
          rw [mul_pow, ← exp_natCast_mul, mul_comm (T : ℝ)]; ring
      _ ≤ _ := by gcongr
  · have h1 : exp (2 / L) ≤ 1 + 4 / L := by
      have hx : |2 / L| ≤ 1 := by
        rw [abs_of_pos (by positivity), div_le_one hL0]; linarith
      have := (abs_le.1 (abs_exp_sub_one_le hx)).2
      rw [abs_of_pos (by positivity)] at this
      have e : 2 * (2 / L) = 4 / L := by ring
      linarith
    have h2 : R / E * exp (2 / L) ≤ R / E + R * (4 / L) := by
      calc _ ≤ R / E * (1 + 4 / L) := by gcongr
        _ = R / E + R / E * (4 / L) := by ring
        _ ≤ _ := by gcongr; exact div_le_self hR0.le hE1
    have h3 : R / L + R * (4 / L) ≤ η / 2 * R := by
      have : 5 / L ≤ η / 2 := by
        rw [div_le_iff₀ hη] at hLη
        rw [div_le_iff₀ hL0]; linarith
      calc R / L + R * (4 / L) = 5 / L * R := by ring
        _ ≤ _ := by gcongr
    have h4 : 3 ≤ η / 2 * R := by
      rw [div_le_iff₀ hη] at hRη; linarith
    have h5 : (2 / E + η) * R = 2 * (R / E) + η / 2 * R + η / 2 * R := by ring
    have : ((s₀ + s + m + 1 : ℕ) : ℝ) ≤ k := by push_cast; linarith
    exact_mod_cast this

end Cops

import Trans.Step

/-!
# The first step (Lemma 2.2 of the paper)
-/

open Finset
open scoped Classical

namespace Cops

variable {V : Type*} {G : SimpleGraph V}

/-- **The first step.** A cop who is within `r` of the place of the robber at time `W` catches it with
chance about `m^{-1/2}`, if the robber has at most `m` possible places. -/
theorem first_step [Fintype V] (hG : G.Connected) {C : (ℕ → V) → Prop} {r W v M : ℕ} {m : ℝ}
    (hC : ∀ R, C R → ∀ t, Step G (R t) (R (t + 1))) (hW : W = v + M) (hv : M + r ≤ v) (hM : 0 < M)
    (hm : ∀ u, ∃ S : Finset V, (#S : ℝ) ≤ m ∧ ∀ R, C R → R 0 = u → ∀ t ≤ W, R t ∈ S) :
    Good G W r C (Real.exp (-(((M + 1) * Real.log m + r * Real.log (Fintype.card V)) /
      (2 * M : ℕ)))) := by
  intro x Ω _ X hX hx
  rcases isEmpty_or_nonempty Ω with hΩ | hΩ
  · exact ⟨⟨fun _ _ => x, fun _ _ _ _ => rfl, fun _ _ => .inl rfl⟩, fun _ => rfl, by simp⟩
  have hwalk : ∀ ω s n, G.dist (X ω s) (X ω (s + n)) ≤ n := fun ω s n =>
    dist_walk hG (hC _ (hX ω)) s n
  set N : ℝ := (Fintype.card Ω : ℝ) with hN
  have hN0 : 0 < N := by rw [hN]; exact_mod_cast Fintype.card_pos
  have hV1 : (1 : ℝ) ≤ Fintype.card V := by
    have : 0 < Fintype.card V := Fintype.card_pos_iff.2 ⟨x⟩
    exact_mod_cast this
  have hlV : 0 ≤ Real.log (Fintype.card V) := Real.log_nonneg hV1
  set Z : Ω → ℕ → V := fun ω => tar hG id (fun j => v + j) M 1 x (X ω) with hZ
  have hZ1 : ∀ ω j, j ≤ M → Z ω j = X ω (v + j) := fun ω j hj => by
    rw [hZ]; dsimp only [tar]; rw [ite_eq_left hj]; rfl
  have hZ2 : ∀ ω j, M ≤ j → Z ω j = along hG (X ω W) x (j - M) := fun ω j hj => by
    rcases hj.eq_or_lt with rfl | hj
    · rw [hZ1 _ _ le_rfl, hW]; simp [along_zero]
    · rw [hZ]; dsimp only [tar]; rw [ite_eq_right (by omega), mul_one, hW]; rfl
  have hxW : ∀ ω, G.dist (X ω W) x ≤ r := fun ω => by rw [SimpleGraph.dist_comm]; exact hx ω
  have hZstep : ∀ ω j, G.dist (Z ω (j + 1)) (Z ω j) ≤ 1 := by
    intro ω j
    rw [SimpleGraph.dist_comm]
    by_cases hj : j + 1 ≤ M
    · rw [hZ1 _ _ hj, hZ1 _ _ (by omega)]; exact hwalk ω (v + j) 1
    · rw [hZ2 _ _ (by omega), hZ2 _ _ (by omega)]
      have := dist_walk hG (along_step hG (X ω W) x) (j - M) 1
      rwa [show j - M + 1 = j + 1 - M by omega] at this
  have hZx : ∀ ω b, G.dist x (Z ω b) ≤ v := by
    intro ω b
    by_cases hb : b ≤ M
    · rw [hZ1 _ _ hb]
      have h1 := hG.dist_triangle (u := x) (v := X ω W) (w := X ω (v + b))
      have h3 := hwalk ω (v + b) (M - b)
      rw [show v + b + (M - b) = W by omega, SimpleGraph.dist_comm] at h3
      have h7 := hx ω
      omega
    · rw [hZ2 _ _ (by omega), SimpleGraph.dist_comm]
      have h1 := along_dist hG (X ω W) x (b - M)
      have h2 := hxW ω
      omega
  set A : ℕ → ℕ → ℝ := fun k j => ent X Z (stg v 1 k) j with hA
  have hA0 : ∀ k j, 0 ≤ A k j := fun k j => ent_nonneg _ _ _ _
  have hAanti : ∀ j, Antitone fun k => A k j := fun j k k' hk => ent_anti X Z j (stg_mono hk)
  have hAV : ∀ k j, A k j ≤ N * Real.log (Fintype.card V) := fun k j =>
    ent_le X Z fun ω => ⟨univ, by rw [card_univ], fun _ _ => mem_univ _⟩
  have hhist : ∀ k ω ω', hist k (X ω') = hist k (X ω) → ∀ i < k, X ω' i = X ω i := fun k ω ω' h =>
    hist_eq.1 h
  have hA1 : ∀ j ≤ M, A 0 j ≤ N * Real.log m := by
    intro j hj
    refine ent_le X Z fun ω => ?_
    obtain ⟨S, h1, h2⟩ := hm (X ω 0)
    refine ⟨S, h1, fun ω' h' => ?_⟩
    rw [hZ1 _ _ hj]
    exact h2 _ (hX ω') (hhist _ _ _ h' 0 (by simp [stg])) _ (by omega)
  have hA2 : ∀ j, M + r ≤ j → A 0 j ≤ 0 := by
    intro j hj
    have := ent_le X Z (k := stg v 1 0) (t := j) (m := 1) fun ω => ⟨{x}, by simp, fun ω' _ => by
      rw [mem_singleton, hZ2 _ _ (by omega)]
      exact along_end hG ((hxW ω').trans (by omega))⟩
    rw [Real.log_one, mul_zero] at this
    exact this
  have hA3 : ∀ j ≤ M, A (j + 1) j ≤ 0 := by
    intro j hj
    have := ent_le X Z (k := stg v 1 (j + 1)) (t := j) (m := 1) fun ω => ⟨{Z ω j}, by simp,
      fun ω' h' => by
        rw [mem_singleton, hZ1 _ _ hj, hZ1 _ _ hj]
        exact hhist _ _ _ h' _ (by rw [stg_succ]; omega)⟩
    rw [Real.log_one, mul_zero] at this
    exact this
  set κ : ℕ → ℕ := fun b => (b + 1) / 2 with hκ
  have hκe : ∀ b, κ b = (b + 1) / 2 := fun _ => rfl
  have hcount := count_gen (a := A) hA0 hAanti (M := M) (J := 2 * M) κ (fun j => j) (by omega)
    (fun b => by rw [hκe]; omega) (fun b hb => by rw [hκe]; omega)
    (fun j k h => by rw [hκe] at h; omega) (fun j k h => by rw [hκe] at h; omega)
  set TOT := (M + 1) * Real.log m + r * Real.log (Fintype.card V) with hTOT
  have hsum : ∑ b ∈ range (2 * M), costB A κ b ≤ N * TOT := by
    refine hcount.trans ?_
    have s2 : ∑ j ∈ range (M + 1), A (j + 1) j ≤ 0 :=
      sum_nonpos fun j hj => hA3 j (by rw [mem_range] at hj; omega)
    have s1 : ∑ j ∈ range (2 * M), A 0 j ≤
        ∑ _j ∈ range (M + 1), N * Real.log m + r * (N * Real.log (Fintype.card V)) := by
      rw [show 2 * M = (M + 1) + (M - 1) by omega, sum_range_add]
      refine add_le_add (sum_le_sum fun j hj => hA1 j (by rw [mem_range] at hj; omega)) ?_
      calc ∑ i ∈ range (M - 1), A 0 (M + 1 + i) ≤
          ∑ i ∈ range (M - 1), if i < r then N * Real.log (Fintype.card V) else 0 := by
            refine sum_le_sum fun i _ => ?_
            split_ifs with h1
            · exact hAV _ _
            · exact hA2 _ (by omega)
        _ = #((range (M - 1)).filter fun i => i < r) * (N * Real.log (Fintype.card V)) := by
            rw [← sum_filter, sum_const, nsmul_eq_mul]
        _ ≤ _ := by
            refine mul_le_mul_of_nonneg_right ?_ (mul_nonneg hN0.le hlV)
            have : #((range (M - 1)).filter fun i => i < r) ≤ #(range r) := card_le_card fun i hi => by
              simp only [mem_filter, mem_range] at hi ⊢; exact hi.2
            rw [card_range] at this; exact_mod_cast this
    rw [sum_const, card_range, nsmul_eq_mul] at s1
    push_cast at s1
    rw [hTOT]; linarith
  obtain ⟨b, hb, hbc⟩ : ∃ b ∈ range (2 * M), costB A κ b ≤ N * (TOT / (2 * M : ℕ)) := by
    refine exists_le_of_sum_le ⟨0, by rw [mem_range]; omega⟩ (hsum.trans (le_of_eq ?_))
    rw [sum_const, card_range, nsmul_eq_mul]
    have : ((2 * M : ℕ) : ℝ) ≠ 0 := by positivity
    field_simp
  rw [mem_range] at hb
  set n := κ b with hn
  have hn' : n = (b + 1) / 2 := rfl
  set j := b - n with hj
  have hjM : j ≤ M := by omega
  have hs1 := stg_pos v 1 n
  obtain ⟨μ, h0, h1, _, h4, h5, h6⟩ := windowZ X Z (tau v 1 b) 1 (stg v 1 n - 1)
  rw [show 1 + (stg v 1 n - 1) = stg v 1 n by omega] at h4 h5 h6
  have hv0 : 0 < v := by omega
  have hτ : tau v 1 b (stg v 1 n) = j :=
    tau_eq one_pos b le_rfl (by
      rw [stg_succ]
      cases hnn : n with
      | zero => simp [stg]; omega
      | succ n => rw [stg_succ]; omega)
  rw [hτ, stage_cost X Z one_pos] at h5
  rw [hτ] at h4
  have hμ : ∑ ω, -Real.log (μ ω (Z ω j)) ≤ N * (TOT / (2 * M : ℕ)) := by
    refine le_trans ?_ hbc
    have e : costB A κ b = ∑ k ∈ range n, (ent X Z (stg v 1 k) (b - k) -
        ent X Z (stg v 1 (k + 1)) (b - k)) + ent X Z (stg v 1 n) j := rfl
    rw [e]
    have e2 : ∑ ω, (Real.log (μ ω (Z ω j)) + Real.log (cH X (stg v 1 n) ω) -
        Real.log (cK X Z (stg v 1 n) j ω)) =
        ∑ ω, Real.log (μ ω (Z ω j)) + ent X Z (stg v 1 n) j := by
      rw [ent, ← sum_add_distrib]; exact sum_congr rfl fun ω _ => by ring
    rw [e2] at h5
    rw [sum_neg_distrib]; linarith
  have hJen := jensen_exp _ h4 hμ
  obtain ⟨g, hg⟩ := h6 fun ω y => if y = Z ω j then 1 else 0
  have hg' : ∑ ω, μ ω (Z ω j) ≤ #(univ.filter fun ω => g.y (stg v 1 n) (X ω) = Z ω j) := by
    refine le_trans (le_of_eq ?_) (hg.trans (le_of_eq ?_))
    · exact sum_congr rfl fun ω _ => by simp
    · simp
  obtain ⟨P, hP1, hP2⟩ := chase hG hv0 one_pos x (fun ω => hZx ω b) hZstep g n
  refine ⟨P, hP1, ?_⟩
  calc _ = N * Real.exp (-(TOT / (2 * M : ℕ))) := by ring
    _ ≤ _ := hJen.trans hg'
    _ ≤ _ := by
      refine Nat.cast_le.2 (card_le_card fun ω hω => ?_)
      have h9 := (mem_filter.1 hω).2
      refine mem_filter.2 ⟨mem_univ _, v + n, by omega, ?_⟩
      rw [hP2 _ _ (by omega), h9, hZ1 _ _ hjM]
      rcases (show n = j ∨ n = j + 1 by omega) with h | h
      · rw [h]; exact .inl rfl
      · rw [h]; exact hC _ (hX ω) _

end Cops

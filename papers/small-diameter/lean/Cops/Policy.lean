import Cops.Kernel
import Cops.Game

/-!
# One attempt of one cop

The cop guesses where the robber will be at a target time and lets the target time move by at most
one at each turn. `window` bounds the average logarithm of its chance by a sum of `gam`.
-/

open Finset
open scoped Classical

namespace Cops

variable {Ω V : Type*} [Fintype Ω]

/-- The first `k` positions of `r`. -/
noncomputable def hist (k : ℕ) (r : ℕ → V) : ℕ → Option V := fun i => if i < k then some (r i) else none

lemma hist_eq {k : ℕ} {r r' : ℕ → V} : hist k r = hist k r' ↔ ∀ i < k, r i = r' i := by
  constructor
  · intro h i hi
    have := congrFun h i
    simpa [hist, hi] using this
  · intro h
    funext i
    unfold hist
    split_ifs with hi
    · rw [h i hi]
    · rfl

lemma hist_succ {k : ℕ} {r r' : ℕ → V} :
    hist (k + 1) r = hist (k + 1) r' ↔ hist k r = hist k r' ∧ r k = r' k := by
  simp only [hist_eq, Nat.lt_succ_iff_lt_or_eq]
  constructor
  · exact fun h => ⟨fun i hi => h i (.inl hi), h k (.inr rfl)⟩
  · rintro ⟨h1, h2⟩ i (hi | rfl)
    exacts [h1 i hi, h2]

lemma cs_eq_of_iff {α β : Type*} {u : Ω → α} {v : Ω → β} (h : ∀ ω ω', u ω' = u ω ↔ v ω' = v ω) (ω : Ω) :
    cs u ω = cs v ω := by
  unfold cs cell; simp_rw [h]

variable (X : Ω → ℕ → V)

/-- What the move at time `k` tells about the position at time `t`, in counting form. -/
noncomputable def gam (k t : ℕ) : ℝ := info (fun ω => hist k (X ω)) (fun ω => X ω k) (fun ω => X ω t)

lemma gam_nonneg (k t : ℕ) : 0 ≤ gam X k t := info_nonneg _ _ _

/-- The number of walks that agree with `ω` before time `k`. -/
noncomputable def cH (k : ℕ) (ω : Ω) : ℝ := cs (fun ω => hist k (X ω)) ω

/-- The number of walks that agree with `ω` before time `k` and at time `t`. -/
noncomputable def cJ (k t : ℕ) (ω : Ω) : ℝ := cs (fun ω => (hist k (X ω), X ω t)) ω

lemma gam_eq (k t : ℕ) : gam X k t =
    ∑ ω, (Real.log (cJ X (k + 1) t ω) + Real.log (cH X k ω) - Real.log (cH X (k + 1) ω)
      - Real.log (cJ X k t ω)) := by
  unfold gam info
  refine sum_congr rfl fun ω _ => ?_
  have h1 : cs (fun ω => (hist k (X ω), X ω k, X ω t)) ω = cJ X (k + 1) t ω :=
    cs_eq_of_iff (fun ω ω' => by simp only [Prod.mk.injEq, hist_succ]; tauto) ω
  have h2 : cs (fun ω => (hist k (X ω), X ω k)) ω = cH X (k + 1) ω :=
    cs_eq_of_iff (fun ω ω' => by simp only [Prod.mk.injEq, hist_succ]) ω
  rw [h1, h2]; rfl

/-- The moves tell at most `log |V|` in all about one position. -/
lemma sum_gam_le [Nonempty Ω] [Fintype V] (K t : ℕ) :
    ∑ k ∈ range K, gam X k t ≤ Fintype.card Ω * Real.log (Fintype.card V) := by
  have h : ∑ k ∈ range K, gam X k t = ∑ ω, ((Real.log (cJ X K t ω) - Real.log (cH X K ω)) -
      (Real.log (cJ X 0 t ω) - Real.log (cH X 0 ω))) := by
    simp_rw [gam_eq]
    rw [sum_comm]
    refine sum_congr rfl fun ω _ => ?_
    rw [← sum_range_sub (fun k => Real.log (cJ X k t ω) - Real.log (cH X k ω))]
    exact sum_congr rfl fun k _ => by ring
  rw [h]
  refine le_trans (sum_le_sum fun ω _ => ?_) (entropy_le fun ω => X ω t)
  have h1 : cJ X 0 t ω = cs (fun ω => X ω t) ω :=
    cs_eq_of_iff (fun ω ω' => by simp [Prod.mk.injEq, hist_eq]) ω
  have h2 : cH X 0 ω = Fintype.card Ω := by simp [cH, cs, cell, hist_eq]
  have h3 : Real.log (cJ X K t ω) ≤ Real.log (cH X K ω) := by
    refine Real.log_le_log (cs_pos _ _) ?_
    unfold cJ cH cs
    exact_mod_cast card_le_card fun ω' h => mem_cell.2 (congrArg Prod.fst (mem_cell.1 h))
  rw [h1, h2]; linarith

/-- A single cop's guesses between times `k₀` and `k`. -/
structure Guess (τ : ℕ → ℕ) (k₀ : ℕ) where
  y : ℕ → (ℕ → V) → V
  adapted : ∀ i, k₀ ≤ i → ∀ r r', (∀ s < i, r s = r' s) → y i r = y i r'
  jump : ∀ i, k₀ ≤ i → ∀ r, y (i + 1) r = y i r ∨
    ∃ ω, y i r = X ω (τ i) ∧ y (i + 1) r = X ω (τ (i + 1))

theorem window [Fintype V] [Nonempty Ω] (τ : ℕ → ℕ) (k₀ j : ℕ) :
    ∃ μ : Ω → V → ℝ, (∀ ω y, 0 ≤ μ ω y) ∧ (∀ ω, ∑ y, μ ω y ≤ 1) ∧
      (∀ ω ω', hist (k₀ + j) (X ω) = hist (k₀ + j) (X ω') → μ ω = μ ω') ∧
      (∀ ω, 0 < μ ω (X ω (τ (k₀ + j)))) ∧
      (-∑ i ∈ range j, gam X (k₀ + i) (τ (k₀ + i)) ≤
        ∑ ω, (Real.log (μ ω (X ω (τ (k₀ + j)))) + Real.log (cH X (k₀ + j) ω)
          - Real.log (cJ X (k₀ + j) (τ (k₀ + j)) ω))) ∧
      ∀ f : Ω → V → ℝ, ∃ g : Guess X τ k₀,
        ∑ ω, ∑ y, μ ω y * f ω y ≤ ∑ ω, f ω (g.y (k₀ + j) (X ω)) := by
  obtain ⟨ω₀⟩ := ‹Nonempty Ω›
  have hpos : ∀ (P : Ω → ℕ → Option V) (Y Y' : Ω → V) (μ : Ω → V → ℝ), (∀ ω, 0 < μ ω (Y ω)) →
      ∀ ω, 0 < ∑ ω' ∈ cell (fun ω => (P ω, Y' ω)) ω, μ ω' (Y ω') / cs (fun ω => (P ω, Y ω)) ω' :=
    fun P Y Y' μ h ω => sum_pos (fun ω' _ => div_pos (h _) (cs_pos _ _)) ⟨ω, mem_cell.2 rfl⟩
  induction j with
  | zero =>
    set P := fun ω => hist k₀ (X ω) with hP
    set v₀ := X ω₀ 0
    set Y : Ω → V := fun _ => v₀ with hY
    set Y' : Ω → V := fun ω => X ω (τ k₀) with hY'
    set μ : Ω → V → ℝ := fun _ y => if y = v₀ then 1 else 0 with hμ
    have h0 : ∀ ω y, 0 ≤ μ ω y := fun _ _ => by rw [hμ]; dsimp only; split_ifs <;> norm_num
    have h3 : ∀ ω ω', P ω = P ω' → μ ω = μ ω' := fun _ _ _ => rfl
    have h4 : ∀ ω, 0 < μ ω (Y ω) := fun ω => by simp [hμ, hY]
    have hle := le_push P Y Y' h0 h3
    refine ⟨push P Y Y' μ, push_nonneg _ _ _ h0, fun ω => ?_, fun ω ω' h => push_inv _ _ _ h3 h,
      fun ω => (hpos P Y Y' μ h4 ω).trans_le (hle ω), ?_, fun f => ?_⟩
    · rw [push_sum]; simp [hμ]
    · rw [range_zero, sum_empty, neg_zero]
      refine sum_nonneg fun ω _ => ?_
      have e1 : ∑ ω' ∈ cell (fun ω => (P ω, Y' ω)) ω, μ ω' (Y ω') / cs (fun ω => (P ω, Y ω)) ω' =
          cJ X k₀ (τ k₀) ω / cH X k₀ ω := by
        have : ∀ ω' ∈ cell (fun ω => (P ω, Y' ω)) ω,
            μ ω' (Y ω') / cs (fun ω => (P ω, Y ω)) ω' = (cH X k₀ ω)⁻¹ := by
          intro ω' h
          have h' : P ω' = P ω := congrArg Prod.fst (mem_cell.1 h)
          have e : cs (fun ω => (P ω, Y ω)) ω' = cH X k₀ ω' :=
            cs_eq_of_iff (fun _ _ => by simp [hY, hP]) _
          rw [e, show cH X k₀ ω' = cH X k₀ ω from cs_congr h']
          simp [hμ, hY]
        rw [sum_congr rfl this, sum_const, nsmul_eq_mul, div_eq_mul_inv]; rfl
      have h5 := hle ω
      rw [e1] at h5
      have p1 : 0 < cJ X k₀ (τ k₀) ω := cs_pos _ _
      have p2 : 0 < cH X k₀ ω := cs_pos _ _
      have := Real.log_le_log (div_pos p1 p2) h5
      rw [Real.log_div p1.ne' p2.ne'] at this
      change 0 ≤ Real.log (push P Y Y' μ ω (Y' ω)) + Real.log (cH X k₀ ω) -
        Real.log (cJ X k₀ (τ k₀) ω)
      linarith
    · obtain ⟨g, _, h2⟩ := exists_choice P Y Y' f
      refine ⟨⟨fun _ r => g (hist k₀ r) v₀, fun i hi r r' h => ?_, fun i _ r => .inl rfl⟩, ?_⟩
      · rw [hist_eq.2 fun s hs => h s (by omega)]
      · have h6 := h2 (fun _ => v₀) (fun _ _ _ => rfl)
        refine le_trans (le_of_eq ?_) h6
        refine sum_congr rfl fun ω _ => ?_
        have := sum_push P Y Y' μ f ω
        refine this.trans ?_
        simp [hμ]
  | succ j ih =>
    obtain ⟨μ, h0, h1, h3, h4, h5, h6⟩ := ih
    set k := k₀ + j with hk
    have hk' : k₀ + (j + 1) = k + 1 := by omega
    rw [hk']
    set P := fun ω => hist (k + 1) (X ω) with hP
    set Y : Ω → V := fun ω => X ω (τ k) with hY
    set Y' : Ω → V := fun ω => X ω (τ (k + 1)) with hY'
    have h3' : ∀ ω ω', P ω = P ω' → μ ω = μ ω' := fun ω ω' h => h3 _ _ (hist_succ.1 h).1
    have hle := le_push P Y Y' h0 h3'
    refine ⟨push P Y Y' μ, push_nonneg _ _ _ h0, fun ω => ?_, fun ω ω' h => push_inv _ _ _ h3' h,
      fun ω => (hpos P Y Y' μ h4 ω).trans_le (hle ω), ?_, fun f => ?_⟩
    · rw [push_sum]; exact h1 ω
    · have s1 := step_log (fun ω => (P ω, Y' ω)) (fun ω => (P ω, Y ω)) (fun ω => μ ω (Y ω)) h4
      have s2 : ∑ ω, Real.log (∑ ω' ∈ cell (fun ω => (P ω, Y' ω)) ω,
          μ ω' (Y ω') / cs (fun ω => (P ω, Y ω)) ω') ≤ ∑ ω, Real.log (push P Y Y' μ ω (Y' ω)) :=
        sum_le_sum fun ω _ => Real.log_le_log (hpos P Y Y' μ h4 ω) (hle ω)
      have s3 := s1.trans s2
      have hg := gam_eq X k (τ k)
      rw [sum_range_succ, ← hk]
      have e1 : ∑ ω, (Real.log (μ ω (Y ω)) - Real.log (cs (fun ω => (P ω, Y ω)) ω) +
          Real.log (cs (fun ω => (P ω, Y' ω)) ω)) = ∑ ω, (Real.log (μ ω (X ω (τ k))) -
          Real.log (cJ X (k + 1) (τ k) ω) + Real.log (cJ X (k + 1) (τ (k + 1)) ω)) := rfl
      have e2 : ∑ ω, Real.log (push P Y Y' μ ω (Y' ω)) =
          ∑ ω, Real.log (push P Y Y' μ ω (X ω (τ (k + 1)))) := rfl
      rw [e1, e2] at s3
      simp only [sum_add_distrib, sum_sub_distrib] at s3 hg h5 ⊢
      linarith
    · obtain ⟨g, hg1, hg2⟩ := exists_choice P Y Y' f
      obtain ⟨G, hG⟩ := h6 (ker P Y Y' f)
      refine ⟨⟨fun i r => if i ≤ k then G.y i r else g (hist (k + 1) r) (G.y k r), ?_, ?_⟩, ?_⟩
      · intro i hi r r' h
        split_ifs with hik
        · exact G.adapted i hi r r' h
        · rw [hist_eq.2 fun s hs => h s (by omega), G.adapted k (by omega) r r' fun s hs => h s (by omega)]
      · intro i hi r
        by_cases hik : i + 1 ≤ k
        · rw [ite_eq_left hik, ite_eq_left (by omega)]
          exact G.jump i hi r
        · rw [ite_eq_right hik]
          by_cases hik' : i ≤ k
          · obtain rfl : i = k := by omega
            rw [ite_eq_left le_rfl]
            rcases hg1 (hist (k + 1) r) (G.y k r) with h | ⟨ω, ha, hb⟩
            · exact .inl h
            · exact .inr ⟨ω, ha.symm, hb.symm⟩
          · rw [ite_eq_right hik']; exact .inl rfl
      · have h7 := hg2 (fun ω => G.y k (X ω)) fun ω ω' h =>
          G.adapted k (by omega) _ _ (hist_eq.1 (hist_succ.1 h).1)
        calc _ = ∑ ω, ∑ y, μ ω y * ker P Y Y' f ω y :=
              sum_congr rfl fun ω _ => sum_push P Y Y' μ f ω
          _ ≤ _ := hG.trans (h7.trans (le_of_eq (sum_congr rfl fun ω _ => by simp [hP])))

end Cops

import Trans.Ahead
import Cops.Policy

/-!
# The guessing chain with separate targets

As in `Cops.Policy`, but the cop guesses the values of any functions `Z j` of the walk, and not
only positions of the robber.
-/

open Finset
open scoped Classical

namespace Cops

variable {Ω V : Type*} [Fintype Ω] (X Z : Ω → ℕ → V)

/-- What the move at time `k` tells about `Z t`, in counting form. -/
noncomputable def gamZ (k t : ℕ) : ℝ := info (fun ω => hist k (X ω)) (fun ω => X ω k) (fun ω => Z ω t)

/-- The number of walks that agree with `ω` before time `k` and in `Z t`. -/
noncomputable def cK (k t : ℕ) (ω : Ω) : ℝ := cs (fun ω => (hist k (X ω), Z ω t)) ω

lemma gamZ_eq (k t : ℕ) : gamZ X Z k t =
    ∑ ω, (Real.log (cK X Z (k + 1) t ω) + Real.log (cH X k ω) - Real.log (cH X (k + 1) ω)
      - Real.log (cK X Z k t ω)) := by
  unfold gamZ info
  refine sum_congr rfl fun ω _ => ?_
  have h1 : cs (fun ω => (hist k (X ω), X ω k, Z ω t)) ω = cK X Z (k + 1) t ω :=
    cs_eq_of_iff (fun ω ω' => by simp only [Prod.mk.injEq, hist_succ]; tauto) ω
  have h2 : cs (fun ω => (hist k (X ω), X ω k)) ω = cH X (k + 1) ω :=
    cs_eq_of_iff (fun ω ω' => by simp only [Prod.mk.injEq, hist_succ]) ω
  rw [h1, h2]; rfl

/-- What is not known about `Z t` at time `k`: the conditional entropy times the number of walks. -/
noncomputable def ent (k t : ℕ) : ℝ := ∑ ω, (Real.log (cH X k ω) - Real.log (cK X Z k t ω))

lemma gamZ_ent (k t : ℕ) : gamZ X Z k t = ent X Z k t - ent X Z (k + 1) t := by
  rw [gamZ_eq, ent, ent, ← sum_sub_distrib]; exact sum_congr rfl fun ω _ => by ring

lemma ent_anti (t : ℕ) : Antitone fun k => ent X Z k t :=
  antitone_nat_of_succ_le fun k => by
    have := info_nonneg (fun ω => hist k (X ω)) (fun ω => X ω k) (fun ω => Z ω t)
    have h := gamZ_ent X Z k t
    unfold gamZ at h
    linarith

lemma ent_nonneg (k t : ℕ) : 0 ≤ ent X Z k t := by
  refine sum_nonneg fun ω _ => sub_nonneg.2 (Real.log_le_log (cs_pos _ _) ?_)
  unfold cH cK cs
  exact_mod_cast card_le_card fun ω' h => mem_cell.2 (congrArg Prod.fst (mem_cell.1 h))

/-- If the history leaves at most `m` values for `Z t`, the entropy is at most `log m`. -/
lemma ent_le {k t : ℕ} {m : ℝ}
    (h : ∀ ω, ∃ S : Finset V, (#S : ℝ) ≤ m ∧ ∀ ω', hist k (X ω') = hist k (X ω) → Z ω' t ∈ S) :
    ent X Z k t ≤ Fintype.card Ω * Real.log m := by
  have key : ∀ ω, (cs (fun ω => hist k (X ω)) ω)⁻¹ *
      ∑ ω' ∈ cell (fun ω => hist k (X ω)) ω, (Real.log (cH X k ω') - Real.log (cK X Z k t ω')) ≤
        Real.log m := by
    intro ω
    obtain ⟨S, hS, hm⟩ := h ω
    set C := cell (fun ω => hist k (X ω)) ω with hC
    have hCm : ∀ ω' ∈ C, hist k (X ω') = hist k (X ω) := fun ω' h => by simpa [hC, cell] using h
    have hne : C.Nonempty := ⟨ω, mem_cell.2 rfl⟩
    have hp : ∀ ω' ∈ C, 0 < cH X k ω' / cK X Z k t ω' := fun _ _ => div_pos (cs_pos _ _) (cs_pos _ _)
    have hj := jensen_log C (fun ω' => cH X k ω' / cK X Z k t ω') hp hne
    have hc : (0 : ℝ) < #C := by exact_mod_cast hne.card_pos
    have e1 : ∀ ω' ∈ C, Real.log (cH X k ω' / cK X Z k t ω') =
        Real.log (cH X k ω') - Real.log (cK X Z k t ω') := fun _ _ =>
      Real.log_div (cs_pos _ _).ne' (cs_pos _ _).ne'
    rw [sum_congr rfl e1] at hj
    refine hj.trans (Real.log_le_log (mul_pos (inv_pos.2 hc) (sum_pos hp hne)) ?_)
    rw [inv_mul_le_iff₀ hc]
    have e2 : ∀ ω' ∈ C, cH X k ω' / cK X Z k t ω' = #C * (cK X Z k t ω')⁻¹ := by
      intro ω' hω'
      have : cH X k ω' = #C := by
        unfold cH cs
        have h1 : (fun ω => hist k (X ω)) ω' = (fun ω => hist k (X ω)) ω := hCm ω' hω'
        rw [cell_congr (u := fun ω => hist k (X ω)) h1]
      rw [this, div_eq_mul_inv]
    rw [sum_congr rfl e2, ← mul_sum]
    refine mul_le_mul_of_nonneg_left (le_trans ?_ hS) hc.le
    rw [← sum_fiberwise_of_maps_to (s := C) (t := S) (g := fun ω' => Z ω' t)
      fun ω' hω' => hm ω' (hCm ω' hω')]
    calc _ ≤ ∑ _v ∈ S, (1 : ℝ) := by
          refine sum_le_sum fun v _ => ?_
          by_cases hv : ∃ ω₀ ∈ C, Z ω₀ t = v
          · obtain ⟨ω₀, h0, rfl⟩ := hv
            have hcell : (C.filter fun ω' => Z ω' t = Z ω₀ t) =
                cell (fun ω => (hist k (X ω), Z ω t)) ω₀ := by
              ext ω'
              have := mem_cell.1 h0
              simp only [hC, mem_filter, mem_cell, Prod.mk.injEq]
              rw [this]
            rw [hcell]
            have : ∀ ω' ∈ cell (fun ω => (hist k (X ω), Z ω t)) ω₀,
                (cK X Z k t ω')⁻¹ = (cK X Z k t ω₀)⁻¹ := fun ω' h' => by
              unfold cK; rw [cs_congr (mem_cell.1 h')]
            rw [sum_congr rfl this, sum_const, nsmul_eq_mul]
            change cK X Z k t ω₀ * _ ≤ 1
            exact (mul_inv_cancel₀ (cs_pos _ _).ne').le
          · push Not at hv
            rw [filter_false_of_mem hv]; simp
      _ = _ := by simp
  unfold ent
  rw [← sum_cell_inv (fun ω => hist k (X ω))]
  exact (sum_le_sum fun ω _ => key ω).trans (by rw [sum_const, nsmul_eq_mul, card_univ])

/-- A single cop's guesses between times `k₀` and `k`. -/
structure GuessZ (τ : ℕ → ℕ) (k₀ : ℕ) where
  y : ℕ → (ℕ → V) → V
  adapted : ∀ i, k₀ ≤ i → ∀ r r', (∀ s < i, r s = r' s) → y i r = y i r'
  init : ∀ r, ∃ ω, y k₀ r = Z ω (τ k₀)
  jump : ∀ i, k₀ ≤ i → ∀ r, y (i + 1) r = y i r ∨
    ∃ ω, y i r = Z ω (τ i) ∧ y (i + 1) r = Z ω (τ (i + 1))

theorem windowZ [Fintype V] [Nonempty Ω] (τ : ℕ → ℕ) (k₀ j : ℕ) :
    ∃ μ : Ω → V → ℝ, (∀ ω y, 0 ≤ μ ω y) ∧ (∀ ω, ∑ y, μ ω y ≤ 1) ∧
      (∀ ω ω', hist (k₀ + j) (X ω) = hist (k₀ + j) (X ω') → μ ω = μ ω') ∧
      (∀ ω, 0 < μ ω (Z ω (τ (k₀ + j)))) ∧
      (-∑ i ∈ range j, gamZ X Z (k₀ + i) (τ (k₀ + i)) ≤
        ∑ ω, (Real.log (μ ω (Z ω (τ (k₀ + j)))) + Real.log (cH X (k₀ + j) ω)
          - Real.log (cK X Z (k₀ + j) (τ (k₀ + j)) ω))) ∧
      ∀ f : Ω → V → ℝ, ∃ g : GuessZ Z τ k₀,
        ∑ ω, ∑ y, μ ω y * f ω y ≤ ∑ ω, f ω (g.y (k₀ + j) (X ω)) := by
  obtain ⟨ω₀⟩ := ‹Nonempty Ω›
  have hpos : ∀ (P : Ω → ℕ → Option V) (Y Y' : Ω → V) (μ : Ω → V → ℝ), (∀ ω, 0 < μ ω (Y ω)) →
      ∀ ω, 0 < ∑ ω' ∈ cell (fun ω => (P ω, Y' ω)) ω, μ ω' (Y ω') / cs (fun ω => (P ω, Y ω)) ω' :=
    fun P Y Y' μ h ω => sum_pos (fun ω' _ => div_pos (h _) (cs_pos _ _)) ⟨ω, mem_cell.2 rfl⟩
  induction j with
  | zero =>
    set P := fun ω => hist k₀ (X ω) with hP
    set v₀ := Z ω₀ (τ k₀)
    set Y : Ω → V := fun _ => v₀ with hY
    set Y' : Ω → V := fun ω => Z ω (τ k₀) with hY'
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
          cK X Z k₀ (τ k₀) ω / cH X k₀ ω := by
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
      have p1 : 0 < cK X Z k₀ (τ k₀) ω := cs_pos _ _
      have p2 : 0 < cH X k₀ ω := cs_pos _ _
      have := Real.log_le_log (div_pos p1 p2) h5
      rw [Real.log_div p1.ne' p2.ne'] at this
      change 0 ≤ Real.log (push P Y Y' μ ω (Y' ω)) + Real.log (cH X k₀ ω) -
        Real.log (cK X Z k₀ (τ k₀) ω)
      linarith
    · obtain ⟨g, h1, h2⟩ := exists_choice P Y Y' f
      refine ⟨⟨fun _ r => g (hist k₀ r) v₀, fun i hi r r' h => ?_, fun r => ?_, fun i _ r => .inl rfl⟩, ?_⟩
      · rw [hist_eq.2 fun s hs => h s (by omega)]
      · rcases h1 (hist k₀ r) v₀ with h | ⟨ω, _, h⟩
        exacts [⟨ω₀, h⟩, ⟨ω, h.symm⟩]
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
    set Y : Ω → V := fun ω => Z ω (τ k) with hY
    set Y' : Ω → V := fun ω => Z ω (τ (k + 1)) with hY'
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
      have hg := gamZ_eq X Z k (τ k)
      rw [sum_range_succ, ← hk]
      have e1 : ∑ ω, (Real.log (μ ω (Y ω)) - Real.log (cs (fun ω => (P ω, Y ω)) ω) +
          Real.log (cs (fun ω => (P ω, Y' ω)) ω)) = ∑ ω, (Real.log (μ ω (Z ω (τ k))) -
          Real.log (cK X Z (k + 1) (τ k) ω) + Real.log (cK X Z (k + 1) (τ (k + 1)) ω)) := rfl
      have e2 : ∑ ω, Real.log (push P Y Y' μ ω (Y' ω)) =
          ∑ ω, Real.log (push P Y Y' μ ω (Z ω (τ (k + 1)))) := rfl
      rw [e1, e2] at s3
      simp only [sum_add_distrib, sum_sub_distrib] at s3 hg h5 ⊢
      linarith
    · obtain ⟨g, hg1, hg2⟩ := exists_choice P Y Y' f
      obtain ⟨G, hG⟩ := h6 (ker P Y Y' f)
      refine ⟨⟨fun i r => if i ≤ k then G.y i r else g (hist (k + 1) r) (G.y k r), ?_, fun r => ?_, ?_⟩, ?_⟩
      · intro i hi r r' h
        split_ifs with hik
        · exact G.adapted i hi r r' h
        · rw [hist_eq.2 fun s hs => h s (by omega), G.adapted k (by omega) r r' fun s hs => h s (by omega)]
      · rw [ite_eq_left (by omega)]; exact G.init r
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

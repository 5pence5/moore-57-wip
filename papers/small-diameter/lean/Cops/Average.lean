import Cops.Attempt

/-!
# Choosing the lag

`lagSum j` adds the information about a position that the move `j` turns earlier gives. All lags
together carry at most `log |V|` for each time. So for some lag the average cost is about half that.
-/

open Finset
open scoped Classical

namespace Cops

variable {Ω V : Type*} [Fintype Ω]

noncomputable def lagSum (X : Ω → ℕ → V) (K j : ℕ) : ℝ := ∑ k ∈ range K, gam X k (k + j)

noncomputable def lagTot (X : Ω → ℕ → V) (K m : ℕ) : ℝ := ∑ j ∈ range m, lagSum X K j

noncomputable def alt (X : Ω → ℕ → V) (K L : ℕ) : ℝ := ∑ x ∈ range (L / 2 + 1), lagSum X K (L - 2 * x)

lemma lagSum_nonneg (X : Ω → ℕ → V) (K j : ℕ) : 0 ≤ lagSum X K j :=
  sum_nonneg fun _ _ => gam_nonneg _ _ _

lemma alt_add (X : Ω → ℕ → V) (K L : ℕ) : alt X K L + alt X K (L + 1) = lagTot X K (L + 2) := by
  have h2 : ∀ L, alt X K (L + 2) = lagSum X K (L + 2) + alt X K L := by
    intro L
    unfold alt
    rw [show (L + 2) / 2 + 1 = (L / 2 + 1) + 1 by omega, sum_range_succ', add_comm]
    congr 1
    exact sum_congr rfl fun x _ => by congr 1; omega
  induction L with
  | zero => simp [alt, lagTot, sum_range_succ]
  | succ L ih =>
    rw [h2, lagTot, sum_range_succ, ← lagTot, ← ih]; ring

lemma lagTot_le [Nonempty Ω] [Fintype V] (X : Ω → ℕ → V) (K m : ℕ) :
    lagTot X K m ≤ (K + m) * (Fintype.card Ω * Real.log (Fintype.card V)) := by
  calc lagTot X K m = ∑ k ∈ range K, ∑ j ∈ range m, gam X k (k + j) := by
        unfold lagTot lagSum; exact sum_comm
    _ ≤ ∑ k ∈ range K, ∑ t ∈ range (K + m), gam X k t := by
        refine sum_le_sum fun k hk => ?_
        rw [mem_range] at hk
        rw [← sum_image (s := range m) (g := fun j => k + j) (f := fun t => gam X k t)
          (fun a _ b _ h => by simpa using h)]
        refine sum_le_sum_of_subset_of_nonneg (fun t ht => ?_) fun _ _ _ => gam_nonneg _ _ _
        obtain ⟨j, hj, rfl⟩ := mem_image.1 ht
        rw [mem_range] at hj ⊢; omega
    _ = ∑ t ∈ range (K + m), ∑ k ∈ range K, gam X k t := sum_comm
    _ ≤ ∑ t ∈ range (K + m), (Fintype.card Ω * Real.log (Fintype.card V) : ℝ) :=
        sum_le_sum fun t _ => sum_gam_le X K t
    _ = _ := by rw [sum_const, card_range, nsmul_eq_mul]; push_cast; ring

/-- The cost over `N` consecutive starting times. -/
lemma sum_cost_le (X : Ω → ℕ → V) (D L N K : ℕ) (hK : N + D + L / 2 ≤ K) :
    ∑ k₀ ∈ range N, cost X D L k₀ ≤ lagTot X K (L + D + 1) - lagTot X K (L + 1) + alt X K L := by
  have hone : ∀ i j, i + N ≤ K → ∑ k₀ ∈ range N, gam X (k₀ + i) (k₀ + i + j) ≤ lagSum X K j := by
    intro i j h
    rw [← sum_image (s := range N) (g := fun k => k + i) (f := fun k => gam X k (k + j))
      (fun a _ b _ h => by simpa using h)]
    refine sum_le_sum_of_subset_of_nonneg (fun t ht => ?_) fun _ _ _ => gam_nonneg _ _ _
    obtain ⟨j, hj, rfl⟩ := mem_image.1 ht
    rw [mem_range] at hj ⊢; omega
  unfold cost
  rw [sum_comm, add_assoc D, sum_range_add]
  refine add_le_add ?_ ?_
  · have e : lagTot X K (L + D + 1) - lagTot X K (L + 1) =
        ∑ i ∈ range D, lagSum X K (L + D - i) := by
      unfold lagTot
      rw [show L + D + 1 = L + 1 + D by omega, sum_range_add, add_sub_cancel_left,
        ← sum_range_reflect]
      refine sum_congr rfl fun i hi => ?_
      rw [mem_range] at hi
      congr 1; omega
    rw [e]
    refine sum_le_sum fun i hi => ?_
    rw [mem_range] at hi
    refine le_trans (le_of_eq (sum_congr rfl fun k₀ _ => ?_)) (hone i (L + D - i) (by omega))
    congr 1; unfold tgt; omega
  · unfold alt
    refine sum_le_sum fun x hx => ?_
    rw [mem_range] at hx
    refine le_trans (le_of_eq (sum_congr rfl fun k₀ _ => ?_)) (hone (D + x) (L - 2 * x) (by omega))
    congr 1; unfold tgt; omega

/-- Some lag costs at most half of `log |V|` and one more, on average. -/
theorem exists_lag [Nonempty Ω] [Fintype V] (X : Ω → ℕ → V) (D I N : ℕ)
    (hI : Real.log (Fintype.card V) + 2 ≤ 2 ^ I)
    (hN : (4 * (I + 1) * (D + 1) : ℕ) * Real.log (Fintype.card V) ≤ N) :
    ∃ L ≤ I * (D + 1) + 1, ∑ k₀ ∈ range N, cost X D L k₀ ≤
      N * Fintype.card Ω * (Real.log (Fintype.card V) / 2 + 1) := by
  set ℓ := Real.log (Fintype.card V) with hℓ
  have hℓ0 : 0 ≤ ℓ := Real.log_natCast_nonneg _
  set K := N + D + I * (D + 1) + 1 with hK
  set U : ℝ := N * Fintype.card Ω with hU
  have hU0 : 0 ≤ U := by positivity
  have hF : ∀ m ≤ (I + 1) * (D + 1) + 1, lagTot X K m ≤ U * (ℓ + 1) := by
    intro m hm
    refine (lagTot_le X K m).trans ?_
    have h1 : ((K : ℝ) + m) * ℓ ≤ N * (ℓ + 1) := by
      have h2 : ((K : ℝ) + m) ≤ N + (4 * (I + 1) * (D + 1) : ℕ) := by
        have : K + m ≤ N + 4 * (I + 1) * (D + 1) := by nlinarith
        exact_mod_cast this
      nlinarith [mul_le_mul_of_nonneg_right h2 hℓ0]
    calc _ = (((K : ℝ) + m) * ℓ) * Fintype.card Ω := by ring
      _ ≤ (N * (ℓ + 1)) * Fintype.card Ω := mul_le_mul_of_nonneg_right h1 (by positivity)
      _ = _ := by rw [hU]; ring
  by_contra hcon
  push Not at hcon
  have hU1 : 0 < U := by
    rcases hU0.lt_or_eq with h | h
    · exact h
    · exfalso
      have hN0 : (N : ℝ) = 0 := by
        have : (Fintype.card Ω : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
        rcases mul_eq_zero.1 h.symm with h | h
        · exact h
        · exact absurd h this
      have := hcon 0 (by omega)
      have h0 : N = 0 := by exact_mod_cast hN0
      rw [← h, h0] at this
      simp at this
  set F : ℕ → ℝ := fun i => lagTot X K (i * (D + 1) + 1) with hFdef
  have hstep : ∀ i < I, U * (ℓ + 2) < 2 * F (i + 1) - F i := by
    intro i hi
    have hle : i * (D + 1) + (D + 1) ≤ I * (D + 1) := by nlinarith
    have a := hcon (i * (D + 1)) (by omega)
    have b := hcon (i * (D + 1) + 1) (by omega)
    have a' := sum_cost_le X D (i * (D + 1)) N K (by omega)
    have b' := sum_cost_le X D (i * (D + 1) + 1) N K (by omega)
    have c := alt_add X K (i * (D + 1))
    have mono : lagTot X K (i * (D + 1) + D + 1) ≤ F (i + 1) := by
      refine sum_le_sum_of_subset_of_nonneg (range_mono ?_) fun _ _ _ => lagSum_nonneg _ _ _
      have : (i + 1) * (D + 1) = i * (D + 1) + (D + 1) := by ring
      omega
    have e : lagTot X K (i * (D + 1) + 1 + D + 1) = F (i + 1) := by
      rw [hFdef]; dsimp only; congr 1; ring
    rw [e] at b'
    have e2 : i * (D + 1) + 1 + 1 = i * (D + 1) + 2 := rfl
    rw [e2] at b'
    change _ ≤ _ - F i + _ at a'
    have e3 : U * (ℓ + 2) = N * Fintype.card Ω * (ℓ / 2 + 1) + N * Fintype.card Ω * (ℓ / 2 + 1) := by
      rw [hU]; ring
    rw [e3]
    linarith
  have hhalf : ∀ i ≤ I, 2 ^ i * (U * (ℓ + 2) - F i) ≤ U * (ℓ + 2) := by
    intro i
    induction i with
    | zero =>
      intro _
      have : 0 ≤ F 0 := sum_nonneg fun _ _ => lagSum_nonneg _ _ _
      simp only [pow_zero, one_mul]; linarith
    | succ i ih =>
      intro hi
      have := ih (by omega)
      have h2 := hstep i (by omega)
      have hp : (0 : ℝ) < 2 ^ i := by positivity
      rw [pow_succ]
      nlinarith
  have h1 := hhalf I le_rfl
  have h2 : U ≤ U * (ℓ + 2) - F I := by
    have := hF (I * (D + 1) + 1) (by nlinarith)
    change F I ≤ _ at this
    linarith
  have hlt : 0 < I := by
    rcases Nat.eq_zero_or_pos I with h | h
    · subst h; simp at hI; linarith
    · exact h
  -- strict form of the last halving
  obtain ⟨i, rfl⟩ : ∃ i, I = i + 1 := ⟨I - 1, by omega⟩
  have h3 := hhalf i (by omega)
  have h4 := hstep i (by omega)
  have hp : (0 : ℝ) < 2 ^ i := by positivity
  rw [pow_succ] at hI
  nlinarith

lemma sum_blocks (f : ℕ → ℝ) (B Q : ℕ) :
    ∑ k ∈ range (Q * B), f k = ∑ i ∈ range Q, ∑ c ∈ range B, f (c + i * B) := by
  induction Q with
  | zero => simp
  | succ Q ih =>
    rw [Nat.succ_mul, sum_range_add, sum_range_succ, ih]
    congr 1
    exact sum_congr rfl fun c _ => by rw [add_comm]

/-- The starting times can be taken `B` apart. -/
lemma exists_offset [Nonempty Ω] (X : Ω → ℕ → V) (D L B Q : ℕ) (hB : 0 < B) (x : ℝ)
    (h : ∑ k₀ ∈ range (Q * B), cost X D L k₀ ≤ (Q * B : ℕ) * x) :
    ∃ c < B, ∑ i ∈ range Q, cost X D L (c + i * B) ≤ Q * x := by
  have e : ∑ k₀ ∈ range (Q * B), cost X D L k₀ =
      ∑ c ∈ range B, ∑ i ∈ range Q, cost X D L (c + i * B) := by
    rw [sum_blocks, sum_comm]
  rw [e] at h
  by_contra hcon
  push Not at hcon
  have := sum_lt_sum_of_nonempty (s := range B) ⟨0, mem_range.2 hB⟩ fun c hc => hcon c (mem_range.1 hc)
  rw [sum_const, card_range, nsmul_eq_mul] at this
  push_cast at h
  linarith

end Cops

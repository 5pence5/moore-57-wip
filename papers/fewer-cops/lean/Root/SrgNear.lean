import Root.Srg

/-!
# Strongly regular graphs of degree near `√n`

Adjacent vertices may share many neighbours here, but a cop never goes next to the robber.
-/

open Finset
open scoped Classical

set_option linter.unusedSectionVars false

namespace Root

open Cops Nib

lemma split_le {w : ℝ} (hw : 0 ≤ w) (p q r u : Prop) (hp : p) :
    (if u then w else 0) ≤ (if p ∧ (¬ q ∧ ¬ r) ∧ u then w else 0)
      + ((if q then w else 0) + if r ∧ u then w else 0) := by
  by_cases hq : q <;> by_cases hr : r <;> by_cases hu : u <;> simp [hp, hq, hr, hu, hw]

theorem near {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1 / 2) (L : ℕ) : ∃ κ₀ > (0 : ℝ),
    ∀ (V : Type*) [Fintype V] (G : SimpleGraph V) (k a b : ℕ) (s t M : ℝ), Par G k a b →
      (∀ u v, ∃ w, Step G u w ∧ Step G w v) →
      (Fintype.card V : ℝ) = s ^ 2 → 2 ≤ s → 1 ≤ ε * s → 1 ≤ t → s ≤ k → k ≤ 4 * s →
      b ≤ L → 1 ≤ M → (a : ℝ) ≤ M → (b : ℝ) ≤ M →
      s ^ 2 * Real.exp (-(ε ^ 2 / (M / s))) + s ^ 2 * Real.exp (2 * 8 - t) < 1 →
      t * (M / s) ≤ κ₀ →
      ∀ m : ℕ, s + 3 + ((12 * ε + 6 * (t * (M / s))) * (4 * s)) ≤ m → CopsWin G m := by
  obtain ⟨κ₀, hκ₀, hturn⟩ := turn hε hε1 L
  refine ⟨κ₀, hκ₀, ?_⟩
  intro V _ G k a b s t M h hcom hn hs hεs ht hsk hks hbL hM1 haM hbM hexp hκ m hm
  have hs0 : 0 < s := by linarith
  have hk0 : (0 : ℝ) < k := by linarith
  have hM0 : 0 < M := by linarith
  have hn0 : (0 : ℝ) < Fintype.card V := by rw [hn]; positivity
  have : Nonempty V := Fintype.card_pos_iff.1 (Nat.cast_pos.1 hn0)
  set n : ℝ := ((Fintype.card V : ℕ) : ℝ) with hnd
  have hco : ∀ u v, u ≠ v → (#(co G u v) : ℝ) ≤ M := by
    intro u v huv
    by_cases h1 : G.Adj u v
    · rw [h.adj u v h1]; exact haM
    · rw [h.non u v huv h1]; exact hbM
  have hkM : ∀ x : ℝ, 0 ≤ x → x ≤ M → x * (1 / k) ≤ M / s := by
    intro x hx0 hx
    rw [mul_one_div]; gcongr
  let W : V → V → ℝ := fun p q => if G.Adj p q then 1 / (k : ℝ) else 0
  have hW0 : ∀ p q, 0 ≤ W p q := by
    intro p q; simp only [W]; split_ifs <;> positivity
  have hW1 : ∀ p, ∑ q, W p q = 1 := by
    intro p; simp only [W]
    rw [← sum_filter, sum_const, nsmul_eq_mul]
    have := h.deg p
    rw [nb] at this
    rw [this]; field_simp
  have hWle : ∀ p q, W p q = (1 / (k : ℝ)) * if G.Adj p q then 1 else 0 := by
    intro p q; simp only [W]; split_ifs <;> simp
  -- common neighbours as sums
  have hWco : ∀ p u, ∑ q, (if G.Adj q u then W p q else 0) = #(co G p u) * (1 / (k : ℝ)) := by
    intro p u
    rw [← nsmul_eq_mul, ← sum_const, co, sum_filter]
    refine sum_congr rfl fun q _ => ?_
    by_cases h3 : G.Adj p q <;> by_cases h4 : G.Adj q u <;> simp [h3, h4, W]
  set K := ⌈s⌉₊ with hKd
  have hKs : s ≤ K := Nat.le_ceil s
  have hKs1 : (K : ℝ) ≤ s + 1 := (Nat.ceil_lt_add_one hs0.le).le
  have hK0 : 0 < K := Nat.ceil_pos.2 hs0
  let X : V → V → ℝ := fun u p => if p ≠ u then #(co G p u) * (1 / (k : ℝ)) else 0
  have hX0 : ∀ u p, 0 ≤ X u p := by
    intro u p; simp only [X]; split_ifs <;> positivity
  have hXc : ∀ u p, X u p ≤ M / s := by
    intro u p; simp only [X]; split_ifs with h1
    · exact hkM _ (Nat.cast_nonneg _) (hco p u h1)
    · positivity
  have hμ : ∀ u ∈ (univ : Finset V), 1 - ε ≤ K * ∑ p, 1 / n * X u p := by
    intro u _
    have h1 : ∑ p, #(co G p u) = k * k := by
      have h2 := sum_comm (s := (univ : Finset V)) (t := (univ : Finset V))
        (f := fun p q => if G.Adj p q ∧ G.Adj q u then 1 else 0)
      simp only [co, card_filter]
      rw [h2]
      have h3 : ∀ q, ∑ p, (if G.Adj p q ∧ G.Adj q u then 1 else 0) = if G.Adj u q then k else 0 := by
        intro q
        by_cases h4 : G.Adj q u
        · rw [ite_eq_left h4.symm, ← h.deg q, nb, card_filter]
          refine sum_congr rfl fun p _ => ?_
          simp [h4, G.adj_comm]
        · rw [ite_eq_right (fun h5 => h4 h5.symm)]; simp [h4]
      rw [sum_congr rfl fun q _ => h3 q, ← sum_filter, sum_const, smul_eq_mul]
      have := h.deg u
      rw [nb] at this; rw [this]
    have h2 : #(co G u u) = k := by
      rw [← h.deg u, co, nb]; congr 1; ext w; simp [G.adj_comm]
    have h3 : ∑ p, X u p = ((k : ℝ) * k - k) * (1 / k) := by
      have h4 : ∀ p, X u p = #(co G p u) * (1 / (k : ℝ)) - if p = u then (k : ℝ) * (1 / k) else 0 := by
        intro p; simp only [X]
        by_cases h5 : p = u
        · rw [h5, h2]; simp
        · simp [h5]
      rw [sum_congr rfl fun p _ => h4 p, sum_sub_distrib, ← sum_mul, sum_ite_eq' univ u]
      have h5 : ∑ p, (#(co G p u) : ℝ) = k * k := by exact_mod_cast h1
      rw [h5, ite_eq_left (mem_univ u)]; ring
    rw [← mul_sum, h3, hn]
    have h4 : (1 - ε) * s ≤ (k : ℝ) - 1 := by nlinarith
    have h5 : ((k : ℝ) * k - k) * (1 / k) = k - 1 := by field_simp
    rw [h5]
    have h6 : 0 ≤ (k : ℝ) - 1 := by linarith
    calc 1 - ε = s * (1 / s ^ 2 * ((1 - ε) * s)) := by field_simp
      _ ≤ K * (1 / s ^ 2 * (k - 1)) := by
        have : 0 ≤ 1 - ε := by linarith
        gcongr
  have hB : ∀ q, K * (∑ p, 1 / n * if G.Adj p q then 1 else 0) ≤ 8 := by
    intro q
    have h1 : ∑ p, (if G.Adj p q then (1 : ℝ) else 0) = k := by
      rw [← h.deg q, nb, card_filter]; push_cast
      exact sum_congr rfl fun p _ => by simp [G.adj_comm]
    rw [← mul_sum, h1, hn]
    calc (K : ℝ) * (1 / s ^ 2 * k) ≤ (2 * s) * (1 / s ^ 2 * (4 * s)) := by gcongr; linarith
      _ = 8 := by field_simp; norm_num
  obtain ⟨P, hP1, hP2⟩ := places (fun _ : V => 1 / n) (fun _ => by positivity)
    (by rw [sum_const, card_univ, nsmul_eq_mul, ← hnd]; field_simp) K hK0 univ X (M / s) ε 8 t
    (by positivity) hε (by linarith) hX0 hXc hμ (fun q p => G.Adj p q) hB (by rw [← hnd, hn]; exact hexp)
  have hKm : K ≤ m := by
    have h2 : 0 ≤ (12 * ε + 6 * (t * (M / s))) * (4 * s) := by positivity
    have : (K : ℝ) ≤ m := by linarith
    exact_mod_cast this
  have : Nonempty (Fin K) := ⟨⟨0, hK0⟩⟩
  refine copsWin_of_index (ι := Fin K ⊕ Fin (m - K)) (by simp; omega)
    (Sum.elim P fun _ => Classical.arbitrary V) fun r => ?_
  set κ := t * (M / s) with hκd
  have hκ0 : 0 ≤ κ := by positivity
  have hcount : ∀ q, ∑ i, W (P i) q ≤ t * (1 / k) := by
    intro q
    simp only [W]
    rw [← sum_filter, sum_const, nsmul_eq_mul]
    gcongr; exact hP2 q
  have hcol : ∀ u v, u ≠ v →
      ∑ i, ∑ q, (if G.Adj q u ∧ G.Adj q v then W (P i) q else 0) ≤ κ := by
    intro u v huv
    rw [sum_comm]
    calc _ = ∑ q ∈ co G u v, ∑ i, W (P i) q := by
          rw [co, sum_filter]
          refine sum_congr rfl fun q _ => ?_
          by_cases h3 : G.Adj u q <;> by_cases h4 : G.Adj q v <;> simp [h3, h4, G.adj_comm q u]
      _ ≤ ∑ q ∈ co G u v, t * (1 / k) := sum_le_sum fun q _ => hcount q
      _ = t * (#(co G u v) * (1 / k)) := by rw [sum_const, nsmul_eq_mul]; ring
      _ ≤ κ := by rw [hκd]; gcongr; exact hkM _ (Nat.cast_nonneg _) (hco u v huv)
  obtain ⟨f, hf1, hf2⟩ := hturn V G K P (fun i q => W (P i) q) (nb G r)
    (fun q => q ≠ r ∧ ¬ G.Adj q r) (3 * ε + 2 * κ) κ hκ (by positivity) hκ0
    (fun i q => hW0 _ _) (fun i => hW1 _)
    (fun i q h => by by_contra h2; exact h (by simp [W, h2]))
    (fun q hq => by
      refine (le_of_eq ?_).trans ((h.non q r hq.1 hq.2).le.trans hbL)
      congr 1; ext u
      rw [mem_filter, mem_nb, mem_co, G.adj_comm r u]; tauto)
    (fun u hu => by
      have hru : r ≠ u := (mem_nb.1 hu).ne
      have h2 : ∀ i, X u (P i) - W (P i) r
          - ∑ q, (if G.Adj q r ∧ G.Adj q u then W (P i) q else 0) ≤
          ∑ q, if P i ≠ u ∧ (q ≠ r ∧ ¬ G.Adj q r) ∧ G.Adj q u then W (P i) q else 0 := by
        intro i
        have h8 : 0 ≤ ∑ q, (if G.Adj q r ∧ G.Adj q u then W (P i) q else 0) :=
          sum_nonneg fun q _ => by split_ifs <;> [exact hW0 _ _; rfl]
        by_cases h1 : P i = u
        · simp only [X, h1, ne_eq, not_true_eq_false, ite_false, false_and, sum_const_zero]
          rw [h1] at h8
          linarith [hW0 u r]
        · simp only [X]
          rw [ite_eq_left h1, ← hWco, sub_sub, sub_le_iff_le_add]
          have h3 : W (P i) r = ∑ q, if q = r then W (P i) q else 0 := by simp
          rw [h3, ← sum_add_distrib, ← sum_add_distrib]
          refine sum_le_sum fun q _ => ?_
          exact (split_le (hW0 (P i) q) (P i ≠ u) (q = r) (G.Adj q r) (G.Adj q u) h1).trans
            (le_of_eq (by congr!))
      refine le_trans ?_ ((sum_le_sum fun i _ => h2 i).trans (le_of_eq (by congr!)))
      rw [sum_sub_distrib, sum_sub_distrib]
      have h3 : ∑ i, W (P i) r ≤ κ := by
        refine (hcount r).trans ?_
        rw [hκd]; gcongr
      have h4 := hcol r u hru
      have := hP1 u (mem_univ _)
      linarith)
    (fun i u _ h1 => by
      rw [hWco]
      refine (hkM _ (Nat.cast_nonneg _) (hco _ _ h1)).trans ?_
      rw [hκd]; exact le_mul_of_one_le_left (by positivity) ht)
    (fun u _ v _ huv => hcol u v huv)
  refine finish hcom P _ r f hf1 ?_
  have h1 : #((nb G r).filter fun u => ∀ i, ¬ Step G (f i) u)
      ≤ #((nb G r).filter fun u => ∀ i, ¬ G.Adj (f i) u) := by
    refine card_le_card fun u hu => ?_
    rw [mem_filter] at hu ⊢
    exact ⟨hu.1, fun i h2 => hu.2 i (Or.inr h2)⟩
  have h2 : (#((nb G r).filter fun u => ∀ i, ¬ Step G (f i) u) : ℝ)
      ≤ #((nb G r).filter fun u => ∀ i, ¬ G.Adj (f i) u) := by exact_mod_cast h1
  rw [h.deg] at hf2
  have h3 : (6 * ε + 2 * (3 * ε + 2 * κ + κ)) * (k : ℝ) ≤ (12 * ε + 6 * κ) * (4 * s) := by
    have h5 : 6 * ε + 2 * (3 * ε + 2 * κ + κ) = 12 * ε + 6 * κ := by ring
    rw [h5]; gcongr
  rw [Nat.cast_sub hKm]
  linarith

end Root

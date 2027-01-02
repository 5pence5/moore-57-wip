import Root.RegTurn

/-!
# Regular graphs of degree at most `4√n`: the choice of the places
-/

open Finset
open scoped Classical

set_option linter.unusedSectionVars false

namespace Root

open Cops Nib

section count

variable {V : Type*} [Fintype V] {G : SimpleGraph V} {k : ℕ}

lemma sum_mv (p u : V) :
    ∑ q, (if G.Adj q u then mv G k p q else 0) = #(co G p u) * (1 / (k : ℝ)) := by
  rw [← nsmul_eq_mul, ← sum_const, co, sum_filter]
  refine sum_congr rfl fun q _ => ?_
  by_cases h3 : G.Adj p q <;> by_cases h4 : G.Adj q u <;> simp [h3, h4, mv]

lemma co_self (u : V) : co G u u = nb G u := by
  ext w; rw [mem_co, mem_nb, G.adj_comm w u]; tauto

lemma sum_co (hdeg : ∀ v, #(nb G v) = k) (u : V) : ∑ p, #(co G p u) = k * k := by
  have h2 := sum_comm (s := (univ : Finset V)) (t := (univ : Finset V))
    (f := fun p q => if G.Adj p q ∧ G.Adj q u then 1 else 0)
  simp only [co, card_filter]
  rw [h2]
  have h3 : ∀ q, ∑ p, (if G.Adj p q ∧ G.Adj q u then 1 else 0) = if G.Adj u q then k else 0 := by
    intro q
    by_cases h4 : G.Adj q u
    · rw [ite_eq_left h4.symm, ← hdeg q, nb, card_filter]
      refine sum_congr rfl fun p _ => ?_
      simp [h4, G.adj_comm]
    · rw [ite_eq_right (fun h5 => h4 h5.symm)]; simp [h4]
  rw [sum_congr rfl fun q _ => h3 q, ← sum_filter, sum_const, smul_eq_mul]
  have := hdeg u
  rw [nb] at this; rw [this]

/-- The mean mass at `u`, without cops that stand on `u`. -/
lemma sum_mass (hdeg : ∀ v, #(nb G v) = k) (hk : 0 < k) (u : V) :
    ∑ p, (if p ≠ u then #(co G p u) * (1 / (k : ℝ)) else 0) = k - 1 := by
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
  have h4 : ∀ p, (if p ≠ u then #(co G p u) * (1 / (k : ℝ)) else 0)
      = #(co G p u) * (1 / (k : ℝ)) - if p = u then (k : ℝ) * (1 / k) else 0 := by
    intro p
    by_cases h5 : p = u
    · rw [h5, co_self, hdeg]; simp
    · simp [h5]
  rw [sum_congr rfl fun p _ => h4 p, sum_sub_distrib, ← sum_mul, sum_ite_eq' univ u]
  have h5 : ∑ p, (#(co G p u) : ℝ) = k * k := by exact_mod_cast sum_co hdeg u
  rw [h5, ite_eq_left (mem_univ u)]; field_simp

lemma sum_adj (hdeg : ∀ v, #(nb G v) = k) (q : V) :
    ∑ p, (if G.Adj p q then (1 : ℝ) else 0) = k := by
  rw [← hdeg q, nb, card_filter]; push_cast
  exact sum_congr rfl fun p _ => by simp [G.adj_comm]

/-- Few vertices are heavy. -/
lemma few_heavy (hdeg : ∀ v, #(nb G v) = k) {L : ℕ} (hL : 0 < L) (r : V) :
    (#(univ.filter fun q => ¬ Light G L r q) : ℝ) ≤ k * k / L + 1 := by
  have hL0 : (0 : ℝ) < L := by exact_mod_cast hL
  have h1 : (univ.filter fun q => ¬ Light G L r q) ⊆
      insert r (univ.filter fun q => L ≤ #(co G q r)) := by
    intro q hq
    by_cases h2 : q = r
    · rw [h2]; exact mem_insert_self _ _
    · refine mem_insert_of_mem (mem_filter.2 ⟨mem_univ _, ?_⟩)
      have h3 := (mem_filter.1 hq).2
      by_contra h4
      exact h3 ⟨h2, by omega⟩
  have h2 := (card_le_card h1).trans (card_insert_le _ _)
  have h3 : L * #(univ.filter fun q => L ≤ #(co G q r)) ≤ k * k := by
    rw [← sum_co hdeg r, mul_comm, ← smul_eq_mul, ← sum_const]
    refine (sum_le_sum fun q hq => (mem_filter.1 hq).2).trans ?_
    exact sum_le_univ_sum_of_nonneg fun q => Nat.zero_le _
  have h4 : (#(univ.filter fun q => L ≤ #(co G q r)) : ℝ) ≤ k * k / L := by
    rw [le_div_iff₀ hL0, mul_comm]; exact_mod_cast h3
  have h5 : (#(univ.filter fun q => ¬ Light G L r q) : ℝ)
      ≤ #(univ.filter fun q => L ≤ #(co G q r)) + 1 := by exact_mod_cast h2
  linarith

end count

theorem reg_near {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1 / 12) (L : ℕ) (hL : 0 < L) : ∃ κ₀ > (0 : ℝ),
    ∀ (V : Type*) [Fintype V] (G : SimpleGraph V) (k : ℕ) (s t M : ℝ),
      (∀ u v, ∃ w, Step G u w ∧ Step G w v) → (∀ v, #(nb G v) = k) →
      (Fintype.card V : ℝ) = s ^ 2 → 2 ≤ s → 1 ≤ ε * s → 1 ≤ t → s ≤ k → k ≤ 4 * s → 1 ≤ M →
      (∀ u v, u ≠ v → (#(co G u v) : ℝ) ≤ M) →
      s ^ 2 * Real.exp (-(ε ^ 2 / (2 * M / s))) + 2 * (s ^ 2 * Real.exp (8 - t)) < 1 →
      t * (M / s) ≤ κ₀ →
      ∀ m : ℕ, s / 2 + 3 + 24 * ε * s + (1 + ε) * (s * (1 + 24 * ε) / 2 + 2 * (32 * s / L + 2 + t)
        + 4 * s * (t * (M / s))) ≤ m → CopsWin G m := by
  obtain ⟨κ₀, hκ₀, hturn⟩ := reg_turn hε (by linarith) L
  refine ⟨κ₀, hκ₀, ?_⟩
  intro V _ G k s t M hcom hdeg hn hs hεs ht hsk hks hM1 hco hexp hκ m hm
  have hs0 : 0 < s := by linarith
  have hk0 : (0 : ℝ) < k := by linarith
  have hk : 0 < k := Nat.cast_pos.1 hk0
  have hM0 : 0 < M := by linarith
  have hL0 : (0 : ℝ) < L := by exact_mod_cast hL
  have hn0 : (0 : ℝ) < Fintype.card V := by rw [hn]; positivity
  have : Nonempty V := Fintype.card_pos_iff.1 (Nat.cast_pos.1 hn0)
  set n : ℝ := ((Fintype.card V : ℕ) : ℝ) with hnd
  have hkM : ∀ x : ℝ, 0 ≤ x → x ≤ M → x * (1 / k) ≤ M / s := by
    intro x hx0 hx
    rw [mul_one_div]; gcongr
  have hm0 : ∀ p q, 0 ≤ mv G k p q := by intro p q; unfold mv; split_ifs <;> positivity
  set h := ⌈s / 2⌉₊ with hhd
  have hh : s / 2 ≤ h := Nat.le_ceil _
  have hh1 : (h : ℝ) ≤ s / 2 + 1 := (Nat.ceil_lt_add_one (by positivity)).le
  have hh0 : 0 < h := Nat.ceil_pos.2 (by positivity)
  have hhs : (h : ℝ) ≤ s := by linarith
  let X : V → V → ℝ := fun u p =>
    2 * (s / k) * if p ≠ u then #(co G p u) * (1 / (k : ℝ)) else 0
  have hsk1 : s / k ≤ 1 := by rw [div_le_one hk0]; exact hsk
  have hXc : ∀ u p, X u p ≤ 2 * M / s := by
    intro u p
    have h1 : (if p ≠ u then #(co G p u) * (1 / (k : ℝ)) else 0) ≤ M / s := by
      split_ifs with h1
      · exact hkM _ (Nat.cast_nonneg _) (hco p u h1)
      · positivity
    calc X u p ≤ 2 * 1 * (M / s) := by
          simp only [X]
          have : (0 : ℝ) ≤ if p ≠ u then #(co G p u) * (1 / (k : ℝ)) else 0 := by
            split_ifs <;> positivity
          gcongr
      _ = _ := by ring
  have hμ : ∀ u, 1 - ε ≤ h * ∑ p, 1 / n * X u p := by
    intro u
    have h1 : ∑ p, 1 / n * X u p = 1 / n * (2 * (s / k) * (k - 1)) := by
      rw [← mul_sum, ← mul_sum, sum_mass hdeg hk]
    rw [h1, hn]
    have h2 : 0 ≤ (k : ℝ) - 1 := by linarith
    calc 1 - ε ≤ (k - 1) / k := by rw [le_div_iff₀ hk0]; nlinarith
      _ = s / 2 * (1 / s ^ 2 * (2 * (s / k) * (k - 1))) := by field_simp
      _ ≤ _ := by gcongr
  let Z : V ⊕ V → V → ℝ := Sum.elim (fun q p => if G.Adj p q then 1 else 0)
    (fun r p => ∑ q, if Light G L r q then 0 else mv G k p q)
  have hZ0 : ∀ j p, 0 ≤ Z j p := by
    rintro (q | r) p
    · simp only [Z, Sum.elim_inl]; split_ifs <;> norm_num
    · exact sum_nonneg fun q _ => by split_ifs <;> [rfl; exact hm0 _ _]
  have hZ1 : ∀ j p, Z j p ≤ 1 := by
    rintro (q | r) p
    · simp only [Z, Sum.elim_inl]; split_ifs <;> norm_num
    · calc Z (Sum.inr r) p ≤ ∑ q, mv G k p q :=
            sum_le_sum fun q _ => by split_ifs <;> [exact hm0 _ _; rfl]
        _ = 1 := by
            unfold mv
            have := hdeg p
            rw [nb] at this
            rw [← sum_filter, sum_const, nsmul_eq_mul, this]; field_simp
  let B : V ⊕ V → ℝ := Sum.elim (fun _ => 4) (fun _ => 16 * s / L + 1)
  let T : V ⊕ V → ℝ := Sum.elim (fun _ => t) (fun _ => 32 * s / L + 2 + t)
  have hB : ∀ j, h * (∑ p, 1 / n * Z j p) ≤ B j := by
    rintro (q | r)
    · rw [← mul_sum]
      have h1 : ∑ p, Z (Sum.inl q) p = k := sum_adj hdeg q
      rw [h1, hn]
      calc (h : ℝ) * (1 / s ^ 2 * k) ≤ s * (1 / s ^ 2 * (4 * s)) := by gcongr
        _ = 4 := by field_simp
    · rw [← mul_sum]
      have h1 : ∑ p, Z (Sum.inr r) p = #(univ.filter fun q => ¬ Light G L r q) := by
        simp only [Z, Sum.elim_inr]
        rw [sum_comm, card_filter]; push_cast
        refine sum_congr rfl fun q _ => ?_
        by_cases h2 : Light G L r q
        · simp [h2]
        · simp only [h2, ite_false, not_false_eq_true, ite_true]
          have h3 : ∀ p, mv G k p q = (1 / (k : ℝ)) * if G.Adj p q then 1 else 0 := by
            intro p; unfold mv; split_ifs <;> simp
          rw [sum_congr rfl fun p _ => h3 p, ← mul_sum, sum_adj hdeg q]; field_simp
      rw [h1, hn]
      calc (h : ℝ) * (1 / s ^ 2 * #(univ.filter fun q => ¬ Light G L r q))
          ≤ s * (1 / s ^ 2 * (k * k / L + 1)) := by gcongr; exact few_heavy hdeg hL r
        _ ≤ s * (1 / s ^ 2 * ((4 * s) * (4 * s) / L + 1)) := by gcongr
        _ = 16 * s / L + 1 / s := by field_simp; ring
        _ ≤ 16 * s / L + 1 := by
            have : 1 / s ≤ 1 := by rw [div_le_one hs0]; linarith
            linarith
  obtain ⟨P, hP1, hP2⟩ := places' (fun _ : V => 1 / n) (fun _ => by positivity)
    (by rw [sum_const, card_univ, nsmul_eq_mul, ← hnd]; field_simp) h hh0 X (2 * M / s) ε
    (by positivity) hε (by linarith) (fun u p => by
      simp only [X]; split_ifs <;> positivity) hXc hμ Z hZ0 hZ1 B T hB (by
      refine lt_of_le_of_lt ?_ hexp
      rw [Fintype.sum_sum_type]
      simp only [B, T, Sum.elim_inl, Sum.elim_inr, sum_const, card_univ, nsmul_eq_mul]
      rw [← hnd, hn]
      have h1 : (2 : ℝ) * 4 - t = 8 - t := by norm_num
      have h2 : 2 * (16 * s / L + 1) - (32 * s / L + 2 + t) = 0 - t := by ring
      rw [h1, h2]
      have h3 : Real.exp (0 - t) ≤ Real.exp (8 - t) := Real.exp_le_exp.2 (by linarith)
      have h4 : s ^ 2 * Real.exp (0 - t) ≤ s ^ 2 * Real.exp (8 - t) := by gcongr
      linarith)
  have h2m : 2 * h ≤ m := by
    have h1 : 0 ≤ 24 * ε * s + (1 + ε) * (s * (1 + 24 * ε) / 2 + 2 * (32 * s / L + 2 + t)
        + 4 * s * (t * (M / s))) - s / 2 := by
      have h2 : s / 2 ≤ (1 + ε) * (s * (1 + 24 * ε) / 2 + 2 * (32 * s / L + 2 + t)
        + 4 * s * (t * (M / s))) := by
        calc s / 2 = 1 * (s * 1 / 2 + 0 + 0) := by ring
          _ ≤ _ := by gcongr <;> first | positivity | linarith
      have : 0 ≤ 24 * ε * s := by positivity
      linarith
    have : ((2 * h : ℕ) : ℝ) ≤ m := by push_cast; linarith
    exact_mod_cast this
  have : Nonempty (Fin h) := ⟨⟨0, hh0⟩⟩
  set κ := t * (M / s) with hκd
  have hκ0 : 0 ≤ κ := by positivity
  refine copsWin_of_index (ι := (Fin h ⊕ Fin h) ⊕ Fin (m - 2 * h)) (by simp; omega)
    (Sum.elim (Sum.elim P P) fun _ => Classical.arbitrary V) fun r => ?_
  have hcount : ∀ q, ∑ i, mv G k (P i) q ≤ t * (1 / k) := by
    intro q
    have h1 : ∑ i, mv G k (P i) q = (∑ i, Z (Sum.inl q) (P i)) * (1 / k) := by
      rw [sum_mul]
      refine sum_congr rfl fun i _ => ?_
      simp only [Z, Sum.elim_inl]; unfold mv; split_ifs <;> simp
    rw [h1]; gcongr; exact hP2 (Sum.inl q)
  refine hturn V G h (m - 2 * h) k P _ r ((k : ℝ) / s * (1 - 3 * ε)) (32 * s / L + 2 + t) κ hcom
    hdeg hk ?_ (hP2 (Sum.inr r)) ?_ ?_ hκ0 hκ ?_
  · intro u
    have h1 := hP1 u
    simp only [X] at h1
    rw [← mul_sum] at h1
    have h2 : ∑ i, (if P i ≠ u then ∑ q, (if G.Adj q u then mv G k (P i) q else 0) else 0)
        = ∑ i, if P i ≠ u then #(co G (P i) u) * (1 / (k : ℝ)) else 0 :=
      sum_congr rfl fun i _ => by rw [sum_mv]
    rw [h2]
    calc (k : ℝ) / s * (1 - 3 * ε) ≤ k / s * (2 * (s / k)
          * ∑ i, if P i ≠ u then #(co G (P i) u) * (1 / (k : ℝ)) else 0) := by gcongr
      _ = _ := by field_simp
  · intro i u hu
    rw [sum_mv]
    refine (hkM _ (Nat.cast_nonneg _) (hco _ _ hu)).trans ?_
    rw [hκd]; exact le_mul_of_one_le_left (by positivity) ht
  · intro u v huv
    rw [sum_comm]
    calc _ = ∑ q ∈ co G u v, ∑ i, mv G k (P i) q := by
          rw [co, sum_filter]
          refine sum_congr rfl fun q _ => ?_
          by_cases h3 : G.Adj u q <;> by_cases h4 : G.Adj q v <;> simp [h3, h4, G.adj_comm q u]
      _ ≤ ∑ q ∈ co G u v, t * (1 / k) := sum_le_sum fun q _ => hcount q
      _ = t * (#(co G u v) * (1 / k)) := by rw [sum_const, nsmul_eq_mul]; ring
      _ ≤ κ := by rw [hκd]; gcongr; exact hkM _ (Nat.cast_nonneg _) (hco u v huv)
  · have h1 : (k : ℝ) * (Real.exp (1 - k / s * (1 - 3 * ε)) / 2) ≤ s * (1 + 24 * ε) / 2 := by
      have hx : (k : ℝ) / s ≤ 4 := by rw [div_le_iff₀ hs0]; exact hks
      have hx1 : (k : ℝ) / s ≤ Real.exp (k / s - 1) := by
        have := Real.add_one_le_exp ((k : ℝ) / s - 1); linarith
      have h2 : Real.exp (12 * ε) ≤ 1 + 24 * ε := by
        have := exp_le_two (z := 12 * ε) (by positivity) (by linarith); linarith
      have h3 : (k : ℝ) / s * Real.exp (1 - k / s * (1 - 3 * ε)) ≤ 1 + 24 * ε := by
        refine le_trans ?_ h2
        calc _ ≤ Real.exp (k / s - 1) * Real.exp (1 - k / s * (1 - 3 * ε)) := by gcongr
          _ = Real.exp (k / s * (3 * ε)) := by rw [← Real.exp_add]; congr 1; ring
          _ ≤ _ := Real.exp_le_exp.2 (by nlinarith)
      calc _ = s * (k / s * Real.exp (1 - k / s * (1 - 3 * ε))) / 2 := by field_simp
        _ ≤ _ := by gcongr
    have h2 : (k : ℝ) * κ ≤ 4 * s * κ := by gcongr
    have h3 : 6 * ε * (k : ℝ) ≤ 24 * ε * s := by nlinarith
    have h4 := mul_le_mul_of_nonneg_left (add_le_add (add_le_add_left h1
      (2 * (32 * s / L + 2 + t))) h2) (show 0 ≤ 1 + ε by linarith)
    rw [Nat.cast_sub h2m]; push_cast
    linarith

end Root

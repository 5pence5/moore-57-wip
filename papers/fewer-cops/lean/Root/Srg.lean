import Root.Pick

/-!
# Strongly regular graphs: three ways to win

`dense`: adjacent vertices share many neighbours. Few cops win, as a cop that moves next to the
robber then watches many of its options.
`middle`: larger degree. `dominate`: very large degree.
-/

open Finset
open scoped Classical

set_option linter.unusedSectionVars false

namespace Root

open Cops Nib

variable {V : Type*} [Fintype V] {G : SimpleGraph V}

/-- The common neighbours of `u` and `v`. -/
noncomputable def co (G : SimpleGraph V) (u v : V) : Finset V :=
  univ.filter fun w => G.Adj u w ∧ G.Adj w v

lemma mem_co {u v w : V} : w ∈ co G u v ↔ G.Adj u w ∧ G.Adj w v := by simp [co]

lemma co_comm (u v : V) : co G u v = co G v u := by
  ext w; simp only [mem_co, G.adj_comm]; tauto

/-- Strongly regular with degree `k`; adjacent vertices share `a` neighbours, others share `b`. -/
structure Par (G : SimpleGraph V) (k a b : ℕ) : Prop where
  deg : ∀ v, #(nb G v) = k
  adj : ∀ u v, G.Adj u v → #(co G u v) = a
  non : ∀ u v, u ≠ v → ¬ G.Adj u v → #(co G u v) = b
  par : (k : ℝ) * (k - 1 - a) = b * (Fintype.card V - k - 1)

lemma step_comm {u v : V} : Step G u v ↔ Step G v u := by
  simp only [Step, G.adj_comm, eq_comm]

/-- If adjacent vertices share many neighbours, few cops win. -/
theorem dense {k a b : ℕ} (h : Par G k a b) (hk : 0 < k) (hb : 0 < b)
    (hcom : ∀ u v, ∃ w, Step G u w ∧ Step G w v)
    (hn : 2 * ((k : ℝ) + 1) ≤ Fintype.card V) (S : ℕ)
    (hS : (Fintype.card V : ℝ) ^ 2 * (1 - a / (2 * k)) ^ S < 1) : CopsWin G (S + 1) := by
  set n : ℝ := ((Fintype.card V : ℕ) : ℝ) with hnd
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
  have hb0 : (0 : ℝ) < b := by exact_mod_cast hb
  have hn0 : (0 : ℝ) < n := by linarith
  have hV : 0 < Fintype.card V := Nat.cast_pos.1 (hnd ▸ hn0)
  have : Nonempty V := Fintype.card_pos_iff.1 hV
  let W : V → V → V → ℝ := fun r p q =>
    if Step G p r then (if q = p then 1 else 0) else (if q ∈ co G p r then 1 / (b : ℝ) else 0)
  have hW0 : ∀ r p q, 0 ≤ W r p q := by
    intro r p q; simp only [W]; split_ifs <;> positivity
  have hW1 : ∀ r p, ∑ q, W r p q = 1 := by
    intro r p; simp only [W]
    by_cases h1 : Step G p r
    · simp [h1]
    · simp only [h1, ite_false]
      rw [sum_ite_mem, univ_inter, sum_const, nsmul_eq_mul,
        h.non p r (fun h2 => h1 (Or.inl h2)) (fun h2 => h1 (Or.inr h2))]
      field_simp
  have hWm : ∀ r p q, W r p q ≠ 0 → Step G p q := by
    intro r p q h1; simp only [W] at h1
    split_ifs at h1 with h2 h3 h3
    · exact Or.inl h3.symm
    · exact absurd rfl h1
    · exact Or.inr (mem_co.1 h3).1
    · exact absurd rfl h1
  let g : V × V → V → ℝ := fun x p => ∑ q, W x.1 p q * if Step G q x.2 then 0 else 1
  have hg : ∀ x p, g x p = 1 - ∑ q, W x.1 p q * if Step G q x.2 then 1 else 0 := by
    intro x p
    have h0 : ∀ z : ℝ, 1 - z = (∑ q, W x.1 p q) - z := fun z => by rw [hW1]
    rw [h0, ← sum_sub_distrib]
    refine sum_congr rfl fun q _ => ?_
    by_cases h1 : Step G q x.2
    · rw [ite_eq_left h1, ite_eq_left h1]; ring
    · rw [ite_eq_right h1, ite_eq_right h1]; ring
  have hg0 : ∀ x p, 0 ≤ g x p := fun x p =>
    sum_nonneg fun q _ => mul_nonneg (hW0 _ _ _) (by split_ifs <;> norm_num)
  have hmain : ∀ r u, G.Adj r u → ∑ p, 1 / n * g (r, u) p ≤ 1 - a / (2 * k) := by
    intro r u hru
    have h1 : (a : ℝ) * ((k - 1 - a) / b) ≤
        ∑ p, ∑ q, W r p q * if Step G q u then 1 else 0 := by
      rw [sum_comm]
      calc (a : ℝ) * ((k - 1 - a) / b) = ∑ q ∈ co G r u, ((k : ℝ) - 1 - a) / b := by
            rw [sum_const, nsmul_eq_mul, h.adj r u hru]
        _ ≤ ∑ q ∈ co G r u, ∑ p, W r p q * if Step G q u then 1 else 0 := by
            refine sum_le_sum fun q hq => ?_
            obtain ⟨hq1, hq2⟩ := mem_co.1 hq
            have h2 : Step G q u := Or.inr hq2
            simp only [h2, ite_true, mul_one]
            have h3 : (k : ℝ) - 1 - a ≤ #(nb G q \ insert r (co G q r)) := by
              have h4 := le_card_sdiff (insert r (co G q r)) (nb G q)
              have h5 := card_insert_le r (co G q r)
              rw [h.adj q r hq1.symm] at h5
              rw [h.deg] at h4
              have h6 : k ≤ #(nb G q \ insert r (co G q r)) + 1 + a := by omega
              have h7 : (k : ℝ) ≤ #(nb G q \ insert r (co G q r)) + 1 + a := by exact_mod_cast h6
              linarith
            calc ((k : ℝ) - 1 - a) / b ≤ #(nb G q \ insert r (co G q r)) * (1 / b) := by
                  rw [mul_one_div]; gcongr
              _ = ∑ p ∈ nb G q \ insert r (co G q r), 1 / (b : ℝ) := by
                  rw [sum_const, nsmul_eq_mul]
              _ = ∑ p ∈ nb G q \ insert r (co G q r), W r p q := by
                  refine sum_congr rfl fun p hp => ?_
                  simp only [mem_sdiff, mem_insert, mem_nb, mem_co, not_or, not_and] at hp
                  have h5 : ¬ Step G p r := by
                    rintro (h6 | h6)
                    · exact hp.2.1 h6
                    · exact hp.2.2 hp.1 h6
                  have h6 : q ∈ co G p r := mem_co.2 ⟨hp.1.symm, hq1.symm⟩
                  simp [W, h5, h6]
              _ ≤ _ := sum_le_univ_sum_of_nonneg fun p => hW0 _ _ _
        _ ≤ _ := sum_le_univ_sum_of_nonneg fun q => sum_nonneg fun p _ =>
            mul_nonneg (hW0 _ _ _) (by split_ifs <;> norm_num)
    have h2 : ((k : ℝ) - 1 - a) / b = (n - k - 1) / k := by
      rw [div_eq_div_iff hb0.ne' hk0.ne']; linarith [h.par]
    have h3 : (a : ℝ) * (n / (2 * k)) ≤ a * ((k - 1 - a) / b) := by
      rw [h2]
      refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
      rw [div_le_div_iff₀ (by positivity) hk0]
      nlinarith
    have h4 : ∑ p, 1 / n * g (r, u) p
        = 1 - 1 / n * ∑ p, ∑ q, W r p q * if Step G q u then 1 else 0 := by
      simp only [hg]
      rw [← mul_sum, sum_sub_distrib, sum_const, card_univ, nsmul_eq_mul, mul_one, ← hnd]
      field_simp
    rw [h4]
    have h5 : 1 / n * (a * (n / (2 * k))) ≤ 1 / n * ∑ p, ∑ q, W r p q * if Step G q u then 1 else 0 :=
      mul_le_mul_of_nonneg_left (h3.trans h1) (by positivity)
    have h6 : 1 / n * (a * (n / (2 * k))) = a / (2 * k) := by field_simp
    linarith
  obtain ⟨P, hP⟩ := draw_sum (fun _ : V => 1 / n) (fun _ => by positivity)
    (by rw [sum_const, card_univ, nsmul_eq_mul, ← hnd]; field_simp) S
    (univ.filter fun x : V × V => G.Adj x.1 x.2) g (by
      refine lt_of_le_of_lt ?_ hS
      calc _ ≤ ∑ x ∈ univ.filter (fun x : V × V => G.Adj x.1 x.2), (1 - (a : ℝ) / (2 * k)) ^ S := by
            refine sum_le_sum fun x hx => pow_le_pow_left₀ ?_ (hmain _ _ (mem_filter.1 hx).2) _
            exact sum_nonneg fun p _ => mul_nonneg (by positivity) (hg0 _ _)
        _ = #(univ.filter fun x : V × V => G.Adj x.1 x.2) * (1 - (a : ℝ) / (2 * k)) ^ S := by
            rw [sum_const, nsmul_eq_mul]
        _ ≤ _ := by
            have h7 : (a : ℝ) ≤ k := by
              by_cases h8 : a = 0
              · simp [h8]
              · obtain ⟨r⟩ := ‹Nonempty V›
                obtain ⟨u, hu⟩ : (nb G r).Nonempty := card_pos.1 (by rw [h.deg]; exact hk)
                have h9 := card_le_card (show co G r u ⊆ nb G r from fun w hw =>
                  mem_nb.2 (mem_co.1 hw).1)
                rw [h.adj r u (mem_nb.1 hu), h.deg] at h9
                exact_mod_cast h9
            have h8 : (0 : ℝ) ≤ 1 - a / (2 * k) := by
              rw [sub_nonneg, div_le_one (by positivity)]; linarith
            gcongr
            have h9 := card_le_univ (univ.filter fun x : V × V => G.Adj x.1 x.2)
            rw [Fintype.card_prod] at h9
            rw [hnd, sq]; exact_mod_cast h9)
  refine copsWin_of_index (ι := Fin S ⊕ Fin 1) (by simp)
    (Sum.elim P fun _ => Classical.arbitrary V) fun r => ?_
  obtain ⟨f, hf1, hf2⟩ := pick (fun i q => W r (P i) q) (fun i q => hW0 _ _ _) (fun i => hW1 _ _)
    (nb G r) (Step G)
  refine finish hcom P _ r f (fun i => hWm _ _ _ (hf1 i)) ?_
  have h1 : ∑ u ∈ nb G r, ∏ i, ∑ q, W r (P i) q * (if Step G q u then 0 else 1)
      ≤ ∑ x ∈ univ.filter (fun x : V × V => G.Adj x.1 x.2), ∏ i, g x (P i) := by
    have h2 : ∑ u ∈ nb G r, ∏ i, ∑ q, W r (P i) q * (if Step G q u then 0 else 1)
        = ∑ x ∈ (nb G r).map ⟨fun u => (r, u), fun u v h => (Prod.ext_iff.1 h).2⟩,
          ∏ i, g x (P i) := by rw [sum_map]; rfl
    rw [h2]
    refine sum_le_sum_of_subset_of_nonneg ?_ fun x _ _ => prod_nonneg fun i _ => hg0 _ _
    intro x hx
    obtain ⟨u, hu, rfl⟩ := mem_map.1 hx
    exact mem_filter.2 ⟨mem_univ _, mem_nb.1 hu⟩
  have h3 := (hf2.trans h1).trans_lt hP
  have h4 : #((nb G r).filter fun u => ∀ i, ¬ Step G (f i) u) < 1 := by exact_mod_cast h3
  have h5 : #((nb G r).filter fun u => ∀ i, ¬ Step G (f i) u) = 0 := by omega
  rw [h5]; simp

/-- Random cops dominate the graph if the degree is large. -/
theorem dominate {k : ℕ} (hdeg : ∀ v, #(nb G v) = k) (hV : 0 < Fintype.card V) (S : ℕ) (hS0 : 0 < S)
    (hS : (Fintype.card V : ℝ) * (1 - k / Fintype.card V) ^ S < 1) : CopsWin G S := by
  set n : ℝ := ((Fintype.card V : ℕ) : ℝ) with hnd
  have hn0 : (0 : ℝ) < n := Nat.cast_pos.2 hV
  obtain ⟨P, hP⟩ := draw_sum (fun _ : V => 1 / n) (fun _ => by positivity)
    (by rw [sum_const, card_univ, nsmul_eq_mul, ← hnd]; field_simp) S
    (univ : Finset V) (fun u p => if G.Adj u p then 0 else 1) (by
      refine lt_of_le_of_lt (le_of_eq ?_) hS
      have h1 : ∀ u : V, ∑ p, 1 / n * (if G.Adj u p then (0 : ℝ) else 1) = 1 - k / n := by
        intro u
        have h2 : ∀ p, (if G.Adj u p then (0 : ℝ) else 1) = 1 - if G.Adj u p then 1 else 0 := by
          intro p; split_ifs <;> norm_num
        have h3 : ∑ p, (if G.Adj u p then (1 : ℝ) else 0) = k := by
          rw [← hdeg u, nb, card_filter]; push_cast; rfl
        rw [← mul_sum, sum_congr rfl fun p _ => h2 p, sum_sub_distrib, h3, sum_const, card_univ,
          nsmul_eq_mul, mul_one, ← hnd]
        field_simp
      rw [sum_congr rfl fun u _ => by rw [h1 u], sum_const, card_univ, nsmul_eq_mul])
  have : Nonempty (Fin S) := ⟨⟨0, hS0⟩⟩
  refine copsWin_of_index (by simp) P fun r => ?_
  by_contra hcon
  have h1 : ∀ i, ¬ G.Adj r (P i) := fun i hi => hcon (Win.capture _ _ i (Or.inr hi.symm))
  have h2 := single_le_sum (f := fun u => ∏ i, if G.Adj u (P i) then (0 : ℝ) else 1)
    (fun u _ => prod_nonneg fun i _ => by split_ifs <;> norm_num) (mem_univ r)
  simp only [h1, ite_false, prod_const_one] at h2
  linarith

/-- Larger degree: every cop moves to a random neighbour. -/
theorem middle {k a b : ℕ} (h : Par G k a b) (hk : 0 < k) (hV : 0 < Fintype.card V)
    (hcom : ∀ u v, ∃ w, Step G u w ∧ Step G w v) (S m : ℕ) (hS0 : 0 < S) (B T : ℝ)
    (hB : S * ((k + 1) / Fintype.card V) ≤ B)
    (hT : Fintype.card V * Real.exp (2 * B - T) < 1)
    (hm : k * Real.exp (-(b / k * (S - T))) + 1 ≤ m) : CopsWin G (S + m) := by
  set n : ℝ := ((Fintype.card V : ℕ) : ℝ) with hnd
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
  have hn0 : (0 : ℝ) < n := Nat.cast_pos.2 hV
  have : Nonempty V := Fintype.card_pos_iff.1 hV
  have hst : ∀ q, (univ.filter fun p => Step G p q) ⊆ insert q (nb G q) := by
    intro q p hp
    rcases (mem_filter.1 hp).2 with h1 | h1
    · rw [h1]; exact mem_insert_self _ _
    · exact mem_insert_of_mem (mem_nb.2 h1.symm)
  obtain ⟨y, hy1, hy2⟩ : ∃ y : ℝ, 0 < y ∧ Real.exp (-y) < (1 - n * Real.exp (2 * B - T)) / n :=
    ((Filter.eventually_gt_atTop 0).and (Real.tendsto_exp_neg_atTop_nhds_zero.eventually_lt_const
      (div_pos (by linarith) hn0))).exists
  rw [lt_div_iff₀ hn0] at hy2
  obtain ⟨P, -, hP⟩ := places (fun _ : V => 1 / n) (fun _ => by positivity)
    (by rw [sum_const, card_univ, nsmul_eq_mul, ← hnd]; field_simp) S hS0 (∅ : Finset V)
    (fun _ _ => 0) (1 / y) 1 B T (by positivity) one_pos le_rfl (fun _ _ => le_rfl)
    (fun _ _ => by positivity) (by simp) (fun q p => Step G p q) (by
      intro q
      refine le_trans ?_ hB
      gcongr
      rw [← mul_sum, ← sum_filter, sum_const, nsmul_eq_mul, mul_one, one_div_mul_eq_div]
      gcongr
      have h1 := (card_le_card (hst q)).trans (card_insert_le _ _)
      rw [h.deg] at h1
      exact_mod_cast h1) (by
      have h1 : (1 : ℝ) ^ 2 / (1 / y) = y := by field_simp
      rw [← hnd, h1]; linarith)
  have : Nonempty (Fin S) := ⟨⟨0, hS0⟩⟩
  refine copsWin_of_index (ι := Fin S ⊕ Fin m) (by simp)
    (Sum.elim P fun _ => Classical.arbitrary V) fun r => ?_
  let W : V → V → ℝ := fun p q => if q ∈ nb G p then 1 / (k : ℝ) else 0
  have hW0 : ∀ p q, 0 ≤ W p q := by
    intro p q; simp only [W]; split_ifs <;> positivity
  have hW1 : ∀ p, ∑ q, W p q = 1 := by
    intro p; simp only [W]
    rw [sum_ite_mem, univ_inter, sum_const, nsmul_eq_mul, h.deg]
    field_simp
  obtain ⟨f, hf1, hf2⟩ := pick (fun i q => W (P i) q) (fun i q => hW0 _ _) (fun i => hW1 _)
    (nb G r) (Step G)
  refine finish hcom P _ r f (fun i => ?_) ?_
  · have h1 := hf1 i
    simp only [W] at h1
    split_ifs at h1 with h2
    · exact Or.inr (mem_nb.1 h2)
    · exact absurd rfl h1
  refine le_trans ?_ hm
  gcongr
  refine hf2.trans ?_
  have hone : ∀ p u, ∑ q, W p q * (if Step G q u then 0 else 1)
      ≤ Real.exp (-(b / k * (1 - if Step G p u then 1 else 0))) := by
    intro p u
    have h1 : ∑ q, W p q * (if Step G q u then (0 : ℝ) else 1)
        = 1 - ∑ q, W p q * if Step G q u then 1 else 0 := by
      have h0 : ∀ z : ℝ, 1 - z = (∑ q, W p q) - z := fun z => by rw [hW1]
      rw [h0, ← sum_sub_distrib]
      refine sum_congr rfl fun q _ => ?_
      by_cases h1 : Step G q u
      · rw [ite_eq_left h1, ite_eq_left h1]; ring
      · rw [ite_eq_right h1, ite_eq_right h1]; ring
    have h0 : ∀ q, 0 ≤ W p q * if Step G q u then (1 : ℝ) else 0 := fun q =>
      mul_nonneg (hW0 _ _) (by split_ifs <;> norm_num)
    rw [h1]
    by_cases hpu : Step G p u
    · have := sum_nonneg fun q (_ : q ∈ univ) => h0 q
      simp only [hpu, ite_true, sub_self, mul_zero, neg_zero, Real.exp_zero]
      linarith
    · simp only [hpu, ite_false, sub_zero, mul_one]
      have h2 : (b : ℝ) / k ≤ ∑ q, W p q * if Step G q u then 1 else 0 := by
        calc (b : ℝ) / k = ∑ q ∈ co G p u, 1 / (k : ℝ) := by
              rw [sum_const, nsmul_eq_mul, h.non p u (fun h3 => hpu (Or.inl h3))
                (fun h3 => hpu (Or.inr h3)), mul_one_div]
          _ = ∑ q ∈ co G p u, W p q * if Step G q u then 1 else 0 := by
              refine sum_congr rfl fun q hq => ?_
              obtain ⟨h3, h4⟩ := mem_co.1 hq
              have h5 : q ∈ nb G p := mem_nb.2 h3
              have h6 : Step G q u := Or.inr h4
              simp [W, h5, h6]
          _ ≤ _ := sum_le_univ_sum_of_nonneg h0
      have := Real.add_one_le_exp (-((b : ℝ) / k))
      linarith
  have hpr : ∀ u, ∏ i, ∑ q, W (P i) q * (if Step G q u then (0 : ℝ) else 1)
      ≤ Real.exp (-(b / k * (S - T))) := by
    intro u
    have h1 : ∏ i, ∑ q, W (P i) q * (if Step G q u then (0 : ℝ) else 1)
        ≤ ∏ i, Real.exp (-(b / k * (1 - if Step G (P i) u then 1 else 0))) := by
      refine prod_le_prod₀ (fun i _ => ?_) (fun i _ => hone (P i) u)
      exact sum_nonneg fun q _ => mul_nonneg (hW0 _ _) (by split_ifs <;> norm_num)
    have h2 : ∏ i, Real.exp (-((b : ℝ) / k * (1 - if Step G (P i) u then 1 else 0)))
        = Real.exp (-(b / k * (S - #(univ.filter fun i => Step G (P i) u)))) := by
      rw [← Real.exp_sum, sum_neg_distrib, ← mul_sum, sum_sub_distrib, card_filter]
      simp
    rw [h2] at h1
    refine h1.trans (Real.exp_le_exp.2 (neg_le_neg (mul_le_mul_of_nonneg_left ?_ (by positivity))))
    linarith [hP u]
  refine (sum_le_sum fun u _ => hpr u).trans (le_of_eq ?_)
  rw [sum_const, nsmul_eq_mul, h.deg]

end Root

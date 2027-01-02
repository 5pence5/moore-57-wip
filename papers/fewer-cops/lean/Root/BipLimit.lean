import Root.Bip

/-!
# Bipartite graphs of diameter three: the strategy and the limit
-/

open Finset Filter Topology
open scoped Classical

set_option linter.unusedSectionVars false

namespace Root

open Cops Nib

section
variable {V : Type*} [Fintype V] {G : SimpleGraph V}

lemma card_index {ι : Type*} [Fintype ι] (m : ℕ) :
    Fintype.card (ι ⊕ Fin m ⊕ Unit) = Fintype.card ι + m + 1 := by simp; ring

/-- Cops next to one vertex of side `A`, and a spare cop. -/
lemma win_bip_small (hG : G.Connected) (C : V → Bool) (hcol : ∀ u v, G.Adj u v → C u ≠ C v)
    (hcom : ∀ u v, C u = C v → u ≠ v → ∃ w, G.Adj u w ∧ G.Adj w v) (v : V) (hv : C v = true)
    (h1 : 1 < Fintype.card V) {k : ℕ} (hk : #(nb G v) + 1 ≤ k) : CopsWin G k := by
  have : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.1 h1
  obtain ⟨x, hx⟩ := hG.preconnected.exists_adj_of_nontrivial v
  have hA : ∀ u, C u = true → ∃ i : nb G v, Step G i.1 u := by
    intro u hu
    by_cases h : v = u
    · subst h; exact ⟨⟨x, mem_nb.2 hx⟩, Or.inr hx.symm⟩
    · obtain ⟨w, h2, h3⟩ := hcom v u (by rw [hv, hu]) h
      exact ⟨⟨w, mem_nb.2 h2⟩, Or.inr h3⟩
  have hwin : ∀ s u, C u = true →
      Win G (mk (fun i : nb G v => i.1) (Fin.elim0 : Fin 0 → V) s) u := by
    intro s u hu
    obtain ⟨i, hi⟩ := hA u hu
    exact Win.capture _ _ (Sum.inl i) hi
  refine copsWin_of_index (by rw [card_index]; simpa using hk)
    (mk (fun i : nb G v => i.1) (Fin.elim0 : Fin 0 → V) v) fun r => ?_
  by_cases hr : C r = true
  · exact hwin v r hr
  · refine loop hG _ _ r (fun s u hu => hwin s u ?_) v
    have := hcol _ _ hu
    cases h2 : C u
    · rw [h2] at this; simp at hr; exact absurd hr this
    · rfl

/-- The finite statement. -/
theorem bip_finite {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1 / 2) (L : ℕ) (hL1 : 1 ≤ L) : ∃ κ₀ > (0 : ℝ),
    ∀ (V : Type*) [Fintype V] (G : SimpleGraph V) (C : V → Bool) (s l t : ℝ),
      G.Connected → (∀ u v, G.Adj u v → C u ≠ C v) → (∀ u v, u ≠ v → cn G u v ≤ L) →
      (∀ u v, C u = C v → u ≠ v → ∃ w, G.Adj u w ∧ G.Adj w v) →
      (#(univ.filter fun q => C q = false) : ℝ) = s ^ 2 →
      2 ≤ s → 1 ≤ l → 1 ≤ t → 2 * l ≤ ε * s → 9 * L < l ^ 2 → 6 * L ≤ ε * l →
      (∀ u, C u = true → s ≤ #(nb G u)) →
      (2 * L + 1) * s ^ 2 * Real.exp (-(ε ^ 2 / (L * (4 * L * l / s))))
        + (2 * L + 1) * s ^ 2 * Real.exp (2 * (6 * L * l ^ 2) - t) < 1 →
      L * t * (4 * L * l / s) ≤ κ₀ →
      ∀ k : ℕ, s + 3 + 3 * (s / l) + (12 * ε + 4 * (L * t * (4 * L * l / s))) * (2 * L * s) ≤ k →
        CopsWin G k := by
  obtain ⟨κ₀, hκ₀, hpl⟩ := bip_places hε hε1 L hL1
  refine ⟨κ₀, hκ₀, ?_⟩
  intro V _ G C s l t hG hcol hL hcom hb hs hl ht hεs hl9 hl6 hd hexp hκ k hk
  have hs0 : 0 < s := by linarith
  have hl0 : 0 < l := by linarith
  have hL0 : (1 : ℝ) ≤ L := by exact_mod_cast hL1
  have hT : ∀ u v, G.Adj u v → C u = false → C v = true := by
    intro u v h h1
    have := hcol _ _ h
    cases h2 : C v
    · rw [h1, h2] at this; exact absurd rfl this
    · rfl
  have hF : ∀ u v, G.Adj u v → C u = true → C v = false := by
    intro u v h h1
    have := hcol _ _ h
    cases h2 : C v
    · rfl
    · rw [h1, h2] at this; exact absurd rfl this
  set B := univ.filter fun q => C q = false with hB
  have hup : ∀ r, C r = false → (#(nb G r) : ℝ) ≤ 2 * L * s := by
    intro r hr
    have h1 : (#(nb G r) : ℝ) * s ≤ ∑ u ∈ nb G r, (#(nb G u) : ℝ) := by
      rw [← nsmul_eq_mul, ← sum_const]
      exact sum_le_sum fun u hu => hd u (hT _ _ (mem_nb.1 hu) hr)
    have h3 : ∑ q, cn G r q ≤ #(nb G r) + #B * L := by
      rw [← sum_erase_add _ _ (mem_univ r), cn_self, add_comm]
      refine Nat.add_le_add_left ?_ _
      have h4 : ∀ q ∈ univ.erase r, cn G r q ≤ if C q = false then L else 0 := by
        intro q hq
        split_ifs with h
        · exact hL r q (ne_of_mem_erase hq).symm
        · rw [Nat.le_zero, cn, card_eq_zero, filter_eq_empty_iff]
          rintro w - ⟨h5, h6⟩
          exact h (hF _ _ h6 (hT _ _ h5 hr))
      refine (sum_le_sum h4).trans ?_
      refine (sum_le_sum_of_subset (erase_subset _ _)).trans ?_
      rw [← sum_filter, sum_const, smul_eq_mul]
    have h4 : ∑ u ∈ nb G r, (#(nb G u) : ℝ) ≤ #(nb G r) + s ^ 2 * L := by
      rw [← hb]; exact_mod_cast (sum_nb (G := G) r) ▸ h3
    have h5 : (0 : ℝ) ≤ #(nb G r) := Nat.cast_nonneg _
    have h6 : (#(nb G r) : ℝ) * (s / 2) ≤ s ^ 2 * L := by nlinarith
    nlinarith
  have hV : (Fintype.card V : ℝ) ≤ (2 * L + 1) * s ^ 2 := by
    have h1 : ∑ u ∈ univ.filter (fun u => C u = true), #(nb G u) ≤ ∑ q ∈ B, #(nb G q) := by
      have h2 : ∀ u ∈ univ.filter (fun u => C u = true), #(nb G u)
          = ∑ q ∈ B, if G.Adj u q then 1 else 0 := by
        intro u hu
        rw [← card_filter]; congr 1; ext q
        rw [mem_nb, mem_filter, hB, mem_filter]
        exact ⟨fun h => ⟨⟨mem_univ _, hF _ _ h (mem_filter.1 hu).2⟩, h⟩, fun h => h.2⟩
      rw [sum_congr rfl h2, sum_comm]
      refine sum_le_sum fun q _ => ?_
      rw [← card_filter]
      exact card_le_card fun u hu => mem_nb.2 (mem_filter.1 hu).2.symm
    have h3 : (#(univ.filter (fun u => C u = true)) : ℝ) * s ≤ s ^ 2 * (2 * L * s) := by
      calc _ = ∑ u ∈ univ.filter (fun u => C u = true), s := by rw [sum_const, nsmul_eq_mul]
        _ ≤ ∑ u ∈ univ.filter (fun u => C u = true), (#(nb G u) : ℝ) :=
            sum_le_sum fun u hu => hd u (mem_filter.1 hu).2
        _ ≤ ∑ q ∈ B, (#(nb G q) : ℝ) := by exact_mod_cast h1
        _ ≤ ∑ q ∈ B, 2 * L * s := sum_le_sum fun q hq => hup q (mem_filter.1 hq).2
        _ = _ := by rw [sum_const, nsmul_eq_mul, hb]
    have h4 : (#(univ.filter (fun u => C u = true)) : ℝ) ≤ 2 * L * s ^ 2 := by
      by_contra h; push Not at h; nlinarith
    have h5 : Fintype.card V = #(univ.filter (fun u => C u = true)) + #B := by
      rw [← card_univ, hB, ← card_filter_add_card_filter_not (fun u => C u = true)]
      congr 2
    rw [h5]; push_cast; rw [hb]; linarith
  -- vertices of large degree
  set H := univ.filter fun u => C u = true ∧ s * l < #(nb G u) with hH
  have hsl1 : 1 ≤ s / l := by rw [le_div_iff₀ hl0]; nlinarith
  have hHc : (#H : ℝ) ≤ 3 * (s / l) := by
    by_contra hcon
    push Not at hcon
    set m := ⌈2 * (s / l)⌉₊ with hm
    have hm1 : 2 * (s / l) ≤ m := Nat.le_ceil _
    have hm2 : (m : ℝ) ≤ 3 * (s / l) := by
      have := (Nat.ceil_lt_add_one (show 0 ≤ 2 * (s / l) by positivity)).le
      linarith
    have hmH : m ≤ #H := by
      have : (m : ℝ) ≤ #H := hm2.trans hcon.le
      exact_mod_cast this
    obtain ⟨S, hS, hSc⟩ := exists_subset_card_eq hmH
    have h1 := few_large L B S (fun u hu q hq => by
      have := (mem_filter.1 (hS hu)).2.1
      rw [hB, mem_filter]; exact ⟨mem_univ _, hF _ _ (mem_nb.1 hq) this⟩) hL
    have h2 : (m : ℝ) * (s * l) ≤ ∑ u ∈ S, (#(nb G u) : ℝ) := by
      rw [← hSc, ← nsmul_eq_mul, ← sum_const]
      exact sum_le_sum fun u hu => (mem_filter.1 (hS hu)).2.2.le
    have h3 : ∑ u ∈ S, (#(nb G u) : ℝ) ≤ s ^ 2 + L * m ^ 2 := by
      rw [← hb, ← hSc]; exact_mod_cast h1
    have h4 : 2 * s ^ 2 ≤ m * (s * l) := by
      calc 2 * s ^ 2 = 2 * (s / l) * (s * l) := by field_simp
        _ ≤ _ := by gcongr
    have h5 : L * (m : ℝ) ^ 2 ≤ L * (3 * (s / l)) ^ 2 := by gcongr
    have h6 : L * (3 * (s / l)) ^ 2 = 9 * L / l ^ 2 * s ^ 2 := by field_simp; ring
    have h7 : 9 * L / l ^ 2 < 1 := by rw [div_lt_one (by positivity)]; exact hl9
    nlinarith [show 0 < s ^ 2 by positivity]
  have hdpos : ∀ u, C u = true → ∃ x, G.Adj x u := by
    intro u hu
    have h1 : 0 < #(nb G u) := by exact_mod_cast hs0.trans_le (hd u hu)
    obtain ⟨x, hx⟩ := card_pos.1 h1
    exact ⟨x, (mem_nb.1 hx).symm⟩
  obtain ⟨K, P, hK, hPA, hP⟩ := hpl V G C s l t H hcol hL (by linarith) hl ht hεs hV hb.le hup
    (fun u hu huH => by
      by_contra h; push Not at h
      exact huH (by rw [hH, mem_filter]; exact ⟨mem_univ _, hu, h⟩))
    (fun q hq hqH => by
      have h1 : #B ≤ ∑ q', cn G q q' := by
        have h2 : ∀ q' ∈ B, 1 ≤ cn G q q' := by
          intro q' hq'
          by_cases h : q = q'
          · subst h
            rw [cn_self, Nat.one_le_iff_ne_zero]
            intro h0
            by_cases hBq : ∃ q' ∈ B, q ≠ q'
            · obtain ⟨q', h3, h4⟩ := hBq
              obtain ⟨w, h5, _⟩ := hcom q q' (by rw [hq, (mem_filter.1 h3).2]) h4
              rw [card_eq_zero] at h0
              have := mem_nb.2 h5; rw [h0] at this; simp at this
            · push Not at hBq
              have h3 : #B ≤ 1 := card_le_one.2 fun a ha b hb => (hBq a ha).symm.trans (hBq b hb)
              have h4 : (#B : ℝ) ≤ 1 := by exact_mod_cast h3
              rw [hb] at h4; nlinarith
          · obtain ⟨w, h3, h4⟩ := hcom q q' (by rw [hq, (mem_filter.1 hq').2]) h
            exact card_pos.2 ⟨w, mem_filter.2 ⟨mem_univ _, h3, h4⟩⟩
        calc #B = ∑ q' ∈ B, 1 := by simp
          _ ≤ ∑ q' ∈ B, cn G q q' := sum_le_sum h2
          _ ≤ _ := sum_le_sum_of_subset (subset_univ _)
      rw [← sum_nb] at h1
      have h2 : ∑ u ∈ nb G q, (#(nb G u) : ℝ) ≤ #(nb G q) * (s * l) := by
        rw [← nsmul_eq_mul, ← sum_const]
        refine sum_le_sum fun u hu => ?_
        by_contra h; push Not at h
        exact hqH u hu (by
          rw [hH, mem_filter]; exact ⟨mem_univ _, hT _ _ (mem_nb.1 hu) hq, h⟩)
      have h3 : s ^ 2 ≤ #(nb G q) * (s * l) := by
        rw [← hb]; refine le_trans ?_ h2; exact_mod_cast h1
      rw [div_le_iff₀ hl0]
      by_contra h; push Not at h; nlinarith)
    (fun u hu huH => by
      have h1 : #(nb G u) ≤ #((nb G u).filter fun q => ∀ u ∈ nb G q, u ∉ H) + #H * L := by
        rw [← card_filter_add_card_filter_not (fun q => ∀ u ∈ nb G q, u ∉ H)]
        refine Nat.add_le_add_left ?_ _
        refine (card_le_card (t := H.biUnion fun h => univ.filter fun w => G.Adj u w ∧ G.Adj w h)
          fun q hq => ?_).trans ?_
        · rw [mem_filter] at hq
          obtain ⟨h2, h3⟩ := hq
          push Not at h3
          obtain ⟨h, h4, h5⟩ := h3
          exact mem_biUnion.2 ⟨h, h5, mem_filter.2 ⟨mem_univ _, mem_nb.1 h2, mem_nb.1 h4⟩⟩
        · refine card_biUnion_le.trans ?_
          rw [← smul_eq_mul, ← sum_const]
          exact sum_le_sum fun h hh => hL u h fun h' => huH (h' ▸ hh)
      have h2 : (#(nb G u) : ℝ) ≤ #((nb G u).filter fun q => ∀ u ∈ nb G q, u ∉ H) + #H * L := by
        exact_mod_cast h1
      have h3 : (#H : ℝ) * L ≤ ε / 2 * s := by
        calc (#H : ℝ) * L ≤ 3 * (s / l) * L := by gcongr
          _ = (6 * L) / l * (s / 2) := by field_simp; norm_num
          _ ≤ ε * (s / 2) := by gcongr; rwa [div_le_iff₀ hl0]
          _ = _ := by ring
      have := hd u hu
      linarith) hexp hκ
  -- the cops
  set κ' := L * t * (4 * L * l / s) with hκ'
  have hκ'0 : 0 ≤ κ' := by positivity
  have hun0 : 0 ≤ (12 * ε + 4 * κ') * (2 * L * s) := by positivity
  have hcount : K + #H + 1 ≤ k := by
    have : ((K + #H + 1 : ℕ) : ℝ) ≤ k := by push_cast; linarith
    exact_mod_cast this
  set m := k - (K + #H + 1) with hmd
  have hmr : (m : ℝ) = k - (K + #H + 1) := by rw [hmd, Nat.cast_sub hcount]; push_cast; ring
  have hVne : Nonempty V := hG.nonempty
  obtain ⟨x₀, hx₀⟩ : ∃ x, C x = true := by
    have h1 : 0 < #B := by
      have : (0 : ℝ) < #B := by rw [hb]; positivity
      exact_mod_cast this
    obtain ⟨q, hq⟩ := card_pos.1 h1
    have h2 : 1 < #B := by
      have : (1 : ℝ) < #B := by rw [hb]; nlinarith
      exact_mod_cast this
    obtain ⟨q', hq', hne⟩ := exists_mem_ne h2 q
    obtain ⟨w, hw, _⟩ := hcom q q' (by rw [(mem_filter.1 hq).2, (mem_filter.1 hq').2]) hne.symm
    exact ⟨w, hT _ _ hw (mem_filter.1 hq).2⟩
  choose! nbr hnbr using hdpos
  let a : Fin K ⊕ H → V := Sum.elim P fun h => nbr h.1
  have hBwin : ∀ s r, C r = false → Win G (mk a (fun _ : Fin m => x₀) s) r := by
    intro s' r hr
    obtain ⟨f, hf1, hf2⟩ := hP r hr
    set Y := (nb G r).filter fun u => u ∉ H ∧ ∀ i, ¬ G.Adj (f i) u with hY
    have hYc : #Y ≤ m := by
      have : (#Y : ℝ) ≤ m := by rw [hmr]; linarith
      exact_mod_cast this
    obtain ⟨e⟩ : Nonempty (Y ↪ Fin m) := by
      rw [Function.Embedding.nonempty_iff_card_le]; simpa using hYc
    have hx : ∀ u, C u = true → ∃ w, Step G x₀ w ∧ Step G w u := by
      intro u hu
      by_cases h : x₀ = u
      · exact ⟨x₀, Or.inl rfl, Or.inl h⟩
      · obtain ⟨w, h1, h2⟩ := hcom x₀ u (by rw [hx₀, hu]) h
        exact ⟨w, Or.inr h1, Or.inr h2⟩
    have hg : ∃ g : Fin m → V, (∀ j, Step G x₀ (g j)) ∧ ∀ u ∈ Y, ∃ j, Step G (g j) u := by
      by_cases hYe : Nonempty Y
      · have hYA : ∀ y : Y, C y.1 = true := fun y =>
          hT _ _ (mem_nb.1 (mem_filter.1 y.2).1) hr
        choose w hw1 hw2 using fun j => hx (Function.invFun e j).1 (hYA _)
        refine ⟨w, hw1, fun u hu => ⟨e ⟨u, hu⟩, ?_⟩⟩
        have := hw2 (e ⟨u, hu⟩)
        rwa [Function.leftInverse_invFun e.injective] at this
      · exact ⟨fun _ => x₀, fun _ => Or.inl rfl, fun u hu => absurd ⟨⟨u, hu⟩⟩ hYe⟩
    obtain ⟨g, hg1, hg2⟩ := hg
    refine Cops.move hG a (Sum.elim f fun h => nbr h.1) _ g r s' ?_ hg1 ?_
    · rintro (i | h)
      · exact hf1 i
      · exact Or.inl rfl
    · intro s'' u hu
      by_cases h1 : u ∈ H
      · exact Win.capture _ _ (Sum.inl (Sum.inr ⟨u, h1⟩))
          (Or.inr (hnbr u (mem_filter.1 h1).2.1))
      · by_cases h2 : ∀ i, ¬ G.Adj (f i) u
        · obtain ⟨j, hj⟩ := hg2 u (mem_filter.2 ⟨mem_nb.2 hu, h1, h2⟩)
          exact Win.capture _ _ (Sum.inr (Sum.inl j)) hj
        · push Not at h2
          obtain ⟨i, hi⟩ := h2
          exact Win.capture _ _ (Sum.inl (Sum.inl i)) (Or.inr hi)
  refine copsWin_of_index (by rw [card_index]; simp; omega) (mk a (fun _ : Fin m => x₀) x₀)
    fun r => ?_
  cases hr : C r
  · exact hBwin _ r hr
  · exact loop hG _ _ r (fun s u hu => hBwin s u (hF _ _ hu hr)) x₀

end

/-- All numerical conditions hold for large `l`, with `s = l ^ 8` and `t = l ^ 4`. -/
lemma bip_large (L : ℕ) (hL1 : 1 ≤ L) {η ε κ₀ : ℝ} (hη : 0 < η) (hε : 0 < ε)
    (hεη : 24 * L * ε ≤ η / 2) (hκ₀ : 0 < κ₀) : ∀ᶠ l : ℝ in atTop, 2 ≤ l ^ 8 ∧ 1 ≤ l ∧ 1 ≤ l ^ 4 ∧
      2 * l ≤ ε * l ^ 8 ∧ 9 * L < l ^ 2 ∧ 6 * L ≤ ε * l ∧
      (2 * L + 1) * (l ^ 8) ^ 2 * Real.exp (-(ε ^ 2 / (L * (4 * L * l / l ^ 8))))
        + (2 * L + 1) * (l ^ 8) ^ 2 * Real.exp (2 * (6 * L * l ^ 2) - l ^ 4) < 1 ∧
      L * l ^ 4 * (4 * L * l / l ^ 8) ≤ κ₀ ∧
      l ^ 8 + 3 + 3 * (l ^ 8 / l) + (12 * ε + 4 * (L * l ^ 4 * (4 * L * l / l ^ 8))) * (2 * L * l ^ 8)
        ≤ (1 + η) * l ^ 8 ∧ 1 ≤ η * l ^ 8 := by
  have hL0 : (1 : ℝ) ≤ L := by exact_mod_cast hL1
  have key : ∀ c : ℝ, 0 < c →
      Tendsto (fun l : ℝ => (2 * L + 1) * (l ^ 8) ^ 2 * Real.exp (-c * l)) atTop (𝓝 0) := by
    intro c hc
    have h1 := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero 16 c hc).const_mul (2 * (L : ℝ) + 1)
    rw [mul_zero] at h1
    refine h1.congr fun l => ?_
    have h2 : l ^ (16 : ℝ) = (l ^ 8) ^ 2 := by
      have h4 : l ^ (16 : ℝ) = l ^ (16 : ℕ) := by norm_cast
      rw [h4]; ring
    rw [h2]; ring
  set c := ε ^ 2 / (4 * L ^ 2) with hc
  have hc0 : 0 < c := by positivity
  have e := (key c hc0).add (key 1 one_pos)
  rw [add_zero] at e
  filter_upwards [eventually_ge_atTop (12 * (L : ℝ) + 2), eventually_ge_atTop (6 * L / ε),
    e.eventually_lt_const one_pos, eventually_ge_atTop (4 * L ^ 2 / κ₀),
    eventually_ge_atTop (64 * L ^ 3 / η + 24 / η)] with l h1 h2 h3 h4 h5
  have hl2 : 2 ≤ l := by linarith
  have hl0 : 0 < l := by linarith
  have hp : ∀ m : ℕ, 1 ≤ l ^ m := fun m => one_le_pow₀ (by linarith)
  rw [div_le_iff₀ hε] at h2
  rw [div_le_iff₀ hκ₀] at h4
  have hκe : L * l ^ 4 * (4 * L * l / l ^ 8) = 4 * L ^ 2 / l ^ 3 := by field_simp
  have hl7 : l ≤ l ^ 7 := by
    calc l = l ^ 1 := (pow_one l).symm
      _ ≤ l ^ 7 := pow_le_pow_right₀ (by linarith) (by norm_num)
  have hl3 : l ≤ l ^ 3 := by
    calc l = l ^ 1 := (pow_one l).symm
      _ ≤ l ^ 3 := pow_le_pow_right₀ (by linarith) (by norm_num)
  have h87 : l ^ 8 = l * l ^ 7 := by ring
  have h8l : l ≤ l ^ 8 := by rw [h87]; nlinarith [hp 7]
  have h24 : 24 ≤ η * l := by
    have h6 : 24 / η ≤ l := by have : 0 ≤ 64 * (L : ℝ) ^ 3 / η := by positivity
                               linarith
    rw [div_le_iff₀ hη] at h6; linarith
  have h64 : 64 * (L : ℝ) ^ 3 ≤ η * l := by
    have h6 : 64 * (L : ℝ) ^ 3 / η ≤ l := by have : 0 ≤ 24 / η := by positivity
                                             linarith
    rw [div_le_iff₀ hη] at h6; linarith
  refine ⟨by linarith, by linarith, hp 4, ?_, by nlinarith, by linarith, ?_, ?_, ?_, ?_⟩
  · have h6 : 2 ≤ ε * l := by nlinarith
    calc 2 * l ≤ ε * l * l := by gcongr
      _ = ε * l ^ 2 := by ring
      _ ≤ ε * l ^ 8 := by gcongr <;> [linarith; norm_num]
  · refine lt_of_le_of_lt (add_le_add ?_ ?_) h3
    · gcongr
      have h6 : ε ^ 2 / (L * (4 * L * l / l ^ 8)) = c * l ^ 7 := by rw [hc]; field_simp
      rw [h6, neg_mul]
      apply neg_le_neg; gcongr
    · gcongr
      have h6 : 12 * L + 1 ≤ l ^ 2 := by nlinarith
      have h7 : l ^ 4 = l ^ 2 * l ^ 2 := by ring
      rw [h7]
      nlinarith [hp 2]
  · rw [hκe, div_le_iff₀ (by positivity)]
    calc 4 * (L : ℝ) ^ 2 ≤ l * κ₀ := h4
      _ ≤ l ^ 3 * κ₀ := by gcongr
      _ = _ := by ring
  · rw [hκe]
    have h6 : 4 * (4 * (L : ℝ) ^ 2 / l ^ 3) * (2 * L * l ^ 8) = 32 * L ^ 3 * l ^ 5 := by
      field_simp; ring
    have h7 : l ^ 8 / l = l ^ 7 := by field_simp
    have h9 : 32 * (L : ℝ) ^ 3 * l ^ 5 ≤ η / 4 * l ^ 8 := by
      have h13 : 4 * l ≤ l ^ 3 := by
        have : l ^ 3 = l * l * l := by ring
        rw [this]; nlinarith
      have h14 : 128 * (L : ℝ) ^ 3 ≤ η * l ^ 3 := by nlinarith
      have h15 : l ^ 8 = l ^ 3 * l ^ 5 := by ring
      have h16 : 0 < l ^ 5 := by positivity
      rw [h15]; nlinarith
    have h10 : 3 * l ^ 7 ≤ η / 8 * l ^ 8 := by
      rw [h87]; nlinarith [hp 7]
    have h11 : 3 ≤ η / 8 * l ^ 8 := by nlinarith
    have h12 : 12 * ε * (2 * L * l ^ 8) ≤ η / 2 * l ^ 8 := by
      calc _ = 24 * L * ε * l ^ 8 := by ring
        _ ≤ _ := by gcongr
    rw [h7, add_mul, h6]
    linarith
  · nlinarith

/-- **Bipartite graphs.** For every `L` and `η > 0`: a connected graph with a proper two-colouring,
all distances at most three, in which two different vertices have at most `L` common neighbours and
side `C = false` has `b ≥ N₀` vertices, is won by any `k ≥ (1 + η) √b` cops. -/
theorem copsWin_side (L : ℕ) (η : ℝ) (hη : 0 < η) : ∃ N₀ : ℕ,
    ∀ (V : Type*) [Fintype V] (G : SimpleGraph V) (C : V → Bool), G.Connected →
      (∀ u v, G.Adj u v → C u ≠ C v) →
      (∀ u v, G.dist u v ≤ 3) → (∀ u v, u ≠ v → (G.commonNeighbors u v).ncard ≤ L) →
      N₀ ≤ #(univ.filter fun v => C v = false) →
      ∀ k : ℕ, (1 + η) * √(#(univ.filter fun v => C v = false)) ≤ k → CopsWin G k := by
  set L' := max L 1 with hL'
  have hL1 : 1 ≤ L' := le_max_right _ _
  have hL0 : (1 : ℝ) ≤ L' := by exact_mod_cast hL1
  set ε := min (1 / 2) (η / (48 * L')) with hεd
  have hε : 0 < ε := by positivity
  have hεη : 24 * L' * ε ≤ η / 2 := by
    calc _ ≤ 24 * L' * (η / (48 * L')) := by gcongr; exact min_le_right _ _
      _ = _ := by field_simp; norm_num
  obtain ⟨κ₀, hκ₀, hfin⟩ := bip_finite hε (min_le_left _ _) L' hL1
  have hev := (((tendsto_rpow_atTop (show (0 : ℝ) < 1 / 8 by norm_num)).comp
    Real.tendsto_sqrt_atTop).comp tendsto_natCast_atTop_atTop).eventually
    (bip_large L' hL1 hη hε hεη hκ₀)
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.1 hev
  refine ⟨max N₀ 2, fun V _ G C hG hcol hdist hcn hV k hk => ?_⟩
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩ := hN₀ _ ((le_max_left _ _).trans hV)
  simp only [Function.comp] at h1 h2 h3 h4 h5 h6 h7 h8 h9 h10
  set b := #(univ.filter fun v => C v = false) with hb
  set l := (√(b : ℝ)) ^ (1 / 8 : ℝ) with hl
  have hls : l ^ 8 = √(b : ℝ) := by
    rw [hl, ← Real.rpow_natCast, ← Real.rpow_mul (Real.sqrt_nonneg _)]; norm_num
  rw [hls] at h1 h4 h7 h8 h9 h10
  have hV2 : 1 < Fintype.card V := by
    have h11 : b ≤ Fintype.card V := card_le_univ _
    have h12 : 2 ≤ b := (le_max_right _ _).trans hV
    omega
  have hcom : ∀ u v, C u = C v → u ≠ v → ∃ w, G.Adj u w ∧ G.Adj w v := by
    intro u v huv hne
    obtain ⟨p, hp⟩ := hG.exists_walk_length_eq_dist u v
    let C' : G.Coloring Bool := SimpleGraph.Coloring.mk C fun {u v} h => hcol u v h
    have h12 : Even p.length := (C'.even_length_iff_congr p).2 (by
      show C u = true ↔ C v = true
      rw [huv])
    have h11 := hdist u v
    rw [← hp] at h11
    match p, h12, h11 with
    | .nil, _, _ => exact absurd rfl hne
    | .cons _ .nil, h, _ => simp at h
    | .cons a (.cons b .nil), _, _ => exact ⟨_, a, b⟩
    | .cons _ (.cons _ (.cons _ .nil)), h, _ => simp [Nat.even_add_one] at h
    | .cons _ (.cons _ (.cons _ (.cons _ _))), _, h => simp at h; omega
  have hcn' : ∀ u v, u ≠ v → cn G u v ≤ L' := by
    intro u v huv
    refine le_trans (le_of_eq ?_) ((hcn u v huv).trans (le_max_left _ _))
    rw [cn, ← Set.ncard_coe_finset]
    congr 1
    ext w
    simp [SimpleGraph.mem_commonNeighbors, G.adj_comm]
  by_cases hd : ∀ u, C u = true → √(b : ℝ) ≤ #(nb G u)
  · exact hfin V G C _ l _ hG hcol hcn' hcom (Real.sq_sqrt (Nat.cast_nonneg _)).symm h1 h2 h3 h4 h5
      h6 hd h7 h8 k (h9.trans hk)
  · push Not at hd
    obtain ⟨v, hv, hvd⟩ := hd
    refine win_bip_small hG C hcol hcom v hv hV2 ?_
    have : ((#(nb G v) + 1 : ℕ) : ℝ) ≤ k := by push_cast; linarith
    exact_mod_cast this

/-- Cops on a whole side win at once. -/
lemma win_side {V : Type*} [Fintype V] {G : SimpleGraph V} (hG : G.Connected) (C : V → Bool)
    (hcol : ∀ u v, G.Adj u v → C u ≠ C v) (h1 : 1 < Fintype.card V) {k : ℕ}
    (hk : #(univ.filter fun v => C v = false) ≤ k) : CopsWin G k := by
  have : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.1 h1
  have hex : ∀ r, ∃ i : univ.filter (fun v => C v = false), Step G i.1 r := by
    intro r
    cases hr : C r
    · exact ⟨⟨r, by simp [hr]⟩, Or.inl rfl⟩
    · obtain ⟨x, hx⟩ := hG.preconnected.exists_adj_of_nontrivial r
      have h2 : C x = false := by
        have := hcol _ _ hx
        rw [hr] at this
        cases h3 : C x
        · rfl
        · exact absurd h3.symm this
      exact ⟨⟨x, by simp [h2]⟩, Or.inr hx.symm⟩
  obtain ⟨r⟩ := hG.nonempty
  have : Nonempty (univ.filter fun v => C v = false) := ⟨(hex r).choose⟩
  refine copsWin_of_index (ι := univ.filter fun v => C v = false) (by rw [Fintype.card_coe]; exact hk)
    (fun i => i.1) fun r => ?_
  obtain ⟨i, hi⟩ := hex r
  exact Win.capture _ _ i hi

/-- **Bipartite graphs of diameter three**: `(1 + η) √(n / 2)` cops are enough, if any two vertices
have at most `L` common neighbours and `n` is large. -/
theorem copsWin_bipartite_sqrt (L : ℕ) (η : ℝ) (hη : 0 < η) : ∃ N₀ : ℕ,
    ∀ (V : Type*) [Fintype V] (G : SimpleGraph V), G.Connected → G.IsBipartite →
      (∀ u v, G.dist u v ≤ 3) → (∀ u v, u ≠ v → (G.commonNeighbors u v).ncard ≤ L) →
      N₀ ≤ Fintype.card V →
      ∀ k : ℕ, (1 + η) * √((Fintype.card V : ℝ) / 2) ≤ k → CopsWin G k := by
  obtain ⟨N₀, hN₀⟩ := copsWin_side L η hη
  refine ⟨2 * N₀ ^ 2 + 2, fun V _ G hG hbip hdist hcn hV k hk => ?_⟩
  obtain ⟨C₀⟩ : Nonempty (G.Coloring Bool) :=
    (SimpleGraph.Colorable.toColoring hbip (by simp)) |> Nonempty.intro
  -- choose the smaller side
  obtain ⟨C, hcol, hC⟩ : ∃ C : V → Bool, (∀ u v, G.Adj u v → C u ≠ C v) ∧
      2 * #(univ.filter fun v => C v = false) ≤ Fintype.card V := by
    have h1 := card_filter_add_card_filter_not (s := (univ : Finset V)) (fun v => C₀ v = false)
    rw [card_univ] at h1
    by_cases h2 : 2 * #(univ.filter fun v => C₀ v = false) ≤ Fintype.card V
    · exact ⟨C₀, fun u v h => C₀.valid h, h2⟩
    · refine ⟨fun v => ! C₀ v, fun u v h h3 => C₀.valid h (by simpa using h3), ?_⟩
      have h3 : (univ.filter fun v => (! C₀ v) = false) = univ.filter fun v => ¬ C₀ v = false := by
        ext v; simp
      rw [h3]; omega
  have hs : (0 : ℝ) ≤ √((Fintype.card V : ℝ) / 2) := Real.sqrt_nonneg _
  by_cases hb : N₀ ≤ #(univ.filter fun v => C v = false)
  · refine hN₀ V G C hG hcol hdist hcn hb k (le_trans ?_ hk)
    gcongr
    rw [le_div_iff₀ (by norm_num), mul_comm]
    exact_mod_cast hC
  · refine win_side hG C hcol (by omega) ?_
    have h1 : (N₀ : ℝ) ≤ √((Fintype.card V : ℝ) / 2) := by
      apply Real.le_sqrt_of_sq_le
      rw [le_div_iff₀ (by norm_num)]
      have : ((2 * N₀ ^ 2 + 2 : ℕ) : ℝ) ≤ Fintype.card V := by exact_mod_cast hV
      push_cast at this; linarith
    have h2 : (N₀ : ℝ) ≤ k := by nlinarith
    have h3 : N₀ ≤ k := by exact_mod_cast h2
    omega

end Root

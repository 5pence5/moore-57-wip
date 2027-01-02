import Root.SrgNear

/-!
# Strongly regular graphs: `(1 + o(1)) √n` cops

`n = s²` and `s = exp y`.
-/

open Finset Filter Topology
open scoped Classical

set_option linter.unusedSectionVars false

namespace Root

open Cops Nib

variable {V : Type*} [Fintype V] {G : SimpleGraph V}

lemma mono {k m : ℕ} (hk : 0 < k) (hkm : k ≤ m) (h : CopsWin G k) : CopsWin G m := by
  obtain ⟨c, hc⟩ := h
  have : Nonempty (Fin k) := ⟨⟨0, hk⟩⟩
  exact copsWin_of_index (by simpa using hkm) c hc

lemma pow_le_exp {x : ℝ} (hx : x ≤ 1) (S : ℕ) : (1 - x) ^ S ≤ Real.exp (-(x * S)) := by
  calc (1 - x) ^ S ≤ Real.exp (-x) ^ S :=
        pow_le_pow_left₀ (by linarith) (Real.one_sub_le_exp_neg x) S
    _ = _ := by rw [← Real.exp_nat_mul]; ring_nf

section cases

variable {k a b : ℕ} {s y : ℝ}

/-- What is assumed in all cases. -/
structure Big (V : Type*) [Fintype V] (s y : ℝ) : Prop where
  card : (Fintype.card V : ℝ) = s ^ 2
  hexp : s = Real.exp y
  hy : 10 ^ 4 ≤ y
  hs : 10 ^ 4 * y ^ 8 ≤ s

lemma Big.pow (h : Big V s y) {i : ℕ} (hi : i ≤ 8) : 10 ^ 4 * y ^ i ≤ s :=
  le_trans (by have := h.hy; gcongr; linarith) h.hs

lemma case_huge (B : Big V s y) (hdeg : ∀ v, #(nb G v) = k) (hk : s * y ^ 2 ≤ k) {m : ℕ} (hm : s ≤ m) :
    CopsWin G m := by
  have hy := B.hy
  have hs := B.pow (i := 0) (by norm_num)
  have hy0 : 0 < y := by linarith
  have hs0 : 0 < s := by linarith
  have hV0 : (0 : ℝ) < Fintype.card V := by rw [B.card]; positivity
  have hV : 0 < Fintype.card V := Nat.cast_pos.1 hV0
  have hx : 0 < 4 * s / y := by positivity
  have hS := Nat.le_ceil (4 * s / y)
  have hS1 := (Nat.ceil_lt_add_one hx.le).le
  have hS0 : 0 < ⌈4 * s / y⌉₊ := Nat.ceil_pos.2 hx
  refine mono hS0 ?_ (dominate hdeg hV _ hS0 ?_)
  · have h1 : 4 * s / y ≤ s / 2 := by
      rw [div_le_div_iff₀ hy0 two_pos]; nlinarith
    have : ((⌈4 * s / y⌉₊ : ℕ) : ℝ) ≤ m := by linarith
    exact_mod_cast this
  · rw [B.card]
    have h2 : (k : ℝ) / s ^ 2 ≤ 1 := by
      obtain ⟨v⟩ : Nonempty V := Fintype.card_pos_iff.1 hV
      rw [← B.card, div_le_one hV0]
      have := card_le_univ (nb G v)
      rw [hdeg] at this; exact_mod_cast this
    have h3 : 4 * y ≤ k / s ^ 2 * ⌈4 * s / y⌉₊ := by
      calc 4 * y = s * y ^ 2 / s ^ 2 * (4 * s / y) := by field_simp
        _ ≤ _ := by gcongr
    calc s ^ 2 * (1 - k / s ^ 2) ^ ⌈4 * s / y⌉₊
        ≤ s ^ 2 * Real.exp (-(k / s ^ 2 * ⌈4 * s / y⌉₊)) := by
          gcongr; exact pow_le_exp h2 _
      _ ≤ s ^ 2 * Real.exp (-(4 * y)) := by gcongr
      _ = Real.exp (-(2 * y)) := by
          rw [B.hexp, ← Real.exp_nat_mul, ← Real.exp_add]; congr 1; push_cast; ring
      _ < 1 := by rw [Real.exp_lt_one_iff]; linarith

lemma Big.half (B : Big V s y) (hk : (k : ℝ) ≤ s * y ^ 2) :
    2 * ((k : ℝ) + 1) ≤ Fintype.card V := by
  have hs := B.pow (i := 0) (by norm_num)
  have h2 := B.pow (i := 2) (by norm_num)
  rw [B.card]
  have : s * (10 ^ 4 * y ^ 2) ≤ s * s := by gcongr; linarith
  nlinarith

lemma case_dense (B : Big V s y) (h : Par G k a b) (hcom : ∀ u v, ∃ w, Step G u w ∧ Step G w v)
    (hb : 0 < b) (hsk : s ≤ k) (hk : (k : ℝ) ≤ s * y ^ 2) (ha : s / y ^ 2 ≤ a) {m : ℕ}
    (hm : s ≤ m) : CopsWin G m := by
  have hy := B.hy
  have hs := B.pow (i := 5) (by norm_num)
  have hy0 : 0 < y := by linarith
  have hs0 : 0 < s := lt_of_lt_of_le (by positivity) hs
  have hk0 : (0 : ℝ) < k := by linarith
  have hx : 0 < 10 * y ^ 5 := by positivity
  have hS := Nat.le_ceil (10 * y ^ 5)
  have hS1 := (Nat.ceil_lt_add_one hx.le).le
  refine mono (Nat.succ_pos _) ?_ (dense h (Nat.cast_pos.1 hk0) hb hcom (B.half hk) ⌈10 * y ^ 5⌉₊ ?_)
  · have h1 : (1 : ℝ) ≤ y ^ 5 := one_le_pow₀ (by linarith)
    have : ((⌈10 * y ^ 5⌉₊ + 1 : ℕ) : ℝ) ≤ m := by push_cast; linarith
    exact_mod_cast this
  · rw [B.card]
    have h1 : 1 / (2 * y ^ 4) ≤ (a : ℝ) / (2 * k) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      rw [div_le_iff₀ (by positivity)] at ha
      have : s * y ^ 2 ≤ a * y ^ 2 * y ^ 2 := by gcongr
      nlinarith
    have h1' : (1 : ℝ) / (2 * y ^ 4) ≤ 1 := by
      rw [div_le_one (by positivity)]
      have : (1 : ℝ) ≤ y ^ 4 := one_le_pow₀ (by linarith)
      linarith
    have h2 : (a : ℝ) / (2 * k) ≤ 1 := by
      have hak : a ≤ k := by
        by_contra hc
        have : Nonempty V := Fintype.card_pos_iff.1 (Nat.cast_pos.1 (by rw [B.card]; positivity))
        obtain ⟨r⟩ := this
        obtain ⟨u, hu⟩ : (nb G r).Nonempty :=
          card_pos.1 (by rw [h.deg]; exact Nat.cast_pos.1 hk0)
        have h9 := card_le_card (show co G r u ⊆ nb G r from fun w hw =>
          mem_nb.2 (mem_co.1 hw).1)
        rw [h.adj r u (mem_nb.1 hu), h.deg] at h9
        exact hc h9
      have : (a : ℝ) ≤ k := by exact_mod_cast hak
      rw [div_le_one (by positivity)]; linarith
    have h3 : 5 * y ≤ a / (2 * k) * ⌈10 * y ^ 5⌉₊ := by
      calc 5 * y = 1 / (2 * y ^ 4) * (10 * y ^ 5) := by field_simp; norm_num
        _ ≤ _ := by gcongr
    calc (s ^ 2) ^ 2 * (1 - (a : ℝ) / (2 * k)) ^ ⌈10 * y ^ 5⌉₊
        ≤ (s ^ 2) ^ 2 * Real.exp (-(a / (2 * k) * ⌈10 * y ^ 5⌉₊)) := by
          gcongr; exact pow_le_exp h2 _
      _ ≤ (s ^ 2) ^ 2 * Real.exp (-(5 * y)) := by gcongr
      _ = Real.exp (-y) := by
          rw [B.hexp, ← Real.exp_nat_mul, ← Real.exp_nat_mul, ← Real.exp_add]; congr 1
          push_cast; ring
      _ < 1 := by rw [Real.exp_lt_one_iff]; linarith

lemma log_small (hy : 10 ^ 4 ≤ y) : 50 * Real.log y ≤ y := by
  have hy0 : 0 < y := by linarith
  have h1 : 100 ≤ √y := Real.le_sqrt_of_sq_le (by linarith)
  have h2 := Real.log_le_sub_one_of_pos (Real.sqrt_pos.2 hy0)
  rw [Real.log_sqrt hy0.le] at h2
  have h3 := Real.mul_self_sqrt hy0.le
  nlinarith

lemma case_middle (B : Big V s y) (h : Par G k a b) (hcom : ∀ u v, ∃ w, Step G u w ∧ Step G w v)
    (hsk : 4 * s ≤ k) (hk : (k : ℝ) ≤ s * y ^ 2) (ha : (a : ℝ) ≤ s / y ^ 2) {m : ℕ}
    (hm : s ≤ m) : CopsWin G m := by
  have hy := B.hy
  have hs3 := B.pow (i := 3) (by norm_num)
  have hs2 := B.pow (i := 2) (by norm_num)
  have hs1 := B.pow (i := 1) (by norm_num)
  have hy0 : 0 < y := by linarith
  have hs0 : 0 < s := lt_of_lt_of_le (by positivity) hs1
  have hk0 : (0 : ℝ) < k := by linarith
  have hV0 : (0 : ℝ) < Fintype.card V := by rw [B.card]; positivity
  obtain ⟨x, hx⟩ : ∃ x, x = (k : ℝ) / s := ⟨_, rfl⟩
  have hkx : (k : ℝ) = x * s := by rw [hx]; field_simp
  have hx4 : 4 ≤ x := by rw [hx, le_div_iff₀ hs0]; exact hsk
  have hxy : x ≤ y ^ 2 := by rw [hx, div_le_iff₀ hs0]; linarith
  have hx0 : 0 < x := by linarith
  have hlx0 : 0 ≤ Real.log x := Real.log_nonneg (by linarith)
  have hlx : 25 * Real.log x ≤ y := by
    have h1 := Real.log_le_log hx0 hxy
    rw [Real.log_pow] at h1
    have h2 := log_small hy
    push_cast at h1; linarith
  -- the number of cops that move at random
  set z := 2 * (s / x) * Real.log x * (50 / 49) + 4 * y with hz
  have hz0 : 0 < z := by positivity
  have hS := Nat.le_ceil z
  have hS1 := (Nat.ceil_lt_add_one hz0.le).le
  have hw0 : 0 ≤ s / x + 1 := by positivity
  have hm2 := Nat.le_ceil (s / x + 1)
  have hm3 := (Nat.ceil_lt_add_one hw0).le
  have hS0 : 0 < ⌈z⌉₊ := Nat.ceil_pos.2 hz0
  have hbk : 49 / 50 * (x / s) ≤ (b : ℝ) / k := by
    have h1 := h.par
    have h2 := B.half hk
    have h3 : (a : ℝ) + 1 ≤ 1 / 50 * k := by
      have h4 : s / y ^ 2 ≤ s / 10 ^ 4 := by
        gcongr
        nlinarith
      linarith
    have h5 : 49 / 50 * (k : ℝ) * k ≤ b * Fintype.card V := by
      calc 49 / 50 * (k : ℝ) * k ≤ (k - 1 - a) * k := by gcongr; linarith
        _ = b * (Fintype.card V - k - 1) := by linarith
        _ ≤ _ := by gcongr; linarith
    rw [B.card] at h5
    have h6 : x / s = k / s ^ 2 := by rw [hkx]; field_simp
    rw [h6, le_div_iff₀ hk0, ← mul_div_assoc, div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    exact h5
  refine mono (Nat.add_pos_left hS0 _) ?_ (middle h (Nat.cast_pos.1 hk0) (Nat.cast_pos.1 hV0) hcom
    ⌈z⌉₊ ⌈s / x + 1⌉₊ hS0 (y / 4 + 1) (4 * y) ?_ ?_ ?_)
  · -- the total
    have h1 : 1 + 2 * Real.log x ≤ 95 / 100 * x := by
      have h2 : Real.log x ≤ Real.log 4 + (x / 4 - 1) := by
        have h3 := Real.log_le_sub_one_of_pos (show 0 < x / 4 by positivity)
        rw [Real.log_div hx0.ne' (by norm_num)] at h3
        linarith
      have h3 : Real.log 4 = 2 * Real.log 2 := by
        rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; norm_num
      have h4 := Real.log_two_lt_d9
      norm_num at h4
      linarith
    have h2 : s / x + 2 * (s / x) * Real.log x ≤ 95 / 100 * s := by
      calc _ = s / x * (1 + 2 * Real.log x) := by ring
        _ ≤ s / x * (95 / 100 * x) := by gcongr
        _ = _ := by field_simp
    have h3 : 0 ≤ s / x := by positivity
    have : ((⌈z⌉₊ + ⌈s / x + 1⌉₊ : ℕ) : ℝ) ≤ m := by
      push_cast
      nlinarith
    exact_mod_cast this
  · -- few cops near any vertex
    rw [B.card]
    have h1 : ((k : ℝ) + 1) / s ^ 2 ≤ 2 * (x / s) := by
      rw [div_le_iff₀ (by positivity), hkx]
      have : 2 * (x / s) * s ^ 2 = 2 * (x * s) := by field_simp
      rw [this]; nlinarith
    calc (⌈z⌉₊ : ℝ) * ((k + 1) / s ^ 2) ≤ (z + 1) * (2 * (x / s)) := by gcongr
      _ = 4 * (50 / 49) * Real.log x + 2 * x * (4 * y + 1) / s := by rw [hz]; field_simp; ring
      _ ≤ y / 4 + 1 := by
          have h2 : 2 * x * (4 * y + 1) / s ≤ 1 := by
            rw [div_le_one hs0]
            calc 2 * x * (4 * y + 1) ≤ 2 * y ^ 2 * (5 * y) := by gcongr; linarith
              _ ≤ s := by nlinarith [pow_pos hy0 3]
          linarith
  · rw [B.card, B.hexp, ← Real.exp_nat_mul, ← Real.exp_add, Real.exp_lt_one_iff]
    push_cast; linarith
  · refine le_trans ?_ hm2
    gcongr
    have h1 : 2 * Real.log x ≤ b / k * (⌈z⌉₊ - 4 * y) := by
      calc 2 * Real.log x = 49 / 50 * (x / s) * (2 * (s / x) * Real.log x * (50 / 49)) := by
            field_simp
        _ ≤ _ := by gcongr; rw [hz] at hS; linarith
    calc (k : ℝ) * Real.exp (-(b / k * (⌈z⌉₊ - 4 * y))) ≤ x * s * Real.exp (-(2 * Real.log x)) := by
          rw [hkx]; rw [hkx] at h1; gcongr
      _ = s / x := by
          rw [Real.exp_neg, two_mul, Real.exp_add, Real.exp_log hx0]; field_simp

end cases

/-- **Strongly regular graphs.** For every `η > 0`, every large enough connected strongly regular
graph on `n` vertices is won by any `m ≥ (1 + η) √n` cops. -/
theorem copsWin_srg (η : ℝ) (hη : 0 < η) : ∃ N₀ : ℕ,
    ∀ (V : Type*) [Fintype V] (G : SimpleGraph V) (n k a b : ℕ), G.Connected →
      G.IsSRGWith n k a b → N₀ ≤ n → ∀ m : ℕ, (1 + η) * √n ≤ m → CopsWin G m := by
  set ε := min (1 / 2) (η / 200) with hεd
  have hε : 0 < ε := by positivity
  have hεη : ε ≤ η / 200 := min_le_right _ _
  obtain ⟨κ₀, hκ₀, hnear⟩ := near hε (min_le_left _ _) 32
  have hlog : Tendsto (fun n : ℕ => Real.log √n) atTop atTop :=
    Real.tendsto_log_atTop.comp (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)
  have hpow : ∀ᶠ n : ℕ in atTop, 10 ^ 4 * (Real.log √n) ^ 8 ≤ √n := by
    have h1 := (Real.isLittleO_pow_log_id_atTop (n := 8)).bound (show (0 : ℝ) < 1 / 10 ^ 4 by positivity)
    have h2 := (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop).eventually h1
    filter_upwards [h2, hlog.eventually_ge_atTop 0] with n h3 h4
    simp only [Function.comp, id, Real.norm_eq_abs] at h3
    rw [abs_of_nonneg (by positivity), abs_of_nonneg (Real.sqrt_nonneg _)] at h3
    linarith
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.1 (hpow.and ((hlog.eventually_ge_atTop (10 ^ 4)).and
    ((hlog.eventually_ge_atTop (4 / ε ^ 2)).and ((hlog.eventually_ge_atTop (4 / κ₀)).and
      (hlog.eventually_ge_atTop (400 / η))))))
  refine ⟨max N₀ 2, fun V _ G n k a b hG hsrg hn m hm => ?_⟩
  obtain ⟨h1, h2, h3, h4, h5⟩ := hN₀ n ((le_max_left _ _).trans hn)
  have hn2 : 2 ≤ n := (le_max_right _ _).trans hn
  set s := √(n : ℝ) with hs
  set y := Real.log s with hy
  have hs0 : 0 < s := Real.sqrt_pos.2 (by exact_mod_cast (by omega : 0 < n))
  have hy0 : 0 < y := by linarith
  have B : Big V s y := ⟨by rw [hsrg.card, hs, Real.sq_sqrt (Nat.cast_nonneg _)],
    (Real.exp_log hs0).symm, h2, h1⟩
  have hsm : s ≤ m := by nlinarith
  have hV : 1 < Fintype.card V := by rw [hsrg.card]; omega
  have hcoe : ∀ u v, #(co G u v) = Fintype.card (G.commonNeighbors u v) := by
    intro u v
    rw [← Set.toFinset_card]; congr 1; ext w
    simp [mem_co, SimpleGraph.mem_commonNeighbors, G.adj_comm]
  have hdeg : ∀ v, #(nb G v) = k := by
    intro v
    rw [← hsrg.regular v, ← SimpleGraph.card_neighborFinset_eq_degree]; congr 1; ext w; simp [nb]
  have hadj : ∀ u v, G.Adj u v → #(co G u v) = a := fun u v h => by
    rw [hcoe, ← hsrg.of_adj u v h]
  have hnon : ∀ u v, u ≠ v → ¬ G.Adj u v → #(co G u v) = b := fun u v huv h => by
    rw [hcoe, ← hsrg.of_not_adj huv h]
  have : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.1 hV
  obtain ⟨v₀⟩ : Nonempty V := inferInstance
  obtain ⟨u₀, hu₀⟩ := hG.preconnected.exists_adj_of_nontrivial v₀
  have hak : a + 1 ≤ k := by
    have h6 : insert u₀ (co G v₀ u₀) ⊆ nb G v₀ := by
      intro w hw
      rcases mem_insert.1 hw with rfl | hw
      · exact mem_nb.2 hu₀
      · exact mem_nb.2 (mem_co.1 hw).1
    have h7 := card_le_card h6
    rw [card_insert_of_notMem (fun h => (mem_co.1 h).2.ne rfl), hadj _ _ hu₀, hdeg] at h7
    exact h7
  have hkn : k + 1 ≤ n := by
    have h7 := card_le_univ (insert v₀ (nb G v₀))
    rw [card_insert_of_notMem (fun h => (mem_nb.1 h).ne rfl), hdeg, hsrg.card] at h7
    exact h7
  have hpar : (k : ℝ) * (k - 1 - a) = b * (Fintype.card V - k - 1) := by
    have h6 := hsrg.param_eq G (by omega)
    obtain ⟨c, hc⟩ := Nat.exists_eq_add_of_le hak
    obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hkn
    have h7 : k - a - 1 = c := by omega
    have h8 : n - k - 1 = d := by omega
    rw [h7, h8] at h6
    have h9 : (k : ℝ) * c = d * b := by exact_mod_cast h6
    have h10 : (k : ℝ) - 1 - a = c := by rw [hc]; push_cast; ring
    have h11 : (Fintype.card V : ℝ) - k - 1 = d := by rw [hsrg.card, hd]; push_cast; ring
    rw [h10, h11, h9]; ring
  have h : Par G k a b := ⟨hdeg, hadj, hnon, hpar⟩
  rcases Nat.eq_zero_or_pos b with hb | hb
  · -- no two vertices at distance two
    have h6 : ∀ u v, G.Reachable u v → Step G u v := by
      intro u v huv
      obtain ⟨p⟩ := huv
      induction p with
      | nil => exact Or.inl rfl
      | @cons u v w h7 _ ih =>
        by_contra h8
        have h9 := hnon u w (fun h => h8 (Or.inl h)) (fun h => h8 (Or.inr h))
        rw [hb, card_eq_zero] at h9
        rcases ih with h10 | h10
        · exact h8 (Or.inr (h10 ▸ h7))
        · exact notMem_empty v (h9 ▸ mem_co.2 ⟨h7, h10⟩)
    have hm1 : 1 ≤ m := by
      have h7 : (0 : ℝ) < m := hs0.trans_le hsm
      exact_mod_cast h7
    exact mono one_pos hm1 ⟨fun _ => v₀, fun r => Win.capture _ _ 0 (h6 _ _ (hG.preconnected _ _))⟩
  have hcom : ∀ u v, ∃ w, Step G u w ∧ Step G w v := by
    intro u v
    by_cases h6 : Step G u v
    · exact ⟨v, h6, Or.inl rfl⟩
    · have h7 := hnon u v (fun h => h6 (Or.inl h)) (fun h => h6 (Or.inr h))
      obtain ⟨w, hw⟩ := card_pos.1 (h7 ▸ hb)
      exact ⟨w, Or.inr (mem_co.1 hw).1, Or.inr (mem_co.1 hw).2⟩
  by_cases hks : (k : ℝ) ≤ s
  · refine win_small hG hcom v₀ hV ?_
    rw [hdeg]; exact_mod_cast hks.trans hsm
  push Not at hks
  by_cases hk1 : s * y ^ 2 ≤ k
  · exact case_huge B hdeg hk1 hsm
  push Not at hk1
  by_cases ha : s / y ^ 2 ≤ a
  · exact case_dense B h hcom hb hks.le hk1.le ha hsm
  push Not at ha
  by_cases hk4 : 4 * s ≤ k
  · exact case_middle B h hcom hk4 hk1.le ha.le hsm
  push Not at hk4
  -- the main case
  have hb32 : (b : ℝ) ≤ 32 := by
    have h6 := B.half hk1.le
    have h7 : (b : ℝ) * (s ^ 2 / 2) ≤ 16 * s ^ 2 := by
      calc (b : ℝ) * (s ^ 2 / 2) ≤ b * (Fintype.card V - k - 1) := by
            gcongr; rw [← B.card]; linarith
        _ = k * (k - 1 - a) := h.par.symm
        _ ≤ (4 * s) * (4 * s) := by
            have h8 : (k : ℝ) - 1 - a ≤ 4 * s := by
              have : (0 : ℝ) ≤ a := Nat.cast_nonneg _
              linarith
            calc (k : ℝ) * (k - 1 - a) ≤ k * (4 * s) := by gcongr
              _ ≤ _ := by gcongr
        _ = _ := by ring
    have h8 : 0 < s ^ 2 := by positivity
    nlinarith
  have hs2 := B.pow (i := 2) (by norm_num)
  have hs1 := B.pow (i := 1) (by norm_num)
  have hM : 32 ≤ s / y ^ 2 := by rw [le_div_iff₀ (by positivity)]; nlinarith [sq_nonneg y]
  have hMs : s / y ^ 2 / s = 1 / y ^ 2 := by field_simp
  have ht : (3 * y + 16) * (1 / y ^ 2) ≤ 4 / y := by
    rw [mul_one_div, div_le_div_iff₀ (by positivity) hy0]; nlinarith
  have hyη : 4 / y ≤ η / 100 := by
    rw [div_le_iff₀ hη] at h5
    rw [div_le_div_iff₀ hy0 (by norm_num)]; linarith
  rw [div_le_iff₀ (by positivity)] at h3
  have hηs : 400 ≤ η * s := by
    rw [div_le_iff₀ hη] at h5
    nlinarith
  refine hnear V G k a b s (3 * y + 16) (s / y ^ 2) h hcom B.card (by linarith) ?_ (by linarith)
    hks.le hk4.le (by exact_mod_cast hb32) (by linarith) ha.le (by linarith) ?_ ?_ m ?_
  · have h6 : ε ^ 2 ≤ ε := by
      have : ε ≤ 1 := (min_le_left _ _).trans (by norm_num)
      nlinarith
    nlinarith
  · rw [hMs]
    have h6 : s ^ 2 * Real.exp (-(ε ^ 2 / (1 / y ^ 2))) ≤ Real.exp (-y) := by
      rw [B.hexp, ← Real.exp_nat_mul, ← Real.exp_add]
      refine Real.exp_le_exp.2 ?_
      have h7 : ε ^ 2 / (1 / y ^ 2) = y * ε ^ 2 * y := by field_simp
      rw [h7]; push_cast; nlinarith
    have h7 : s ^ 2 * Real.exp (2 * 8 - (3 * y + 16)) = Real.exp (-y) := by
      rw [B.hexp, ← Real.exp_nat_mul, ← Real.exp_add]; congr 1; push_cast; ring
    have h8 : Real.exp (-y) ≤ 1 / 4 := by
      rw [Real.exp_neg, ← one_div]
      have := Real.add_one_le_exp y
      exact one_div_le_one_div_of_le (by norm_num) (by linarith)
    refine (add_le_add h6 h7.le).trans_lt ?_
    linarith
  · rw [hMs]
    refine ht.trans ?_
    rw [div_le_iff₀ hκ₀] at h4
    rw [div_le_iff₀ hy0]; linarith
  · rw [hMs]
    refine le_trans ?_ hm
    have h6 : (12 * ε + 6 * ((3 * y + 16) * (1 / y ^ 2))) * (4 * s)
        ≤ (12 * (η / 200) + 6 * (η / 100)) * (4 * s) := by
      gcongr; exact ht.trans hyη
    nlinarith

end Root

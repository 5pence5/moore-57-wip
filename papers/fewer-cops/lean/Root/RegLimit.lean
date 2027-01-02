import Root.RegNear
import Root.SrgLimit

/-!
# Regular graphs of diameter two: `(1 + o(1)) √n` cops

Any two vertices may share up to `√n / (ln n)²` neighbours.
-/

open Finset Filter Topology
open scoped Classical

set_option linter.unusedSectionVars false

namespace Root

open Cops Nib

variable {V : Type*} [Fintype V] {G : SimpleGraph V}

/-- Every cop moves to a random neighbour. -/
theorem reg_middle {k : ℕ} (hdeg : ∀ v, #(nb G v) = k) (hk : 0 < k) (hV : 0 < Fintype.card V)
    (hcom : ∀ u v, ∃ w, Step G u w ∧ Step G w v) (S m : ℕ) (hS0 : 0 < S) (M ε : ℝ) (hM : 0 < M)
    (hε : 0 < ε) (hε1 : ε ≤ 1) (hεk : 1 ≤ ε * k) (hco : ∀ u v, u ≠ v → (#(co G u v) : ℝ) ≤ M)
    (hT : Fintype.card V * Real.exp (-(ε ^ 2 / (Fintype.card V * M / (S * k ^ 2)))) < 1)
    (hm : k * Real.exp (-((1 - 3 * ε) * (S * k / Fintype.card V))) + 1 ≤ m) : CopsWin G (S + m) := by
  set n : ℝ := ((Fintype.card V : ℕ) : ℝ) with hnd
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
  have hSr : (0 : ℝ) < S := by exact_mod_cast hS0
  have hn0 : (0 : ℝ) < n := Nat.cast_pos.2 hV
  have : Nonempty V := Fintype.card_pos_iff.1 hV
  have hm0 : ∀ p q, 0 ≤ mv G k p q := by intro p q; unfold mv; split_ifs <;> positivity
  let X : V → V → ℝ := fun u p =>
    n / (S * k) * if p ≠ u then #(co G p u) * (1 / (k : ℝ)) else 0
  obtain ⟨P, hP, -⟩ := places' (J' := Empty) (fun _ : V => 1 / n) (fun _ => by positivity)
    (by rw [sum_const, card_univ, nsmul_eq_mul, ← hnd]; field_simp) S hS0 X
    (n * M / (S * k ^ 2)) ε (by positivity) hε hε1
    (fun u p => by simp only [X]; split_ifs <;> positivity)
    (fun u p => by
      have h1 : (if p ≠ u then #(co G p u) * (1 / (k : ℝ)) else 0) ≤ M * (1 / k) := by
        split_ifs with h1
        · gcongr; exact hco p u h1
        · positivity
      calc X u p ≤ n / (S * k) * (M * (1 / k)) := by simp only [X]; gcongr
        _ = _ := by field_simp)
    (fun u => by
      have h1 : ∑ p, 1 / n * X u p = 1 / n * (n / (S * k) * (k - 1)) := by
        rw [← mul_sum, ← mul_sum, sum_mass hdeg hk]
      rw [h1]
      calc 1 - ε ≤ (k - 1) / k := by rw [le_div_iff₀ hk0]; linarith
        _ = _ := by field_simp
        _ ≤ _ := le_rfl)
    (fun q => q.elim) (fun q => q.elim) (fun q => q.elim) (fun q => q.elim) (fun q => q.elim)
    (fun q => q.elim) (by simpa using hT)
  have : Nonempty (Fin S) := ⟨⟨0, hS0⟩⟩
  refine copsWin_of_index (ι := Fin S ⊕ Fin m) (by simp)
    (Sum.elim P fun _ => Classical.arbitrary V) fun r => ?_
  have hm1 : ∀ p, ∑ q, mv G k p q = 1 := by
    intro p; unfold mv
    have := hdeg p
    rw [nb] at this
    rw [← sum_filter, sum_const, nsmul_eq_mul, this]; field_simp
  obtain ⟨f, hf1, hf2⟩ := pick (fun i q => mv G k (P i) q) (fun i q => hm0 _ _) (fun i => hm1 _)
    (nb G r) (Step G)
  refine finish hcom P _ r f (fun i => Or.inr ?_) ?_
  · by_contra hc; exact hf1 i (by simp [mv, hc])
  refine le_trans ?_ hm
  gcongr
  refine hf2.trans ?_
  have hpr : ∀ u, ∏ i, ∑ q, mv G k (P i) q * (if Step G q u then (0 : ℝ) else 1)
      ≤ Real.exp (-((1 - 3 * ε) * (S * k / n))) := by
    intro u
    have h1 : ∏ i, ∑ q, mv G k (P i) q * (if Step G q u then (0 : ℝ) else 1)
        ≤ ∏ i, Real.exp (-(if P i ≠ u then #(co G (P i) u) * (1 / (k : ℝ)) else 0)) := by
      refine prod_le_prod₀ (fun i _ => ?_) (fun i _ => ?_)
      · exact sum_nonneg fun q _ => mul_nonneg (hm0 _ _) (by split_ifs <;> norm_num)
      · refine (miss_le _ (hm1 _) _).trans (Real.exp_le_exp.2 (neg_le_neg ?_))
        have h2 : #(co G (P i) u) * (1 / (k : ℝ)) ≤ ∑ q, if Step G q u then mv G k (P i) q else 0 := by
          rw [← sum_mv]
          refine sum_le_sum fun q _ => ?_
          by_cases h3 : G.Adj q u
          · have h4 : Step G q u := Or.inr h3
            simp [h3, h4]
          · rw [ite_eq_right h3]; split_ifs <;> [exact hm0 _ _; rfl]
        refine le_trans ?_ h2
        split_ifs <;> [rfl; positivity]
    refine h1.trans ?_
    rw [← Real.exp_sum, sum_neg_distrib]
    refine Real.exp_le_exp.2 (neg_le_neg ?_)
    have h2 := hP u
    simp only [X] at h2
    rw [← mul_sum] at h2
    calc (1 - 3 * ε) * (S * k / n) ≤ n / (S * k)
          * (∑ i, if P i ≠ u then #(co G (P i) u) * (1 / (k : ℝ)) else 0) * (S * k / n) := by gcongr
      _ = _ := by field_simp
  refine (sum_le_sum fun u _ => hpr u).trans (le_of_eq ?_)
  rw [sum_const, nsmul_eq_mul, hdeg]

lemma case_reg_middle {k : ℕ} {s y : ℝ} (B : Big V s y) (hdeg : ∀ v, #(nb G v) = k)
    (hcom : ∀ u v, ∃ w, Step G u w ∧ Step G w v)
    (hsk : 4 * s ≤ k) (hk : (k : ℝ) ≤ s * y ^ 2)
    (hco : ∀ u v, u ≠ v → (#(co G u v) : ℝ) ≤ s / y ^ 2) {m : ℕ} (hm : s ≤ m) : CopsWin G m := by
  have hy := B.hy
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
  have hlx1 : 1 ≤ Real.log x := by
    rw [Real.le_log_iff_exp_le hx0]
    linarith [Real.exp_one_lt_d9]
  set z := 2 * (s / x) * Real.log x * (50 / 49) with hz
  have hz0 : 0 < z := by positivity
  have hS := Nat.le_ceil z
  have hS1 := (Nat.ceil_lt_add_one hz0.le).le
  have hw0 : 0 ≤ s / x + 1 := by positivity
  have hm2 := Nat.le_ceil (s / x + 1)
  have hm3 := (Nat.ceil_lt_add_one hw0).le
  have hS0 : 0 < ⌈z⌉₊ := Nat.ceil_pos.2 hz0
  have hSr : (0 : ℝ) < ⌈z⌉₊ := by exact_mod_cast hS0
  refine mono (Nat.add_pos_left hS0 _) ?_ (reg_middle hdeg (Nat.cast_pos.1 hk0) (Nat.cast_pos.1 hV0)
    hcom ⌈z⌉₊ ⌈s / x + 1⌉₊ hS0 (s / y ^ 2) (1 / 150) (by positivity) (by norm_num) (by norm_num)
    (by linarith) hco ?_ ?_)
  · have h1 : 1 + 2 * Real.log x ≤ 95 / 100 * x := by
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
  · rw [B.card]
    have h1 : s ^ 2 * (s / y ^ 2) / (⌈z⌉₊ * (k : ℝ) ^ 2) ≤ 1 / (8 * y ^ 2) := by
      have h2 : 2 * (s / x) ≤ ⌈z⌉₊ := by
        refine le_trans ?_ hS
        have h3 : 0 ≤ s / x := by positivity
        rw [hz]; nlinarith
      calc _ ≤ s ^ 2 * (s / y ^ 2) / (2 * (s / x) * (k : ℝ) ^ 2) := by gcongr
        _ = 1 / (2 * x * y ^ 2) := by rw [hkx]; field_simp
        _ ≤ _ := by
          refine one_div_le_one_div_of_le (by positivity) ?_
          have : 0 < y ^ 2 := by positivity
          nlinarith
    have h2 : 3 * y ≤ (1 / 150) ^ 2 / (s ^ 2 * (s / y ^ 2) / (⌈z⌉₊ * (k : ℝ) ^ 2)) := by
      calc 3 * y ≤ (1 / 150) ^ 2 / (1 / (8 * y ^ 2)) := by
            have : (1 / 150 : ℝ) ^ 2 / (1 / (8 * y ^ 2)) = 8 / 22500 * y * y := by
              field_simp; norm_num
            rw [this]; nlinarith
        _ ≤ _ := by gcongr
    calc _ ≤ s ^ 2 * Real.exp (-(3 * y)) := by gcongr
      _ = Real.exp (-y) := by
          rw [B.hexp, ← Real.exp_natCast_mul, ← Real.exp_add]; congr 1; push_cast; ring
      _ < 1 := by rw [Real.exp_lt_one_iff]; linarith
  · refine le_trans ?_ hm2
    gcongr
    rw [B.card]
    have h1 : 2 * Real.log x ≤ (1 - 3 * (1 / 150)) * (⌈z⌉₊ * k / s ^ 2) := by
      calc 2 * Real.log x = (1 - 3 * (1 / 150)) * (z * k / s ^ 2) := by
            rw [hkx, hz]; field_simp; norm_num
        _ ≤ _ := by gcongr
    calc _ ≤ (k : ℝ) * Real.exp (-(2 * Real.log x)) := by gcongr
      _ = s / x := by
          rw [Real.exp_neg, two_mul, Real.exp_add, Real.exp_log hx0, hkx]; field_simp

/-- **Regular graphs.** For every `η > 0`, every large enough connected regular graph on `n`
vertices, of diameter at most two, in which any two different vertices have at most
`√n / (ln n)²` common neighbours, is won by any `m ≥ (1 + η) √n` cops. -/
theorem copsWin_regular (η : ℝ) (hη : 0 < η) : ∃ N₀ : ℕ,
    ∀ (V : Type*) [Fintype V] (G : SimpleGraph V) (k : ℕ), G.Connected →
      (∀ u v, G.dist u v ≤ 2) → G.IsRegularOfDegree k →
      (∀ u v, u ≠ v → ((G.commonNeighbors u v).ncard : ℝ)
        ≤ √(Fintype.card V) / Real.log (Fintype.card V) ^ 2) →
      N₀ ≤ Fintype.card V →
      ∀ m : ℕ, (1 + η) * √(Fintype.card V) ≤ m → CopsWin G m := by
  set ε := min (1 / 12) (η / 400) with hεd
  have hε : 0 < ε := by positivity
  have hεη : ε ≤ η / 400 := min_le_right _ _
  have hε12 : ε ≤ 1 / 12 := min_le_left _ _
  obtain ⟨L, hL⟩ := exists_nat_gt (512 / η)
  have hL0 : (0 : ℝ) < L := lt_trans (by positivity) hL
  obtain ⟨κ₀, hκ₀, hnear⟩ := reg_near hε hε12 L (by exact_mod_cast hL0)
  have hlog : Tendsto (fun n : ℕ => Real.log √n) atTop atTop :=
    Real.tendsto_log_atTop.comp (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)
  have hpow : ∀ᶠ n : ℕ in atTop, 10 ^ 4 * (Real.log √n) ^ 8 ≤ √n := by
    have h1 := (Real.isLittleO_pow_log_id_atTop (n := 8)).bound
      (show (0 : ℝ) < 1 / 10 ^ 4 by positivity)
    have h2 := (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop).eventually h1
    filter_upwards [h2, hlog.eventually_ge_atTop 0] with n h3 h4
    simp only [Function.comp, id, Real.norm_eq_abs] at h3
    rw [abs_of_nonneg (by positivity), abs_of_nonneg (Real.sqrt_nonneg _)] at h3
    linarith
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.1 (hpow.and ((hlog.eventually_ge_atTop (10 ^ 4)).and
    ((hlog.eventually_ge_atTop (8 / ε ^ 2)).and ((hlog.eventually_ge_atTop (4 / κ₀)).and
      (hlog.eventually_ge_atTop (256 / η))))))
  refine ⟨max N₀ 2, fun V _ G k hG hdist hreg hcn hn m hm => ?_⟩
  obtain ⟨h1, h2, h3, h4, h5⟩ := hN₀ (Fintype.card V) ((le_max_left _ _).trans hn)
  have hn2 : 2 ≤ Fintype.card V := (le_max_right _ _).trans hn
  have hlogn : Real.log (Fintype.card V) = 2 * Real.log √(Fintype.card V) := by
    rw [Real.log_sqrt (Nat.cast_nonneg _)]; ring
  rw [hlogn] at hcn
  set s := √(Fintype.card V : ℝ) with hs
  set y := Real.log s with hy
  have hs0 : 0 < s := Real.sqrt_pos.2 (by exact_mod_cast (by omega : 0 < Fintype.card V))
  have hy0 : 0 < y := by linarith
  have B : Big V s y := ⟨by rw [hs, Real.sq_sqrt (Nat.cast_nonneg _)],
    (Real.exp_log hs0).symm, h2, h1⟩
  have hsm : s ≤ m := by nlinarith
  have hV : 1 < Fintype.card V := by omega
  have hdeg : ∀ v, #(nb G v) = k := by
    intro v
    rw [← hreg v, ← SimpleGraph.card_neighborFinset_eq_degree]; congr 1; ext w; simp [nb]
  have hco : ∀ u v, u ≠ v → (#(co G u v) : ℝ) ≤ s / y ^ 2 := by
    intro u v huv
    have h6 : #(co G u v) = (G.commonNeighbors u v).ncard := by
      rw [← Set.ncard_coe_finset]; congr 1; ext w
      simp [mem_co, SimpleGraph.mem_commonNeighbors, G.adj_comm]
    rw [h6]
    refine (hcn u v huv).trans ?_
    gcongr; linarith
  have hcom : ∀ u v, ∃ w, Step G u w ∧ Step G w v := by
    intro u v
    obtain ⟨p, hp⟩ := hG.exists_walk_length_eq_dist u v
    have h7 := hdist u v
    rw [← hp] at h7
    match p, h7 with
    | .nil, _ => exact ⟨u, Or.inl rfl, Or.inl rfl⟩
    | .cons h .nil, _ => exact ⟨v, Or.inr h, Or.inl rfl⟩
    | .cons h (.cons h' .nil), _ => exact ⟨_, Or.inr h, Or.inr h'⟩
  have : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.1 hV
  obtain ⟨v₀⟩ : Nonempty V := inferInstance
  by_cases hks : (k : ℝ) ≤ s
  · refine win_small hG hcom v₀ hV ?_
    rw [hdeg]; exact_mod_cast hks.trans hsm
  push Not at hks
  by_cases hk1 : s * y ^ 2 ≤ k
  · exact case_huge B hdeg hk1 hsm
  push Not at hk1
  by_cases hk4 : 4 * s ≤ k
  · exact case_reg_middle B hdeg hcom hk4 hk1.le hco hsm
  push Not at hk4
  have hs2 := B.pow (i := 2) (by norm_num)
  have hs1 := B.pow (i := 1) (by norm_num)
  have hM : 1 ≤ s / y ^ 2 := by rw [le_div_iff₀ (by positivity)]; nlinarith [sq_nonneg y]
  have hMs : s / y ^ 2 / s = 1 / y ^ 2 := by field_simp
  have hMs' : 2 * (s / y ^ 2) / s = 2 / y ^ 2 := by field_simp
  have ht : (3 * y + 8) * (1 / y ^ 2) ≤ 4 / y := by
    rw [mul_one_div, div_le_div_iff₀ (by positivity) hy0]; nlinarith
  rw [div_le_iff₀ (by positivity)] at h3
  rw [div_le_iff₀ hη] at h5
  have hyη : 4 / y ≤ η / 64 := by rw [div_le_div_iff₀ hy0 (by norm_num)]; linarith
  have hηs : 104 * y + 400 ≤ η * s := by
    have h6 : 256 * (10 ^ 4 * y) ≤ y * η * (10 ^ 4 * y) := by gcongr
    have h7 : η * (10 ^ 4 * y ^ 2) ≤ η * s := by gcongr
    nlinarith
  refine hnear V G k s (3 * y + 8) (s / y ^ 2) hcom hdeg B.card (by linarith) ?_ (by linarith)
    hks.le hk4.le hM hco ?_ ?_ m ?_
  · have h6 : ε ^ 2 ≤ ε := by nlinarith
    nlinarith
  · rw [hMs']
    have h6 : s ^ 2 * Real.exp (-(ε ^ 2 / (2 / y ^ 2))) ≤ Real.exp (-y) := by
      rw [B.hexp, ← Real.exp_natCast_mul, ← Real.exp_add]
      refine Real.exp_le_exp.2 ?_
      have h7 : ε ^ 2 / (2 / y ^ 2) = y * ε ^ 2 * y / 2 := by field_simp
      rw [h7]; push_cast; nlinarith
    have h7 : s ^ 2 * Real.exp (8 - (3 * y + 8)) = Real.exp (-y) := by
      rw [B.hexp, ← Real.exp_natCast_mul, ← Real.exp_add]; congr 1; push_cast; ring
    have h8 : Real.exp (-y) ≤ 1 / 4 := by
      rw [Real.exp_neg, ← one_div]
      have := Real.add_one_le_exp y
      exact one_div_le_one_div_of_le (by norm_num) (by linarith)
    rw [h7]
    linarith
  · rw [hMs]
    refine ht.trans ?_
    rw [div_le_iff₀ hκ₀] at h4
    rw [div_le_iff₀ hy0]; linarith
  · rw [hMs]
    refine le_trans ?_ hm
    have h6 : 32 * s / L ≤ η / 16 * s := by
      rw [div_le_iff₀ hL0]
      rw [div_lt_iff₀ hη] at hL
      nlinarith
    have h7 : 4 * s * ((3 * y + 8) * (1 / y ^ 2)) ≤ 4 * s * (η / 64) := by
      gcongr; exact ht.trans hyη
    have h8 : (0 : ℝ) ≤ 2 * (32 * s / L + 2 + (3 * y + 8))
        + 4 * s * ((3 * y + 8) * (1 / y ^ 2)) := by positivity
    have h9 : ε * (2 * (32 * s / L + 2 + (3 * y + 8))
        + 4 * s * ((3 * y + 8) * (1 / y ^ 2))) ≤ 1 / 12 * (2 * (32 * s / L + 2 + (3 * y + 8))
        + 4 * s * ((3 * y + 8) * (1 / y ^ 2))) := by gcongr
    have h10 : (1 + ε) * (s * (1 + 24 * ε) / 2) ≤ s / 2 + 27 / 2 * (ε * s) := by
      have : ε * (ε * s) ≤ 1 / 12 * (ε * s) := by gcongr
      nlinarith
    have h11 : ε * s ≤ η / 400 * s := by gcongr
    have h12 : (1 + ε) * (s * (1 + 24 * ε) / 2 + 2 * (32 * s / L + 2 + (3 * y + 8))
        + 4 * s * ((3 * y + 8) * (1 / y ^ 2)))
        = (1 + ε) * (s * (1 + 24 * ε) / 2) + (2 * (32 * s / L + 2 + (3 * y + 8))
        + 4 * s * ((3 * y + 8) * (1 / y ^ 2))) + ε * (2 * (32 * s / L + 2 + (3 * y + 8))
        + 4 * s * ((3 * y + 8) * (1 / y ^ 2))) := by ring
    rw [h12]
    linarith

end Root

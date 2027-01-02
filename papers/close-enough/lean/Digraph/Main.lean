import Digraph.Team
import Digraph.Group

/-!
# The bound, for moves that may change from round to round

`winE_of_card`: `√(card (V 0)) ln (card (V 0)) + 544 (1 + ln N)^2` cops win.
-/

open Finset

namespace Chase

variable {V : ℕ → Type} [∀ m, Fintype (V m)] {E : ∀ m, V (m + 1) → V m → Prop}

/-- Size of one group: a request `R` is lowered to `S ≤ 16 R / 17`. -/
lemma sizes {R L : ℝ} (hR : 0 < R) (hL : 0 ≤ L) : ∃ (k : ℕ) (S a b : ℝ), 0 < k ∧ 0 < S ∧
    0 ≤ a ∧ 0 ≤ b ∧ a + b = 1 ∧
    S ≤ 16 / 17 * R ∧ (k : ℝ) ≤ R - S + (16 * L + 4) ∧
    ∀ u c v : ℝ, 0 ≤ u → 0 ≤ v → 0 ≤ c → (9 * k - 8 * L) * u ≤ c + 8 * k * v →
      R * u ≤ c + S * (a * u + b * v) := by
  by_cases h : 136 * L + 20 ≤ R
  · set k := ⌊(R + 8 * L) / 9⌋₊
    have h1 : (k : ℝ) ≤ (R + 8 * L) / 9 := Nat.floor_le (by positivity)
    have h2 : (R + 8 * L) / 9 < k + 1 := Nat.lt_floor_add_one _
    have hk : (0 : ℝ) < k := by linarith
    have hS : 0 < R - k + 8 * L := by linarith
    refine ⟨k, R - k + 8 * L, (R - 9 * k + 8 * L) / (R - k + 8 * L), 8 * k / (R - k + 8 * L),
      by exact_mod_cast hk, hS, div_nonneg (by linarith) hS.le, by positivity, by field_simp; ring,
      by linarith, by linarith, ?_⟩
    intro u c v _ _ _ hc
    have : (R - k + 8 * L) * ((R - 9 * k + 8 * L) / (R - k + 8 * L) * u + 8 * k / (R - k + 8 * L) * v) =
        (R - 9 * k + 8 * L) * u + 8 * k * v := by field_simp
    rw [this]; linarith
  · push Not at h
    set k := ⌈16 * L⌉₊ + 3
    have h1 : 16 * L ≤ ⌈16 * L⌉₊ := Nat.le_ceil _
    have h2 : (⌈16 * L⌉₊ : ℝ) < 16 * L + 1 := Nat.ceil_lt_add_one (by positivity)
    have hk : (k : ℝ) = ⌈16 * L⌉₊ + 3 := by simp [k]
    have hq : 0 < 9 * (k : ℝ) - 8 * L := by rw [hk]; linarith
    have hkpos : (0 : ℝ) < k := by rw [hk]; positivity
    have hS : 8 * k * R / (9 * k - 8 * L) ≤ 16 / 17 * R := by
      rw [div_le_iff₀ hq]
      have : 8 * (k : ℝ) ≤ 16 / 17 * (9 * k - 8 * L) := by rw [hk]; linarith
      nlinarith
    refine ⟨k, 8 * k * R / (9 * k - 8 * L), 0, 1, by simp [k], by positivity, le_rfl, zero_le_one,
      by norm_num, hS, by rw [hk] at *; linarith, ?_⟩
    intro u c v _ hv hc0 hc
    have h3 : R * (9 * k - 8 * L) * u ≤ R * c + 8 * k * R * v := by
      have := mul_le_mul_of_nonneg_left hc hR.le; nlinarith
    have h4 : R * c ≤ (9 * k - 8 * L) * c := mul_le_mul_of_nonneg_right (by rw [hk]; linarith) hc0
    have h5 : (9 * k - 8 * L) * (R * u) ≤ (9 * k - 8 * L) * (c + 8 * k * R / (9 * k - 8 * L) * (0 * u + 1 * v)) := by
      have : (9 * k - 8 * L) * (c + 8 * k * R / (9 * k - 8 * L) * (0 * u + 1 * v)) =
          (9 * k - 8 * L) * c + 8 * k * R * v := by field_simp; ring
      rw [this]; linarith
    exact le_of_mul_le_mul_left h5 hq

/-- Times at which groups arrive. -/
def T (d : ℕ) : ℕ → ℕ
  | 0 => d
  | h + 1 => T d h + d

open Classical in
/-- All groups, one after the other. -/
lemma groups [∀ m, Nonempty (V m)] (d : ℕ) (hout : ∀ m, ∀ b : V (m + 1), ∃ z, E m b z)
    (hlast : ∀ h (x : V (T d h)) j, Last E _ x j)
    (hwalk : ∀ h (a : V (T d h + d)) b, Walk E (T d h) d a b) {L : ℝ} (hL0 : 0 ≤ L)
    (hL : ∀ h, (Fintype.card (V (T d h)) : ℝ) * Fintype.card (V 0) ≤ Real.exp (2 * L)) :
    ∀ (h : ℕ) (R : ℝ), 0 < R → ∃ K : ℕ, (K : ℝ) ≤ R + h * (16 * L + 4) ∧
      ∀ (I : Type) (_ : Fintype I) (A : Finset I) (x : V (T d h)) (c : I → V (T d h))
        (g : I → V 0 → ℝ) (C u : V 0 → ℝ), K ≤ #Aᶜ → (∀ j, 0 < u j) → ∑ j, u j ^ 2 ≤ 1 →
        (∀ i ∈ A, g i ∈ H E _ x (c i)) → Phi E _ x A g C ≤ Fintype.card (V 0) →
        (∀ j, Real.log (Fintype.card (V 0)) < C j + R * u j - R * (16 / 17) ^ h) →
        WinE E _ c x := by
  have hn : (0 : ℝ) < Fintype.card (V 0) := by exact_mod_cast Fintype.card_pos
  intro h
  induction h with
  | zero =>
    intro R hR
    refine ⟨0, by simpa using hR.le, ?_⟩
    intro I _ A x c g C u _ hu hu1 hg hPhi hC
    refine pursue hout A C _ x c g hg fun j => hPhi.trans_lt ?_
    rw [← Real.log_lt_iff_lt_exp hn]
    have h1 : u j ≤ 1 := by
      have : u j ^ 2 ≤ 1 := (single_le_sum (f := fun j => u j ^ 2) (fun i _ => sq_nonneg _)
        (mem_univ j)).trans hu1
      nlinarith [hu j]
    have := hC j
    nlinarith
  | succ h ih =>
    intro R hR
    obtain ⟨k, S, α, β, hk, hS, hα, hβ, hαβ, hSR, hkS, hreq⟩ := sizes hR hL0
    obtain ⟨K, hK, hwin⟩ := ih S hS
    refine ⟨k + K, by push_cast; nlinarith, ?_⟩
    intro I _ A x c g C u hcard hu hu1 hg hPhi hC
    obtain ⟨b, G, v, hG, hv, hv1, hGv⟩ := batch (m := T d h) (hlast h) hu hu1 (hL h) k hk
    obtain ⟨B, hBA, hBk⟩ := exists_subset_card_eq (show k ≤ #Aᶜ by omega)
    let e := B.equivFinOfCardEq hBk
    set idx : I → ℕ := fun i => if hi : i ∈ B then (e ⟨i, hi⟩ : ℕ) else 0 with hidx
    have hsum : ∀ f : ℕ → ℝ, ∑ i ∈ B, f (idx i) = ∑ i ∈ range k, f i := by
      intro f
      rw [← sum_coe_sort, ← Fin.sum_univ_eq_sum_range]
      refine Fintype.sum_equiv e _ _ fun i => ?_
      simp [hidx]
    have hidxlt : ∀ i ∈ B, idx i < k := fun i hi => by simp [hidx, hi]
    have hdisj : Disjoint A B := disjoint_left.2 fun i hA hB => (mem_compl.1 (hBA hB)) hA
    refine phase hout A C (T d h) (fun i => b (idx i)) d x c g hg (fun i _ => hwalk h _ _) ?_
    intro x' c' g' hg' hc' hPhi'
    have hAn : ∀ i ∈ B, i ∉ A := fun i hB hA => disjoint_left.1 hdisj hA hB
    set g'' : I → V 0 → ℝ := fun i => if i ∈ B then G (idx i) x' else g' i with hg''
    have hG01 : ∀ i ∈ B, ∀ j, 0 ≤ G (idx i) x' j ∧ G (idx i) x' j ≤ 1 := fun i hi j =>
      H_box (hG _ (hidxlt i hi) x') j
    have hreq' := fun j => hreq (u j) (∑ i ∈ range k, G i x' j) (v x' j)
      (hu j).le (hv x' j).le (by rw [← hsum fun i => G i x' j]; exact sum_nonneg fun i hi => (hG01 i hi j).1)
      (hGv x' j)
    refine hwin I ‹_› (A ∪ B) x' c' g'' (fun j => C j + ∑ i ∈ range k, G i x' j)
      (fun j => α * u j + β * v x' j) ?_ ?_ ?_ ?_ ?_ ?_
    · have h1 := card_union_of_disjoint hdisj
      rw [card_compl] at hcard ⊢
      omega
    · intro j
      rcases hα.eq_or_lt with h0 | h0
      · have : β = 1 := by linarith
        rw [← h0, this]; simpa using hv x' j
      · have := mul_pos h0 (hu j); have := mul_nonneg hβ (hv x' j).le; linarith
    · calc ∑ j, (α * u j + β * v x' j) ^ 2 ≤ ∑ j, (α * u j ^ 2 + β * v x' j ^ 2) := by
            refine sum_le_sum fun j _ => ?_
            have : β = 1 - α := by linarith
            subst this
            nlinarith [mul_nonneg (mul_nonneg hα hβ) (sq_nonneg (u j - v x' j))]
        _ = α * ∑ j, u j ^ 2 + β * ∑ j, v x' j ^ 2 := by rw [sum_add_distrib, mul_sum, mul_sum]
        _ ≤ 1 := by nlinarith [hv1 x']
    · intro i hi
      by_cases hiB : i ∈ B
      · have : g'' i = G (idx i) x' := by simp [hg'', hiB]
        rw [this, hc' i (hAn i hiB)]
        exact hG _ (hidxlt i hiB) x'
      · have : g'' i = g' i := by simp [hg'', hiB]
        rw [this]
        exact hg' i ((mem_union.1 hi).resolve_right hiB)
    · refine le_trans (sum_le_sum fun j _ => ?_) (hPhi'.trans hPhi)
      split_ifs
      · rw [prod_union hdisj, Real.exp_add, ← hsum fun i => G i x' j, Real.exp_sum]
        have e1 : ∏ i ∈ A, (1 - g'' i j) = ∏ i ∈ A, (1 - g' i j) := prod_congr rfl fun i hi => by
          have : i ∉ B := fun hB => hAn i hB hi
          simp [hg'', this]
        have e2 : ∏ i ∈ B, (1 - g'' i j) = ∏ i ∈ B, (1 - G (idx i) x' j) := prod_congr rfl fun i hi => by
          simp [hg'', hi]
        rw [e1, e2]
        have h1 : (∏ i ∈ B, Real.exp (G (idx i) x' j)) * ∏ i ∈ B, (1 - G (idx i) x' j) ≤ 1 := by
          rw [← prod_mul_distrib]
          refine prod_le_one₀ (fun i hi => mul_nonneg (Real.exp_pos _).le ?_) fun i hi => ?_
          · linarith [(hG01 i hi j).2]
          · have h2 := Real.add_one_le_exp (-(G (idx i) x' j))
            calc Real.exp (G (idx i) x' j) * (1 - G (idx i) x' j) ≤
                Real.exp (G (idx i) x' j) * Real.exp (-(G (idx i) x' j)) :=
                  mul_le_mul_of_nonneg_left (by linarith) (Real.exp_pos _).le
              _ = 1 := by rw [← Real.exp_add]; simp
        have h0 : 0 ≤ ∏ i ∈ A, (1 - g' i j) := prod_nonneg fun i hi => by
          linarith [(H_box (hg' i hi) j).2]
        calc _ = (Real.exp (C j) * ∏ i ∈ A, (1 - g' i j)) *
              ((∏ i ∈ B, Real.exp (G (idx i) x' j)) * ∏ i ∈ B, (1 - G (idx i) x' j)) := by ring
          _ ≤ (Real.exp (C j) * ∏ i ∈ A, (1 - g' i j)) * 1 :=
              mul_le_mul_of_nonneg_left h1 (mul_nonneg (Real.exp_pos _).le h0)
          _ = _ := mul_one _
      · exact le_rfl
    · intro j
      have h1 := hC j
      have h2 := hreq' j
      have h3 : S * (16 / 17) ^ h ≤ R * (16 / 17) ^ (h + 1) := by
        rw [pow_succ]
        have := mul_le_mul_of_nonneg_right hSR (show (0 : ℝ) ≤ (16 / 17) ^ h by positivity)
        linarith
      linarith

/-- **The general bound.** All players use the moves `E`, the robber moves first in each round, and
`T d h` rounds are played, with `h = ⌊34 ln N⌋ + 1`. -/
theorem winE_of_card [∀ m, Nonempty (V m)] (d : ℕ) (hout : ∀ m, ∀ b : V (m + 1), ∃ z, E m b z)
    (hlast : ∀ h (x : V (T d h)) j, Last E _ x j)
    (hwalk : ∀ h (a : V (T d h + d)) b, Walk E (T d h) d a b) (N : ℕ)
    (hN : ∀ m, Fintype.card (V m) ≤ N) {I : Type} [Fintype I]
    (hI : √(Fintype.card (V 0)) * Real.log (Fintype.card (V 0)) + 544 * (1 + Real.log N) ^ 2 ≤
      Fintype.card I) (c : I → V (T d (⌊34 * Real.log N⌋₊ + 1))) (x) : WinE E _ c x := by
  classical
  generalize hh : ⌊34 * Real.log N⌋₊ + 1 = h at c x ⊢
  obtain ⟨n, hn⟩ : ∃ n : ℝ, n = Fintype.card (V 0) := ⟨_, rfl⟩
  rw [← hn] at hI
  have hn1 : (1 : ℝ) ≤ n := by rw [hn]; exact_mod_cast Fintype.card_pos (α := V 0)
  have hnN : n ≤ N := by rw [hn]; exact_mod_cast hN 0
  have hN1 : (1 : ℝ) ≤ N := hn1.trans hnN
  set L := Real.log N with hLdef
  have hL0 : 0 ≤ L := Real.log_nonneg hN1
  have hexpL : Real.exp L = N := Real.exp_log (by linarith)
  have hexp2 : Real.exp (2 * L) = (N : ℝ) * N := by rw [two_mul, Real.exp_add, hexpL]
  have hs : 0 < √n := Real.sqrt_pos.2 (by linarith)
  have hss : √n * √n = n := Real.mul_self_sqrt (by linarith)
  have hs1 : 1 ≤ √n := Real.one_le_sqrt.2 hn1
  have hl0 : 0 ≤ Real.log n := Real.log_nonneg hn1
  have hh1 : 34 * L < h := by rw [← hh]; push_cast; exact Nat.lt_floor_add_one _
  have hh2 : (h : ℝ) ≤ 34 * L + 1 := by
    rw [← hh]; push_cast; have := Nat.floor_le (show 0 ≤ 34 * L by positivity); linarith
  have hR : 0 < √n * Real.log n + 1 := by positivity
  obtain ⟨K, hK, hwin⟩ := groups (E := E) d hout hlast hwalk hL0 (fun h => by
    rw [hexp2]; exact mul_le_mul (by exact_mod_cast hN _) (hn ▸ hnN) (by positivity) (by linarith)) h _ hR
  refine hwin I ‹_› ∅ x c (fun _ _ => 0) (fun _ => 0) (fun _ => 1 / √n) ?_ (fun _ => by positivity)
    ?_ (by simp) ?_ fun j => ?_
  · rw [compl_empty, card_univ]
    have : (K : ℝ) ≤ Fintype.card I := by
      refine le_trans ?_ hI
      have : (h : ℝ) * (16 * L + 4) ≤ (34 * L + 1) * (16 * L + 4) :=
        mul_le_mul_of_nonneg_right hh2 (by linarith)
      nlinarith [sq_nonneg L]
    exact_mod_cast this
  · simp only [div_pow, one_pow, sum_const, card_univ, nsmul_eq_mul, Real.sq_sqrt (show 0 ≤ n by linarith)]
    rw [← hn, mul_one_div_cancel (by linarith)]
  · rw [Phi]
    calc _ ≤ ∑ _j : V 0, (1 : ℝ) := sum_le_sum fun j _ => by split_ifs <;> simp
      _ = _ := by simp
  · have h1 : (√n * Real.log n + 1) * (1 / √n) = Real.log n + 1 / √n := by field_simp
    have h2 : (16 / 17 : ℝ) ^ h ≤ Real.exp (-(h / 17)) := by
      have : (16 / 17 : ℝ) ≤ Real.exp (-(1 / 17)) := by
        have := Real.add_one_le_exp (-(1 / 17 : ℝ)); linarith
      calc (16 / 17 : ℝ) ^ h ≤ Real.exp (-(1 / 17)) ^ h := pow_le_pow_left₀ (by norm_num) this _
        _ = _ := by rw [← Real.exp_nat_mul]; congr 1; ring
    have h3 : Real.exp (-((h : ℝ) / 17)) < Real.exp (-(2 * L)) := Real.exp_lt_exp.2 (by linarith)
    have h4 : √n * (√n * Real.log n + 1) ≤ Real.exp (2 * L) := by
      rw [hexp2]
      have a : Real.log n ≤ n - 1 := Real.log_le_sub_one_of_pos (by linarith)
      have b : √n ≤ n := by nlinarith
      have c : n * n ≤ (N : ℝ) * N := mul_self_le_mul_self (by linarith) hnN
      nlinarith
    have h5 : (√n * Real.log n + 1) * (16 / 17) ^ h < 1 / √n := by
      rw [lt_div_iff₀ hs]
      calc (√n * Real.log n + 1) * (16 / 17) ^ h * √n = √n * (√n * Real.log n + 1) * (16 / 17) ^ h := by ring
        _ < Real.exp (2 * L) * Real.exp (-(2 * L)) :=
            mul_lt_mul' h4 (h2.trans_lt h3) (by positivity) (Real.exp_pos _)
        _ = 1 := by rw [← Real.exp_add]; simp
    rw [h1, ← hn]
    linarith

end Chase

import Cops.Final

/-!
# The theorem

`500 D √n log(Δ+1) log log n` cops win on every connected graph with `n ≥ 16` vertices, diameter at
most `D ≥ 1` and largest degree at most `Δ`.
-/

open Finset
open scoped Classical

namespace Cops

variable {V : Type*} [Fintype V] {G : SimpleGraph V}

lemma copsWin_all {k : ℕ} [Nonempty V] (hk : Fintype.card V ≤ k) : CopsWin G k :=
  copsWin_of_fintype hk id fun r => .capture _ _ r (.inl rfl)

theorem many_cops (T : ℕ) (q : ℝ) (hq : 0 ≤ q)
    (h : ∀ S ⊆ walks G T, ∃ P : Plan G, (#(S.filter fun w => ¬ P.Catches (ext w) T) : ℝ) ≤ #S * q)
    (k : ℕ) : ∃ P : Fin k → Plan G,
      (#((walks G T).filter fun w => ∀ i, ¬ (P i).Catches (ext w) T) : ℝ) ≤ #(walks G T) * q ^ k := by
  induction k with
  | zero => exact ⟨Fin.elim0, by simp⟩
  | succ k ih =>
    obtain ⟨P, hP⟩ := ih
    obtain ⟨P', hP'⟩ := h _ (filter_subset (fun w => ∀ i, ¬ (P i).Catches (ext w) T) (walks G T))
    refine ⟨Fin.cons P' P, ?_⟩
    have e : ((walks G T).filter fun w => ∀ i, ¬ ((Fin.cons P' P : Fin (k + 1) → Plan G) i).Catches (ext w) T) =
        ((walks G T).filter fun w => ∀ i, ¬ (P i).Catches (ext w) T).filter
          fun w => ¬ P'.Catches (ext w) T := by
      ext w; simp only [mem_filter, Fin.forall_fin_succ, Fin.cons_zero, Fin.cons_succ]; tauto
    rw [e, pow_succ, ← mul_assoc]
    exact hP'.trans (mul_le_mul_of_nonneg_right hP hq)

lemma exp_big {y : ℝ} (hy : 7 / 2 ≤ y) : (2 * y - 1) * (y + 1) ≤ Real.exp y := by
  have h := Real.sum_le_exp_of_nonneg (show 0 ≤ y by linarith) 6
  simp only [sum_range_succ, range_zero, sum_empty, Nat.factorial] at h
  norm_num at h
  have h3 : 343 / 8 ≤ y ^ 3 := by nlinarith [sq_nonneg (y - 7 / 2), mul_self_nonneg y]
  have h2 : 49 / 4 ≤ y ^ 2 := by nlinarith
  have h5 : y ^ 5 = y ^ 2 * y ^ 3 := by ring
  have h4 : y ^ 4 = y ^ 2 * y ^ 2 := by ring
  have h3' : y ^ 3 = y ^ 2 * y := by ring
  have a : y ^ 2 * (343 / 8) ≤ y ^ 5 := by rw [h5]; exact mul_le_mul_of_nonneg_left h3 (by positivity)
  have b : y ^ 2 * (49 / 4) ≤ y ^ 4 := by rw [h4]; exact mul_le_mul_of_nonneg_left h2 (by positivity)
  have c : y ^ 2 * (7 / 2) ≤ y ^ 3 := by rw [h3']; exact mul_le_mul_of_nonneg_left hy (by positivity)
  nlinarith

set_option maxHeartbeats 800000 in
theorem copsWin_diam (hG : G.Connected) (D Δ k : ℕ) (hD : ∀ u v, G.dist u v ≤ D)
    (hΔ : ∀ v, G.degree v ≤ Δ) (hn : 16 ≤ Fintype.card V)
    (hk : 500 * D * √(Fintype.card V) * Real.log (Δ + 1) * Real.log (Real.log (Fintype.card V)) ≤ k) :
    CopsWin G k := by
  have hne := hG.nonempty
  set n := Fintype.card V with hndef
  set ℓ := Real.log n with hℓ
  set LL := Real.log ℓ with hLL
  set lam := Real.log ((Δ : ℝ) + 1) with hlam
  have hn' : (16 : ℝ) ≤ n := by exact_mod_cast hn
  have l2 : 0.6931471803 < Real.log 2 := Real.log_two_gt_d9
  have l2' : Real.log 2 < 0.6931471808 := Real.log_two_lt_d9
  have he : Real.exp 1 < 2.7182818286 := Real.exp_one_lt_d9
  have hℓ1 : 2.77 ≤ ℓ := by
    have : Real.log 16 ≤ ℓ := Real.log_le_log (by norm_num) hn'
    rw [show (16 : ℝ) = 2 ^ 4 by norm_num, Real.log_pow] at this
    push_cast at this; linarith
  have hLL1 : 1 ≤ LL := by
    rw [hLL, Real.le_log_iff_exp_le (by linarith)]; linarith
  obtain ⟨u, v, huv⟩ : ∃ u v : V, u ≠ v := Fintype.exists_pair_of_one_lt_card (by omega)
  have hD1 : (1 : ℝ) ≤ D := by
    have : 0 < G.dist u v := hG.pos_dist_of_ne huv
    exact_mod_cast this.trans_le (hD u v)
  have hΔ1 : (1 : ℝ) ≤ Δ := by
    have : 0 < G.degree u := by
      have : Nontrivial V := ⟨u, v, huv⟩
      exact hG.preconnected.degree_pos_of_nontrivial u
    exact_mod_cast this.trans_le (hΔ u)
  have hlam1 : Real.log 2 ≤ lam := Real.log_le_log (by norm_num) (by linarith)
  have hs : 0 ≤ √(n : ℝ) := Real.sqrt_nonneg _
  have hss : √(n : ℝ) * √(n : ℝ) = n := Real.mul_self_sqrt (by linarith)
  set M := (D : ℝ) * lam * LL with hM
  have hM1 : Real.log 2 ≤ M := by
    have a : Real.log 2 ≤ D * lam := by nlinarith
    rw [hM]; nlinarith
  have hk' : 500 * √(n : ℝ) * M ≤ k := by
    refine le_trans (le_of_eq ?_) hk; rw [hM]; ring
  by_cases hsmall : ℓ < 5
  · refine copsWin_all ?_
    have h1 : (n : ℝ) < Real.exp 5 := by
      rwa [hℓ, Real.log_lt_iff_lt_exp (by linarith)] at hsmall
    have h2 : Real.exp 5 ≤ 243 := by
      rw [show (5 : ℝ) = ((5 : ℕ) : ℝ) * 1 by norm_num, Real.exp_natCast_mul]
      calc _ ≤ (3 : ℝ) ^ 5 := by gcongr; linarith
        _ = _ := by norm_num
    have h3 : √(n : ℝ) ≤ 16 := by
      rw [Real.sqrt_le_left (by norm_num)]; linarith
    have h4 : (n : ℝ) ≤ k := by
      refine le_trans ?_ hk'
      nlinarith [mul_le_mul_of_nonneg_left hM1 hs]
    exact_mod_cast h4
  push Not at hsmall
  -- parameters
  set Q := ⌈ℓ⌉₊ with hQdef
  have hQ1 : ℓ ≤ Q := Nat.le_ceil _
  have hQ2 : (Q : ℝ) < ℓ + 1 := Nat.ceil_lt_add_one (by linarith)
  have hQ0 : 0 < Q := by
    have : (0 : ℝ) < Q := by linarith
    exact_mod_cast this
  set I := ⌈Real.log (ℓ + 2) / Real.log 2⌉₊ with hIdef
  have hI1 : Real.log (ℓ + 2) / Real.log 2 ≤ I := Nat.le_ceil _
  have hI2 : (I : ℝ) < Real.log (ℓ + 2) / Real.log 2 + 1 := Nat.ceil_lt_add_one
    (div_nonneg (Real.log_nonneg (by linarith)) (by linarith))
  have hI : ℓ + 2 ≤ 2 ^ I := by
    rw [div_le_iff₀ (by linarith), ← Real.log_pow] at hI1
    exact (Real.log_le_log_iff (by linarith) (by positivity)).1 hI1
  have hI3 : (I : ℝ) + 1 ≤ 9 / 2 * LL := by
    have a : Real.log (ℓ + 2) ≤ Real.log 2 + LL := by
      rw [hLL, ← Real.log_mul (by norm_num) (by linarith)]
      exact Real.log_le_log (by linarith) (by linarith)
    have b : Real.log (ℓ + 2) / Real.log 2 ≤ 1 + 3 / 2 * LL := by
      rw [div_le_iff₀ (by linarith)]; nlinarith
    linarith
  set H := 4 * (I + 1) * (D + 1) with hH
  have hH' : (H : ℝ) ≤ 36 * (D * LL) := by
    rw [hH]; push_cast
    have : 4 * ((I : ℝ) + 1) * (D + 1) ≤ 4 * (9 / 2 * LL) * (2 * D) := by
      refine mul_le_mul (by linarith) (by linarith) (by positivity) (by linarith)
    linarith
  set T := (Q + 1) * H with hT
  have hT' : (T : ℝ) * lam ≤ 72 * Q * M := by
    rw [hT]; push_cast
    have hQ3 : (Q : ℝ) + 1 ≤ 2 * Q := by linarith
    have : ((Q : ℝ) + 1) * H ≤ 2 * Q * (36 * (D * LL)) :=
      mul_le_mul hQ3 hH' (by positivity) (by positivity)
    calc _ ≤ 2 * Q * (36 * (D * LL)) * lam := mul_le_mul_of_nonneg_right this (by linarith)
      _ = _ := by rw [hM]; ring
  set y := ℓ / 2 + 1 with hy
  have hyE : Real.exp y = Real.exp 1 * √(n : ℝ) := by
    rw [hy, Real.exp_add, hℓ, ← Real.log_sqrt (by linarith), Real.exp_log (by positivity), mul_comm]
  have hone := one_cop hG hD I Q hQ0 hI hQ1 (by
    rw [Real.exp_neg, ← div_eq_mul_inv, div_le_one (Real.exp_pos _)]
    refine le_trans ?_ (exp_big (y := y) (by linarith))
    have : (Q : ℝ) ≤ 2 * y - 1 := by linarith
    change (Q : ℝ) * (1 + y) ≤ _
    nlinarith) T le_rfl
  set δ := Q * Real.exp (-y) / 2 with hδ
  have hδ1 : δ ≤ 1 := by
    have h1 := exp_big (y := y) (by linarith)
    have h2 : (Q : ℝ) ≤ Real.exp y := by nlinarith
    rw [hδ, Real.exp_neg]
    have : (Q : ℝ) * (Real.exp y)⁻¹ ≤ 1 := by
      rw [← div_eq_mul_inv, div_le_one (Real.exp_pos _)]; exact h2
    linarith
  obtain ⟨P, hP⟩ := many_cops T (1 - δ) (by linarith) hone k
  -- no walk escapes
  have hlt : (#(walks G T) : ℝ) * (1 - δ) ^ k < 1 := by
    have h1 : (#(walks G T) : ℝ) ≤ Real.exp (ℓ + T * lam) := by
      have := card_walks_le Δ hΔ T
      have h2 : (#(walks G T) : ℝ) ≤ n * ((Δ : ℝ) + 1) ^ T := by exact_mod_cast this
      refine h2.trans (le_of_eq ?_)
      rw [Real.exp_add, hℓ, Real.exp_log (by linarith), Real.exp_natCast_mul, hlam, Real.exp_log (by linarith)]
    have h2 : (1 - δ) ^ k ≤ Real.exp (-(k * δ)) := by
      rw [show -((k : ℝ) * δ) = k * (-δ) by ring, Real.exp_natCast_mul]
      exact pow_le_pow_left₀ (by linarith) (by linarith [Real.add_one_le_exp (-δ)]) _
    have h3 : ℓ + T * lam < k * δ := by
      have hsp : 0 < √(n : ℝ) := Real.sqrt_pos.2 (by linarith)
      have e1 : δ = Q / (2 * (Real.exp 1 * √(n : ℝ))) := by
        rw [hδ, Real.exp_neg, hyE]; field_simp
      have h4 : 91 * (Q * M) ≤ k * δ := by
        rw [e1, mul_div_assoc', le_div_iff₀ (by positivity)]
        have h5 : 182 * Real.exp 1 ≤ 500 := by linarith
        have h6 : 0 ≤ √(n : ℝ) * M * Q := by
          have : 0 ≤ M := by linarith
          positivity
        calc _ = 182 * Real.exp 1 * (√(n : ℝ) * M * Q) := by ring
          _ ≤ 500 * (√(n : ℝ) * M * Q) := mul_le_mul_of_nonneg_right h5 h6
          _ = 500 * √(n : ℝ) * M * Q := by ring
          _ ≤ k * Q := mul_le_mul_of_nonneg_right hk' (by positivity)
      have hQp : (0 : ℝ) < Q := by exact_mod_cast hQ0
      have h7 : ℓ ≤ 2 * (Q * M) := by
        have := mul_le_mul_of_nonneg_left (show (0.6 : ℝ) ≤ M by linarith) hQp.le
        linarith
      have h8 : 0 < (Q : ℝ) * M := by
        have : 0 < M := by linarith
        positivity
      linarith
    calc _ ≤ Real.exp (ℓ + T * lam) * Real.exp (-(k * δ)) :=
          mul_le_mul h1 h2 (pow_nonneg (by linarith) _) (Real.exp_pos _).le
      _ = Real.exp (ℓ + T * lam - k * δ) := by rw [← Real.exp_add]; congr 1
      _ < 1 := by rw [Real.exp_lt_one_iff]; linarith
  have hempty : #((walks G T).filter fun w => ∀ i, ¬ (P i).Catches (ext w) T) = 0 := by
    have := hP.trans_lt hlt
    exact_mod_cast Nat.lt_one_iff.1 (by exact_mod_cast this)
  have hall : ∀ r : ℕ → V, (∀ t, Step G (r t) (r (t + 1))) → ∃ i, (P i).Catches r T := by
    intro r hr
    by_contra hcon
    push Not at hcon
    rw [card_eq_zero, filter_eq_empty_iff] at hempty
    refine hempty (x := fun i : Fin (T + 1) => r i) ?_ fun i => ?_
    · refine mem_filter.2 ⟨mem_univ _, fun t => ?_⟩
      by_cases ht : t < T
      · rw [ext_restrict r ht.le, ext_restrict r ht]; exact hr t
      · left; unfold ext; congr 1; ext; simp; omega
    · rintro ⟨t, ht, hst⟩
      rw [ext_restrict r ht, (P i).adapted t _ r fun s hs => ext_restrict r (by omega)] at hst
      exact hcon i ⟨t, ht, hst⟩
  refine ⟨fun i => (P i).pos 0 fun _ => u, fun r => ?_⟩
  have := win_of_plans P T hall T 0 (by simp) (fun _ => r) (by simp) (by simp)
  have e : (fun i => (P i).pos 0 fun _ => r) = fun i => (P i).pos 0 fun _ => u := by
    funext i; exact (P i).adapted _ _ _ (by simp)
  rwa [e] at this

/-- At bounded diameter: `√n log n log log n` cops, up to a constant. -/
theorem copsWin_bounded_diam (hG : G.Connected) (D k : ℕ) (hD : ∀ u v, G.dist u v ≤ D)
    (hn : 16 ≤ Fintype.card V)
    (hk : 500 * D * √(Fintype.card V) * Real.log (Fintype.card V) *
      Real.log (Real.log (Fintype.card V)) ≤ k) : CopsWin G k := by
  refine copsWin_diam hG D (Fintype.card V - 1) k hD
    (fun v => Nat.le_sub_one_of_lt (G.degree_lt_card_verts v)) hn ?_
  have : ((Fintype.card V - 1 : ℕ) : ℝ) + 1 = Fintype.card V := by
    rw [Nat.cast_sub (by omega)]; simp
  rw [this]; exact hk

end Cops

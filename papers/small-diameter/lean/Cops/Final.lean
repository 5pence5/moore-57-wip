import Cops.Average

/-!
# The bound on the cop number in terms of diameter and degree
-/

open Finset
open scoped Classical

namespace Cops

/-- Jensen and a tangent line: `Q` attempts of average log-cost `x` stop a fraction
`Q exp(-x) / 2` of the walks. -/
lemma uncaught_le {Ω : Type*} [Fintype Ω] (p : ℕ → Ω → ℝ) (Q : ℕ) (hQ : 0 < Q) (x : ℝ)
    (h0 : ∀ i ω, 0 < p i ω) (h1 : ∀ i ω, p i ω ≤ 1)
    (hx : ∑ i ∈ range Q, ∑ ω, -Real.log (p i ω) ≤ Q * (Fintype.card Ω * x))
    (hsmall : Q * (1 + x) * Real.exp (-x) ≤ 1) :
    ∑ ω, ∏ i ∈ range Q, (1 - p i ω) ≤ Fintype.card Ω * (1 - Q * Real.exp (-x) / 2) := by
  have hQ' : (0 : ℝ) < Q := by exact_mod_cast hQ
  set C : Ω → ℝ := fun ω => (Q : ℝ)⁻¹ * ∑ i ∈ range Q, -Real.log (p i ω) with hC
  have hC0 : ∀ ω, 0 ≤ C ω := fun ω => mul_nonneg (by positivity)
    (sum_nonneg fun i _ => by linarith [Real.log_nonpos (h0 i ω).le (h1 i ω)])
  have hCs : ∑ ω, C ω ≤ Fintype.card Ω * x := by
    rw [hC, ← mul_sum, sum_comm, inv_mul_le_iff₀ hQ']; exact hx
  have pt : ∀ ω, ∏ i ∈ range Q, (1 - p i ω) ≤ 1 - Q * Real.exp (-x) * (1 + x - C ω) / 2 := by
    intro ω
    set s := ∑ i ∈ range Q, p i ω with hs
    have hs0 : 0 ≤ s := sum_nonneg fun i _ => (h0 i ω).le
    have a1 : ∏ i ∈ range Q, (1 - p i ω) ≤ Real.exp (-s) := by
      rw [hs, ← sum_neg_distrib, Real.exp_sum]
      refine prod_le_prod₀ (fun i _ => by linarith [h1 i ω]) fun i _ => ?_
      linarith [Real.add_one_le_exp (-p i ω)]
    have a2 : Real.exp (-s) * (1 + s) ≤ 1 := by
      rw [Real.exp_neg, inv_mul_le_iff₀ (Real.exp_pos _)]
      linarith [Real.add_one_le_exp s]
    have a3 : (Q : ℝ) * Real.exp (-C ω) ≤ s := by
      have := jensen_log (range Q) (fun i => p i ω) (fun i _ => h0 i ω) ⟨0, mem_range.2 hQ⟩
      rw [card_range] at this
      have e : (Q : ℝ)⁻¹ * ∑ i ∈ range Q, Real.log (p i ω) = -C ω := by
        rw [hC]; simp [sum_neg_distrib]
      rw [e] at this
      have hp : 0 < (Q : ℝ)⁻¹ * s := mul_pos (by positivity)
        (sum_pos (fun i _ => h0 i ω) ⟨0, mem_range.2 hQ⟩)
      have := (Real.le_log_iff_exp_le hp).1 this
      rwa [le_inv_mul_iff₀ hQ'] at this
    have a4 : Real.exp (-x) * (1 + x - C ω) ≤ Real.exp (-C ω) := by
      have : Real.exp (-C ω) = Real.exp (-x) * Real.exp (x - C ω) := by
        rw [← Real.exp_add]; congr 1; ring
      rw [this]
      exact mul_le_mul_of_nonneg_left (by linarith [Real.add_one_le_exp (x - C ω)]) (Real.exp_pos _).le
    have a5 : (Q : ℝ) * Real.exp (-x) * (1 + x - C ω) ≤ s := by
      refine le_trans ?_ a3
      rw [mul_assoc]; exact mul_le_mul_of_nonneg_left a4 hQ'.le
    refine a1.trans ?_
    have hE := Real.exp_pos (-s)
    by_cases h : s ≤ 1
    · nlinarith
    · push Not at h
      have a6 : (Q : ℝ) * Real.exp (-x) * (1 + x - C ω) ≤ 1 := by
        refine le_trans ?_ hsmall
        have := mul_nonneg (mul_nonneg hQ'.le (Real.exp_pos (-x)).le) (hC0 ω)
        nlinarith
      nlinarith
  refine (sum_le_sum fun ω _ => pt ω).trans ?_
  have hE := mul_nonneg hQ'.le (Real.exp_pos (-x)).le
  have e : ∑ ω, (1 - Q * Real.exp (-x) * (1 + x - C ω) / 2) =
      Fintype.card Ω - Q * Real.exp (-x) / 2 * (Fintype.card Ω * (1 + x) - ∑ ω, C ω) := by
    rw [sum_sub_distrib, ← sum_div, ← mul_sum, sum_sub_distrib]
    simp; ring
  rw [e]
  nlinarith [mul_le_mul_of_nonneg_left hCs hE]

variable {V : Type*} {G : SimpleGraph V}

/-- If every walk is caught by some plan, the plans win. -/
lemma win_of_plans {ι : Type*} (P : ι → Plan G) (T : ℕ)
    (h : ∀ r : ℕ → V, (∀ t, Step G (r t) (r (t + 1))) → ∃ i, (P i).Catches r T) :
    ∀ n t, t + n = T → ∀ r : ℕ → V, (∀ x < t, Step G (r x) (r (x + 1))) →
      (∀ x < t, ∀ i, ¬ Step G ((P i).pos x r) (r x)) → Win G (fun i => (P i).pos t r) (r t) := by
  intro n
  induction n with
  | zero =>
    intro t ht r hr hnc
    obtain ⟨i, x, hx, hc⟩ := h (fun s => r (min s t)) fun s => by
      by_cases hs : s < t
      · rw [min_eq_left hs.le, min_eq_left hs]; exact hr s hs
      · left; congr 1; omega
    rw [(P i).adapted x _ r fun s hs => by rw [min_eq_left (by omega)]] at hc
    dsimp only at hc
    rw [min_eq_left (by omega)] at hc
    rcases (show x ≤ t by omega).lt_or_eq with h' | rfl
    · exact absurd hc (hnc x h' i)
    · exact .capture _ _ i hc
  | succ n ih =>
    intro t ht r hr hnc
    by_cases hcap : ∃ i, Step G ((P i).pos t r) (r t)
    · obtain ⟨i, hi⟩ := hcap
      exact .capture _ _ i hi
    push Not at hcap
    refine .step _ (fun i => (P i).pos (t + 1) r) _ (fun i => (P i).legal t r) fun u hu => ?_
    have hup : ∀ x ≤ t, Function.update r (t + 1) u x = r x := fun x hx =>
      Function.update_of_ne (by omega) _ _
    have key := ih (t + 1) (by omega) (Function.update r (t + 1) u) ?_ ?_
    · have e : (fun i => (P i).pos (t + 1) (Function.update r (t + 1) u)) =
          fun i => (P i).pos (t + 1) r := by
        funext i
        exact (P i).adapted _ _ _ fun x hx => hup x (by omega)
      rwa [e, Function.update_self] at key
    · intro x hx
      rw [hup x (by omega)]
      rcases Nat.lt_succ_iff_lt_or_eq.1 hx with h | rfl
      · rw [hup _ h]; exact hr x h
      · rw [Function.update_self]; exact hu
    · intro x hx i
      rw [hup x (by omega), (P i).adapted x _ r fun y hy => hup y (by omega)]
      rcases Nat.lt_succ_iff_lt_or_eq.1 hx with h | rfl
      · exact hnc x h i
      · exact hcap i

variable [Fintype V]

variable (G) in
/-- Walks of length `T`, where the robber may also stay. -/
noncomputable def walks (T : ℕ) : Finset (Fin (T + 1) → V) :=
  univ.filter fun w => ∀ t, Step G (ext w t) (ext w (t + 1))

omit [Fintype V] in
lemma ext_succ {T : ℕ} (w : Fin (T + 2) → V) {t : ℕ} (ht : t ≤ T) :
    ext (fun i : Fin (T + 1) => w i.castSucc) t = ext w t := by
  simp only [ext, min_eq_left ht, min_eq_left (show t ≤ T + 1 by omega)]; rfl

lemma card_walks_le (Δ : ℕ) (hΔ : ∀ v, G.degree v ≤ Δ) (T : ℕ) :
    #(walks G T) ≤ Fintype.card V * (Δ + 1) ^ T := by
  induction T with
  | zero => exact (card_le_univ _).trans (by simp)
  | succ T ih =>
    have : #(walks G (T + 1)) ≤ (Δ + 1) * #(walks G T) := by
      refine card_le_mul_card_image_of_maps_to
        (f := fun w : Fin (T + 2) → V => fun i : Fin (T + 1) => w i.castSucc) ?_ (Δ + 1) ?_
      · intro w hw
        simp only [walks, mem_filter, mem_univ, true_and] at hw ⊢
        intro t
        by_cases ht : t < T
        · rw [ext_succ w ht.le, ext_succ w ht]; exact hw t
        · left; unfold ext; congr 1; ext; simp; omega
      · intro w' _
        have hinj : Set.InjOn (fun w : Fin (T + 2) → V => w (Fin.last _))
            ((walks G (T + 1)).filter fun w => (fun i : Fin (T + 1) => w i.castSucc) = w') := by
          intro a ha b hb hab
          have h1 := (mem_filter.1 ha).2
          have h2 := (mem_filter.1 hb).2
          funext i
          refine Fin.lastCases hab (fun j => ?_) i
          exact (congrFun h1 j).trans (congrFun h2 j).symm
        rw [← card_image_of_injOn hinj]
        refine (card_le_card (t := insert (w' (Fin.last _)) (G.neighborFinset (w' (Fin.last _)))) ?_).trans
          ((card_insert_le _ _).trans (by rw [G.card_neighborFinset_eq_degree]; have := hΔ (w' (Fin.last _)); omega))
        intro v hv
        obtain ⟨w, hw, rfl⟩ := mem_image.1 hv
        obtain ⟨hw1, rfl⟩ := mem_filter.1 hw
        have h := (mem_filter.1 hw1).2 T
        have e1 : ext w T = w (Fin.last T).castSucc := by
          unfold ext; congr 1; ext; simp
        have e2 : ext w (T + 1) = w (Fin.last (T + 1)) := by
          unfold ext; congr 1; ext; simp
        rw [e1, e2] at h
        rw [mem_insert, SimpleGraph.mem_neighborFinset]
        exact h.imp Eq.symm id
    calc _ ≤ _ := this
      _ ≤ (Δ + 1) * (Fintype.card V * (Δ + 1) ^ T) := Nat.mul_le_mul_left _ ih
      _ = _ := by ring

/-- One more cop catches a fixed fraction of any set of walks. -/
theorem one_cop (hG : G.Connected) {D : ℕ} (hD : ∀ u v, G.dist u v ≤ D) (I Q : ℕ) (hQ : 0 < Q)
    (hI : Real.log (Fintype.card V) + 2 ≤ 2 ^ I) (hQl : Real.log (Fintype.card V) ≤ Q)
    (hsmall : Q * (1 + (Real.log (Fintype.card V) / 2 + 1)) *
      Real.exp (-(Real.log (Fintype.card V) / 2 + 1)) ≤ 1)
    (T : ℕ) (hT : (Q + 1) * (4 * (I + 1) * (D + 1)) ≤ T) (S : Finset (Fin (T + 1) → V))
    (hS : S ⊆ walks G T) :
    ∃ P : Plan G, (#(S.filter fun w => ¬ P.Catches (ext w) T) : ℝ) ≤
      #S * (1 - Q * Real.exp (-(Real.log (Fintype.card V) / 2 + 1)) / 2) := by
  set ℓ := Real.log (Fintype.card V)
  set H := 4 * (I + 1) * (D + 1) with hH
  rcases S.eq_empty_or_nonempty with rfl | hne
  · obtain ⟨v₀⟩ := hG.nonempty
    exact ⟨⟨fun _ _ => v₀, fun _ _ _ _ => rfl, fun _ _ => .inl rfl⟩, by simp⟩
  have : Nonempty S := hne.to_subtype
  set X : S → ℕ → V := fun w => ext w.1 with hXdef
  have hX : ∀ ω t, Step G (X ω t) (X ω (t + 1)) := fun ω t => (mem_filter.1 (hS ω.2)).2 t
  have hH0 : 0 < H := by positivity
  obtain ⟨L, hL, hcost⟩ := exists_lag X D I (Q * H) hI (by
    push_cast
    have : (0 : ℝ) < H := by exact_mod_cast hH0
    rw [mul_comm]
    have := mul_le_mul_of_nonneg_right hQl this.le
    rw [hH] at this ⊢; push_cast at this ⊢; linarith)
  obtain ⟨c, hc, hc'⟩ := exists_offset X D L H Q hH0 (Fintype.card S * (ℓ / 2 + 1)) (by
    refine hcost.trans (le_of_eq ?_); push_cast; ring)
  have hLH : D + L / 2 + 1 ≤ H := by
    have : I * (D + 1) + (D + 1) ≤ H := by rw [hH]; nlinarith
    omega
  obtain ⟨p, h0, h1, h2, P, hP⟩ := attempts hX hG hD L H c Q hLH
  refine ⟨P, ?_⟩
  have hu := uncaught_le p Q hQ (ℓ / 2 + 1) h0 h1 ((sum_le_sum fun i _ => h2 i).trans hc') hsmall
  have hmain := hP.trans hu
  rw [Fintype.card_coe] at hmain
  refine le_trans ?_ hmain
  have hTT : c + Q * H ≤ T := by nlinarith
  norm_cast
  rw [← card_map (Function.Embedding.subtype _)]
  refine card_le_card fun w hw => ?_
  obtain ⟨hw1, hw2⟩ := mem_filter.1 hw
  refine mem_map.2 ⟨⟨w, hw1⟩, mem_filter.2 ⟨mem_univ _, ?_⟩, rfl⟩
  rintro ⟨t, ht, hs⟩
  exact hw2 ⟨t, ht.trans hTT, hs⟩

end Cops

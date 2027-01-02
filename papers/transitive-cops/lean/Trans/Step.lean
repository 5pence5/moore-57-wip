import Trans.Chase

/-!
# The general step (Lemma 2.3 of the paper)
-/

open Finset
open scoped Classical

namespace Cops

variable {V : Type*} {G : SimpleGraph V}

lemma along_dist (hG : G.Connected) (a b : V) (i : ℕ) : G.dist (along hG a b i) b ≤ G.dist a b := by
  by_cases h : G.dist a b ≤ i
  · rw [along_end hG h]; simp
  · have := dist_walk hG (along_step hG a b) i (G.dist a b - i)
    rw [show i + (G.dist a b - i) = G.dist a b by omega, along_end hG le_rfl] at this
    omega

/-- The targets: coarse positions of the robber, then points on the way from the last one to `x`. -/
noncomputable def tar (hG : G.Connected) (φ : V → V) (c : ℕ → ℕ) (M h : ℕ) (x : V) (R : ℕ → V) (j : ℕ) : V :=
  if j ≤ M then φ (R (c j)) else along hG (φ (R (c M))) x ((j - M) * h)

/-- **The general step.** A cop who is within `r` of the place of the robber at time `W` can, with the stated
loss, come within `r'` of the place where the robber will be after `a` more steps, `a` steps before. -/
theorem general_step [Fintype V] (hG : G.Connected) {C C' : (ℕ → V) → Prop}
    {a r' r W v M D B h : ℕ} {p' m' : ℝ} {m : ℕ → ℝ} (φ : V → V)
    (hp' : 0 ≤ p') (hgood : Good G a r' C' p')
    (hC : ∀ R, C R → ∀ t, Step G (R t) (R (t + 1)))
    (hC' : ∀ R, C R → ∀ s, s + a ≤ W → C' fun t => R (s + t))
    (hφ : ∀ x, G.dist x (φ x) ≤ r') (hW : W = v + a + M * h) (hh : 0 < h) (hv0 : 0 < v)
    (hB : h + 2 * r' ≤ B) (hB2 : B ≤ 2 * h) (hv : r + r' + M * h ≤ v) (hD : r + r' ≤ D * h)
    (hm' : 1 ≤ m')
    (hm : ∀ j ≤ M, ∀ u, ∃ S : Finset V, (#S : ℝ) ≤ m j ∧
      ∀ R, C R → R 0 = u → φ (R (v + a + j * h)) ∈ S)
    (hm2 : ∀ u, ∃ S : Finset V, (#S : ℝ) ≤ m' ∧
      ∀ R, C R → ∀ s t, s ≤ t → t ≤ s + a + 3 * B → t ≤ W → R s = u → φ (R t) ∈ S) :
    Good G W r C (p' * Real.exp (-((∑ j ∈ range (M + 1), (Real.log (m j) + Real.log m') +
      (D + 3) * Real.log (Fintype.card V)) / (M + M * h / B + 1 : ℕ)))) := by
  intro x Ω _ X hX hx
  rcases isEmpty_or_nonempty Ω with hΩ | hΩ
  · exact ⟨⟨fun _ _ => x, fun _ _ _ _ => rfl, fun _ _ => .inl rfl⟩, fun _ => rfl, by simp⟩
  have hB0 : 0 < B := by omega
  have hwalk : ∀ ω s n, G.dist (X ω s) (X ω (s + n)) ≤ n := fun ω s n =>
    dist_walk hG (hC _ (hX ω)) s n
  set N : ℝ := (Fintype.card Ω : ℝ) with hN
  have hN0 : 0 < N := by rw [hN]; exact_mod_cast Fintype.card_pos
  have hV1 : (1 : ℝ) ≤ Fintype.card V := by
    have : 0 < Fintype.card V := Fintype.card_pos_iff.2 ⟨x⟩
    exact_mod_cast this
  have hlV : 0 ≤ Real.log (Fintype.card V) := Real.log_nonneg hV1
  have hlm' : 0 ≤ Real.log m' := Real.log_nonneg hm'
  set c : ℕ → ℕ := fun j => v + a + j * h with hc
  set Z : Ω → ℕ → V := fun ω => tar hG φ c M h x (X ω) with hZ
  have hZ1 : ∀ ω j, j ≤ M → Z ω j = φ (X ω (c j)) := fun ω j hj => by
    rw [hZ]; dsimp only [tar]; rw [ite_eq_left hj]
  have hZ2 : ∀ ω j, M ≤ j → Z ω j = along hG (φ (X ω (c M))) x ((j - M) * h) := fun ω j hj => by
    rcases hj.eq_or_lt with rfl | hj
    · rw [hZ1 _ _ le_rfl]; simp [along_zero]
    · rw [hZ]; dsimp only [tar]; rw [ite_eq_right (by omega)]
  have hcM : c M = W := by rw [hc, hW]
  have hxM : ∀ ω, G.dist (φ (X ω (c M))) x ≤ r + r' := by
    intro ω
    have h1 := hG.dist_triangle (u := x) (v := X ω W) (w := φ (X ω W))
    have h2 := hx ω
    have h3 := hφ (X ω W)
    rw [hcM, SimpleGraph.dist_comm]; omega
  have hZstep : ∀ ω j, G.dist (Z ω (j + 1)) (Z ω j) ≤ B := by
    intro ω j
    rw [SimpleGraph.dist_comm]
    by_cases hj : j + 1 ≤ M
    · rw [hZ1 _ _ hj, hZ1 _ _ (by omega)]
      have h1 := hG.dist_triangle (u := φ (X ω (c j))) (v := X ω (c j)) (w := φ (X ω (c (j + 1))))
      have h2 := hG.dist_triangle (u := X ω (c j)) (v := X ω (c (j + 1))) (w := φ (X ω (c (j + 1))))
      have h3 := hφ (X ω (c j))
      have h4 := hφ (X ω (c (j + 1)))
      have h5 := hwalk ω (c j) h
      rw [show c j + h = c (j + 1) by rw [hc]; ring] at h5
      rw [SimpleGraph.dist_comm] at h3
      omega
    · rw [hZ2 _ _ (by omega), hZ2 _ _ (by omega)]
      have := dist_walk hG (along_step hG (φ (X ω (c M))) x) ((j - M) * h) h
      rw [show (j - M) * h + h = (j + 1 - M) * h by rw [Nat.sub_add_comm (by omega)]; ring] at this
      omega
  have hZx : ∀ ω b, G.dist x (Z ω b) ≤ v := by
    intro ω b
    by_cases hb : b ≤ M
    · rw [hZ1 _ _ hb]
      have h1 := hG.dist_triangle (u := x) (v := X ω W) (w := φ (X ω (c b)))
      have h2 := hG.dist_triangle (u := X ω W) (v := X ω (c b)) (w := φ (X ω (c b)))
      have h3 := hwalk ω (c b) ((M - b) * h)
      have h4 : (M - b) * h ≤ M * h := Nat.mul_le_mul_right _ (by omega)
      have h5 : c b + (M - b) * h = W := by
        rw [hc, hW]; dsimp only
        obtain ⟨q, rfl⟩ := Nat.exists_eq_add_of_le hb
        rw [Nat.add_sub_cancel_left]; ring
      rw [h5, SimpleGraph.dist_comm] at h3
      have h6 := hφ (X ω (c b))
      have h7 := hx ω
      omega
    · rw [hZ2 _ _ (by omega), SimpleGraph.dist_comm]
      have h1 := along_dist hG (φ (X ω (c M))) x ((b - M) * h)
      have h2 := hxM ω
      omega
  -- the entropies
  set A : ℕ → ℕ → ℝ := fun k j => ent X Z (stg v B k) j with hA
  have hA0 : ∀ k j, 0 ≤ A k j := fun k j => ent_nonneg _ _ _ _
  have hAanti : ∀ j, Antitone fun k => A k j := fun j k k' hk => ent_anti X Z j (stg_mono hk)
  have hAV : ∀ k j, A k j ≤ N * Real.log (Fintype.card V) := fun k j =>
    ent_le X Z fun ω => ⟨univ, by rw [card_univ], fun _ _ => mem_univ _⟩
  have hhist : ∀ k ω ω', hist k (X ω') = hist k (X ω) → ∀ i < k, X ω' i = X ω i := fun k ω ω' h =>
    hist_eq.1 h
  have hA1 : ∀ j ≤ M, A 0 j ≤ N * Real.log (m j) := by
    intro j hj
    refine ent_le X Z fun ω => ?_
    obtain ⟨S, h1, h2⟩ := hm j hj (X ω 0)
    refine ⟨S, h1, fun ω' h' => ?_⟩
    rw [hZ1 _ _ hj]
    exact h2 _ (hX ω') (hhist _ _ _ h' 0 (by simp [stg]))
  have hA2 : ∀ j, M + D ≤ j → A 0 j ≤ 0 := by
    intro j hj
    have := ent_le X Z (k := stg v B 0) (t := j) (m := 1) fun ω => ⟨{x}, by simp, fun ω' _ => by
      rw [mem_singleton, hZ2 _ _ (by omega)]
      refine along_end hG ((hxM ω').trans (hD.trans (Nat.mul_le_mul_right _ (by omega))))⟩
    rw [Real.log_one, mul_zero] at this
    exact this
  have hA3 : ∀ j ≤ M, A ((j * h - h) / B) j ≤
      N * Real.log m' + if j < 3 then N * Real.log (Fintype.card V) else 0 := by
    intro j hj
    have p1 : 0 ≤ N * Real.log m' := mul_nonneg hN0.le hlm'
    have p2 : 0 ≤ N * Real.log (Fintype.card V) := mul_nonneg hN0.le hlV
    by_cases h3 : j < 3
    · rw [ite_eq_left h3]; have := hAV ((j * h - h) / B) j; linarith
    · rw [ite_eq_right h3, add_zero]
      obtain ⟨K, hK⟩ : ∃ K, (j * h - h) / B = K + 1 := by
        have h1 : 3 * h ≤ j * h := Nat.mul_le_mul_right _ (by omega)
        have : 0 < (j * h - h) / B := Nat.div_pos (by omega) hB0
        exact ⟨(j * h - h) / B - 1, by omega⟩
      have hKl : (K + 1) * B ≤ j * h - h := by rw [← hK]; exact Nat.div_mul_le_self _ _
      have hKu : j * h - h < (K + 2) * B := by
        have := Nat.lt_mul_div_succ (j * h - h) hB0
        rw [hK, mul_comm B] at this; exact this
      have e1 : (K + 1) * B = K * B + B := by ring
      have e2 : (K + 2) * B = K * B + B + B := by ring
      have hjW : j * h ≤ M * h := Nat.mul_le_mul_right _ hj
      rw [hK]
      refine ent_le X Z fun ω => ?_
      obtain ⟨S, h1, h2⟩ := hm2 (X ω (v + K * B))
      refine ⟨S, h1, fun ω' h' => ?_⟩
      rw [hZ1 _ _ hj]
      refine h2 _ (hX ω') (v + K * B) (c j) ?_ ?_ ?_ (hhist _ _ _ h' _ (by rw [stg_succ]; omega))
      · rw [hc]; dsimp only; omega
      · rw [hc]; dsimp only; omega
      · rw [hc, hW]; dsimp only; omega
  -- the count
  have hqM : M * h / B * B ≤ M * h := Nat.div_mul_le_self _ _
  generalize M * h / B = q at hqM ⊢
  set J := M + q + 1 with hJ
  set κ : ℕ → ℕ := fun b => b * h / (B + h) with hκ
  have hκM : ∀ b < J, b - κ b ≤ M := by
    intro b hb
    by_cases hbM : b ≤ M
    · omega
    · obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le (show M ≤ b by omega)
      have h1 : i * B ≤ q * B := Nat.mul_le_mul_right _ (by omega)
      have : i ≤ κ (M + i) := by
        rw [hκ]; dsimp only
        rw [Nat.le_div_iff_mul_le (by omega)]; nlinarith
      omega
  have hcount := count (a := A) hA0 hAanti hh (show h ≤ B by omega) (show M < J by omega) hκM
  set TOT := ∑ j ∈ range (M + 1), (Real.log (m j) + Real.log m') +
      (D + 3) * Real.log (Fintype.card V) with hTOT
  have hsum : ∑ b ∈ range J, costB A κ b ≤ N * TOT := by
    refine hcount.trans ?_
    have s1 : ∑ j ∈ range J, A 0 j ≤
        ∑ j ∈ range (M + 1), N * Real.log (m j) + D * (N * Real.log (Fintype.card V)) := by
      rw [hJ, show M + q + 1 = (M + 1) + q by omega, sum_range_add]
      refine add_le_add (sum_le_sum fun j hj => hA1 j (by rw [mem_range] at hj; omega)) ?_
      calc ∑ i ∈ range q, A 0 (M + 1 + i) ≤
          ∑ i ∈ range q, if i < D then N * Real.log (Fintype.card V) else 0 := by
            refine sum_le_sum fun i _ => ?_
            split_ifs with h1
            · exact hAV _ _
            · exact hA2 _ (by omega)
        _ = #((range q).filter fun i => i < D) * (N * Real.log (Fintype.card V)) := by
            rw [← sum_filter, sum_const, nsmul_eq_mul]
        _ ≤ _ := by
            refine mul_le_mul_of_nonneg_right ?_ (mul_nonneg hN0.le hlV)
            have : #((range q).filter fun i => i < D) ≤ #(range D) := card_le_card fun i hi => by
              simp only [mem_filter, mem_range] at hi ⊢; exact hi.2
            rw [card_range] at this; exact_mod_cast this
    have s2 : ∑ j ∈ range (M + 1), A ((j * h - h) / B) j ≤
        ∑ j ∈ range (M + 1), N * Real.log m' + 3 * (N * Real.log (Fintype.card V)) := by
      refine (sum_le_sum fun j hj => hA3 j (by rw [mem_range] at hj; omega)).trans ?_
      rw [sum_add_distrib]
      refine add_le_add le_rfl ?_
      rw [← sum_filter, sum_const, nsmul_eq_mul]
      refine mul_le_mul_of_nonneg_right ?_ (mul_nonneg hN0.le hlV)
      have : #((range (M + 1)).filter fun j => j < 3) ≤ #(range 3) := card_le_card fun i hi => by
        simp only [mem_filter, mem_range] at hi ⊢; exact hi.2
      rw [card_range] at this; exact_mod_cast this
    refine (add_le_add s1 s2).trans (le_of_eq ?_)
    rw [hTOT, mul_add, sum_add_distrib, mul_add, mul_sum, mul_sum]; ring
  obtain ⟨b, hb, hbc⟩ : ∃ b ∈ range J, costB A κ b ≤ N * (TOT / J) := by
    refine exists_le_of_sum_le ⟨0, by rw [mem_range]; omega⟩ (hsum.trans (le_of_eq ?_))
    rw [sum_const, card_range, nsmul_eq_mul]
    have : (J : ℝ) ≠ 0 := by positivity
    field_simp
  rw [mem_range] at hb
  -- the attempt with parameter `b`
  set n := κ b with hn
  set j := b - n with hj
  have hjM : j ≤ M := hκM b hb
  have hnb : n ≤ b := Nat.div_le_of_le_mul (by nlinarith)
  have hnj : n * B ≤ j * h := by
    have h1 : n * (B + h) ≤ b * h := Nat.div_mul_le_self _ _
    obtain ⟨i, hi⟩ := Nat.exists_eq_add_of_le hnb
    have : j = i := by omega
    rw [this]; rw [hi] at h1; nlinarith
  have hs1 := stg_pos v B n
  obtain ⟨μ, h0, h1, _, h4, h5, h6⟩ := windowZ X Z (tau v B b) 1 (stg v B n - 1)
  rw [show 1 + (stg v B n - 1) = stg v B n by omega] at h4 h5 h6
  have hτ : tau v B b (stg v B n) = j :=
    tau_eq hB0 b le_rfl (by
      rw [stg_succ]
      cases n with
      | zero => simp [stg]; omega
      | succ n => rw [stg_succ]; have : (n + 1) * B = n * B + B := by ring
                  omega)
  rw [hτ, stage_cost X Z hB0] at h5
  rw [hτ] at h4
  have hμ : ∑ ω, -Real.log (μ ω (Z ω j)) ≤ N * (TOT / J) := by
    refine le_trans ?_ hbc
    have e : costB A κ b = ∑ k ∈ range n, (ent X Z (stg v B k) (b - k) -
        ent X Z (stg v B (k + 1)) (b - k)) + ent X Z (stg v B n) j := rfl
    rw [e]
    have e2 : ∑ ω, (Real.log (μ ω (Z ω j)) + Real.log (cH X (stg v B n) ω) -
        Real.log (cK X Z (stg v B n) j ω)) =
        ∑ ω, Real.log (μ ω (Z ω j)) + ent X Z (stg v B n) j := by
      rw [ent, ← sum_add_distrib]; exact sum_congr rfl fun ω _ => by ring
    rw [e2] at h5
    rw [sum_neg_distrib]; linarith
  have hJen := jensen_exp _ h4 hμ
  obtain ⟨g, hg⟩ := h6 fun ω y => if y = Z ω j then 1 else 0
  have hg' : ∑ ω, μ ω (Z ω j) ≤ #(univ.filter fun ω => g.y (stg v B n) (X ω) = Z ω j) := by
    refine le_trans (le_of_eq ?_) (hg.trans (le_of_eq ?_))
    · exact sum_congr rfl fun ω _ => by simp
    · simp
  obtain ⟨P, hP1, hP2⟩ := chase hG hv0 hB0 x (fun ω => hZx ω b) hZstep g n
  set S := univ.filter fun ω => g.y (stg v B n) (X ω) = Z ω j with hS
  have hTa : v + j * h + a = c j := by rw [hc]; dsimp only; omega
  have hjh : j * h ≤ M * h := Nat.mul_le_mul_right _ hjM
  obtain ⟨P', h7, h8⟩ := finish (T := v + j * h) hgood P S (X := X)
    (fun ω _ => hC' _ (hX ω) _ (by rw [hTa, hc, hW]; dsimp only; omega))
    (fun ω hω => by
      rw [hP2 _ _ (by omega), (mem_filter.1 hω).2, hZ1 _ _ hjM, hTa, SimpleGraph.dist_comm]
      exact hφ _)
  refine ⟨P', fun r => by rw [h7, hP1], ?_⟩
  calc _ = p' * (N * Real.exp (-(TOT / J))) := by ring
    _ ≤ p' * #S := mul_le_mul_of_nonneg_left (hJen.trans hg') hp'
    _ ≤ _ := h8
    _ ≤ _ := by
      refine Nat.cast_le.2 (card_le_card fun ω hω => ?_)
      obtain ⟨_, t, ht, h9⟩ := mem_filter.1 hω
      refine mem_filter.2 ⟨mem_univ _, t, ht.trans ?_, h9⟩
      rw [hTa, hc, hW]; dsimp only; omega

end Cops

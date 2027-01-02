import GirthCap.Block

/-! The block theorem for graphs, and the abelian group theorem. -/

open Finset

namespace GirthCap

section
variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- Keep only the edges with both ends in `p`. -/
def keep (p : V → Prop) : SimpleGraph V where
  Adj u v := G.Adj u v ∧ p u ∧ p v
  symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.2, h.2.1⟩⟩
  loopless := ⟨fun _ h => G.loopless.irrefl _ h.1⟩

instance (p : V → Prop) [DecidablePred p] : DecidableRel (keep G p).Adj := fun u v =>
  inferInstanceAs (Decidable (G.Adj u v ∧ p u ∧ p v))

omit [DecidableEq V] in
theorem dT_univ (v : V) : dT G univ v = G.degree v := by
  rw [dT, ← G.card_neighborFinset_eq_degree, SimpleGraph.neighborFinset_eq_filter]

theorem keep_sum (p : V → Prop) [DecidablePred p] :
    ∑ v, (G.degree v : ℝ) ≤ ∑ v, ((keep G p).degree v : ℝ)
      + 2 * ∑ v with ¬ p v, (G.degree v : ℝ) := by
  set Z := univ.filter fun v => ¬ p v
  have h1 : ∀ v, G.degree v ≤ (keep G p).degree v + (if ¬ p v then G.degree v else 0) + dT G Z v := by
    intro v
    by_cases h : p v
    · simp only [h, not_true, ite_false, add_zero]
      rw [← dT_univ, ← dT_univ, dT, dT, dT]
      refine (card_le_card fun w hw => ?_).trans (card_union_le _ _)
      have hw := (mem_filter.1 hw).2
      by_cases h' : p w
      · exact mem_union_left _ (mem_filter.2 ⟨mem_univ _, hw, h, h'⟩)
      · exact mem_union_right _ (mem_filter.2 ⟨mem_filter.2 ⟨mem_univ _, h'⟩, hw⟩)
    · simp only [h, not_false_eq_true, ite_true]; omega
  have h2 : ∑ v, dT G Z v = ∑ v ∈ Z, G.degree v := by
    rw [swap]; exact sum_congr rfl fun v _ => dT_univ G v
  have h3 := sum_le_sum fun v (_ : v ∈ univ) => h1 v
  rw [sum_add_distrib, sum_add_distrib, h2, ← sum_filter] at h3
  have h4 : ((∑ v, G.degree v : ℕ) : ℝ) ≤ ((∑ v, (keep G p).degree v + ∑ v ∈ Z, G.degree v
    + ∑ v ∈ Z, G.degree v : ℕ) : ℝ) := Nat.cast_le.2 h3
  push_cast at h4
  linarith

/-- Few edges meet vertices of large degree or small blocks. -/
theorem bad_sum (hC : ∀ u v, u ≠ v → #(univ.filter fun z => G.Adj z u ∧ G.Adj z v) ≤ 1)
    (hV : 0 < Fintype.card V) {ι : Type*} [Fintype ι] [DecidableEq ι] (f : V → ι) {C c : ℝ}
    (hc : 0 < c) (hι : (Fintype.card ι : ℝ) ≤ C * √(Fintype.card V)) :
    ∑ v with ¬ ((G.degree v : ℝ) ≤ √(Fintype.card V) / c ∧ c * √(Fintype.card V) ≤ bs f v),
      (G.degree v : ℝ) ≤ (3 * c + √(3 * C * c)) * (Fintype.card V * √(Fintype.card V)) := by
  set n : ℝ := (Fintype.card V : ℝ) with hn
  have hn0 : 0 < n := Nat.cast_pos.2 hV
  have hn1 : 1 ≤ n := by rw [hn]; exact_mod_cast hV
  have hr : 0 < √n := Real.sqrt_pos.2 hn0
  have hr2 : √n * √n = n := Real.mul_self_sqrt hn0.le
  have hr1 : 1 ≤ √n := Real.one_le_sqrt.2 hn1
  have hC0 : 0 ≤ C := by
    by_contra h
    have := mul_neg_of_neg_of_pos (not_le.1 h) hr
    linarith [Nat.cast_nonneg (α := ℝ) (Fintype.card ι)]
  set D := ∑ v, (G.degree v : ℝ)
  have hD0 : 0 ≤ D := sum_nonneg fun _ _ => Nat.cast_nonneg _
  set Q := ∑ v, (G.degree v : ℝ) ^ 2
  have hQ : Q ≤ n ^ 2 + D := by
    have := pairs G hC univ
    simpa [dT_univ, hn] using this
  have hcs : D ^ 2 ≤ n * Q := by
    have := sq_sum_le_card_mul_sum_sq (s := (univ : Finset V)) (f := fun v => (G.degree v : ℝ))
    simpa [hn] using this
  have hD : D ≤ 2 * (n * √n) := by
    by_contra h
    push Not at h
    have a : D ^ 2 ≤ n ^ 3 + n * D := by nlinarith
    have b : (2 * (n * √n)) * D ≤ D * D := mul_le_mul_of_nonneg_right h.le hD0
    have e : n * D ≤ n * √n * D := by
      have := mul_le_mul_of_nonneg_left hr1 (mul_nonneg hn0.le hD0); nlinarith
    have g : n * √n * (2 * (n * √n)) < n * √n * D := mul_lt_mul_of_pos_left h (by positivity)
    have i : n * √n * (2 * (n * √n)) = 2 * n ^ 3 := by
      calc _ = 2 * n ^ 2 * (√n * √n) := by ring
        _ = _ := by rw [hr2]; ring
    have j : 0 < n ^ 3 := by positivity
    nlinarith
  have hQ3 : Q ≤ 3 * n ^ 2 := by
    have : n * √n ≤ n * n := mul_le_mul_of_nonneg_left (by nlinarith) hn0.le
    nlinarith
  set H := univ.filter fun v => ¬ (G.degree v : ℝ) ≤ √n / c
  set Z := univ.filter fun v => ¬ c * √n ≤ bs f v
  have hsub : (univ.filter fun v => ¬ ((G.degree v : ℝ) ≤ √n / c ∧ c * √n ≤ bs f v)) ⊆ H ∪ Z := by
    intro v hv
    have := (mem_filter.1 hv).2
    by_cases h : (G.degree v : ℝ) ≤ √n / c
    · exact mem_union_right _ (mem_filter.2 ⟨mem_univ _, fun h' => this ⟨h, h'⟩⟩)
    · exact mem_union_left _ (mem_filter.2 ⟨mem_univ _, h⟩)
  have b1 : ∑ v ∈ H, (G.degree v : ℝ) ≤ 3 * c * (n * √n) := by
    have h1 : √n / c * ∑ v ∈ H, (G.degree v : ℝ) ≤ Q := by
      rw [mul_sum]
      refine (sum_le_sum fun v hv => ?_).trans (sum_le_univ_sum_of_nonneg fun _ => sq_nonneg _)
      have := (not_le.1 (mem_filter.1 hv).2).le
      rw [sq]; exact mul_le_mul_of_nonneg_right this (Nat.cast_nonneg _)
    have h2 : √n / c * ∑ v ∈ H, (G.degree v : ℝ) ≤ √n / c * (3 * c * (n * √n)) := by
      have : √n / c * (3 * c * (n * √n)) = 3 * n * (√n * √n) := by field_simp
      rw [this, hr2]; nlinarith
    exact le_of_mul_le_mul_left h2 (by positivity)
  have hZ : (#Z : ℝ) ≤ C * c * n := by
    have h1 : (#Z : ℝ) ≤ ∑ _i : ι, c * √n := by
      rw [card_eq_sum_card_fiberwise (f := f) (t := univ) fun _ _ => mem_univ _, Nat.cast_sum]
      refine sum_le_sum fun i _ => ?_
      rcases (Z.filter fun v => f v = i).eq_empty_or_nonempty with h | ⟨v, hv⟩
      · rw [h]; simp; positivity
      · have hv' := mem_filter.1 hv
        have h3 := (not_le.1 (mem_filter.1 hv'.1).2).le
        refine le_trans ?_ h3
        unfold bs
        exact_mod_cast card_le_card fun w hw => by
          have := mem_filter.1 hw
          exact mem_filter.2 ⟨mem_univ _, this.2.trans hv'.2.symm⟩
    rw [sum_const, nsmul_eq_mul, card_univ] at h1
    have h2 := mul_le_mul_of_nonneg_right hι (by positivity : 0 ≤ c * √n)
    have h3 : C * √n * (c * √n) = C * c * (√n * √n) := by ring
    rw [h3, hr2] at h2
    linarith
  have b2 : ∑ v ∈ Z, (G.degree v : ℝ) ≤ √(3 * C * c) * (n * √n) := by
    have h1 := sq_sum_le_card_mul_sum_sq (s := Z) (f := fun v => (G.degree v : ℝ))
    have h2 : ∑ v ∈ Z, (G.degree v : ℝ) ^ 2 ≤ Q := sum_le_univ_sum_of_nonneg fun _ => sq_nonneg _
    have h3 : (∑ v ∈ Z, (G.degree v : ℝ)) ^ 2 ≤ (C * c * n) * (3 * n ^ 2) :=
      h1.trans (mul_le_mul hZ (h2.trans hQ3) (sum_nonneg fun _ _ => sq_nonneg _) (by positivity))
    refine le_of_sq_le_sq ?_ (by positivity)
    rw [mul_pow, Real.sq_sqrt (by positivity)]
    have : (n * √n) ^ 2 = n ^ 2 * (√n * √n) := by ring
    rw [this, hr2]; linarith
  calc _ ≤ ∑ v ∈ H ∪ Z, (G.degree v : ℝ) :=
        sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => Nat.cast_nonneg _
    _ ≤ ∑ v ∈ H, (G.degree v : ℝ) + ∑ v ∈ Z, (G.degree v : ℝ) := by
        rw [← sum_union_inter]; linarith [sum_nonneg fun v (_ : v ∈ H ∩ Z) => Nat.cast_nonneg (α := ℝ) (G.degree v)]
    _ ≤ _ := by linarith
end

open Matrix in
/-- Cubes of nonnegative matrices are monotone in trace. -/
theorem trace_mono {V : Type*} [Fintype V] [DecidableEq V] {B B' : Matrix V V ℝ}
    (h0 : ∀ x y, 0 ≤ B x y) (h : ∀ x y, B x y ≤ B' x y) : trace (B ^ 3) ≤ trace (B' ^ 3) := by
  rw [pow_succ, sq, pow_succ, sq, trace, trace]
  refine sum_le_sum fun x _ => ?_
  rw [diag_apply, diag_apply, Matrix.mul_apply, Matrix.mul_apply]
  refine sum_le_sum fun z _ => ?_
  rw [Matrix.mul_apply, Matrix.mul_apply]
  have h1 : ∑ j, B x j * B j z ≤ ∑ j, B' x j * B' j z := sum_le_sum fun y _ =>
    mul_le_mul (h _ _) (h _ _) (h0 _ _) ((h0 _ _).trans (h _ _))
  exact mul_le_mul h1 (h _ _) (h0 _ _)
    (sum_nonneg fun y _ => mul_nonneg ((h0 _ _).trans (h _ _)) ((h0 _ _).trans (h _ _)))

open Matrix in
/-- **Block theorem with triangles.** Let `f` map the vertices to at most `C√n` blocks. The weight
of closed 3-walks in the pattern is `tr (PAP)³ = ∑ e(X,Y) e(Y,Z) e(Z,X) / (|X||Y||Z|)`. If it is at
most `τ n^{3/2}` and the degree sum is `ρ n^{3/2}`, then `2ρ³ ≤ ρ + τ + ε` for large `n`. -/
theorem block_tri (C ε : ℝ) (hε : 0 < ε) : ∃ N : ℕ,
    ∀ (V : Type*) [Fintype V] [DecidableEq V], N ≤ Fintype.card V →
      ∀ (G : SimpleGraph V) [DecidableRel G.Adj],
      (∀ u v, u ≠ v → #(univ.filter fun z => G.Adj z u ∧ G.Adj z v) ≤ 1) →
      ∀ (ι : Type*) [Fintype ι] [DecidableEq ι] (f : V → ι),
      (Fintype.card ι : ℝ) ≤ C * √(Fintype.card V) → ∀ τ ρ : ℝ, 0 ≤ τ →
      trace ((avg f * G.adjMatrix ℝ * avg f) ^ 3) ≤ τ * (Fintype.card V * √(Fintype.card V)) →
      ∑ v, (G.degree v : ℝ) = ρ * (Fintype.card V * √(Fintype.card V)) →
      2 * ρ ^ 3 ≤ ρ + τ + ε := by
  set C' := max C 0
  have hC' : 0 ≤ C' := le_max_right _ _
  -- loss of edges at most `η n^{3/2}`
  set η : ℝ := min (ε / 100) 1 with hη
  have hη0 : 0 < η := by positivity
  have hη1 : 100 * η ≤ ε := by have := min_le_left (ε / 100) 1; linarith
  set c : ℝ := min (η / 12) (η ^ 2 / (48 * (C' + 1)))
  have hc : 0 < c := by positivity
  have hc1 : 12 * c ≤ η := by have := min_le_left (η / 12) (η ^ 2 / (48 * (C' + 1))); linarith
  have hc2 : √(3 * C' * c) ≤ η / 4 := by
    refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
    have h : c * (48 * (C' + 1)) ≤ η ^ 2 := (le_div_iff₀ (by positivity)).1 (min_le_right _ _)
    nlinarith
  obtain ⟨N, hN⟩ := core_tri (1 + 1 / c ^ 2) (1 / c) (ε / 2) (by positivity) (by positivity) (by positivity)
  refine ⟨N + 1, ?_⟩
  intro V _ _ hV G _ hC ι _ _ f hι τ ρ hτ htr hρ
  classical
  have hV0 : 0 < Fintype.card V := by omega
  have hn0 : 0 < (Fintype.card V : ℝ) := Nat.cast_pos.2 hV0
  have hr : 0 < √(Fintype.card V : ℝ) := Real.sqrt_pos.2 hn0
  have hι' : (Fintype.card ι : ℝ) ≤ C' * √(Fintype.card V) :=
    hι.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hr.le)
  let p : V → Prop := fun v => (G.degree v : ℝ) ≤ √(Fintype.card V) / c ∧ c * √(Fintype.card V) ≤ bs f v
  have hb := bad_sum G hC hV0 f hc hι'
  have hk := keep_sum G p
  have hCk : ∀ u v, u ≠ v → #(univ.filter fun z => (keep G p).Adj z u ∧ (keep G p).Adj z v) ≤ 1 :=
    fun u v h => (card_le_card (monotone_filter_right _ fun z _ hz => ⟨hz.1.1, hz.2.1⟩)).trans (hC u v h)
  have hdk : ∀ v, ((keep G p).degree v : ℝ) ≤ √(Fintype.card V) / c := by
    intro v
    by_cases h : p v
    · refine le_trans ?_ h.1
      rw [← dT_univ, ← dT_univ]
      exact Nat.cast_le.2 (card_le_card fun z hz =>
        mem_filter.2 ⟨mem_univ _, (mem_filter.1 hz).2.1⟩)
    · have : (keep G p).degree v = 0 := by
        rw [← dT_univ, dT, card_eq_zero, filter_eq_empty_iff]
        exact fun w _ hw => h hw.2.1
      rw [this]; simp; positivity
  obtain ⟨B, hB, b1, b2, b3, b5, b6⟩ := block_regular (keep G p) hCk hdk (by positivity)
    (s₀ := c * √(Fintype.card V)) (by positivity) f
    (fun x => by
      by_cases h : c * √(Fintype.card V) ≤ bs f x
      · exact Or.inl h
      · refine Or.inr fun y hy z hz => h ?_
        have := hz.2.2.2
        rwa [bs_congr f hy] at this)
  have e1 : 1 + √(Fintype.card V) / c / (c * √(Fintype.card V)) = 1 + 1 / c ^ 2 := by field_simp
  have e2 : √(Fintype.card V) / c = 1 / c * √(Fintype.card V) := by ring
  rw [e1] at b3
  rw [e2] at b5
  have b4 : trace (B ^ 3) ≤ τ * (Fintype.card V * √(Fintype.card V)) := by
    refine (trace_mono b2 fun x y => ?_).trans htr
    rw [hB, Matrix.mul_apply, Matrix.mul_apply]
    refine sum_le_sum fun v _ => mul_le_mul_of_nonneg_right ?_ (avg_nonneg f _ _)
    rw [Matrix.mul_apply, Matrix.mul_apply]
    refine sum_le_sum fun u _ => mul_le_mul_of_nonneg_left ?_ (avg_nonneg f _ _)
    rw [SimpleGraph.adjMatrix_apply, SimpleGraph.adjMatrix_apply]
    by_cases h : (keep G p).Adj u v
    · simp [h, h.1]
    · rw [ite_eq_right h]; split_ifs <;> norm_num
  set m : ℝ := (Fintype.card V : ℝ) * √(Fintype.card V)
  have hm : 0 < m := by positivity
  obtain ⟨ρ', hρ'⟩ : ∃ ρ', ∑ v, ((keep G p).degree v : ℝ) = ρ' * m :=
    ⟨(∑ v, ((keep G p).degree v : ℝ)) / m, by field_simp⟩
  have key := hN V (by omega) B τ ρ' b1 b2 b3 hτ b4 b5 (b6.trans hρ')
  have hle : ρ ≤ ρ' + η := by
    have h3 := mul_le_mul_of_nonneg_right (by linarith : 3 * c + √(3 * C' * c) ≤ η / 2) hm.le
    have h4 : m * ρ ≤ m * (ρ' + η) := by rw [hρ, hρ'] at hk; linarith
    exact le_of_mul_le_mul_left h4 hm
  have hρ'0 : 0 ≤ ρ' := by
    have : 0 ≤ ∑ v, ((keep G p).degree v : ℝ) := sum_nonneg fun _ _ => Nat.cast_nonneg _
    rw [hρ'] at this; exact nonneg_of_mul_nonneg_left this hm
  have hρ'2 : ρ' ≤ 2 := by
    have q := pairs (keep G p) hCk univ
    have cs := sq_sum_le_card_mul_sum_sq (s := (univ : Finset V))
      (f := fun v => ((keep G p).degree v : ℝ))
    simp only [dT_univ, card_univ] at q cs
    rw [hρ'] at q cs
    by_contra h
    push Not at h
    have hn1 : (1 : ℝ) ≤ Fintype.card V := by exact_mod_cast hV0
    have hr1 : 1 ≤ √(Fintype.card V : ℝ) := Real.one_le_sqrt.2 hn1
    have hr2 : √(Fintype.card V : ℝ) * √(Fintype.card V) = Fintype.card V := Real.mul_self_sqrt hn0.le
    have i1 : (ρ' * m) ^ 2 = (Fintype.card V : ℝ) ^ 3 * ρ' ^ 2 := by
      calc _ = ρ' ^ 2 * (Fintype.card V : ℝ) ^ 2 * (√(Fintype.card V) * √(Fintype.card V)) := by ring
        _ = _ := by rw [hr2]; ring
    have i2 : (Fintype.card V : ℝ) * m ≤ (Fintype.card V : ℝ) ^ 3 := by
      have : √(Fintype.card V : ℝ) ≤ Fintype.card V := by nlinarith
      calc _ = (Fintype.card V : ℝ) ^ 2 * √(Fintype.card V) := by ring
        _ ≤ (Fintype.card V : ℝ) ^ 2 * Fintype.card V := mul_le_mul_of_nonneg_left this (by positivity)
        _ = _ := by ring
    have i3 : (Fintype.card V : ℝ) ^ 3 * ρ' ^ 2 ≤ (Fintype.card V : ℝ) ^ 3 * (1 + ρ') := by
      have := mul_le_mul_of_nonneg_left q hn0.le
      have := mul_le_mul_of_nonneg_left i2 hρ'0
      rw [← i1]; linarith
    have := le_of_mul_le_mul_left i3 (by positivity)
    nlinarith
  by_cases h : ρ ≤ ρ'
  · by_cases h7 : ρ ≤ 7 / 10
    · have hρ0 : 0 ≤ ρ := by
        have : 0 ≤ ∑ v, (G.degree v : ℝ) := sum_nonneg fun _ _ => Nat.cast_nonneg _
        rw [hρ] at this; exact nonneg_of_mul_nonneg_left this hm
      have h1 : ρ ^ 2 ≤ 1 / 2 := by nlinarith
      have h2 : ρ * ρ ^ 2 ≤ ρ * (1 / 2) := mul_le_mul_of_nonneg_left h1 hρ0
      have h3 : ρ ^ 3 = ρ * ρ ^ 2 := by ring
      linarith
    · have a1 : 0 ≤ ρ' - ρ := by linarith
      have a2 : (1 : ℝ) ≤ 2 * (ρ' ^ 2 + ρ' * ρ + ρ ^ 2) := by nlinarith
      have a3 := mul_le_mul_of_nonneg_left a2 a1
      have a4 : (ρ' - ρ) * (2 * (ρ' ^ 2 + ρ' * ρ + ρ ^ 2)) = 2 * ρ' ^ 3 - 2 * ρ ^ 3 := by ring
      linarith
  · have a1 : 0 ≤ ρ - ρ' := by linarith
    have hη2 : η ≤ 1 := min_le_right _ _
    have hρ3 : ρ ≤ 3 := by linarith
    by_cases h7 : ρ ≤ 0
    · have h8 : ρ ^ 3 = ρ * ρ ^ 2 := by ring
      have h9 : ρ = 0 := le_antisymm h7 (by linarith)
      rw [h9]; norm_num; linarith
    have a2 : 2 * (ρ ^ 2 + ρ * ρ' + ρ' ^ 2) ≤ 38 := by
      have q1 : ρ * ρ ≤ 3 * 3 := mul_le_mul hρ3 hρ3 (by linarith) (by norm_num)
      have q2 : ρ * ρ' ≤ 3 * 2 := mul_le_mul hρ3 hρ'2 hρ'0 (by norm_num)
      have q3 : ρ' * ρ' ≤ 2 * 2 := mul_le_mul hρ'2 hρ'2 hρ'0 (by norm_num)
      have q4 : ρ ^ 2 = ρ * ρ := sq ρ
      have q5 : ρ' ^ 2 = ρ' * ρ' := sq ρ'
      linarith
    have a3 := mul_le_mul_of_nonneg_left a2 a1
    have a4 : (ρ - ρ') * (2 * (ρ ^ 2 + ρ * ρ' + ρ' ^ 2)) = 2 * ρ ^ 3 - 2 * ρ' ^ 3 := by ring
    linarith

/-- **Block theorem.** For all `C` and `ε > 0` there is `N` such that the following holds for every
graph on `n ≥ N` vertices in which two distinct vertices have at most one common neighbour (no
4-cycles). Let `f` map the vertices to at most `C√n` blocks so that the pattern of blocks has no
closed walk of length 3. Then the degree sum is at most `(1/√2 + ε) n^{3/2}`. -/
theorem block_theorem (C ε : ℝ) (hε : 0 < ε) : ∃ N : ℕ,
    ∀ (V : Type*) [Fintype V] [DecidableEq V], N ≤ Fintype.card V →
      ∀ (G : SimpleGraph V) [DecidableRel G.Adj],
      (∀ u v, u ≠ v → #(univ.filter fun z => G.Adj z u ∧ G.Adj z v) ≤ 1) →
      ∀ (ι : Type*) [Fintype ι] (f : V → ι), (Fintype.card ι : ℝ) ≤ C * √(Fintype.card V) →
      (∀ u v u' v' u'' v'', G.Adj u v → G.Adj u' v' → G.Adj u'' v'' →
        f v = f u' → f v' = f u'' → f v'' = f u → False) →
      ∑ v, (G.degree v : ℝ) ≤ (1 / √2 + ε) * (Fintype.card V * √(Fintype.card V)) := by
  obtain ⟨N, hN⟩ := block_tri C ε hε
  refine ⟨N + 1, ?_⟩
  intro V _ _ hV G _ hC ι _ f hι hT
  classical
  have hn0 : 0 < (Fintype.card V : ℝ) := Nat.cast_pos.2 (by omega)
  have hm : 0 < (Fintype.card V : ℝ) * √(Fintype.card V) := by positivity
  have key := hN V (by omega) G hC ι f hι 0 ((∑ v, (G.degree v : ℝ)) / (Fintype.card V * √(Fintype.card V)))
    le_rfl (by rw [trace_zero G f hT, zero_mul]) (by field_simp)
  rw [← div_le_iff₀ hm]
  set ρ := (∑ v, (G.degree v : ℝ)) / (Fintype.card V * √(Fintype.card V))
  have h1 : 0 < 1 / √2 := by positivity
  have h2 : (1 / √2) ^ 2 = (1 / 2 : ℝ) := by rw [div_pow, Real.sq_sqrt (by norm_num)]; norm_num
  set σ : ℝ := 1 / √2
  by_contra h
  push Not at h
  have h3 : σ * ε ≤ ρ * ε := mul_le_mul_of_nonneg_right (by linarith) hε.le
  have h4 : ρ ^ 2 ≥ 1 / 2 + 2 * σ * ε := by nlinarith
  have h5 : ρ * (2 * ρ ^ 2 - 1) ≥ ρ * (4 * σ * ε) := mul_le_mul_of_nonneg_left (by linarith) (by linarith)
  have h6 : σ * σ ≤ ρ * σ := mul_le_mul_of_nonneg_right (by linarith) h1.le
  have h7 : ρ * (4 * σ * ε) ≥ 2 * ε := by
    have := mul_le_mul_of_nonneg_right h6 hε.le; nlinarith
  have h8 : ρ * (2 * ρ ^ 2 - 1) = 2 * ρ ^ 3 - ρ := by ring
  linarith

end GirthCap

import MetricDimension.NibGrow

/-!
# A matching that covers almost everything

A form of the theorems of Pippenger and Kahn on nearly perfect matchings.
-/

open Finset

set_option linter.unusedSectionVars false

namespace Nib

variable {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
variable {vs : E → Finset V} {w : E → ℝ} {k : ℕ} {κ : ℝ}

/-- Edges are chosen in proportion to their weight, at most. -/
def Small (ε : ℝ) (D : Dist vs) (w : E → ℝ) (y : ℝ) : Prop := ∀ e, D.b e ≤ (1 + ε) * w e * (1 - y)

lemma small_step {ε : ℝ} (H : Hyp vs w k κ) (D : Dist vs) {y θ C C₁ η : ℝ} (hy : 0 < y)
    (hθ : 0 < θ) (hC : 1 ≤ C) (hC1 : C ≤ C₁) (hθ1 : θ * C₁ ^ k ≤ ε) (hη : 0 < η)
    (hp : ∀ e, 0 ≤ prob vs w η y e) (hs : ∑ e, prob vs w η y e ≤ 1) (hN : Near D y θ C)
    (hb : Small ε D w y) : Small ε (D.next (prob vs w η y) hp hs) w (y * (1 - η)) := by
  intro e
  refine (next_b D _ hp hs e).trans ?_
  have h1 := (abs_le.1 (hN (vs e))).2
  have h2 : C ^ #(vs e) ≤ C₁ ^ k :=
    (pow_le_pow_right₀ hC (H.card e)).trans (pow_le_pow_left₀ (by linarith) hC1 k)
  have h3 : θ * C ^ #(vs e) ≤ ε := (mul_le_mul_of_nonneg_left h2 hθ.le).trans hθ1
  have h4 : D.a (vs e) ≤ (1 + ε) * y ^ #(vs e) := by
    have : 0 < y ^ #(vs e) := by positivity
    nlinarith
  obtain ⟨s, hs'⟩ : ∃ s, #(vs e) = s + 1 := ⟨#(vs e) - 1, by have := (H.ne e).card_pos; omega⟩
  have h5 : prob vs w η y e * D.a (vs e) ≤ (1 + ε) * w e * (η * y) := by
    calc _ ≤ prob vs w η y e * ((1 + ε) * y ^ #(vs e)) := mul_le_mul_of_nonneg_left h4 (hp e)
      _ = _ := by
        unfold prob
        rw [hs', Nat.add_sub_cancel, pow_succ]
        have : y ^ s ≠ 0 := by positivity
        field_simp
  have := hb e
  nlinarith

/-- Many small steps: `y` drops by a constant factor and `C` at most doubles. -/
lemma slice (H : Hyp vs w k κ) (hκ : 0 ≤ κ) {ε θ : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1 / 2)
    (hθ : 0 < θ) (hκθ : κ * ((ε ^ k)⁻¹ + 1) ≤ θ) (hθ1 : θ * (4 / ε) ^ k ≤ ε)
    (D : Dist vs) {y : ℝ} (hy : 2 * ε ≤ y) (hy1 : y ≤ 1) (hN : Near D y θ (2 / ε))
    (hb : Small ε D w y) :
    ∃ (D' : Dist vs) (y' : ℝ), ε ≤ y' ∧
      y' ≤ y * Real.exp (-(1 / (4 * ((4 / ε) ^ k + (ε ^ k)⁻¹ + 4)))) ∧
      Near D' y' θ (4 / ε) ∧ Small ε D' w y' := by
  set Z := (ε ^ k)⁻¹ with hZ
  set C₁ := 4 / ε with hC₁
  set b := C₁ ^ k + Z + 4 with hbd
  have hZ1 : 1 ≤ Z := by
    rw [hZ]; exact (one_le_inv₀ (by positivity)).2 (pow_le_one₀ hε.le (by linarith))
  have hC10 : 0 < C₁ := by positivity
  have hb4 : 4 ≤ b := by have : 0 < C₁ ^ k := by positivity
                         linarith
  have hC2 : 2 ≤ 2 / ε := by rw [le_div_iff₀ hε]; linarith
  have hCC : C₁ = 2 * (2 / ε) := by rw [hC₁]; ring
  set W := ∑ e, w e with hW
  have hW0 : 0 ≤ W := sum_nonneg fun e _ => H.w0 e
  obtain ⟨N, hN1⟩ := exists_nat_gt (1 / θ + 1 + W * Z)
  have hNpos : (0 : ℝ) < N := by
    have : 0 < 1 / θ := by positivity
    have : 0 ≤ W * Z := by positivity
    linarith
  set η := 1 / (4 * b * N) with hηd
  have hη : 0 < η := by positivity
  have hηN : η * N = 1 / (4 * b) := by rw [hηd]; field_simp
  have hηle : η ≤ 1 / N := by
    rw [hηd]; apply one_div_le_one_div_of_le hNpos; nlinarith
  have hηθ : η ≤ θ := by
    refine hηle.trans ?_
    rw [div_le_iff₀ hNpos]
    have h1 : 1 / θ ≤ N := by have : 0 ≤ W * Z := by positivity
                              linarith
    rw [div_le_iff₀ hθ] at h1; linarith
  have hN1' : (1 : ℝ) ≤ N := by
    have : 0 < 1 / θ := by positivity
    have : 0 ≤ W * Z := by positivity
    linarith
  have hηb : b * η ≤ 1 := by
    have : b * η = 1 / (4 * N) := by rw [hηd]; field_simp
    rw [this, div_le_one (by positivity)]; linarith
  have hη1 : η ≤ 1 / 4 := by nlinarith
  have hηW : η * (W * Z) ≤ 1 := by
    have h1 : W * Z ≤ N := by have : 0 < 1 / θ := by positivity
                              linarith
    calc η * (W * Z) ≤ 1 / N * N := mul_le_mul hηle h1 (by positivity) (by positivity)
      _ = 1 := by field_simp
  have hlow : ∀ j ≤ N, ε ≤ y * (1 - η) ^ j := by
    intro j hj
    have h1 := one_add_mul_le_pow (a := -η) (by linarith) j
    rw [← sub_eq_add_neg] at h1
    have h2 : (j : ℝ) * η ≤ 1 / 2 := by
      have h3 : (j : ℝ) ≤ N := by exact_mod_cast hj
      have h4 : (j : ℝ) * η ≤ 1 / (4 * b) := by rw [← hηN, mul_comm]; gcongr
      refine h4.trans ?_
      apply one_div_le_one_div_of_le (by norm_num); linarith
    nlinarith
  have hCj : ∀ j ≤ N, 2 / ε * (1 + b * η) ^ j ≤ C₁ := by
    intro j hj
    rw [hCC, mul_comm]
    refine mul_le_mul_of_nonneg_right ?_ (by positivity)
    have h1 : (1 + b * η) ^ j ≤ (1 + b * η) ^ N := pow_le_pow_right₀ (by nlinarith) hj
    have h2 : (1 + b * η) ^ N ≤ Real.exp (b * η) ^ N := by
      refine pow_le_pow_left₀ (by positivity) ?_ N
      linarith [Real.add_one_le_exp (b * η)]
    rw [← Real.exp_nat_mul] at h2
    have h3 : (N : ℝ) * (b * η) = 1 / 4 := by rw [hηd]; field_simp
    rw [h3] at h2
    have h4 : Real.exp (1 / 4) ≤ 2 := by
      have h5 : Real.exp (1 / 4) ^ 4 = Real.exp 1 := by rw [← Real.exp_nat_mul]; norm_num
      by_contra h6
      have h7 : (2 : ℝ) ^ 4 ≤ Real.exp (1 / 4) ^ 4 := pow_le_pow_left₀ (by norm_num) (not_le.1 h6).le 4
      have := Real.exp_one_lt_d9
      rw [h5] at h7; linarith
    linarith
  have main : ∀ j ≤ N, ∃ D' : Dist vs,
      Near D' (y * (1 - η) ^ j) θ (2 / ε * (1 + b * η) ^ j) ∧ Small ε D' w (y * (1 - η) ^ j) := by
    intro j
    induction j with
    | zero => intro _; exact ⟨D, by simpa using hN, by simpa using hb⟩
    | succ j ih =>
      intro hj
      obtain ⟨D', h1, h2⟩ := ih (by omega)
      have hl := hlow j (by omega)
      have hyj : 0 < y * (1 - η) ^ j := by linarith
      have hyj1 : y * (1 - η) ^ j ≤ 1 := by
        have h5 : (1 - η) ^ j ≤ 1 := pow_le_one₀ (by linarith) (by linarith)
        have h6 : 0 ≤ (1 - η) ^ j := pow_nonneg (by linarith) _
        nlinarith
      have hp : ∀ e, 0 ≤ prob vs w η (y * (1 - η) ^ j) e := fun e =>
        mul_nonneg (mul_nonneg hη.le (H.w0 e)) (by positivity)
      have hZy : ((y * (1 - η) ^ j) ^ k)⁻¹ ≤ Z :=
        inv_anti₀ (by positivity) (pow_le_pow_left₀ hε.le hl k)
      have hs : ∑ e, prob vs w η (y * (1 - η) ^ j) e ≤ 1 := by
        refine le_trans ?_ hηW
        rw [hW, sum_mul, mul_sum]
        refine sum_le_sum fun e _ => ?_
        unfold prob
        rw [mul_assoc]
        refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_ (H.w0 e)) hη.le
        refine le_trans ?_ hZy
        have := H.card e
        exact inv_anti₀ (by positivity) (pow_le_pow_of_le_one hyj.le hyj1 (by omega))
      have hC2' : 2 ≤ 2 / ε * (1 + b * η) ^ j := by
        have : 1 ≤ (1 + b * η) ^ j := one_le_pow₀ (by nlinarith)
        nlinarith
      have hCj' := hCj j (by omega)
      refine ⟨D'.next _ hp hs, ?_, ?_⟩
      · have := near_step H hκ D' hyj hyj1 hθ hC2' hCj' hZ1 hZy hη hηθ hκθ hηb hp hs h1
        rw [pow_succ, pow_succ, ← mul_assoc, ← mul_assoc]; exact this
      · have := small_step H D' hyj hθ (by linarith) hCj' hθ1 hη hp hs h1 h2
        rw [pow_succ, ← mul_assoc]; exact this
  obtain ⟨D', h1, h2⟩ := main N le_rfl
  refine ⟨D', _, hlow N le_rfl, ?_, ?_, h2⟩
  · refine mul_le_mul_of_nonneg_left ?_ (by linarith)
    have h3 : (1 - η) ^ N ≤ Real.exp (-η) ^ N := by
      refine pow_le_pow_left₀ (by linarith) ?_ N
      linarith [Real.add_one_le_exp (-η)]
    rw [← Real.exp_nat_mul] at h3
    have h4 : (N : ℝ) * -η = -(1 / (4 * b)) := by rw [← hηN]; ring
    rwa [h4] at h3
  · intro A
    refine (h1 A).trans ?_
    have hyN : 0 < y * (1 - η) ^ N := lt_of_lt_of_le hε (hlow N le_rfl)
    have h7 : (2 / ε * (1 + b * η) ^ N) ^ #A ≤ C₁ ^ #A :=
      pow_le_pow_left₀ (by positivity) (hCj N le_rfl) _
    gcongr

/-- Back from `4/ε` to `2/ε`: for large sets the trivial bound is enough. -/
lemma near_back (D : Dist vs) {ε θ θ' y : ℝ} (hε : 0 < ε) (hθ : 0 < θ) 
    (hθθ : θ' ≤ θ ^ 2) (hy : ε ≤ y) (hy1 : y ≤ 1) (h : Near D y θ' (4 / ε)) :
    Near D y θ (2 / ε) := by
  intro A
  have hy0 : 0 < y := by linarith
  by_cases h2 : θ * 2 ^ #A ≤ 1
  · refine (h A).trans ?_
    have h3 : (4 / ε) ^ #A = 2 ^ #A * (2 / ε) ^ #A := by rw [← mul_pow]; congr 1; ring
    rw [h3]
    refine mul_le_mul_of_nonneg_right ?_ (by positivity)
    have h4 : θ' * 2 ^ #A ≤ θ := by
      have : θ' * 2 ^ #A ≤ θ ^ 2 * 2 ^ #A := by gcongr
      nlinarith
    calc θ' * (2 ^ #A * (2 / ε) ^ #A) = (θ' * 2 ^ #A) * (2 / ε) ^ #A := by ring
      _ ≤ _ := by gcongr
  · have h3 : |D.a A - y ^ #A| ≤ 1 := by
      have := a_nonneg D A
      have := a_le_one D A
      have : 0 ≤ y ^ #A := by positivity
      have : y ^ #A ≤ 1 := pow_le_one₀ hy0.le hy1
      rw [abs_le]; constructor <;> linarith
    refine h3.trans ?_
    have h4 : θ * (2 / ε) ^ #A * y ^ #A = θ * 2 ^ #A * (y / ε) ^ #A := by
      rw [div_pow, div_pow]; ring
    rw [h4]
    have h5 : 1 ≤ (y / ε) ^ #A := one_le_pow₀ ((one_le_div hε).2 hy)
    nlinarith [not_le.1 h2]

universe u v

lemma outer {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1 / 2) (k S : ℕ) : ∀ θ > 0, ∃ κ > (0 : ℝ),
    ∀ (V : Type u) (E : Type v) [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
      (vs : E → Finset V) (w : E → ℝ), Hyp vs w k κ →
      ∃ (D : Dist vs) (y : ℝ), ε ≤ y ∧ y ≤ 1 ∧
        (y < 2 * ε ∨ y ≤ Real.exp (-(1 / (4 * ((4 / ε) ^ k + (ε ^ k)⁻¹ + 4)))) ^ S) ∧
        Near D y θ (2 / ε) ∧ Small ε D w y := by
  induction S with
  | zero =>
    intro θ hθ
    refine ⟨1, one_pos, fun V E _ _ _ _ vs w H => ⟨start, 1, by linarith, le_rfl, by simp, ?_, ?_⟩⟩
    · intro A; rw [start_a]; simp; positivity
    · intro e; rw [start_b]; simp
  | succ S ih =>
    intro θ hθ
    set θ' := min (min (θ ^ 2) θ) (ε / (4 / ε) ^ k) with hθ'
    have hθ0 : 0 < θ' := by positivity
    obtain ⟨κ, hκ, hI⟩ := ih θ' hθ0
    have hZ : 0 < (ε ^ k)⁻¹ + 1 := by positivity
    refine ⟨min κ (θ' / ((ε ^ k)⁻¹ + 1)), by positivity, fun V E _ _ _ _ vs w H => ?_⟩
    have H1 : Hyp vs w k κ := ⟨H.ne, H.card, H.w0, H.deg,
      fun u v h => (H.pair u v h).trans (min_le_left _ _)⟩
    obtain ⟨D, y, h1, h2, h3, h4, h5⟩ := hI V E vs w H1
    have hle : θ' ≤ θ := (min_le_left _ _).trans (min_le_right _ _)
    by_cases h6 : y < 2 * ε
    · refine ⟨D, y, h1, h2, Or.inl h6, fun A => (h4 A).trans ?_, h5⟩
      have : 0 < y := by linarith
      gcongr
    · have h7 := h3.resolve_left h6
      have h8 : θ' * (4 / ε) ^ k ≤ ε := by
        have h9 : θ' ≤ ε / (4 / ε) ^ k := min_le_right _ _
        rwa [le_div_iff₀ (by positivity)] at h9
      obtain ⟨D', y', g1, g2, g3, g4⟩ := slice H (by positivity) hε hε1 hθ0 (by
        have : min κ (θ' / ((ε ^ k)⁻¹ + 1)) ≤ θ' / ((ε ^ k)⁻¹ + 1) := min_le_right _ _
        rwa [le_div_iff₀ hZ] at this) h8 D (not_lt.1 h6) h2 h4 h5
      set q := Real.exp (-(1 / (4 * ((4 / ε) ^ k + (ε ^ k)⁻¹ + 4)))) with hq
      have hq0 : 0 < q := Real.exp_pos _
      have hq1 : q ≤ 1 := by
        rw [hq, Real.exp_le_one_iff]; simp only [Left.neg_nonpos_iff]; positivity
      have hy1 : y' ≤ 1 := by
        have : 0 < y := by linarith
        nlinarith
      refine ⟨D', y', g1, hy1, Or.inr ?_, near_back D' hε hθ
        ((min_le_left _ _).trans (min_le_left _ _)) g1 hy1 g3, g4⟩
      rw [pow_succ]
      exact g2.trans (mul_le_mul_of_nonneg_right h7 hq0.le)

/-- **Almost perfect matchings.** If edges have at most `k` vertices, the weights at each vertex add
up to one, and the weight at each pair is small, then some set of disjoint edges misses few vertices
of `X` and uses few edges of `F`. -/
theorem exists_matching_sharp {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1 / 2) (k : ℕ) : ∃ κ > (0 : ℝ),
    ∀ (V : Type u) (E : Type v) [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
      (vs : E → Finset V) (w : E → ℝ), Hyp vs w k κ → ∀ (X : Finset V) (F : Finset E),
      ∃ M : Finset E, (∀ e ∈ M, ∀ f ∈ M, e ≠ f → Disjoint (vs e) (vs f)) ∧
        (#(X.filter fun v => ∀ e ∈ M, v ∉ vs e) : ℝ) + #(F ∩ M) ≤
          6 * ε * #X + (1 + ε) * ∑ e ∈ F, w e := by
  set q := Real.exp (-(1 / (4 * ((4 / ε) ^ k + (ε ^ k)⁻¹ + 4)))) with hq
  have hq1 : q < 1 := by
    rw [hq, Real.exp_lt_one_iff]; simp only [Left.neg_neg_iff]; positivity
  obtain ⟨S, hS⟩ := exists_pow_lt_of_lt_one (show 0 < 2 * ε by positivity) hq1
  obtain ⟨κ, hκ, h⟩ := outer.{u, v} hε hε1 k S ε hε
  refine ⟨κ, hκ, fun V E _ _ _ _ vs w H X F => ?_⟩
  obtain ⟨D, y, h1, h2, h3, h4, h5⟩ := h V E vs w H
  have h6 : y < 2 * ε := h3.elim id fun h => h.trans_lt hS
  let φ : St vs → ℝ := ∑ v ∈ X, fr {v} + ∑ e ∈ F, fun M => if e ∈ M.1 then 1 else 0
  have hφ : D.L φ ≤ 6 * ε * #X + (1 + ε) * ∑ e ∈ F, w e := by
    rw [map_add, map_sum, map_sum]
    refine add_le_add ?_ ?_
    · have h7 : ∀ v ∈ X, D.L (fr {v}) ≤ 6 * ε := by
        intro v _
        have := (abs_le.1 (h4 {v})).2
        rw [card_singleton, pow_one, pow_one] at this
        have h8 : ε * (2 / ε) = 2 := by field_simp
        rw [h8] at this
        unfold Dist.a at this
        linarith
      refine (sum_le_sum h7).trans ?_
      rw [sum_const, nsmul_eq_mul, mul_comm]
    · rw [mul_sum]
      refine sum_le_sum fun e _ => (h5 e).trans ?_
      have h9 := H.w0 e
      have h10 : 0 ≤ (1 + ε) * w e * y := by
        have : 0 < y := by linarith
        positivity
      linarith
  obtain ⟨M, hM⟩ : ∃ M, φ M ≤ D.L φ := by
    haveI : Nonempty (St vs) := ⟨⟨∅, by simp⟩⟩
    obtain ⟨M, hM⟩ := Finite.exists_min φ
    refine ⟨M, ?_⟩
    have := D.mono (fun _ => φ M) φ hM
    have h8 : D.L (fun _ => φ M) = φ M := by
      have : (fun _ : St vs => φ M) = φ M • (fun _ => (1 : ℝ)) := by funext; simp
      rw [this, map_smul, D.one]; simp
    rwa [h8] at this
  refine ⟨M.1, M.2, le_trans (le_of_eq ?_) (hM.trans hφ)⟩
  simp only [φ, Pi.add_apply, Finset.sum_apply]
  congr 1
  · rw [card_filter]; push_cast
    refine sum_congr rfl fun v _ => ?_
    unfold fr Fr
    simp only [disjoint_singleton_right]
  · rw [← filter_mem_eq_inter, card_filter]; push_cast; rfl

/-- The same with costs: `c v ≥ 0` for each missed vertex and `d e ≥ 0` for each chosen edge. -/
theorem exists_matching_cost {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1 / 2) (k : ℕ) : ∃ κ > (0 : ℝ),
    ∀ (V : Type u) (E : Type v) [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
      (vs : E → Finset V) (w : E → ℝ), Hyp vs w k κ → ∀ (c : V → ℝ) (d : E → ℝ),
      (∀ v, 0 ≤ c v) → (∀ e, 0 ≤ d e) →
      ∃ M : Finset E, (∀ e ∈ M, ∀ f ∈ M, e ≠ f → Disjoint (vs e) (vs f)) ∧
        ∑ v with ∀ e ∈ M, v ∉ vs e, c v + ∑ e ∈ M, d e ≤
          6 * ε * ∑ v, c v + (1 + ε) * ∑ e, w e * d e := by
  set q := Real.exp (-(1 / (4 * ((4 / ε) ^ k + (ε ^ k)⁻¹ + 4)))) with hq
  have hq1 : q < 1 := by
    rw [hq, Real.exp_lt_one_iff]; simp only [Left.neg_neg_iff]; positivity
  obtain ⟨S, hS⟩ := exists_pow_lt_of_lt_one (show 0 < 2 * ε by positivity) hq1
  obtain ⟨κ, hκ, h⟩ := outer.{u, v} hε hε1 k S ε hε
  refine ⟨κ, hκ, fun V E _ _ _ _ vs w H c d hc hd => ?_⟩
  obtain ⟨D, y, h1, h2, h3, h4, h5⟩ := h V E vs w H
  have h6 : y < 2 * ε := h3.elim id fun h => h.trans_lt hS
  let φ : St vs → ℝ := ∑ v, c v • fr {v} + ∑ e, d e • fun M => if e ∈ M.1 then 1 else 0
  have hφ : D.L φ ≤ 6 * ε * ∑ v, c v + (1 + ε) * ∑ e, w e * d e := by
    rw [map_add, map_sum, map_sum, mul_sum, mul_sum]
    refine add_le_add (sum_le_sum fun v _ => ?_) (sum_le_sum fun e _ => ?_)
    · have := (abs_le.1 (h4 {v})).2
      rw [card_singleton, pow_one, pow_one] at this
      have h8 : ε * (2 / ε) = 2 := by field_simp
      rw [h8] at this
      unfold Dist.a at this
      rw [map_smul, smul_eq_mul, mul_comm]
      exact mul_le_mul_of_nonneg_right (by linarith) (hc v)
    · have h9 := H.w0 e
      have h10 : 0 ≤ (1 + ε) * w e * y := by
        have : 0 < y := by linarith
        positivity
      have h11 : D.L (fun M => if e ∈ M.1 then 1 else 0) ≤ (1 + ε) * w e :=
        (h5 e).trans (by linarith)
      rw [map_smul, smul_eq_mul, mul_comm, ← mul_assoc]
      exact mul_le_mul_of_nonneg_right h11 (hd e)
  obtain ⟨M, hM⟩ : ∃ M, φ M ≤ D.L φ := by
    haveI : Nonempty (St vs) := ⟨⟨∅, by simp⟩⟩
    obtain ⟨M, hM⟩ := Finite.exists_min φ
    refine ⟨M, ?_⟩
    have := D.mono (fun _ => φ M) φ hM
    have h8 : D.L (fun _ => φ M) = φ M := by
      have : (fun _ : St vs => φ M) = φ M • (fun _ => (1 : ℝ)) := by funext; simp
      rw [this, map_smul, D.one]; simp
    rwa [h8] at this
  refine ⟨M.1, M.2, le_trans (le_of_eq ?_) (hM.trans hφ)⟩
  simp only [φ, Pi.add_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  congr 1
  · rw [sum_filter]
    refine sum_congr rfl fun v _ => ?_
    unfold fr Fr
    simp only [disjoint_singleton_right]
    split_ifs <;> simp
  · simp

/-- The same with a factor two, which is enough for most uses. -/
theorem exists_matching {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1 / 2) (k : ℕ) : ∃ κ > (0 : ℝ),
    ∀ (V : Type u) (E : Type v) [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
      (vs : E → Finset V) (w : E → ℝ), Hyp vs w k κ → ∀ (X : Finset V) (F : Finset E),
      ∃ M : Finset E, (∀ e ∈ M, ∀ f ∈ M, e ≠ f → Disjoint (vs e) (vs f)) ∧
        (#(X.filter fun v => ∀ e ∈ M, v ∉ vs e) : ℝ) + #(F ∩ M) ≤
          6 * ε * #X + 2 * ∑ e ∈ F, w e := by
  obtain ⟨κ, hκ, h⟩ := exists_matching_sharp.{u, v} hε hε1 k
  refine ⟨κ, hκ, fun V E _ _ _ _ vs w H X F => ?_⟩
  obtain ⟨M, h1, h2⟩ := h V E vs w H X F
  refine ⟨M, h1, h2.trans ?_⟩
  have : 0 ≤ ∑ e ∈ F, w e := sum_nonneg fun e _ => H.w0 e
  nlinarith

end Nib

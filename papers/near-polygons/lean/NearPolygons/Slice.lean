import NearPolygons.Data

/-!
# Clusters, and the common distribution seen by every function of `E`
-/

open Finset Polynomial Matrix

namespace NearPolygons

/-- `cl v` is the cluster of `v`: outside `T`, `θ v` is close to `√z · c (cl v)`. -/
def Clu {V : Type*} (k z : ℕ) (D : ℝ) (θ : V → ℝ) (T : Finset V) (cl : V → Fin (k - 1)) : Prop :=
  ∀ v, v ∉ T → |θ v - √z * c k (cl v)| ≤ D / √z ^ (k - 2)

lemma exists_clu {k : ℕ} (hk : 2 ≤ k) (f : ℕ) : ∃ D > 0, ∀ {V : Type*} [Fintype V] [DecidableEq V]
    {K z : ℕ} {E : Matrix V V ℤ} {s : ℝ} {θ μ : V → ℝ} {T : Finset V}, 1 ≤ z →
    Spec k f K z E s θ μ T → ∃ cl, Clu k z D θ T cl ∧ ∀ u v, θ u = θ v → cl u = cl v := by
  obtain ⟨K₀, hK₀, h⟩ := near_centre hk
  refine ⟨K₀ * f + 1, by positivity, ?_⟩
  intro V _ _ K z E s θ μ T hz S
  have hr : 0 < √(z : ℝ) := Real.sqrt_pos.2 (by exact_mod_cast hz)
  choose g' hg' using h
  let g := fun v => g' (θ v / √z)
  have hg := fun v => hg' (θ v / √z)
  refine ⟨g, fun v hv => ?_, fun u v huv => by simp only [g, huv]⟩
  have h1 : |W (z : ℝ) (θ v) k| ≤ f := by
    have := S.hμf v
    rw [S.hμ v hv, abs_mul, abs_neg, S.hs, one_mul] at this
    exact this
  have h2 : W (z : ℝ) (θ v) k = √z ^ (k - 1) * W 1 (θ v / √z) k := by
    have := W_scale (√(z : ℝ)) (θ v / √z) (k - 1)
    rw [Real.sq_sqrt (by positivity), mul_div_cancel₀ _ hr.ne', show k - 1 + 1 = k by omega] at this
    exact this
  rw [h2, abs_mul, abs_of_pos (by positivity)] at h1
  have h3 : |θ v / √z - c k (g v)| ≤ _ := hg v
  have h4 : θ v - √z * c k (g v) = √z * (θ v / √z - c k (g v)) := by field_simp
  rw [h4, abs_mul, abs_of_pos hr, le_div_iff₀ (by positivity)]
  calc √z * |θ v / √z - c k (g v)| * √z ^ (k - 2)
      ≤ √z * (K₀ * |W 1 (θ v / √z) k|) * √z ^ (k - 2) := by gcongr
    _ = K₀ * (√z ^ (k - 2 + 1) * |W 1 (θ v / √z) k|) := by rw [pow_succ]; ring
    _ ≤ K₀ * f := by rw [show k - 2 + 1 = k - 1 by omega]; gcongr
    _ ≤ _ := by linarith

/-- On a bounded interval `W 1 · m` is bounded and Lipschitz. -/
lemma W_lip (B : ℝ) (hB : 0 ≤ B) (m : ℕ) : ∃ M ≥ 0, ∃ L ≥ 0, (∀ x : ℝ, |x| ≤ B → |W 1 x m| ≤ M) ∧
    ∀ x y : ℝ, |x| ≤ B → |y| ≤ B → |W 1 x m - W 1 y m| ≤ L * |x - y| := by
  induction m using Nat.twoStepInduction with
  | zero => exact ⟨0, le_rfl, 0, le_rfl, by simp [W], by simp [W]⟩
  | one => exact ⟨1, by norm_num, 0, le_rfl, by simp [W], by simp [W]⟩
  | more n h1 h2 =>
    obtain ⟨M₁, hM₁, L₁, hL₁, a1, b1⟩ := h1
    obtain ⟨M₂, hM₂, L₂, hL₂, a2, b2⟩ := h2
    refine ⟨B * M₂ + M₁, by positivity, B * L₂ + M₂ + L₁, by positivity, ?_, ?_⟩
    · intro x hx
      rw [W_succ, one_mul]
      refine (abs_sub _ _).trans ?_
      rw [abs_mul]
      exact add_le_add (mul_le_mul hx (a2 x hx) (abs_nonneg _) hB) (a1 x hx)
    · intro x y hx hy
      have e : W 1 x (n + 2) - W 1 y (n + 2) = x * (W 1 x (n + 1) - W 1 y (n + 1))
          + (x - y) * W 1 y (n + 1) - (W 1 x n - W 1 y n) := by rw [W_succ, W_succ]; ring
      rw [e]
      refine (abs_sub _ _).trans ?_
      refine (add_le_add_left (abs_add_le _ _) _).trans ?_
      rw [abs_mul, abs_mul]
      have i1 : |x| * |W 1 x (n + 1) - W 1 y (n + 1)| ≤ B * (L₂ * |x - y|) :=
        mul_le_mul hx (b2 x y hx hy) (abs_nonneg _) hB
      have i2 : |x - y| * |W 1 y (n + 1)| ≤ |x - y| * M₂ := by gcongr; exact a2 y hy
      have i3 := b1 x y hx hy
      linarith

lemma W_big {z x : ℝ} (hz : 1 ≤ z) (hx : |x| ≤ z + 1) (n : ℕ) :
    |W z x (n + 1)| ≤ (3 * z) ^ n := by
  induction n using Nat.twoStepInduction with
  | zero => simp [W]
  | one => simp [W]; linarith
  | more n h1 h2 =>
    rw [W_succ]
    refine (abs_sub _ _).trans ?_
    rw [abs_mul, abs_mul, abs_of_pos (by linarith : 0 < z)]
    calc |x| * |W z x (n + 1 + 1)| + z * |W z x (n + 1)|
        ≤ (z + 1) * (3 * z) ^ (n + 1) + z * (3 * z) ^ n := by gcongr
      _ ≤ (2 * z) * (3 * z) ^ (n + 1) + z * (3 * z) ^ (n + 1) := by
          have : (3 * z) ^ n ≤ (3 * z) ^ (n + 1) := pow_le_pow_right₀ (by linarith) (by omega)
          gcongr; linarith
      _ = _ := by ring

lemma eval_le_rc (q : ℝ[X]) {f : ℕ} {x : ℝ} (hx : |x| ≤ f) : |q.eval x| ≤ rc q f := by
  rw [eval_eq_sum, Polynomial.sum]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  unfold rc
  gcongr with i
  rw [abs_mul, abs_pow]; gcongr

lemma abs_c_le {k : ℕ} (j : Fin (k - 1)) : |c k j| ≤ 2 := by
  unfold c
  rw [abs_mul, abs_two]
  have := Real.abs_cos_le_one (ang k j)
  linarith

/-- **Every function of `E` sees the same distribution of clusters.** -/
theorem slice {k : ℕ} (hk : 3 ≤ k) (f K : ℕ) (D : ℝ) (hD : 0 < D) (q : ℝ[X]) :
    ∃ C ≥ 0, ∀ {V : Type*} [Fintype V] [DecidableEq V]
    {z : ℕ} {E : Matrix V V ℤ} {s : ℝ} {θ μ : V → ℝ} {T : Finset V} {cl : V → Fin (k - 1)}, 1 ≤ z →
    Spec k f K z E s θ μ T → Clu k z D θ T cl → ∀ j,
    |∑ v ∈ univ \ T with cl v = j, q.eval (μ v) - w k j * ∑ v ∈ univ \ T, q.eval (μ v)|
      ≤ C * Fintype.card V / √z := by
  choose M hM L hL hb hl using fun m => W_lip (2 + D) (by positivity) m
  let Ci : ℕ → ℝ := fun i => rc q f * L (i + 1) * D + rc q f * K + 2 * (rc q f * 3 ^ i)
  have hrc := rc_nonneg q f
  refine ⟨∑ i : Fin (k - 1), (∑ j : Fin (k - 1), w k j) * M (i + 1) * Ci i, ?_, ?_⟩
  · have := fun j : Fin (k - 1) => (w_pos j).le
    have := fun i => hM i
    have := fun i => hL i
    refine sum_nonneg fun i _ => mul_nonneg (mul_nonneg (sum_nonneg fun j _ => (w_pos j).le) (hM _)) ?_
    have := hL (i + 1)
    positivity
  intro V _ _ z E s θ μ T cl hz S hcl j
  have hz' : (1 : ℝ) ≤ z := by exact_mod_cast hz
  set r := √(z : ℝ) with hr
  have hr1 : 1 ≤ r := Real.one_le_sqrt.2 hz'
  have hr0 : 0 < r := by linarith
  have hr2 : r ^ 2 = z := Real.sq_sqrt (by positivity)
  set n : ℝ := (Fintype.card V : ℝ) with hn
  have hn0 : 0 ≤ n := by positivity
  let N : Fin (k - 1) → ℝ := fun l => ∑ v ∈ univ \ T with cl v = l, q.eval (μ v)
  have hmom : ∀ i, ∑ l, N l * W 1 (c k l) (i + 1)
      = ∑ v ∈ univ \ T, q.eval (μ v) * W 1 (c k (cl v)) (i + 1) := by
    intro i
    rw [← sum_fiberwise (univ \ T) cl]
    refine sum_congr rfl fun l _ => ?_
    rw [sum_mul]
    exact sum_congr rfl fun v hv => by rw [(mem_filter.1 hv).2]
  have hsmall : ∀ i, 1 ≤ i → i < k - 1 → |∑ l, N l * W 1 (c k l) (i + 1)| ≤ Ci i * (n / r) := by
    intro i hi1 hi
    rw [hmom]
    have hy : ∀ v, v ∉ T → |θ v / r - c k (cl v)| ≤ D / r := by
      intro v hv
      have h := hcl v hv
      have e : θ v / r - c k (cl v) = (θ v - r * c k (cl v)) / r := by field_simp
      rw [e, abs_div, abs_of_pos hr0]
      gcongr
      exact h.trans (div_le_self hD.le (one_le_pow₀ hr1))
    have hDr : D / r ≤ D := div_le_self hD.le hr1
    have hW : ∀ v, W (z : ℝ) (θ v) (i + 1) = r ^ i * W 1 (θ v / r) (i + 1) := by
      intro v
      have := W_scale r (θ v / r) i
      rwa [hr2, mul_div_cancel₀ _ hr0.ne'] at this
    have split : ∑ v ∈ univ \ T, q.eval (μ v) * W 1 (c k (cl v)) (i + 1)
        = ∑ v ∈ univ \ T, q.eval (μ v) * (W 1 (c k (cl v)) (i + 1) - W 1 (θ v / r) (i + 1))
          + (∑ v, q.eval (μ v) * W (z : ℝ) (θ v) (i + 1)) / r ^ i
          - (∑ v ∈ T, q.eval (μ v) * W (z : ℝ) (θ v) (i + 1)) / r ^ i := by
      have h1 : ∑ v, q.eval (μ v) * W (z : ℝ) (θ v) (i + 1)
          = ∑ v ∈ univ \ T, q.eval (μ v) * W (z : ℝ) (θ v) (i + 1)
            + ∑ v ∈ T, q.eval (μ v) * W (z : ℝ) (θ v) (i + 1) := (sum_sdiff (subset_univ T)).symm
      have h2 : ∑ v ∈ univ \ T, q.eval (μ v) * W (z : ℝ) (θ v) (i + 1)
          = r ^ i * ∑ v ∈ univ \ T, q.eval (μ v) * W 1 (θ v / r) (i + 1) := by
        rw [mul_sum]; exact sum_congr rfl fun v _ => by rw [hW]; ring
      rw [h1, add_div, h2, mul_div_cancel_left₀ _ (by positivity)]
      simp only [mul_sub, sum_sub_distrib]; ring
    rw [split]
    have b1 : |∑ v ∈ univ \ T, q.eval (μ v) * (W 1 (c k (cl v)) (i + 1) - W 1 (θ v / r) (i + 1))|
        ≤ rc q f * L (i + 1) * D * (n / r) := by
      calc _ ≤ ∑ v ∈ univ \ T, rc q f * (L (i + 1) * (D / r)) := by
            refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun v hv => ?_)
            have hv' := (mem_sdiff.1 hv).2
            rw [abs_mul]
            have h1 := hy v hv'
            have h2 : |θ v / r| ≤ 2 + D := by
              have := abs_add_le (θ v / r - c k (cl v)) (c k (cl v))
              rw [sub_add_cancel] at this
              have := abs_c_le (cl v)
              linarith
            have h3 := hl (i + 1) _ _ ((abs_c_le (cl v)).trans (by linarith)) h2
            rw [abs_sub_comm (c k (cl v))] at h3
            have := hL (i + 1)
            gcongr
            · exact eval_le_rc q (S.hμf v)
            · exact h3.trans (by gcongr)
        _ = (univ \ T).card * (rc q f * (L (i + 1) * (D / r))) := by rw [sum_const, nsmul_eq_mul]
        _ ≤ n * (rc q f * (L (i + 1) * (D / r))) := by
            have := hL (i + 1)
            gcongr
            rw [hn]; exact_mod_cast card_le_univ _
        _ = _ := by ring
    have hri : r ≤ r ^ i := by
      calc r = r ^ 1 := (pow_one r).symm
        _ ≤ _ := pow_le_pow_right₀ hr1 hi1
    have b2 : |(∑ v, q.eval (μ v) * W (z : ℝ) (θ v) (i + 1)) / r ^ i| ≤ rc q f * K * (n / r) := by
      rw [abs_div, abs_of_pos (by positivity : 0 < r ^ i)]
      calc _ ≤ rc q f * K * n / r ^ i := by gcongr; exact S.mom q i hi
        _ ≤ rc q f * K * n / r := by gcongr
        _ = _ := by ring
    have b3 : |(∑ v ∈ T, q.eval (μ v) * W (z : ℝ) (θ v) (i + 1)) / r ^ i|
        ≤ 2 * (rc q f * 3 ^ i) * (n / r) := by
      rw [abs_div, abs_of_pos (by positivity : 0 < r ^ i), div_le_iff₀ (by positivity)]
      calc _ ≤ ∑ v ∈ T, rc q f * (3 * z) ^ i := by
            refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun v _ => ?_)
            rw [abs_mul]
            gcongr
            · exact eval_le_rc q (S.hμf v)
            · exact W_big hz' (S.hθ v) i
        _ = 2 * (rc q f * 3 ^ i) * r ^ (2 * i) := by
            rw [sum_const, S.cardT, pow_mul, hr2, mul_pow]; simp; ring
        _ ≤ 2 * (rc q f * 3 ^ i) * (n / r * r ^ i) := by
            gcongr
            have h1 : r ^ (2 * (k - 1)) ≤ n := by rw [pow_mul, hr2]; exact S.card_ge
            rw [div_mul_eq_mul_div, le_div_iff₀ hr0, ← pow_succ]
            calc r ^ (2 * i + 1) ≤ r ^ (2 * (k - 1)) := pow_le_pow_right₀ hr1 (by omega)
              _ ≤ n * 1 := by linarith
              _ ≤ _ := by gcongr; exact one_le_pow₀ hr1
        _ = _ := by ring
    have t1 := abs_sub (∑ v ∈ univ \ T, q.eval (μ v) * (W 1 (c k (cl v)) (i + 1) - W 1 (θ v / r) (i + 1))
          + (∑ v, q.eval (μ v) * W (z : ℝ) (θ v) (i + 1)) / r ^ i)
      ((∑ v ∈ T, q.eval (μ v) * W (z : ℝ) (θ v) (i + 1)) / r ^ i)
    have t2 := abs_add_le (∑ v ∈ univ \ T, q.eval (μ v) * (W 1 (c k (cl v)) (i + 1) - W 1 (θ v / r) (i + 1)))
      ((∑ v, q.eval (μ v) * W (z : ℝ) (θ v) (i + 1)) / r ^ i)
    simp only [Ci]
    linarith
  have h0 : ∑ l, N l * W 1 (c k l) (0 + 1) = ∑ v ∈ univ \ T, q.eval (μ v) := by
    rw [hmom]; simp [W]
  have hinv := invert N j
  change |N j - _| ≤ _
  let i0 : Fin (k - 1) := ⟨0, by omega⟩
  rw [← add_sum_erase _ _ (mem_univ i0)] at hinv
  have e0 : W 1 (c k j) ((i0 : ℕ) + 1) * ∑ l, N l * W 1 (c k l) ((i0 : ℕ) + 1)
      = ∑ v ∈ univ \ T, q.eval (μ v) := by
    change W 1 (c k j) (0 + 1) * ∑ l, N l * W 1 (c k l) (0 + 1) = _
    rw [h0]; simp [W]
  rw [e0] at hinv
  have e1 : N j - w k j * ∑ v ∈ univ \ T, q.eval (μ v)
      = w k j * ∑ i ∈ univ.erase i0, W 1 (c k j) ((i : ℕ) + 1) * ∑ l, N l * W 1 (c k l) ((i : ℕ) + 1) := by
    linear_combination hinv
  rw [e1, abs_mul, abs_of_pos (w_pos j)]
  have hwj : w k j ≤ ∑ j, w k j := single_le_sum (fun j _ => (w_pos j).le) (mem_univ j)
  have hCi : ∀ i, 0 ≤ Ci i := fun i => by have := hL (i + 1); simp only [Ci]; positivity
  calc w k j * |∑ i ∈ univ.erase i0, W 1 (c k j) ((i : ℕ) + 1) * ∑ l, N l * W 1 (c k l) ((i : ℕ) + 1)|
      ≤ (∑ j, w k j) * ∑ i ∈ univ.erase i0, M (i + 1) * (Ci i * (n / r)) := by
        refine mul_le_mul hwj ?_ (abs_nonneg _) (sum_nonneg fun j _ => (w_pos j).le)
        refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i hi => ?_)
        rw [abs_mul]
        have hi1 : 1 ≤ (i : ℕ) := by
          have := ne_of_mem_erase hi
          have : (i : ℕ) ≠ 0 := fun h => this (Fin.ext h)
          omega
        exact mul_le_mul (hb (i + 1) _ ((abs_c_le j).trans (by linarith))) (hsmall i hi1 i.2)
          (abs_nonneg _) (hM _)
    _ ≤ (∑ j, w k j) * ∑ i : Fin (k - 1), M (i + 1) * (Ci i * (n / r)) := by
        refine mul_le_mul_of_nonneg_left (sum_le_sum_of_subset_of_nonneg (erase_subset _ _) ?_)
          (sum_nonneg fun j _ => (w_pos j).le)
        intro i _ _
        have := hM (i + 1); have := hCi i
        positivity
    _ = _ := by
        rw [mul_sum, sum_mul, sum_div]
        exact sum_congr rfl fun i _ => by ring

end NearPolygons

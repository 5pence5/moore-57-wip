import Gibbs.Graph
import Gibbs.Zeros

/-! Simple random walk on a graph with classical parameters `(d, 1, α, β)`, `α ≥ 1` (Johnson graphs,
halved cubes): after every number of steps the distance from the start is a sum of independent
coin tosses. -/
namespace Gibbs
open Finset

/-- Coefficients of `∏_{k<n} (1 - t k + t k * y)`. -/
noncomputable def cf (t : ℕ → ℝ) : ℕ → ℕ → ℝ
  | 0, i => if i = 0 then 1 else 0
  | n + 1, i => (1 - t n) * cf t n i + t n * (if i = 0 then 0 else cf t n (i - 1))

lemma cf_top (t : ℕ → ℝ) : ∀ n i, n < i → cf t n i = 0 := by
  intro n; induction n with
  | zero => intro i hi; simp [cf]; omega
  | succ n ih =>
    intro i hi
    rw [cf, ih i (by omega), ite_eq_right (by omega), ih (i - 1) (by omega)]; ring

lemma cf_pos {t : ℕ → ℝ} (h : ∀ k, 0 < t k ∧ t k < 1) : ∀ n i, i ≤ n → 0 < cf t n i := by
  intro n; induction n with
  | zero => intro i hi; have : i = 0 := by omega
            subst this; simp [cf]
  | succ n ih =>
    intro i hi
    have a := (h n).1
    have b : 0 < 1 - t n := by linarith [(h n).2]
    rw [cf]
    rcases i with _ | i
    · have := ih 0 (by omega); simp; positivity
    · have c := ih i (by omega)
      have c' : 0 ≤ cf t n (i + 1) := by
        by_cases hh : i + 1 ≤ n
        · exact (ih _ hh).le
        · exact (cf_top t n _ (by omega)).symm.le
      simp only [Nat.succ_ne_zero, ite_false, Nat.add_sub_cancel]; positivity

lemma cf_cont (n i : ℕ) : Continuous fun t : ℕ → ℝ => cf t n i := by
  induction n generalizing i with
  | zero => simp only [cf]; exact continuous_const
  | succ n ih =>
    simp only [cf]
    have h1 : Continuous fun t : ℕ → ℝ => t n := continuous_apply n
    split_ifs
    · exact ((continuous_const.sub h1).mul (ih i)).add (h1.mul continuous_const)
    · exact ((continuous_const.sub h1).mul (ih i)).add (h1.mul (ih (i - 1)))

/-- Weighted sums `∑ φ(i) f_i y^i`. -/
noncomputable def ws (φ : ℕ → ℝ) (f : ℕ → ℝ) (n : ℕ) (y : ℝ) : ℝ := ∑ i ∈ range (n + 1), φ i * (f i * y ^ i)

lemma ws_succ (φ : ℕ → ℝ) (t : ℕ → ℝ) (n : ℕ) (y : ℝ) :
    ws φ (cf t (n + 1)) (n + 1) y
      = (1 - t n) * ws φ (cf t n) n y + t n * y * ws (fun i => φ (i + 1)) (cf t n) n y := by
  have a : ∑ i ∈ range (n + 1 + 1), φ i * (cf t n i * y ^ i) = ws φ (cf t n) n y := by
    rw [sum_range_succ, cf_top t n _ (by omega)]; simp [ws]
  have b : ∑ i ∈ range (n + 1 + 1), φ i * ((if i = 0 then 0 else cf t n (i - 1)) * y ^ i)
      = y * ws (fun i => φ (i + 1)) (cf t n) n y := by
    rw [sum_range_succ', ws, mul_sum]
    simp only [Nat.succ_ne_zero, ite_false, Nat.add_sub_cancel, ite_true, zero_mul, mul_zero, add_zero]
    apply sum_congr rfl; intros; rw [pow_succ]; ring
  rw [mul_assoc, ← b, ← a, mul_sum, mul_sum, ← sum_add_distrib, ws]
  apply sum_congr rfl; intros; rw [cf]; ring

lemma ws_add (φ ψ : ℕ → ℝ) (f : ℕ → ℝ) (n : ℕ) (y : ℝ) :
    ws (fun i => φ i + ψ i) f n y = ws φ f n y + ws ψ f n y := by
  rw [ws, ws, ws, ← sum_add_distrib]; apply sum_congr rfl; intros; ring

lemma ws_smul (c : ℝ) (φ : ℕ → ℝ) (f : ℕ → ℝ) (n : ℕ) (y : ℝ) :
    ws (fun i => c * φ i) f n y = c * ws φ f n y := by
  rw [ws, ws, mul_sum]; apply sum_congr rfl; intros; ring

/-- value, first and second moment -/
noncomputable def w0 (t : ℕ → ℝ) (n : ℕ) (y : ℝ) := ws (fun _ => 1) (cf t n) n y
noncomputable def w1 (t : ℕ → ℝ) (n : ℕ) (y : ℝ) := ws (fun i => (i : ℝ)) (cf t n) n y
noncomputable def w2 (t : ℕ → ℝ) (n : ℕ) (y : ℝ) := ws (fun i => (i : ℝ) ^ 2) (cf t n) n y

/-- the factors -/
noncomputable def z (t : ℕ → ℝ) (y : ℝ) (k : ℕ) : ℝ := 1 - t k + t k * y

lemma w0_succ (t : ℕ → ℝ) (n : ℕ) (y : ℝ) : w0 t (n + 1) y = z t y n * w0 t n y := by
  rw [w0, ws_succ, z, w0]; ring

lemma w1_succ (t : ℕ → ℝ) (n : ℕ) (y : ℝ) :
    w1 t (n + 1) y = z t y n * w1 t n y + t n * y * w0 t n y := by
  rw [w1, ws_succ, z, w1, w0]
  have : (fun i : ℕ => ((i + 1 : ℕ) : ℝ)) = fun i : ℕ => (i : ℝ) + 1 := by funext i; push_cast; rfl
  rw [this, ws_add]; ring

lemma w2_succ (t : ℕ → ℝ) (n : ℕ) (y : ℝ) :
    w2 t (n + 1) y = z t y n * w2 t n y + 2 * (t n * y) * w1 t n y + t n * y * w0 t n y := by
  rw [w2, ws_succ, z, w2, w1, w0]
  have : (fun i : ℕ => ((i + 1 : ℕ) : ℝ) ^ 2) = fun i : ℕ => ((i : ℝ) ^ 2 + 2 * (i : ℝ)) + 1 := by
    funext i; push_cast; ring
  rw [this, ws_add, ws_add, ws_smul]; ring

lemma w0_prod (t : ℕ → ℝ) (n : ℕ) (y : ℝ) : w0 t n y = ∏ k ∈ range n, z t y k := by
  induction n with
  | zero => simp [w0, ws, cf]
  | succ n ih => rw [w0_succ, prod_range_succ, ih]; ring

/-- at a zero of one factor -/
lemma w1_at (t : ℕ → ℝ) (y : ℝ) (j : ℕ) (hj : z t y j = 0) : ∀ n, j < n →
    w1 t n y = t j * y * ∏ k ∈ (range n).erase j, z t y k := by
  intro n; induction n with
  | zero => intro h; omega
  | succ n ih =>
    intro h
    rw [w1_succ]
    rcases Nat.lt_succ_iff_lt_or_eq.mp h with h' | h'
    · rw [ih h', w0_prod, prod_eq_zero (mem_range.mpr h') hj, range_add_one,
        erase_insert_of_ne (by omega), prod_insert (by simp)]; ring
    · subst h'
      rw [hj, w0_prod, range_add_one, erase_insert (by simp)]; ring

/-- moments through the factors -/
lemma moments (t : ℕ → ℝ) (y : ℝ) (hy : y ≠ 1) : ∀ n, (∀ k < n, z t y k ≠ 0) →
    (1 - y) * w1 t n y = y * (∑ k ∈ range n, 1 / z t y k - n) * w0 t n y ∧
    (1 - y) ^ 2 * w2 t n y = ((y * (∑ k ∈ range n, 1 / z t y k - n)) ^ 2
      + y * ((1 + y) * ∑ k ∈ range n, 1 / z t y k - y * ∑ k ∈ range n, 1 / z t y k ^ 2 - n)) * w0 t n y := by
  intro n; induction n with
  | zero => intro _; simp [w1, w2, ws]
  | succ n ih =>
    intro h
    obtain ⟨a, b⟩ := ih (fun k hk => h k (by omega))
    have h1 := h n (by omega)
    have h2 : 1 - y ≠ 0 := sub_ne_zero.mpr (Ne.symm hy)
    have ht : t n * (1 - y) = 1 - z t y n := by rw [z]; ring
    rw [w0_succ, w1_succ, w2_succ, sum_range_succ, sum_range_succ]
    push_cast
    set Z := z t y n
    set W := ∑ k ∈ range n, 1 / z t y k
    set Q := ∑ k ∈ range n, 1 / z t y k ^ 2
    set f := w0 t n y
    constructor
    · have : (1 - y) * (Z * w1 t n y + t n * y * f) = Z * ((1 - y) * w1 t n y) + (t n * (1 - y)) * y * f := by ring
      rw [this, a, ht]; field_simp; ring
    · have : (1 - y) ^ 2 * (Z * w2 t n y + 2 * (t n * y) * w1 t n y + t n * y * f)
        = Z * ((1 - y) ^ 2 * w2 t n y) + 2 * (t n * (1 - y)) * y * ((1 - y) * w1 t n y)
          + (1 - y) * (t n * (1 - y)) * y * f := by ring
      rw [this, a, b, ht]; field_simp; ring

/-- One step of the walk on distance counts, `b = 1`. -/
noncomputable def stp (d : ℕ) (α β : ℝ) (f : ℕ → ℝ) (i : ℕ) : ℝ :=
  (if i = 0 then 0 else (d - (i - 1 : ℕ)) * (β - α * (i - 1 : ℕ)) * f (i - 1))
    + (i + 1) * (1 + α * i) * f (i + 1)
    + (d * β - (d - i) * (β - α * i) - i * (1 + α * (i - 1))) * f i

/-- The step in terms of the three moments. -/
lemma stp_ev (d : ℕ) (α β : ℝ) (t : ℕ → ℝ) (y : ℝ) :
    y * ev (stp d α β (cf t d)) d y = y * (d * β + (y - 1) * (d * β)) * w0 t d y
      + ((1 - y) * y * (β + α * d) + (1 - y) * (1 - α)) * w1 t d y + α * (1 - y) ^ 2 * w2 t d y := by
  set f := cf t d with hf
  have ft : f (d + 1) = 0 := cf_top t d _ (by omega)
  have up : ∑ i ∈ range (d + 1), (if i = 0 then 0 else ((d : ℝ) - (i - 1 : ℕ)) * (β - α * (i - 1 : ℕ)) * f (i - 1)) * y ^ i
      = ∑ i ∈ range (d + 1), y * (((d : ℝ) - i) * (β - α * i) * (f i * y ^ i)) := by
    rw [sum_range_succ', sum_range_succ]
    simp only [Nat.succ_ne_zero, ite_false, Nat.add_sub_cancel, ite_true, zero_mul, add_zero, sub_self, mul_zero]
    apply sum_congr rfl; intros; rw [pow_succ]; ring
  have dn : y * ∑ i ∈ range (d + 1), ((i : ℝ) + 1) * (1 + α * i) * f (i + 1) * y ^ i
      = ∑ i ∈ range (d + 1), (i : ℝ) * (1 + α * (i - 1)) * (f i * y ^ i) := by
    rw [sum_range_succ, ft, sum_range_succ' (fun i : ℕ => (i : ℝ) * (1 + α * (i - 1)) * (f i * y ^ i))]
    simp only [mul_zero, zero_mul, add_zero, Nat.cast_zero, mul_sum]
    apply sum_congr rfl; intros; push_cast; rw [pow_succ]; ring
  have e : ev (stp d α β f) d y
      = ∑ i ∈ range (d + 1), (if i = 0 then 0 else ((d : ℝ) - (i - 1 : ℕ)) * (β - α * (i - 1 : ℕ)) * f (i - 1)) * y ^ i
        + ∑ i ∈ range (d + 1), ((i : ℝ) + 1) * (1 + α * i) * f (i + 1) * y ^ i
        + ∑ i ∈ range (d + 1), ((d : ℝ) * β - (d - i) * (β - α * i) - i * (1 + α * (i - 1))) * f i * y ^ i := by
    rw [← sum_add_distrib, ← sum_add_distrib, ev]; apply sum_congr rfl; intros; rw [stp]; ring
  rw [e, mul_add, mul_add, dn, up, mul_sum, mul_sum, ← sum_add_distrib, ← sum_add_distrib,
    w0, w1, w2, ws, ws, ws, mul_sum, mul_sum, mul_sum, ← sum_add_distrib, ← sum_add_distrib]
  apply sum_congr rfl; intros; ring

/-- At the zeros of `d y f + (1 - y) ∑ i f_i y^i` the step keeps the sign. -/
lemma step_sign {d : ℕ} (hd : 0 < d) {α β : ℝ} (ha : 1 ≤ α) {t : ℕ → ℝ} (ht : ∀ k, 0 < t k ∧ t k < 1)
    {y : ℝ} (hy : y < 0) (hz : ∀ k < d, z t y k ≠ 0)
    (h : d * y * w0 t d y + (1 - y) * w1 t d y = 0) :
    ∃ c > 0, ev (stp d α β (cf t d)) d y = c * w0 t d y := by
  obtain ⟨a, b⟩ := moments t y (by linarith) d hz
  have f0 : w0 t d y ≠ 0 := by rw [w0_prod]; exact prod_ne_zero_iff.mpr fun k hk => hz k (mem_range.mp hk)
  have hW : ∑ k ∈ range d, 1 / z t y k = 0 := by
    rw [a] at h
    have : (y * ∑ k ∈ range d, 1 / z t y k) * w0 t d y = 0 := by linear_combination h
    exact (mul_eq_zero.mp ((mul_eq_zero.mp this).resolve_right f0)).resolve_left hy.ne
  have hQ : (d : ℝ) < -y * ∑ k ∈ range d, 1 / z t y k ^ 2 := by
    have : ∀ k ∈ range d, 1 + (-y - 1) * (1 / z t y k) < -y * (1 / z t y k ^ 2) := by
      intro k hk
      have n := hz k (mem_range.mp hk)
      have p : 0 < z t y k ^ 2 := by positivity
      have e : -y * (1 / z t y k ^ 2) - (1 + (-y - 1) * (1 / z t y k))
          = (1 - z t y k) * (z t y k - y) / z t y k ^ 2 := by field_simp; ring
      have : 0 < (1 - z t y k) * (z t y k - y) / z t y k ^ 2 := by
        apply div_pos _ p
        have e1 : 1 - z t y k = t k * (1 - y) := by rw [z]; ring
        have e2 : z t y k - y = (1 - t k) * (1 - y) := by rw [z]; ring
        rw [e1, e2]
        have := (ht k).1
        have : 0 < 1 - t k := by linarith [(ht k).2]
        have : 0 < 1 - y := by linarith
        positivity
      linarith
    have s := sum_lt_sum_of_nonempty (nonempty_range_iff.mpr hd.ne') this
    rw [sum_add_distrib, ← mul_sum, ← mul_sum, hW] at s
    simpa using s
  set Q := ∑ k ∈ range d, 1 / z t y k ^ 2
  rw [hW] at a b
  refine ⟨α * (-y * Q) - d, by nlinarith, ?_⟩
  have e := stp_ev d α β t y
  have e2 : y * ev (stp d α β (cf t d)) d y = y * ((α * (-y * Q) - d) * w0 t d y) := by
    rw [e]; linear_combination (y * (β + α * d) + (1 - α)) * a + α * b
  exact mul_left_cancel₀ hy.ne e2

lemma stp_one (d : ℕ) (α β : ℝ) (t : ℕ → ℝ) : ev (stp d α β (cf t d)) d 1 = d * β := by
  have := stp_ev d α β t 1
  rw [w0_prod] at this; simpa [z] using this

/-- admissible biases -/
def Adm : Set (ℕ → ℝ) := {t | (∀ k, t k ∈ Set.Icc (0 : ℝ) 1) ∧ Antitone t}

lemma adm_compact : IsCompact Adm := by
  have h1 : IsCompact (Set.pi Set.univ fun _ : ℕ => Set.Icc (0 : ℝ) 1) := isCompact_univ_pi fun _ => isCompact_Icc
  have h2 : IsClosed {t : ℕ → ℝ | Antitone t} := by
    have : {t : ℕ → ℝ | Antitone t} = ⋂ i, ⋂ j, ⋂ (_ : i ≤ j), {t | t j ≤ t i} := by
      ext t; simp [Antitone]
    rw [this]
    exact isClosed_iInter fun i => isClosed_iInter fun j => isClosed_iInter fun _ =>
      isClosed_le (continuous_apply j) (continuous_apply i)
  convert h1.inter_right h2 using 1
  ext t; simp only [Adm, Set.mem_setOf_eq, Set.mem_inter_iff, Set.mem_pi, Set.mem_univ, true_implies]

/-- signs of the product between its zeros -/
lemma prod_sign {t : ℕ → ℝ} {y : ℝ} {n m : ℕ} (hm : m ≤ n) (h1 : ∀ k < m, z t y k < 0)
    (h2 : ∀ k, m ≤ k → k < n → 0 < z t y k) : 0 < (-1 : ℝ) ^ m * ∏ k ∈ range n, z t y k := by
  obtain ⟨e, rfl⟩ := Nat.exists_eq_add_of_le hm
  rw [prod_range_add, ← mul_assoc, ← card_range m, ← prod_const, card_range, ← prod_mul_distrib]
  apply mul_pos
  · apply prod_pos; intro k hk; linarith [h1 k (mem_range.mp hk)]
  · apply prod_pos; intro k hk; exact h2 _ (by omega) (by have := mem_range.mp hk; omega)

lemma w_cont (φ f : ℕ → ℝ) (n : ℕ) : Continuous (ws φ f n) := by unfold ws; fun_prop

/-- **One step keeps coin tosses**, for strictly ordered biases. -/
lemma step_strict {d : ℕ} (hd : 0 < d) {α β : ℝ} (ha : 1 ≤ α) (hβ : α * (d - 1) < β)
    (hk : 0 ≤ d * β - d * (1 + α * (d - 1))) {t : ℕ → ℝ} (ht : ∀ k, 0 < t k ∧ t k < 1)
    (hs : StrictAnti t) :
    ∃ t' ∈ Adm, ∀ y, ev (stp d α β (cf t d)) d y = d * β * ∏ k ∈ range d, (1 - t' k + t' k * y) := by
  obtain ⟨M, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hd.ne'
  have fp := cf_pos ht (M + 1)
  set F := stp (M + 1) α β (cf t (M + 1)) with hF
  have F0 : 0 < F 0 := by rw [hF]; simp [stp]; exact fp 1 (by omega)
  have Ft : 0 < F (M + 1) := by
    have a := fp M (by omega)
    have b := fp (M + 1) le_rfl
    have c : 0 < β - α * M := by push_cast at hβ; linarith
    rw [hF, stp, cf_top t (M + 1) (M + 1 + 1) (by omega), ite_eq_right (by omega), Nat.add_sub_cancel]
    push_cast at hk ⊢
    have a' := mul_pos c a
    have b' := mul_nonneg hk b.le
    nlinarith
  -- zeros of the product
  let ξ : ℕ → ℝ := fun k => 1 - 1 / t k
  have zx : ∀ y k, z t y k = t k * (y - ξ k) := by
    intro y k; have := (ht k).1.ne'; simp only [z, ξ]; field_simp; ring
  have ξneg : ∀ k, ξ k < 0 := fun k => by
    have : 1 < 1 / t k := by rw [lt_div_iff₀ (ht k).1]; linarith [(ht k).2]
    simp only [ξ]; linarith
  have ξanti : ∀ i j, i < j → ξ j < ξ i := fun i j h => by
    have := one_div_lt_one_div_of_lt (ht j).1 (hs h); simp only [ξ]; linarith
  have zneg : ∀ y k, y < ξ k → z t y k < 0 := fun y k h => by
    rw [zx]; exact mul_neg_of_pos_of_neg (ht k).1 (by linarith)
  have zpos : ∀ y k, ξ k < y → 0 < z t y k := fun y k h => by
    rw [zx]; exact mul_pos (ht k).1 (by linarith)
  -- the interlacing function
  let g : ℝ → ℝ := fun y => ((M + 1 : ℕ) : ℝ) * y * w0 t (M + 1) y + (1 - y) * w1 t (M + 1) y
  have gc : Continuous g := by
    have h0 : Continuous (w0 t (M + 1)) := w_cont _ _ _
    have h1 : Continuous (w1 t (M + 1)) := w_cont _ _ _
    exact ((continuous_const.mul continuous_id).mul h0).add ((continuous_const.sub continuous_id).mul h1)
  have gs : ∀ k ≤ M, (-1 : ℝ) ^ k * g (ξ k) < 0 := by
    intro k hk'
    have z0 : z t (ξ k) k = 0 := by rw [zx]; ring
    have e : g (ξ k) = (1 - ξ k) * (t k * ξ k * ∏ j ∈ (range (M + 1)).erase k, z t (ξ k) j) := by
      simp only [g]
      rw [w0_prod, prod_eq_zero (mem_range.mpr (by omega : k < M + 1)) z0, w1_at t _ k z0 _ (by omega)]; ring
    have s : 0 < (-1 : ℝ) ^ k * ∏ j ∈ (range (M + 1)).erase k, z t (ξ k) j := by
      have sp : (range (M + 1)).erase k = range k ∪ Ico (k + 1) (M + 1) := by
        ext j; simp only [mem_erase, mem_range, mem_union, mem_Ico]; omega
      rw [sp, prod_union (by
        rw [disjoint_left]; intro j h1 h2; have := mem_range.mp h1; have := mem_Ico.mp h2; omega),
        ← mul_assoc]
      apply mul_pos
      · have : (-1 : ℝ) ^ k = ∏ _j ∈ range k, (-1 : ℝ) := by simp
        rw [this, ← prod_mul_distrib]
        apply prod_pos; intro j hj
        linarith [zneg _ j (ξanti j k (mem_range.mp hj))]
      · apply prod_pos; intro j hj
        exact zpos _ j (ξanti k j (by have := mem_Ico.mp hj; omega))
    rw [e]
    have a1 : 0 < 1 - ξ k := by linarith [ξneg k]
    have a2 := (ht k).1
    have a3 := ξneg k
    have : (-1 : ℝ) ^ k * ((1 - ξ k) * (t k * ξ k * ∏ j ∈ (range (M + 1)).erase k, z t (ξ k) j))
      = ((1 - ξ k) * t k * ((-1 : ℝ) ^ k * ∏ j ∈ (range (M + 1)).erase k, z t (ξ k) j)) * ξ k := by ring
    rw [this]; exact mul_neg_of_pos_of_neg (by positivity) a3
  have ex : ∀ k, ∃ η, k < M → (ξ (k + 1) < η ∧ η < ξ k) ∧ g η = 0 := by
    intro k
    by_cases hk' : k < M
    · have a1 := gs k (by omega)
      have a2 := gs (k + 1) (by omega)
      have c : ContinuousOn (fun x => (-1 : ℝ) ^ k * g x) (Set.Icc (ξ (k + 1)) (ξ k)) :=
        (gc.const_mul _).continuousOn
      obtain ⟨r, hr, hr0⟩ := intermediate_value_Ioo' (ξanti k (k + 1) (by omega)).le c
        (show (0 : ℝ) ∈ _ from ⟨a1, by rw [pow_succ] at a2; linarith⟩)
      exact ⟨r, fun _ => ⟨hr, (mul_eq_zero.mp hr0).resolve_left (by simp)⟩⟩
    · exact ⟨0, fun h => absurd h hk'⟩
  choose η hη using ex
  have ηs : ∀ k < M, 0 < (-1 : ℝ) ^ (k + 1) * ev F (M + 1) (η k) := by
    intro k hk'
    obtain ⟨⟨h1, h2⟩, h3⟩ := hη k hk'
    have n1 : ∀ j ≤ k, z t (η k) j < 0 := fun j hj => zneg _ j (by
      rcases Nat.lt_or_eq_of_le hj with h | h
      · linarith [ξanti j k h]
      · rw [h]; exact h2)
    have n2 : ∀ j, k + 1 ≤ j → 0 < z t (η k) j := fun j hj => zpos _ j (by
      rcases Nat.lt_or_eq_of_le hj with h | h
      · linarith [ξanti (k + 1) j h]
      · rw [← h]; exact h1)
    obtain ⟨c, c0, hc⟩ := step_sign (β := β) hd ha ht (y := η k) (by linarith [ξneg k])
      (fun j _ => by
        rcases Nat.lt_or_ge j (k + 1) with h | h
        · exact (n1 j (by omega)).ne
        · exact (n2 j h).ne') h3
    rw [hc, w0_prod, mul_left_comm]
    exact mul_pos c0 (prod_sign (by omega) (fun j hj => n1 j (by omega)) (fun j hj _ => n2 j hj))
  -- normalise and split
  let H : ℕ → ℝ := fun i => F i / F 0
  have Hev : ∀ y, ev F (M + 1) y = F 0 * ev H (M + 1) y := by
    intro y; rw [ev, ev, mul_sum]; apply sum_congr rfl; intros; simp only [H]; field_simp
  have Hs : ∀ m y, 0 < (-1 : ℝ) ^ m * ev F (M + 1) y → 0 < (-1 : ℝ) ^ m * ev H (M + 1) y := by
    intro m y h; rw [Hev, mul_left_comm] at h; exact pos_of_mul_pos_right h F0.le
  obtain ⟨L, hL, hLs⟩ := far_left H (M + 1) (by omega) (div_pos Ft F0) (if M = 0 then 0 else η (M - 1))
  let p : ℕ → ℝ := fun k => if k = 0 then 0 else if k = M + 1 then L else η (k - 1)
  obtain ⟨ρ, hρ, hprod⟩ := split_of_signs H M (by simp only [H]; field_simp) p (by simp [p])
    (by
      intro k hk'
      simp only [p]
      rw [ite_eq_right (by omega), Nat.add_sub_cancel]
      by_cases k0 : k = 0
      · subst k0; rw [ite_eq_left rfl]
        split_ifs with h1
        · have : M = 0 := by omega
          rw [ite_eq_left this] at hL; exact hL
        · linarith [(hη 0 (by omega)).1.2, ξneg 0]
      · rw [ite_eq_right k0, ite_eq_right (show k ≠ M + 1 by omega)]
        split_ifs with h1
        · have : k = M := by omega
          subst this; rwa [ite_eq_right k0] at hL
        · have a1 := (hη k (by omega)).1.2
          have a2 := (hη (k - 1) (by omega)).1.1
          rw [show k - 1 + 1 = k by omega] at a2; linarith)
    (by
      intro k hk'
      simp only [p]
      split_ifs with h1 h2
      · subst h1; simp [ev, sum_range_succ', H]; field_simp; norm_num
      · rw [h2]; exact hLs
      · have := Hs _ _ (ηs (k - 1) (by omega))
        rwa [show k - 1 + 1 = k by omega] at this)
  have pn : ∀ k ≤ M, p k ≤ 0 := by
    intro k hk'; simp only [p]
    rw [ite_eq_right (show k ≠ M + 1 by omega)]
    split_ifs
    · exact le_rfl
    · linarith [(hη (k - 1) (by omega)).1.2, ξneg (k - 1)]
  have ρn : ∀ k ≤ M, ρ k < 0 := fun k hk' => lt_of_lt_of_le (hρ k hk').2 (pn k hk')
  have ρs : ∀ k < M, ρ (k + 1) < ρ k := fun k hk' => (hρ (k + 1) (by omega)).2.trans (hρ k (by omega)).1
  let t' : ℕ → ℝ := fun k => if k < M + 1 then 1 / (1 - ρ k) else 0
  refine ⟨t', ⟨fun k => ?_, antitone_nat_of_succ_le fun k => ?_⟩, fun y => ?_⟩
  · simp only [t']; split_ifs with h
    · have := ρn k (by omega)
      exact ⟨by apply div_nonneg <;> linarith, by rw [div_le_one (by linarith)]; linarith⟩
    · simp
  · simp only [t']
    split_ifs with h1 h2
    · have a1 := ρn k (by omega)
      have a2 := ρs k (by omega)
      exact one_div_le_one_div_of_le (by linarith) (by linarith)
    · omega
    · have := ρn k (by omega)
      apply div_nonneg <;> linarith
    · exact le_rfl
  · have one := stp_one (M + 1) α β t
    rw [← hF, Hev, hprod] at one
    have P0 : ∏ k ∈ range (M + 1), (1 - 1 / ρ k) ≠ 0 := by
      apply prod_ne_zero_iff.mpr; intro k hk'
      have := ρn k (by have := mem_range.mp hk'; omega)
      have : 1 / ρ k < 0 := one_div_neg.mpr this
      linarith
    rw [Hev, hprod, ← one, mul_assoc, ← prod_mul_distrib]
    congr 1
    apply prod_congr rfl; intro k hk'
    have hk'' := mem_range.mp hk'
    have a := ρn k (by omega)
    have b : 1 - ρ k ≠ 0 := by linarith
    simp only [t', hk'', ite_true]
    have := a.ne
    field_simp; ring

/-- One step keeps coin tosses, for all biases. -/
lemma step_all {d : ℕ} (hd : 0 < d) {α β : ℝ} (ha : 1 ≤ α) (hβ : α * (d - 1) < β)
    (hk : 0 ≤ d * β - d * (1 + α * (d - 1))) {t : ℕ → ℝ} (ht : t ∈ Adm) :
    ∃ t' ∈ Adm, ∀ y, ev (stp d α β (cf t d)) d y = d * β * ∏ k ∈ range d, (1 - t' k + t' k * y) := by
  let ε : ℕ → ℝ := fun N => 1 / ((N : ℝ) + 2)
  have e1 : ∀ N, 0 < ε N ∧ ε N < 1 := fun N => by
    have : (0 : ℝ) ≤ N := Nat.cast_nonneg N
    exact ⟨by positivity, by simp only [ε]; rw [div_lt_one (by linarith)]; linarith⟩
  have e0 : Filter.Tendsto ε Filter.atTop (nhds 0) := by
    have := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp (Filter.tendsto_add_atTop_nat 1)
    refine this.congr fun N => ?_
    simp only [Function.comp, ε]; push_cast; congr 1; ring
  let s : ℕ → ℕ → ℝ := fun N k => (1 - ε N) * t k + ε N * (1 / ((k : ℝ) + 2))
  have sl : Filter.Tendsto s Filter.atTop (nhds t) := by
    rw [tendsto_pi_nhds]; intro k
    have := ((tendsto_const_nhds (x := (1 : ℝ))).sub e0).mul_const (t k) |>.add (e0.mul_const (1 / ((k : ℝ) + 2)))
    rw [sub_zero, one_mul, zero_mul, add_zero] at this
    exact this
  have ex : ∀ N, ∃ t' ∈ Adm, ∀ y, ev (stp d α β (cf (s N) d)) d y
      = d * β * ∏ k ∈ range d, (1 - t' k + t' k * y) := by
    intro N
    obtain ⟨p, q⟩ := e1 N
    apply step_strict hd ha hβ hk
    · intro k
      have a := (ht.1 k).1
      have b := (ht.1 k).2
      have c : (0 : ℝ) < 1 / ((k : ℝ) + 2) := by positivity
      have c' : 1 / ((k : ℝ) + 2) < 1 := by
        have : (0 : ℝ) ≤ k := Nat.cast_nonneg k
        rw [div_lt_one (by linarith)]; linarith
      have q' : 0 < 1 - ε N := by linarith
      simp only [s]
      exact ⟨by positivity, by nlinarith [mul_le_mul_of_nonneg_left b q'.le, mul_lt_mul_of_pos_left c' p]⟩
    · apply strictAnti_nat_of_succ_lt; intro k
      have a := ht.2 (Nat.le_succ k)
      have c : 1 / (((k + 1 : ℕ) : ℝ) + 2) < 1 / ((k : ℝ) + 2) := by
        apply one_div_lt_one_div_of_lt (by positivity); push_cast; linarith
      have q' : 0 < 1 - ε N := by linarith
      simp only [s]
      linarith [mul_le_mul_of_nonneg_left a q'.le, mul_lt_mul_of_pos_left c p]
  choose T hT hTe using ex
  obtain ⟨t', ht', φ, hφ, hl⟩ := adm_compact.tendsto_subseq hT
  refine ⟨t', ht', fun y => ?_⟩
  have c1 : Continuous fun t : ℕ → ℝ => ev (stp d α β (cf t d)) d y := by
    have h := cf_cont d
    have hs : ∀ i, Continuous fun t : ℕ → ℝ => stp d α β (cf t d) i := by
      intro i
      by_cases h0 : i = 0
      · have e : (fun t : ℕ → ℝ => stp d α β (cf t d) i) = fun t => (i + 1) * (1 + α * i) * cf t d (i + 1)
            + (d * β - (d - i) * (β - α * i) - i * (1 + α * (i - 1))) * cf t d i := by
          funext t; rw [stp, ite_eq_left h0, zero_add]
        rw [e]; exact (continuous_const.mul (h _)).add (continuous_const.mul (h _))
      · have e : (fun t : ℕ → ℝ => stp d α β (cf t d) i) = fun t =>
            (d - (i - 1 : ℕ)) * (β - α * (i - 1 : ℕ)) * cf t d (i - 1)
            + (i + 1) * (1 + α * i) * cf t d (i + 1)
            + (d * β - (d - i) * (β - α * i) - i * (1 + α * (i - 1))) * cf t d i := by
          funext t; rw [stp, ite_eq_right h0]
        rw [e]
        exact ((continuous_const.mul (h _)).add (continuous_const.mul (h _))).add (continuous_const.mul (h _))
    exact continuous_finsetSum _ fun i _ => (hs i).mul continuous_const
  have c2 : Continuous fun t : ℕ → ℝ => d * β * ∏ k ∈ range d, (1 - t k + t k * y) := by
    have : Continuous fun t : ℕ → ℝ => ∏ k ∈ range d, (1 - t k + t k * y) :=
      continuous_finsetProd _ fun k _ => by
        have := continuous_apply (A := fun _ : ℕ => ℝ) k
        exact (continuous_const.sub this).add (this.mul continuous_const)
    exact continuous_const.mul this
  have l1 := (c1.tendsto t).comp (sl.comp hφ.tendsto_atTop)
  have l2 := (c2.tendsto t').comp hl
  refine tendsto_nhds_unique l1 (l2.congr fun N => ?_)
  exact (hTe (φ N) y).symm

section graph
variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {d : ℕ} {α β : ℝ}

/-- Number of walks of length `n` from `u` that end at distance `i`. -/
noncomputable def mass (G : SimpleGraph V) [DecidableRel G.Adj] (n : ℕ) (u : V) (i : ℕ) : ℝ :=
  ∑ v, (G.adjMatrix ℝ ^ n) u v * (if G.dist u v = i then 1 else 0)

lemma qn_b1 (i : ℕ) : qn 1 i = i := by
  induction i with
  | zero => simp
  | succ i ih => rw [qn, ih]; push_cast; ring

lemma mass_succ (h : IsClassical G d 1 α β) (n : ℕ) (u : V) (i : ℕ) :
    mass G (n + 1) u i = stp d α β (mass G n u) i := by
  have e : mass G (n + 1) u i = ∑ v, (G.adjMatrix ℝ ^ n) u v *
      ∑ w, (if G.Adj v w then (if G.dist u w = i then (1 : ℝ) else 0) else 0) := by
    simp only [mass, pow_succ, Matrix.mul_apply, sum_mul, mul_sum]
    rw [sum_comm]
    apply sum_congr rfl; intro v _
    apply sum_congr rfl; intro w _
    rw [SimpleGraph.adjMatrix_apply]; split_ifs <;> ring
  rw [e, stp]
  simp only [mass]
  have r : ∀ v, ∑ w, (if G.Adj v w then (if G.dist u w = i then (1 : ℝ) else 0) else 0)
      = (if i = 0 then 0 else (d - (i - 1 : ℕ)) * (β - α * (i - 1 : ℕ)) * (if G.dist u v = i - 1 then 1 else 0))
        + (i + 1) * (1 + α * i) * (if G.dist u v = i + 1 then 1 else 0)
        + (d * β - (d - i) * (β - α * i) - i * (1 + α * (i - 1))) * (if G.dist u v = i then 1 else 0) := by
    intro v
    have := nbr_sum h (fun j => if j = i then (1 : ℝ) else 0) u v
    refine Eq.trans (by congr!) (this.trans ?_)
    set j := G.dist u v
    simp only [bb, cc, qn_b1]
    rcases i with _ | i
    · rcases j with _ | _ | j
      · simp
      · simp
      · simp
    · simp only [Nat.succ_ne_zero, ite_false, Nat.add_sub_cancel]
      by_cases h1 : j = i
      · subst h1
        rw [ite_eq_left rfl, ite_eq_left rfl, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]
        ring
      · by_cases h2 : j = i + 1
        · rw [h2]; simp
        · by_cases h3 : j = i + 1 + 1
          · rw [h3]; simp [show ¬ i + 1 + 1 = i by omega]
          · rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right h2, ite_eq_right h1, ite_eq_right h3]
            ring
  rw [sum_congr rfl fun v _ => by rw [r v]]
  split_ifs with h0
  · simp only [mul_sum, zero_add, ← sum_add_distrib]
    apply sum_congr rfl; intro v _; ring
  · simp only [mul_sum, ← sum_add_distrib]
    apply sum_congr rfl; intro v _; ring

lemma mass_ev (h : IsClassical G d 1 α β) (n : ℕ) (u : V) (y : ℝ) :
    ∑ v, (G.adjMatrix ℝ ^ n) u v * y ^ G.dist u v = ev (mass G n u) d y := by
  simp only [ev, mass, sum_mul]
  rw [sum_comm]; apply sum_congr rfl; intro v _
  rw [sum_eq_single (G.dist u v)]
  · simp
  · intro j _ hj; rw [ite_eq_right (Ne.symm hj)]; ring
  · intro hn; exact absurd (mem_range.mpr (by have := h.le_diam u v; omega)) hn

lemma mass_top (h : IsClassical G d 1 α β) (n : ℕ) (u : V) (i : ℕ) (hi : d < i) : mass G n u i = 0 :=
  sum_eq_zero fun v _ => by rw [ite_eq_right (by have := h.le_diam u v; omega), mul_zero]

lemma stay_nonneg (h : IsClassical G d 1 α β) : 0 ≤ d * β - d * (1 + α * (d - 1)) := by
  obtain ⟨u, v, hv⟩ := h.attained
  have := nbr_sum h (fun j => if j = d then (1 : ℝ) else 0) u v
  have p : 0 ≤ ∑ w, (if G.Adj v w then (if G.dist u w = d then (1 : ℝ) else 0) else 0) :=
    sum_nonneg fun w _ => by split_ifs <;> norm_num
  replace p := p.trans_eq (Eq.trans (by congr!) this)
  rw [hv] at p
  simp only [bb, cc, qn_b1] at p
  rcases d with _ | d
  · simp
  · simpa using p

/-- polynomials with the same values have the same coefficients -/
lemma coeff_ext {f g : ℕ → ℝ} {n : ℕ} (h : ∀ y, ev f n y = ev g n y) : ∀ i ≤ n, f i = g i := by
  intro i hi
  rw [← toPoly_coeff f n i hi, ← toPoly_coeff g n i hi]
  have : toPoly f n = toPoly g n := Polynomial.funext fun y => by rw [toPoly_eval, toPoly_eval, h]
  rw [this]

/-- **Random walk on Johnson graphs and halved cubes.** Let `G` have classical parameters
`(d, 1, α, β)` with `α ≥ 1`. Its degree is `d β`. For every `n` and every start `u`, the distance from
`u` after `n` steps of the simple random walk is distributed as the number of heads in `d`
independent coin tosses. -/
theorem walk_coins (h : IsClassical G d 1 α β) (hd : 0 < d) (ha : 1 ≤ α) (hβ : α * (d - 1) < β)
    (n : ℕ) (u : V) :
    ∃ p : ℕ → ℝ, (∀ k, 0 ≤ p k ∧ p k ≤ 1) ∧ ∀ y : ℝ,
      (∑ v, (G.adjMatrix ℝ ^ n) u v * y ^ G.dist u v) / (d * β) ^ n
        = ∏ k ∈ range d, (1 - p k + p k * y) := by
  have b0 : 0 < (d : ℝ) * β := by
    have h1 : (1 : ℝ) ≤ d := by exact_mod_cast hd
    have : 0 ≤ α * (d - 1) := mul_nonneg (by linarith) (by linarith)
    exact mul_pos (by linarith) (by linarith)
  have key : ∃ t ∈ Adm, ∀ i, mass G n u i = (d * β) ^ n * cf t d i := by
    induction n with
    | zero =>
      refine ⟨fun _ => 0, ⟨fun _ => by simp, fun _ _ _ => le_rfl⟩, fun i => ?_⟩
      have c0 : ∀ m, cf (fun _ => 0) m i = if i = 0 then 1 else 0 := by
        intro m; induction m with
        | zero => rfl
        | succ m ih => rw [cf, ih]; ring
      rw [c0, mass]; simp only [pow_zero, one_mul, Matrix.one_apply]
      rw [sum_eq_single u]
      · simp [eq_comm]
      · intro v _ hv; rw [ite_eq_right (Ne.symm hv), zero_mul]
      · simp
    | succ n ih =>
      obtain ⟨t, ht, e⟩ := ih
      obtain ⟨t', ht', e'⟩ := step_all hd ha hβ (stay_nonneg h) ht
      refine ⟨t', ht', fun i => ?_⟩
      have s : ∀ i, mass G (n + 1) u i = (d * β) ^ n * stp d α β (cf t d) i := by
        intro i; rw [mass_succ h]; simp only [stp, e]; split_ifs <;> ring
      by_cases hi : i ≤ d
      · have := coeff_ext (f := stp d α β (cf t d)) (g := fun i => d * β * cf t' d i) (n := d) (by
          intro y; rw [e' y]
          have := w0_prod t' d y
          simp only [w0, ws, z, one_mul] at this
          rw [← this, ev, mul_sum]; apply sum_congr rfl; intros; ring) i hi
        rw [s, this, pow_succ]; ring
      · rw [mass_top h _ _ _ (by omega), cf_top _ _ _ (by omega), mul_zero]
  obtain ⟨t, ht, e⟩ := key
  refine ⟨t, fun k => ht.1 k, fun y => ?_⟩
  have := w0_prod t d y
  simp only [w0, ws, z, one_mul] at this
  rw [mass_ev h, ← this, ev, sum_div]
  apply sum_congr rfl; intro i _
  rw [e]; have := (pow_pos b0 n).ne'; field_simp

end graph

#print axioms walk_coins

end Gibbs

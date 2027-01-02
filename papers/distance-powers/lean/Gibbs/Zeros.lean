import Gibbs.Coeffs

/-! Real zeros and interlacing, by induction on the degree. -/
namespace Gibbs
open Finset

/-- Sign of `∏ (1 - x/σ k)` between zeros. -/
lemma sign_prod (σ : ℕ → ℝ) (D m : ℕ) (x : ℝ) (hm : m ≤ D) (hσ : ∀ k < D, σ k < 0)
    (h1 : ∀ k < m, x < σ k) (h2 : ∀ k, m ≤ k → k < D → σ k < x) :
    0 < (-1 : ℝ) ^ m * ∏ k ∈ range D, (1 - x / σ k) := by
  obtain ⟨e, rfl⟩ := Nat.exists_eq_add_of_le hm
  rw [prod_range_add, ← mul_assoc, ← card_range m, ← prod_const, card_range, ← prod_mul_distrib]
  apply mul_pos
  · apply prod_pos
    intro k hk
    have hk := mem_range.mp hk
    have a1 := hσ k (by omega)
    have : 1 < x / σ k := by rw [lt_div_iff_of_neg a1]; linarith [h1 k hk]
    linarith
  · apply prod_pos
    intro k hk
    have hk := mem_range.mp hk
    have a1 := hσ (m + k) (by omega)
    have : x / σ (m + k) < 1 := by rw [div_lt_iff_of_neg a1]; linarith [h2 (m + k) (by omega) (by omega)]
    linarith

noncomputable def toPoly (f : ℕ → ℝ) (M : ℕ) : Polynomial ℝ :=
  ∑ i ∈ range (M + 1), Polynomial.C (f i) * Polynomial.X ^ i

lemma toPoly_eval (f : ℕ → ℝ) (M : ℕ) (x : ℝ) : (toPoly f M).eval x = ev f M x := by
  simp [toPoly, ev, Polynomial.eval_finsetSum]

lemma toPoly_degree (f : ℕ → ℝ) (M : ℕ) : (toPoly f M).degree < (M + 1 : ℕ) :=
  Polynomial.degree_sum_fin_lt_aux f M
where
  Polynomial.degree_sum_fin_lt_aux (f : ℕ → ℝ) (M : ℕ) : (toPoly f M).degree < (M + 1 : ℕ) := by
    rw [toPoly, Polynomial.degree_lt_iff_coeff_zero]
    intro m hm
    simp only [Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
    apply sum_eq_zero
    intro i hi
    have := mem_range.mp hi
    rw [ite_eq_right (by omega)]; simp

lemma toPoly_coeff (f : ℕ → ℝ) (M i : ℕ) (hi : i ≤ M) : (toPoly f M).coeff i = f i := by
  simp only [toPoly, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
  rw [sum_eq_single i]
  · simp
  · intro j _ hj; rw [ite_eq_right (Ne.symm hj)]; simp
  · intro h; exact absurd (mem_range.mpr (by omega)) h

lemma ev_cont (f : ℕ → ℝ) (M : ℕ) : Continuous (ev f M) := by unfold ev; fun_prop

/-- far to the left the sign is that of the leading term -/
lemma far_left (f : ℕ → ℝ) (M : ℕ) (hM : 0 < M) (hf : 0 < f M) (z : ℝ) :
    ∃ y < z, 0 < (-1 : ℝ) ^ M * ev f M y := by
  set P := toPoly (fun i => (-1) ^ (M + i) * f i) M with hP
  have c1 : P.coeff M = f M := by rw [hP, toPoly_coeff _ _ _ le_rfl]; simp [← two_mul, pow_mul]
  have d1 : P.natDegree = M := by
    apply Polynomial.natDegree_eq_of_degree_eq_some
    apply le_antisymm
    · rw [Polynomial.degree_le_iff_coeff_zero]
      intro m hm
      exact Polynomial.coeff_eq_zero_of_degree_lt ((toPoly_degree _ M).trans_le (by exact_mod_cast hm))
    · exact Polynomial.le_degree_of_ne_zero (by rw [c1]; exact hf.ne')
  have t := Polynomial.tendsto_atTop_of_leadingCoeff_nonneg (P := P)
    (by rw [← Polynomial.natDegree_pos_iff_degree_pos, d1]; exact hM)
    (by rw [Polynomial.leadingCoeff, d1, c1]; exact hf.le)
  obtain ⟨w, hw1, hw2⟩ := ((t.eventually_gt_atTop 0).and (Filter.eventually_gt_atTop (-z))).exists
  refine ⟨-w, by linarith, ?_⟩
  have : P.eval w = (-1 : ℝ) ^ M * ev f M (-w) := by
    rw [hP, toPoly_eval, ev, ev, mul_sum]
    apply sum_congr rfl; intro i _
    rw [pow_add, neg_pow w]; ring
  rwa [← this]

/-- Splitting from sign changes. -/
lemma split_of_signs (f : ℕ → ℝ) (M : ℕ) (f0 : f 0 = 1) (p : ℕ → ℝ) (p0 : p 0 = 0)
    (hp : ∀ k ≤ M, p (k + 1) < p k) (hs : ∀ k ≤ M + 1, 0 < (-1 : ℝ) ^ k * ev f (M + 1) (p k)) :
    ∃ ρ : ℕ → ℝ, (∀ k ≤ M, p (k + 1) < ρ k ∧ ρ k < p k) ∧
      ∀ x, ev f (M + 1) x = ∏ k ∈ range (M + 1), (1 - x / ρ k) := by
  have ex : ∀ k, ∃ r, k ≤ M → (p (k + 1) < r ∧ r < p k) ∧ ev f (M + 1) r = 0 := by
    intro k
    by_cases hk : k ≤ M
    · have a1 := hs k (by omega)
      have a2 := hs (k + 1) (by omega)
      have c : ContinuousOn (fun x => (-1 : ℝ) ^ k * ev f (M + 1) x) (Set.Icc (p (k + 1)) (p k)) :=
        ((ev_cont f _).const_mul _ |>.continuousOn)
      have := intermediate_value_Ioo (hp k hk).le c
      obtain ⟨r, hr, hr0⟩ := this (show (0 : ℝ) ∈ _ from ⟨by rw [pow_succ] at a2; linarith, a1⟩)
      refine ⟨r, fun _ => ⟨hr, ?_⟩⟩
      exact (mul_eq_zero.mp hr0).resolve_left (by simp)
    · exact ⟨0, fun h => absurd h hk⟩
  choose ρ hρ using ex
  refine ⟨ρ, fun k hk => (hρ k hk).1, ?_⟩
  have pn : ∀ k ≤ M + 1, p k ≤ 0 := by
    intro k; induction k with
    | zero => simp [p0]
    | succ k ih => intro h; linarith [hp k (by omega), ih (by omega)]
  have ρneg : ∀ k ≤ M, ρ k < 0 := fun k hk => by linarith [(hρ k hk).1.2, pn k (by omega)]
  have ρanti : ∀ j, ∀ i < j, j ≤ M → ρ j < ρ i := by
    intro j; induction j with
    | zero => simp
    | succ j ih =>
      intro i hi hj
      have : ρ (j + 1) < ρ j := by linarith [(hρ (j + 1) hj).1.2, (hρ j (by omega)).1.1]
      rcases Nat.lt_succ_iff_lt_or_eq.mp hi with h | h
      · linarith [ih i h (by omega)]
      · subst h; exact this
  let v : ℕ → ℝ := fun k => match k with | 0 => 0 | k + 1 => ρ k
  let q : Polynomial ℝ := ∏ k ∈ range (M + 1), (1 - Polynomial.C (1 / ρ k) * Polynomial.X)
  have qe : ∀ x, q.eval x = ∏ k ∈ range (M + 1), (1 - x / ρ k) := by
    intro x; simp only [q, Polynomial.eval_prod]; apply prod_congr rfl; intros; simp; ring
  have key : toPoly f (M + 1) = q := by
    apply Polynomial.eq_of_degrees_lt_of_eval_index_eq (range (M + 2)) (v := v)
    · intro i hi j hj hij
      simp only [coe_range, Set.mem_Iio] at hi hj
      rcases i with _ | i <;> rcases j with _ | j
      · rfl
      · simp only [v] at hij; linarith [ρneg j (by omega)]
      · simp only [v] at hij; linarith [ρneg i (by omega)]
      · simp only [v] at hij
        rcases lt_trichotomy i j with h | h | h
        · linarith [ρanti j i h (by omega)]
        · rw [h]
        · linarith [ρanti i j h (by omega)]
    · rw [card_range]; exact toPoly_degree f (M + 1)
    · rw [card_range]
      refine lt_of_le_of_lt (Polynomial.degree_prod_le _ _) ?_
      refine lt_of_le_of_lt (sum_le_sum (g := fun _ => (1 : WithBot ℕ)) ?_) ?_
      · intro k _
        refine (Polynomial.degree_sub_le _ _).trans (max_le ?_ ?_)
        · exact Polynomial.degree_one_le.trans (by norm_num)
        · simpa using Polynomial.degree_C_mul_X_pow_le 1 (1 / ρ k)
      · simp only [sum_const, card_range, nsmul_eq_mul, mul_one]
        exact_mod_cast Nat.lt_succ_self _
    · intro i hi
      rw [toPoly_eval, qe]
      rcases i with _ | i
      · simp only [v, zero_div, sub_zero, prod_const_one]
        rw [ev, sum_range_succ', f0]; simp
      · have hi : i ≤ M := by have := mem_range.mp hi; omega
        simp only [v]
        rw [(hρ i hi).2, prod_eq_zero (mem_range.mpr (by omega : i < M + 1))]
        rw [div_self (ρneg i hi).ne, sub_self]
  intro x
  rw [← toPoly_eval, key, qe]

/-- `σ 0 > σ 1 > ...` are the zeros, with the sign and the bound carried through the induction. -/
structure Good (b a t B : ℝ) (D : ℕ) (σ : ℕ → ℝ) : Prop where
  prod : ∀ x, ev (g b a t B D) D x = ∏ k ∈ range D, (1 - x / σ k)
  neg : ∀ k < D, σ k < 0
  anti : ∀ k, k + 1 < D → σ (k + 1) < σ k
  sgn : ∀ k < D, 0 < (-1 : ℝ) ^ (k + 1) * ev (ng b a t B D) D (σ k)
  bd : ∀ k < D, b ^ D * (B * (b - 1) + a * t) * σ k < b * (a + 1 - b)

lemma anti_lt {σ : ℕ → ℝ} {D : ℕ} (h : ∀ k, k + 1 < D → σ (k + 1) < σ k) :
    ∀ j, ∀ i < j, j < D → σ j < σ i := by
  intro j; induction j with
  | zero => simp
  | succ j ih =>
    intro i hi hj
    rcases Nat.lt_succ_iff_lt_or_eq.mp hi with h' | h'
    · linarith [ih i h' (by omega), h j hj]
    · subst h'; exact h _ hj

lemma good_one {b a t B : ℝ} (hb : 1 ≤ b) (ha : 0 < a) (ht : 0 < t) (hB : 0 < B) :
    Good b a t B 1 (fun _ => -1 / B) where
  prod x := by
    have : x / (-1 / B) = -(B * x) := by field_simp
    simp [ev, sum_range_succ, g, this]
  neg k _ := by rw [div_neg_iff]; right; constructor <;> linarith
  anti k h := by omega
  sgn k hk := by
    have : k = 0 := by omega
    subst this
    simp [ev, sum_range_succ, g, ng]
    field_simp; norm_num
  bd k _ := by
    have h1 : 0 < a * t / B := by positivity
    have h2 : b ^ 1 * (B * (b - 1) + a * t) * (-1 / B) = -b * ((b - 1) + a * t / B) := by field_simp
    rw [h2]; nlinarith

lemma good_step {b a t B : ℝ} {D : ℕ} {σ : ℕ → ℝ} (hb : 1 ≤ b) (ha : 0 < a) (ht : 0 < t)
    (hD : 0 < D) (hB : a * t * qn b D < B) (H : Good b a (b * t) (B - a * t) D σ) :
    ∃ ρ, Good b a t B (D + 1) ρ ∧ ∀ k < D, σ k < ρ k ∧ ρ (k + 1) < σ k := by
  have hb0 : 0 < b := by linarith
  have qD : 1 ≤ qn b D := by
    have := (qn_strictMono hb0).monotone (show 1 ≤ D from hD); simpa using this
  have at0 : 0 < a * t := by positivity
  have B0 : 0 < B - a * t := by nlinarith
  have B1 : 0 < B := by linarith
  set E := qn b (D + 1) with hE
  have E1 : 1 < E := by
    have := qn_strictMono hb0 (show 1 < D + 1 by omega); simpa using this
  have R0 : 0 < R1 b a t B D := by
    rw [R1, ← hE]
    have h1 : 0 ≤ B * E * (b - 1) := by have : 0 ≤ b - 1 := by linarith
                                        positivity
    have h2 : 0 < t * ((E - 1) * a + b) := by have : 0 < E - 1 := by linarith
                                              positivity
    apply mul_pos ha; nlinarith
  have Dn0 : 0 < D1 b a t B D := by
    rw [D1, ← hE]
    have h2 : 0 < (E - 1) * a + b := by have : 0 < E - 1 := by linarith
                                        positivity
    have h3 : 0 < b * t := by positivity
    apply mul_pos <;> nlinarith
  have M0 : 0 < M1 b a t B D := by
    rw [M1, ← hE]
    have : 0 < b * t := by positivity
    have : 0 < a * t * E := by positivity
    linarith
  have c0 : 0 < E * B := by positivity
  have F0 : 0 < B * (b - 1) + a * t := by
    have : 0 ≤ B * (b - 1) := mul_nonneg B1.le (by linarith)
    linarith
  have hlt := anti_lt H.anti
  -- signs of G at the zeros of H
  obtain ⟨Q, r2⟩ := rel2 (b := b) (a := a) (t := t) (B := B) (D := D) hb0 ha.le
  have s1 : ∀ k < D, 0 < (-1 : ℝ) ^ (k + 1) * ev (g b a t B (D + 1)) (D + 1) (σ k) := by
    intro k hk
    have e := r2 (σ k)
    have z : ev (g b a (b * t) (B - a * t) D) D (σ k) = 0 := by
      rw [H.prod, prod_eq_zero (mem_range.mpr hk)]
      rw [div_self (H.neg k hk).ne, sub_self]
    rw [z, mul_zero, zero_add] at e
    have n := H.neg k hk
    have p1 : 0 < 1 - b * t * σ k := by
      have : 0 < b * t * (-σ k) := by have : 0 < -σ k := by linarith
                                      positivity
      linarith
    have s := mul_pos (mul_pos R0 p1) (H.sgn k hk)
    have : 0 < D1 b a t B D * ((-1 : ℝ) ^ (k + 1) * ev (g b a t B (D + 1)) (D + 1) (σ k)) := by
      have e' : D1 b a t B D * ((-1 : ℝ) ^ (k + 1) * ev (g b a t B (D + 1)) (D + 1) (σ k))
        = R1 b a t B D * (1 - b * t * σ k) * ((-1 : ℝ) ^ (k + 1)
            * ev (ng b a (b * t) (B - a * t) D) D (σ k)) := by linear_combination (-1 : ℝ) ^ (k + 1) * e
      rw [e']; exact s
    exact pos_of_mul_pos_right this Dn0.le
  have gtop : 0 < g b a t B (D + 1) (D + 1) := by
    apply g_pos hb0 ha.le _ _ le_rfl
    intro i hi
    have := (qn_strictMono hb0).monotone (show i ≤ D by omega)
    nlinarith
  obtain ⟨y, hy, hys⟩ := far_left (g b a t B (D + 1)) (D + 1) (by omega) gtop (σ (D - 1))
  let p : ℕ → ℝ := fun k => if k = 0 then 0 else if k = D + 1 then y else σ (k - 1)
  have p1 : ∀ k < D, p (k + 1) = σ k := by
    intro k hk; simp only [p]; rw [ite_eq_right (by omega), ite_eq_right (by omega)]; simp
  have pD : p (D + 1) = y := by simp [p]
  have p0 : p 0 = 0 := by simp [p]
  obtain ⟨ρ, hρ, hprod⟩ := split_of_signs (g b a t B (D + 1)) D g_zero p p0
    (by
      intro k hk
      rcases k with _ | k
      · rw [p0, p1 0 hD]; exact H.neg 0 hD
      · rw [p1 k (by omega)]
        rcases Nat.lt_or_eq_of_le hk with h | h
        · rw [p1 (k + 1) h]; exact H.anti k h
        · subst h; rw [pD]; simpa using hy)
    (by
      intro k hk
      rcases k with _ | k
      · rw [p0]; simp [ev, sum_range_succ', g_zero]
      · rcases Nat.lt_or_eq_of_le hk with h | h
        · rw [p1 k (by omega)]; exact s1 k (by omega)
        · rw [h, pD]; exact hys)
  have lo : ∀ k < D, σ k < ρ k := fun k hk => by have := (hρ k (by omega)).1; rwa [p1 k hk] at this
  have hi : ∀ k < D, ρ (k + 1) < σ k := fun k hk => by
    have := (hρ (k + 1) (by omega)).2; rwa [p1 k hk] at this
  have ρ0 : ρ 0 < 0 := by have := (hρ 0 (by omega)).2; rwa [p0] at this
  have neg : ∀ k < D + 1, ρ k < 0 := by
    intro k hk
    rcases k with _ | k
    · exact ρ0
    · linarith [hi k (by omega), H.neg k (by omega)]
  have anti : ∀ k, k + 1 < D + 1 → ρ (k + 1) < ρ k := fun k hk => by
    linarith [hi k (by omega), lo k (by omega)]
  have z : ∀ k < D + 1, ev (g b a t B (D + 1)) (D + 1) (ρ k) = 0 := by
    intro k hk
    rw [hprod, prod_eq_zero (mem_range.mpr hk)]
    rw [div_self (neg k hk).ne, sub_self]
  -- sign of H at zeros of G
  have s2 : ∀ k < D + 1, 0 < (-1 : ℝ) ^ k * ev (g b a (b * t) (B - a * t) D) D (ρ k) := by
    intro k hk
    rw [H.prod]
    apply sign_prod σ D k _ (by omega) H.neg
    · intro i hik
      rcases k with _ | k
      · omega
      · rcases Nat.lt_succ_iff_lt_or_eq.mp hik with h | h
        · linarith [hi k (by omega), hlt k i h (by omega)]
        · subst h; exact hi _ (by omega)
    · intro i hki hi'
      rcases Nat.lt_or_eq_of_le hki with h | h
      · linarith [lo k (by omega), hlt i k h hi']
      · subst h; exact lo _ hi'
  have r3 : ∀ k < D + 1, R1 b a t B D * ev (ng b a t B (D + 1)) (D + 1) (ρ k)
      = - (E * B * (b * (a + 1 - b) - b ^ (D + 1) * (B * (b - 1) + a * t) * ρ k)
          * ev (g b a (b * t) (B - a * t) D) D (ρ k)) := by
    intro k hk
    rw [rel3 hb0 ha.le, z k hk]; ring
  have bpos : 0 < b ^ (D + 1) * (B * (b - 1) + a * t) := by positivity
  have bd0 : b ^ (D + 1) * (B * (b - 1) + a * t) * ρ 0 < b * (a + 1 - b) := by
    by_contra hcon
    push Not at hcon
    have h1 := H.bd 0 hD
    have h2 : σ 0 < b * ρ 0 := by
      have : b ^ D * (B * (b - 1) + a * t) * σ 0 < b ^ D * (B * (b - 1) + a * t) * (b * ρ 0) := by
        have e1 : b ^ D * ((B - a * t) * (b - 1) + a * (b * t)) = b ^ D * (B * (b - 1) + a * t) := by ring
        rw [e1] at h1
        have e2 : b ^ D * (B * (b - 1) + a * t) * (b * ρ 0) = b ^ (D + 1) * (B * (b - 1) + a * t) * ρ 0 := by ring
        rw [e2]; linarith
      exact lt_of_mul_lt_mul_left this (by positivity)
    have h3 : 0 < ev (g b a (b * t) (B - a * t) D) D (b * ρ 0) := by
      rw [H.prod]
      have := sign_prod σ D 0 (b * ρ 0) (by omega) H.neg (by simp) (fun i _ hi' => by
        rcases Nat.eq_zero_or_pos i with h | h
        · subst h; exact h2
        · linarith [hlt i 0 h hi'])
      simpa using this
    have h4 := rel1 (b := b) (a := a) (t := t) (B := B) (D := D) hb0 ha.le (ρ 0)
    rw [z 0 (by omega)] at h4
    have p1 : 0 < 1 - b * t * ρ 0 := by
      have : 0 < b * t * (-ρ 0) := by have : 0 < -ρ 0 := by linarith
                                      positivity
      linarith
    have h5 : M1 b a t B D * ev (ng b a t B (D + 1)) (D + 1) (ρ 0) < 0 := by
      have := mul_pos (mul_pos c0 p1) h3
      linarith
    have h6 : ev (ng b a t B (D + 1)) (D + 1) (ρ 0) < 0 := by
      by_contra h; push Not at h; linarith [mul_nonneg M0.le h]
    have h7 := r3 0 (by omega)
    have h8 := s2 0 (by omega)
    simp only [pow_zero, one_mul] at h8
    have h9 := mul_neg_of_pos_of_neg R0 h6
    have h10 : 0 ≤ E * B * (b ^ (D + 1) * (B * (b - 1) + a * t) * ρ 0 - b * (a + 1 - b))
        * ev (g b a (b * t) (B - a * t) D) D (ρ 0) :=
      mul_nonneg (mul_nonneg c0.le (by linarith)) h8.le
    linarith
  have hlt' := anti_lt anti
  have bd : ∀ k < D + 1, b ^ (D + 1) * (B * (b - 1) + a * t) * ρ k < b * (a + 1 - b) := by
    intro k hk
    rcases Nat.eq_zero_or_pos k with h | h
    · subst h; exact bd0
    · have := mul_lt_mul_of_pos_left (hlt' k 0 h hk) bpos
      linarith
  refine ⟨ρ, ⟨hprod, neg, anti, ?_, bd⟩, fun k hk => ⟨lo k hk, hi k hk⟩⟩
  intro k hk
  have h1 := mul_pos (mul_pos c0 (sub_pos.mpr (bd k hk))) (s2 k hk)
  have h2 : 0 < R1 b a t B D * ((-1 : ℝ) ^ (k + 1) * ev (ng b a t B (D + 1)) (D + 1) (ρ k)) := by
    have := r3 k hk
    have e : R1 b a t B D * ((-1 : ℝ) ^ (k + 1) * ev (ng b a t B (D + 1)) (D + 1) (ρ k))
      = E * B * (b * (a + 1 - b) - b ^ (D + 1) * (B * (b - 1) + a * t) * ρ k)
          * ((-1 : ℝ) ^ k * ev (g b a (b * t) (B - a * t) D) D (ρ k)) := by
      linear_combination (-1 : ℝ) ^ (k + 1) * this
    rw [e]; exact h1
  exact pos_of_mul_pos_right h2 R0.le

/-- All zeros are real, negative and simple. -/
theorem good_exists {b a : ℝ} (hb : 1 ≤ b) (ha : 0 < a) : ∀ (D : ℕ) (t B : ℝ), 0 < t →
    a * t * qn b D < B → ∃ σ, Good b a t B (D + 1) σ := by
  intro D
  have hb0 : 0 < b := by linarith
  induction D with
  | zero => intro t B ht hB; exact ⟨_, good_one hb ha ht (by simpa using hB)⟩
  | succ D ih =>
    intro t B ht hB
    obtain ⟨σ, hσ⟩ := ih (b * t) (B - a * t) (by positivity) (by rw [qn_succ] at hB; linarith)
    obtain ⟨ρ, h, _⟩ := good_step hb ha ht (Nat.succ_pos D) hB hσ
    exact ⟨ρ, h⟩

end Gibbs

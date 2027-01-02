import MetricDimension.Spread
import MetricDimension.Place

/-! **A round of probes from random colours.** The lines get random colours, each of which depends on few coins.
Cells get weights that depend on the colours of their three lines. If for each colour that has to be hit the expected
weight on a line is one, then probes can be placed: a line that has to be hit is heavy (three probes), or it has
exactly one probe, at a cell of a type with positive weight. -/

open Finset

set_option linter.unusedSectionVars false
set_option linter.deprecated false

namespace MetricDimension

/-- A type with given entries, starting at `d`. -/
def tr {C : Type} (d : Fin 3) (c c' c'' : C) : Fin 3 → C := fun e => if e = d then c else if e = d + 1 then c' else c''

lemma tr_eq {C : Type} (d : Fin 3) (t : Fin 3 → C) : tr d (t d) (t (d + 1)) (t (d + 2)) = t := by
  funext e
  rcases three_cov d e with rfl | rfl | rfl
  · simp [tr]
  · simp [tr, three_one]
  · have : d + 2 ≠ d + 1 := by revert d; decide
    simp [tr, three_two, this]

section
variable {I V Ω C : Type} [Fintype I] [DecidableEq I] [Fintype V] [DecidableEq V] [Fintype Ω] [Fintype C] [DecidableEq C]
variable {L : I → I → I} {p : Ω → ℝ} {X : (V → Ω) → Fin 3 → I → C}

/-- The weights on a line by the colours of the other two lines. -/
lemma weight_line (F : Fin 3 → I → C) (w : (Fin 3 → C) → ℝ) (d : Fin 3) (i : I) :
    ∑ x with lab L d x = i, w (fun e => F e (lab L e x)) =
      ∑ c, ∑ c', w (tr d (F d i) c c') * occ L F d i c c' := by
  have : ∀ x ∈ univ.filter fun x => lab L d x = i, w (fun e => F e (lab L e x)) =
      ∑ c, ∑ c', w (tr d (F d i) c c') * if F (d + 1) (lab L (d + 1) x) = c ∧ F (d + 2) (lab L (d + 2) x) = c' then 1 else 0 := fun x hx => by
    rw [sum_eq_single (F (d + 1) (lab L (d + 1) x)), sum_eq_single (F (d + 2) (lab L (d + 2) x))]
    · rw [if_pos ⟨rfl, rfl⟩, mul_one]; congr 1
      rw [← (mem_filter.mp hx).2]; exact (tr_eq d fun e => F e (lab L e x)).symm
    · intro c' _ h; rw [if_neg fun q => h q.2.symm, mul_zero]
    · simp
    · intro c _ h; exact sum_eq_zero fun c' _ => by rw [if_neg fun q => h q.1.symm, mul_zero]
    · simp
  rw [sum_congr rfl this, sum_comm]
  refine sum_congr rfl fun c _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun c' _ => ?_
  rw [← mul_sum, sum_boole, filter_filter]; rfl

lemma mu_sum (hp : ∑ a, p a = 1) (d : Fin 3) (i : I) : ∑ c, mu p X d i c = 1 := by
  unfold mu
  rw [← Ex_sum]
  simp only [sum_ite_eq, mem_univ, if_true]
  exact Ex_const hp 1

/-- The number of rows whose colour is to be hit, from the counts on one column. -/
lemma rows_hit (h : IsLatin L) (hp : ∑ a, p a = 1) (q : C → Prop) [DecidablePred q] (F : Fin 3 → I → C) (j : I) {η : ℝ}
    (hj : ∀ c c', |(occ L F 1 j c c' : ℝ) - eocc L p X 1 j c c'| ≤ η) :
    ((univ.filter fun i => q (F 0 i)).card : ℝ) ≤ ∑ i, ∑ c with q c, mu p X 0 i c + (Fintype.card C) ^ 2 * η := by
  have e1 : ((univ.filter fun i => q (F 0 i)).card : ℝ) = ∑ c, ∑ c' with q c', (occ L F 1 j c c' : ℝ) := by
    have : ∀ x : I × I, (if q (F 0 (lab L 0 x)) then (1 : ℝ) else 0) = ∑ c, ∑ c' with q c',
        if F (1 + 1) (lab L (1 + 1) x) = c ∧ F (1 + 2) (lab L (1 + 2) x) = c' then 1 else 0 := fun x => by
      rw [sum_eq_single (F (1 + 1) (lab L (1 + 1) x))]
      · simp only [true_and]
        rw [sum_ite_eq]; simp
      · intro c _ hc; exact sum_eq_zero fun c' _ => if_neg fun r => hc r.1.symm
      · simp
    calc _ = ∑ i, if q (F 0 i) then (1 : ℝ) else 0 := by rw [sum_boole]
      _ = ∑ x with lab L 1 x = j, if q (F 0 (lab L 0 x)) then (1 : ℝ) else 0 := by
        refine (sum_bij (fun x _ => lab L 0 x) (fun _ _ => mem_univ _) (fun x hx y hy e =>
          h.lab_inj (show (0 : Fin 3) ≠ 1 by decide) e ((mem_filter.mp hx).2.trans (mem_filter.mp hy).2.symm)) (fun i _ => ?_) fun x _ => rfl).symm
        obtain ⟨x, x1, x2⟩ := h.meet (show (0 : Fin 3) ≠ 1 by decide) i j
        exact ⟨x, mem_filter.mpr ⟨mem_univ _, x2⟩, x1⟩
      _ = _ := by
        rw [sum_congr rfl fun x _ => this x, sum_comm]
        refine sum_congr rfl fun c _ => ?_
        rw [sum_comm]
        refine sum_congr rfl fun c' _ => ?_
        rw [sum_boole, filter_filter]; rfl
  have e2 : ∑ c, ∑ c' with q c', eocc L p X 1 j c c' = ∑ i, ∑ c with q c, mu p X 0 i c := by
    unfold eocc
    calc _ = ∑ x with lab L 1 x = j, ∑ c with q c, mu p X 0 (lab L 0 x) c := by
          rw [sum_congr rfl fun c _ => sum_comm, sum_comm]
          refine sum_congr rfl fun x _ => ?_
          rw [sum_congr rfl fun c _ => (mul_sum _ _ _).symm, ← sum_mul, mu_sum hp, one_mul]; rfl
      _ = _ := by
        refine sum_bij (fun x _ => lab L 0 x) (fun _ _ => mem_univ _) (fun x hx y hy e =>
          h.lab_inj (show (0 : Fin 3) ≠ 1 by decide) e ((mem_filter.mp hx).2.trans (mem_filter.mp hy).2.symm)) (fun i _ => ?_) fun x _ => rfl
        obtain ⟨x, x1, x2⟩ := h.meet (show (0 : Fin 3) ≠ 1 by decide) i j
        exact ⟨x, mem_filter.mpr ⟨mem_univ _, x2⟩, x1⟩
  have η0 : 0 ≤ η := (abs_nonneg _).trans (hj (F 0 j) (F 0 j))
  rw [e1, ← e2, ← sub_le_iff_le_add', ← sum_sub_distrib]
  calc _ ≤ ∑ c : C, ∑ c' : C, η := sum_le_sum fun c _ => by
        rw [← sum_sub_distrib]
        exact (sum_le_sum fun c' _ => (le_abs_self _).trans (hj c c')).trans (sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ => η0)
    _ = _ := by simp; ring
end

theorem deal (C : Type) [Fintype C] [DecidableEq C] {ε : ℝ} (hε : 0 < ε) {K : ℝ} (hK : 0 ≤ K) (b : ℕ) : ∃ τ0 > (0 : ℝ), ∀ τ > (0 : ℝ), ∃ n0 : ℕ,
    ∀ (I : Type) [Fintype I] [DecidableEq I] (L : I → I → I), IsLatin L → n0 ≤ Fintype.card I →
    ∀ (V Ω : Type) [Fintype V] [DecidableEq V] [Fintype Ω] (p : Ω → ℝ), (∀ a, 0 ≤ p a) → ∑ a, p a = 1 →
    ∀ (X : (V → Ω) → Fin 3 → I → C) (S : Fin 3 → I → Finset V), Loc X S b →
    ∀ (w : (Fin 3 → C) → ℝ), (∀ t, 0 ≤ w t) → (∀ t, w t ≤ K) →
    ∀ hit : Fin 3 → C → Prop, (∀ t, 0 < w t → ∀ d, hit d (t d)) →
    ∀ E : Fin 3 → Finset I, (∀ d, ((E d).card : ℝ) ≤ τ0 * Fintype.card I) →
    (∀ d, ∀ i ∉ E d, ∀ c, hit d c → (∃ ω, X ω d i = c) →
      |∑ c', ∑ c'', w (tr d c c' c'') * eocc L p X d i c' c'' - Fintype.card I| ≤ τ0 * Fintype.card I) →
    ∀ κ : ℝ, (∀ q : C → Prop, ∀ [DecidablePred q], (∀ c, q c ↔ hit 0 c) → ∑ i, ∑ c with q c, mu p X 0 i c ≤ κ * Fintype.card I) →
    ∀ Z : Fin 3 → Finset I, (∀ d, ((Z d).card : ℝ) ≤ τ0 * Fintype.card I) →
      ∃ (ω : V → Ω) (P : Finset (I × I)) (H : Fin 3 → Finset I),
        (P.card : ℝ) ≤ (κ + ε) * Fintype.card I ∧ (∀ d, Z d ⊆ H d) ∧
        (∀ d, ((H d).card : ℝ) ≤ ε * Fintype.card I) ∧
        (∀ d, ∀ i ∈ H d, 3 ≤ (P.filter fun x => lab L d x = i).card) ∧
        (∀ d, ∀ i ∉ H d, ∀ x ∈ P, ∀ y ∈ P, lab L d x = i → lab L d y = i → x = y) ∧
        (∀ d, ∀ i ∉ H d, ∀ x ∈ P, lab L d x = i → 0 < w fun e => X ω e (lab L e x)) ∧
        (∀ d, ∀ i ∉ H d, hit d (X ω d i) → ∃ x ∈ P, lab L d x = i) ∧
        ∃ B : Fin 3 → Finset I, (∀ d, ((B d).card : ℝ) ≤ τ * Fintype.card I) ∧
          ∀ d, ∀ i ∉ B d, ∀ c c', |(occ L (X ω) d i c c' : ℝ) - eocc L p X d i c c'| ≤ τ * Fintype.card I := by
  classical
  obtain ⟨δ, hδ, n1, hP⟩ := place (show 0 < ε / 2 by positivity) K
  set τ0 : ℝ := min (δ / (8 * (K + 1))) (1 / 4) with hτ0
  have t0 : 0 < τ0 := by positivity
  have t1 : τ0 * (8 * (K + 1)) ≤ δ := by rw [← le_div_iff₀ (by positivity)]; exact min_le_left _ _
  have t1' : τ0 ≤ 1 / 4 := min_le_right _ _
  refine ⟨τ0, t0, fun τ hτ => ?_⟩
  set N : ℝ := (Fintype.card C : ℝ) ^ 2 with hN
  have N0 : 0 ≤ N := by positivity
  set τ1 : ℝ := min τ (min (τ0 / (K * N + 1)) (ε / (2 * (N + 1)))) with hτ1
  have s0 : 0 < τ1 := by positivity
  have s1 : τ1 ≤ τ := min_le_left _ _
  have s2 : τ1 * (K * N + 1) ≤ τ0 := by
    rw [← le_div_iff₀ (by positivity)]; exact (min_le_right _ _).trans (min_le_left _ _)
  have s3 : τ1 * (2 * (N + 1)) ≤ ε := by
    rw [← le_div_iff₀ (by positivity)]; exact (min_le_right _ _).trans (min_le_right _ _)
  have s4 : τ1 ≤ τ0 := by nlinarith [mul_nonneg hK N0, mul_nonneg s0.le (mul_nonneg hK N0)]
  obtain ⟨n2, hn2⟩ := exists_nat_ge (15 * N * b ^ 2 / τ1 ^ 2 / τ1 + 1)
  refine ⟨max n1 n2, fun I _ _ L h hn V Ω _ _ _ p p0 hp X S hL w w0 wK hit wh E cE ex κ hκ Z cZ => ?_⟩
  set n := Fintype.card I with hnd
  have nb : 15 * N * b ^ 2 / τ1 ^ 2 / τ1 + 1 ≤ n := hn2.trans (by exact_mod_cast (le_max_right _ _).trans hn)
  have nn : (1 : ℝ) ≤ n := le_trans (by have : 0 ≤ 15 * N * b ^ 2 / τ1 ^ 2 / τ1 := by positivity
                                        linarith) nb
  have n0 : (0 : ℝ) < n := by linarith
  have nb' : 15 * N * b ^ 2 / τ1 ^ 2 ≤ τ1 * n := by
    have : 15 * N * b ^ 2 / τ1 ^ 2 / τ1 ≤ n := by linarith
    rwa [div_le_iff₀ s0, mul_comm (n : ℝ)] at this
  obtain ⟨ω, B, cB, hB⟩ := spread_out h p0 hp hL s0 (by exact_mod_cast n0)
  have cB' : ∀ d, ((B d).card : ℝ) ≤ τ1 * n := fun d => (cB d).trans nb'
  set F := X ω with hF
  let bad : Fin 3 → Finset I := fun d => B d ∪ E d
  have cbad : ∀ d, ((bad d).card : ℝ) ≤ 2 * τ0 * n := fun d => by
    have : ((bad d).card : ℝ) ≤ (B d).card + (E d).card := by exact_mod_cast card_union_le _ _
    have a := cB' d; have a' := cE d
    have := mul_le_mul_of_nonneg_right s4 n0.le
    linarith
  set θ : ℝ := 2 * τ0 with hθ
  let T : I × I → Finset C := fun x => {F 0 (lab L 0 x)}
  let ty : I × I → Fin 3 → C := fun x e => F e (lab L e x)
  let W : I × I → ℝ := fun x => if ∀ e, lab L e x ∉ bad e then w (ty x) / ((1 + θ) * n) else 0
  have den : 0 < (1 + θ) * n := by positivity
  have W0 : ∀ x, 0 ≤ W x := fun x => by simp only [W]; split_ifs; exacts [div_nonneg (w0 _) den.le, le_rfl]
  have Wle : ∀ x, W x ≤ w (ty x) / ((1 + θ) * n) := fun x => by
    simp only [W]; split_ifs; exacts [le_rfl, div_nonneg (w0 _) den.le]
  -- the total weight on a good line
  have good : ∀ d, ∀ i ∉ bad d, hit d (F d i) → |∑ x with lab L d x = i, w (ty x) - n| ≤ θ * n := fun d i hi hh => by
    have b1 : i ∉ B d := fun q => hi (mem_union_left _ q)
    have b2 : i ∉ E d := fun q => hi (mem_union_right _ q)
    have a1 := ex d i b2 _ hh ⟨ω, rfl⟩
    rw [weight_line F w d i]
    have a2 : |∑ c, ∑ c', w (tr d (F d i) c c') * occ L F d i c c' - ∑ c, ∑ c', w (tr d (F d i) c c') * eocc L p X d i c c'| ≤ K * N * (τ1 * n) := by
      rw [← sum_sub_distrib]
      refine (abs_sum_le_sum_abs _ _).trans ?_
      have : ∀ c : C, |∑ c', w (tr d (F d i) c c') * (occ L F d i c c' : ℝ) - ∑ c', w (tr d (F d i) c c') * eocc L p X d i c c'| ≤
          Fintype.card C * (K * (τ1 * n)) := fun c => by
        rw [← sum_sub_distrib]
        refine (abs_sum_le_sum_abs _ _).trans ((sum_le_card_nsmul _ _ (K * (τ1 * n)) fun c' _ => ?_).trans (by rw [card_univ, nsmul_eq_mul]))
        rw [← mul_sub, abs_mul, abs_of_nonneg (w0 _)]
        exact mul_le_mul (wK _) (hB d i b1 c c') (abs_nonneg _) hK
      refine (sum_le_card_nsmul _ _ _ fun c _ => this c).trans (le_of_eq ?_)
      rw [card_univ, nsmul_eq_mul, hN]; ring
    have a3 : K * N * (τ1 * n) ≤ τ0 * n := by
      rw [← mul_assoc]; refine mul_le_mul_of_nonneg_right ?_ n0.le
      linarith
    rw [abs_le] at a1 a2 ⊢
    constructor <;> linarith [a1.1, a1.2, a2.1, a2.2]
  have out : ∀ d i, (i ∈ bad d ∨ ¬ hit d (F d i)) → load L W d i = 0 := fun d i q => sum_eq_zero fun x hx => by
    have xi := (mem_filter.mp hx).2
    simp only [W]; split_ifs with r
    · rcases q with q | q
      · exact absurd q (xi ▸ r d)
      · have : w (ty x) = 0 := by
          by_contra s
          exact q (xi ▸ wh _ (lt_of_le_of_ne (w0 _) (Ne.symm s)) d)
        rw [this, zero_div]
    · rfl
  have up : ∀ d i, load L W d i ≤ if hit d (F d i) then 1 else 0 := fun d i => by
    by_cases q : i ∈ bad d ∨ ¬ hit d (F d i)
    · rw [out d i q]; split_ifs <;> norm_num
    push Not at q
    rw [if_pos q.2]
    have a := (abs_le.mp (good d i q.1 q.2)).2
    calc load L W d i ≤ ∑ x with lab L d x = i, w (ty x) / ((1 + θ) * n) := sum_le_sum fun x _ => Wle x
      _ = (∑ x with lab L d x = i, w (ty x)) / ((1 + θ) * n) := (sum_div _ _ _).symm
      _ ≤ 1 := by rw [div_le_one den]; linarith
  have lo : ∀ d, ∀ i ∉ bad d, hit d (F d i) → 1 - δ ≤ load L W d i := fun d i q hh => by
    have a := (abs_le.mp (good d i q hh)).1
    have b1 : ∑ x with lab L d x = i, w (ty x) ≤ (1 + θ) * n * load L W d i + K * (4 * τ0 * n) := by
      unfold load
      rw [mul_sum]
      have pt : ∀ x ∈ univ.filter fun x => lab L d x = i, w (ty x) ≤ (1 + θ) * n * W x +
          K * ((if lab L (d + 1) x ∈ bad (d + 1) then 1 else 0) + if lab L (d + 2) x ∈ bad (d + 2) then 1 else 0) := fun x hx => by
        have xi := (mem_filter.mp hx).2
        by_cases r : ∀ e, lab L e x ∉ bad e
        · simp only [W]; rw [if_pos r, if_neg (r _), if_neg (r _), mul_div_cancel₀ _ den.ne']; simp
        · have : lab L (d + 1) x ∈ bad (d + 1) ∨ lab L (d + 2) x ∈ bad (d + 2) := by
            by_contra s; push Not at s
            exact r fun e => by rcases three_cov d e with rfl | rfl | rfl; exacts [xi ▸ q, s.1, s.2]
          have e1 : (1 : ℝ) ≤ (if lab L (d + 1) x ∈ bad (d + 1) then 1 else 0) + if lab L (d + 2) x ∈ bad (d + 2) then 1 else 0 := by
            rcases this with s | s <;> rw [if_pos s] <;> split_ifs <;> norm_num
          have := mul_nonneg den.le (W0 x)
          have := mul_le_mul_of_nonneg_left e1 hK
          linarith [wK (ty x)]
      refine (sum_le_sum pt).trans ?_
      rw [sum_add_distrib, ← mul_sum, ← mul_sum, sum_add_distrib]
      have on : ∀ e, e ≠ d → ∑ x with lab L d x = i, (if lab L e x ∈ bad e then (1 : ℝ) else 0) ≤ 2 * τ0 * n := fun e ed => by
        refine le_trans ?_ (cbad e)
        rw [sum_boole, filter_filter]
        exact_mod_cast card_le_card_of_injOn (s := univ.filter fun x => lab L d x = i ∧ lab L e x ∈ bad e) (t := bad e) (lab L e) (fun x hx => (mem_filter.mp (mem_coe.mp hx)).2.2) fun x hx y hy r =>
          h.lab_inj ed r ((mem_filter.mp (mem_coe.mp hx)).2.1.trans (mem_filter.mp (mem_coe.mp hy)).2.1.symm)
      have := on (d + 1) (three_one d); have := on (d + 2) (three_two d)
      have := mul_le_mul_of_nonneg_left (show ∑ x with lab L d x = i, (if lab L (d + 1) x ∈ bad (d + 1) then (1 : ℝ) else 0) +
        ∑ x with lab L d x = i, (if lab L (d + 2) x ∈ bad (d + 2) then (1 : ℝ) else 0) ≤ 4 * τ0 * n by linarith) hK
      linarith
    have b2 : (1 - δ) * ((1 + θ) * n) ≤ load L W d i * ((1 + θ) * n) := by
      have : (1 - δ) * (1 + θ) ≤ 1 - θ - K * (4 * τ0) := by
        have : 0 ≤ K * τ0 := by positivity
        nlinarith
      have := mul_le_mul_of_nonneg_right this n0.le
      linarith
    exact le_of_mul_le_mul_right b2 den
  obtain ⟨P, H, cP, ZH, cH, hv, li, po, hi⟩ := hP I L h ((le_max_left _ _).trans hn) W W0
    (fun x => by
      have : W x * n ≤ w (ty x) / ((1 + θ) * n) * n := mul_le_mul_of_nonneg_right (Wle x) n0.le
      refine this.trans ?_
      have e : w (ty x) / ((1 + θ) * n) * n = w (ty x) / (1 + θ) := by field_simp
      rw [e, div_le_iff₀ (by positivity)]
      have : 0 ≤ K * θ := by positivity
      linarith [wK (ty x)])
    (fun d i => (up d i).trans (by split_ifs <;> norm_num)) (fun d => Z d ∪ bad d) (fun d => by
      have a : ((Z d ∪ bad d).card : ℝ) ≤ (Z d).card + (bad d).card := by exact_mod_cast card_union_le _ _
      have a1 := cZ d; have a2 := cbad d
      have : 3 * τ0 ≤ δ := by nlinarith [mul_nonneg hK t0.le]
      have := mul_le_mul_of_nonneg_right this n0.le
      linarith)
  refine ⟨ω, P, H, ?_, fun d => subset_union_left.trans (ZH d), fun d => (cH d).trans (mul_le_mul_of_nonneg_right (by linarith) n0.le), hv, li,
    fun d i hh x hx e => ?_, fun d i hh q => hi d i hh (lo d i (fun r => hh (ZH d (mem_union_right _ r))) q), B, fun d => (cB' d).trans (mul_le_mul_of_nonneg_right s1 n0.le),
    fun d i hh c c' => (hB d i hh c c').trans (mul_le_mul_of_nonneg_right s1 n0.le)⟩
  · have a : ∃ j, j ∉ B 1 := by
      by_contra q; push Not at q
      have : (n : ℝ) ≤ (B 1).card := by exact_mod_cast card_le_card fun j _ => q j
      have := cB' 1
      nlinarith
    obtain ⟨j, hj⟩ := a
    have a1 := rows_hit h hp (fun c => hit 0 c) F j (hB 1 j hj)
    have a2 := hκ (fun c => hit 0 c) fun c => Iff.rfl
    have a3 : ∑ x, W x ≤ (univ.filter fun i => hit 0 (F 0 i)).card := by
      rw [← sum_load (L := L) W 0, ← sum_boole]
      exact sum_le_sum fun i _ => up 0 i
    have a4 : N * (τ1 * n) ≤ ε / 2 * n := by
      rw [← mul_assoc]; refine mul_le_mul_of_nonneg_right ?_ n0.le
      linarith
    linarith
  · have := po d i hh x hx e
    simp only [W] at this
    split_ifs at this
    · by_contra q
      have : w (ty x) = 0 := le_antisymm (not_lt.mp q) (w0 _)
      simp [this] at *
    · exact absurd this (lt_irrefl _)

end MetricDimension

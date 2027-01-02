import MetricDimension.Large

/-! Groups with a large cyclic quotient: weights for the rounds, by averaging shifted matchings. -/

open Finset

set_option linter.unusedSectionVars false

namespace MetricDimension

lemma cyc_sum' {A : Type} [AddCommGroup A] {f : Fin 3 → A} (h : f 0 + f 1 + f 2 = 0) (d : Fin 3) : f d + f (d + 1) + f (d + 2) = 0 := by
  rw [← h]; fin_cases d
  · rfl
  · show f 1 + f 2 + f 0 = _; abel
  · show f 2 + f 0 + f 1 = _; abel

end MetricDimension

namespace MetricDimension.Thirds

lemma step_nat {n u : ℕ} (hn : 2 ≤ n) (h : cf n u ≠ cf n (u + 1)) : u = 0 ∨ u = n / 3 ∨ u = 2 * (n / 3) + n % 3 / 2 := by
  by_contra q; push Not at q
  obtain ⟨a, b, c⟩ := q
  refine h ?_
  unfold cf
  split_ifs <;> first | rfl | (exfalso; omega)

variable (n : ℕ) [NeZero n]

/-- The places where the colour changes. -/
def steps : Finset (ZMod n) := univ.filter fun v => cf n v.val ≠ cf n (v + 1).val

lemma card_steps (hn : 2 ≤ n) : (steps n).card ≤ 4 := by
  have h : ∀ v ∈ steps n, v.val ∈ ({0, n / 3, 2 * (n / 3) + n % 3 / 2, n - 1} : Finset ℕ) := fun v hv => by
    have hv := (mem_filter.mp hv).2
    have hl := ZMod.val_lt v
    by_cases e : v.val = n - 1
    · simp [e]
    have e1 : (v + 1).val = v.val + 1 := by
      have o : (1 : ZMod n).val = 1 := by rw [ZMod.val_one_eq_one_mod, Nat.mod_eq_of_lt (by omega)]
      rw [ZMod.val_add_of_lt (by rw [o]; omega), o]
    rw [e1] at hv
    have := step_nat hn hv
    simp only [mem_insert, mem_singleton]
    rcases this with a | a | a <;> simp [a]
  have := card_le_card_of_injOn (fun v : ZMod n => v.val) h (ZMod.val_injective n).injOn
  exact this.trans card_le_four

lemma cross (r : ZMod n) (k : ℕ) (h : cf n r.val ≠ cf n (r + k).val) : ∃ j < k, r + (j : ℕ) ∈ steps n := by
  induction k with
  | zero => simp at h
  | succ k ih =>
    by_cases q : cf n r.val = cf n (r + k).val
    · refine ⟨k, by omega, mem_filter.mpr ⟨mem_univ _, ?_⟩⟩
      rw [← q, add_assoc]
      have : ((k + 1 : ℕ) : ZMod n) = k + 1 := by push_cast; rfl
      rw [← this]; exact h
    · obtain ⟨j, hj, e⟩ := ih q
      exact ⟨j, by omega, e⟩

lemma cross_int (r : ZMod n) (k : ℤ) {s : ℤ} (h1 : -s ≤ k) (h2 : k ≤ s) (h : cf n r.val ≠ cf n (r + k).val) :
    ∃ j ∈ Finset.Icc (-s) s, r + (j : ℤ) ∈ steps n := by
  rcases Int.le_total 0 k with a | a
  · obtain ⟨m, rfl⟩ := Int.eq_ofNat_of_zero_le a
    obtain ⟨j, hj, e⟩ := cross n r m (by simpa using h)
    exact ⟨j, mem_Icc.mpr ⟨by omega, by omega⟩, by simpa using e⟩
  · obtain ⟨m, hm⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ -k by omega)
    have hk : k = -(m : ℤ) := by omega
    obtain ⟨j, hj, e⟩ := cross n (r + k) m (by
      rw [hk]; push_cast; rw [neg_add_cancel_right]
      rw [hk] at h; push_cast at h; exact h.symm)
    refine ⟨k + j, mem_Icc.mpr ⟨by omega, by omega⟩, ?_⟩
    push_cast; rw [← add_assoc]; exact e

/-- The shifts. -/
def sh (σ : ℕ × ℕ) : Fin 3 → ℤ := ![σ.1, σ.2, -σ.1 - σ.2]

lemma sh_range {s : ℕ} {σ : ℕ × ℕ} (h : σ ∈ range s ×ˢ range s) (d : Fin 3) : -(2 * s : ℤ) ≤ sh σ d ∧ sh σ d ≤ (2 * s : ℤ) := by
  obtain ⟨a, b⟩ := mem_product.mp h
  have a := mem_range.mp a
  have b := mem_range.mp b
  fin_cases d <;> simp [sh] <;> omega

lemma sh_sum (σ : ℕ × ℕ) : ((sh σ 0 : ℤ) : ZMod n) + (sh σ 1 : ℤ) + (sh σ 2 : ℤ) = 0 := by
  simp [sh]

/-- **Weights.** Averages of shifted matchings: small weights, each line has weight at most one, and lines outside
the pattern have weight one except for few. -/
theorem weights (hn : 30 ≤ n) (h3 : n % 3 ≠ 0) (W : Fin 3 → Fin 4) (hW : ∀ d, W d ≠ 3) {s : ℕ} (s0 : 0 < s) (sn : s ≤ n) :
    ∃ w : (Fin 3 → ZMod n) → ℝ, (∀ t, 0 ≤ w t) ∧ (∀ t, w t * s ≤ 1) ∧ (∀ d r, cload w d r ≤ 1) ∧
      ∑ r, cload w 0 r ≤ 2 / 3 * n + 1 ∧
      ∀ d, ((univ.filter fun r => cf n r.val ≠ W d ∧ cload w d r < 1).card : ℝ) ≤ 15 * (4 * s + 1) := by
  classical
  obtain ⟨M, cM, iM, mM⟩ := matching n hn W hW
  have k0 : (kap n : ZMod n) = 0 := by simp [kap, h3]
  let F : ℕ × ℕ → (Fin 3 → ZMod n) → Prop := fun σ t => ∃ y ∈ M, ∀ d, co n d y = t d + (sh σ d : ℤ)
  let Sg := range s ×ˢ range s
  have cS : (Sg.card : ℝ) = (s : ℝ) * s := by simp [Sg]
  have sp : (0 : ℝ) < s := by exact_mod_cast s0
  let w : (Fin 3 → ZMod n) → ℝ := fun t => ((Sg.filter fun σ => F σ t).card : ℝ) / (s * s)
  have cnt : ∀ σ d r, (univ.filter fun a => F σ (tri d r a)).card = if ∃ y ∈ M, co n d y = r + (sh σ d : ℤ) then 1 else 0 := fun σ d r => by
    have t0 : ∀ a, tri d r a d = r := fun a => by simp [tri]
    have t1 : ∀ a, tri d r a (d + 1) = a := fun a => by simp [tri, three_one d]
    have le : (univ.filter fun a => F σ (tri d r a)).card ≤ 1 := card_le_one.mpr fun a ha b hb => by
      obtain ⟨y, y1, y2⟩ := (mem_filter.mp ha).2
      obtain ⟨z, z1, z2⟩ := (mem_filter.mp hb).2
      have := iM d y y1 z z1 (by rw [y2, z2, t0, t0])
      subst this
      have := (y2 (d + 1)).symm.trans (z2 (d + 1))
      rw [t1, t1] at this; exact add_right_cancel this
    split_ifs with q
    · obtain ⟨y, y1, y2⟩ := q
      refine le_antisymm le (card_pos.mpr ⟨co n (d + 1) y - (sh σ (d + 1) : ℤ), mem_filter.mpr ⟨mem_univ _, y, y1, fun e => ?_⟩⟩)
      have sy := cyc_sum' (f := fun e => co n e y) (by show co n 0 y + co n 1 y + co n 2 y = 0; rw [co_sum, k0]) d
      have ss := cyc_sum' (f := fun e => ((sh σ e : ℤ) : ZMod n)) (sh_sum n σ) d
      rcases three_cov d e with rfl | rfl | rfl
      · rw [t0]; exact y2
      · rw [t1]; ring
      · have ne : d + 2 ≠ d + 1 := by clear * -; revert d; decide
        simp only [tri, if_neg (three_two d), if_neg ne]
        linear_combination sy - ss - y2
    · refine card_eq_zero.mpr (filter_eq_empty_iff.mpr fun a _ ⟨y, y1, y2⟩ => q ⟨y, y1, by rw [y2, t0]⟩)
  have cl : ∀ d r, cload w d r = ((Sg.filter fun σ => ∃ y ∈ M, co n d y = r + (sh σ d : ℤ)).card : ℝ) / (s * s) := fun d r => by
    unfold cload
    simp only [w]
    rw [← sum_div]
    congr 1
    rw [← Nat.cast_sum]
    congr 1
    simp only [card_filter]
    rw [sum_comm]
    refine sum_congr rfl fun σ _ => ?_
    rw [← card_filter]; exact cnt σ d r
  have le1 : ∀ d r, cload w d r ≤ 1 := fun d r => by
    rw [cl, div_le_one (by positivity), ← cS]; exact_mod_cast card_filter_le _ _
  refine ⟨w, fun t => by positivity, fun t => ?_, le1, ?_, fun d => ?_⟩
  · have : (Sg.filter fun σ => F σ t).card ≤ s := by
      have := card_le_card_of_injOn (s := Sg.filter fun σ => F σ t) (t := range s) Prod.fst
        (fun σ hσ => (mem_product.mp (mem_filter.mp (mem_coe.mp hσ)).1).1) (fun σ hσ τ hτ e => by
          obtain ⟨σ1, y, y1, y2⟩ := mem_filter.mp (mem_coe.mp hσ)
          obtain ⟨τ1, z, z1, z2⟩ := mem_filter.mp (mem_coe.mp hτ)
          have e0 : sh σ 0 = sh τ 0 := by show (σ.1 : ℤ) = τ.1; exact_mod_cast e
          have := iM 0 y y1 z z1 (by rw [y2, z2, e0])
          subst this
          have a := add_left_cancel ((y2 1).symm.trans (z2 1))
          have b1 := mem_range.mp (mem_product.mp σ1).2
          have b2 := mem_range.mp (mem_product.mp τ1).2
          have a : ((σ.2 : ℤ) : ZMod n) = ((τ.2 : ℤ) : ZMod n) := a
          have := cast_inj n a (by omega) (by omega)
          exact Prod.ext e (by exact_mod_cast this))
      rwa [card_range] at this
    have : ((Sg.filter fun σ => F σ t).card : ℝ) ≤ s := by exact_mod_cast this
    simp only [w]
    rw [div_mul_eq_mul_div, div_le_one (by positivity)]
    exact mul_le_mul_of_nonneg_right this sp.le
  · have a : ∑ r, cload w 0 r = (∑ σ ∈ Sg, ((univ.filter fun r => ∃ y ∈ M, co n 0 y = r + (sh σ 0 : ℤ)).card : ℝ)) / (s * s) := by
      rw [sum_congr rfl fun r _ => cl 0 r, ← sum_div]
      congr 1
      simp only [card_filter]; push_cast; exact sum_comm
    have b : ∀ σ, (univ.filter fun r => ∃ y ∈ M, co n 0 y = r + (sh σ 0 : ℤ)).card ≤ M.card := fun σ => by
      refine (card_le_card fun r hr => ?_).trans (card_image_le (s := M) (f := fun y => co n 0 y - (sh σ 0 : ℤ)))
      obtain ⟨y, y1, y2⟩ := (mem_filter.mp hr).2
      exact mem_image.mpr ⟨y, y1, by rw [y2]; ring⟩
    have c : (M.card : ℝ) ≤ 2 / 3 * n + 1 := by
      have : (3 * M.card : ℝ) ≤ 2 * n + 3 := by exact_mod_cast (by omega : 3 * M.card ≤ 2 * n + 3)
      linarith
    rw [a, div_le_iff₀ (by positivity)]
    calc _ ≤ ∑ σ ∈ Sg, (M.card : ℝ) := sum_le_sum fun σ _ => by exact_mod_cast b σ
      _ = (s * s) * M.card := by rw [sum_const, nsmul_eq_mul, cS]
      _ ≤ _ := by rw [mul_comm]; exact mul_le_mul_of_nonneg_right c (by positivity)
  · let E := steps n ∪ miss n W M d
    let J := Finset.Icc (-(2 * s : ℤ)) (2 * s)
    have sub : (univ.filter fun r => cf n r.val ≠ W d ∧ cload w d r < 1) ⊆ J.biUnion fun j : ℤ => E.image fun v : ZMod n => v - (j : ZMod n) := fun r hr => by
      obtain ⟨-, r1, r2⟩ := mem_filter.mp hr
      have : ∃ σ ∈ Sg, ¬ ∃ y ∈ M, co n d y = r + (sh σ d : ℤ) := by
        by_contra q; push Not at q
        rw [cl, filter_true_of_mem fun σ hσ => q σ hσ, cS, div_self (by positivity)] at r2
        exact lt_irrefl _ r2
      obtain ⟨σ, hσ, no⟩ := this
      obtain ⟨a, b⟩ := sh_range hσ d
      have put : ∀ j ∈ J, r + (j : ℤ) ∈ E → r ∈ J.biUnion fun j : ℤ => E.image fun v : ZMod n => v - (j : ZMod n) := fun j hj h =>
        mem_biUnion.mpr ⟨j, hj, mem_image.mpr ⟨_, h, by ring⟩⟩
      by_cases q : cf n (r + (sh σ d : ℤ)).val = W d
      · obtain ⟨j, hj, e⟩ := cross_int n r (sh σ d) a b (by rw [q]; exact r1)
        exact put j hj (mem_union_left _ e)
      · refine put _ (mem_Icc.mpr ⟨a, b⟩) (mem_union_right _ (mem_filter.mpr ⟨mem_univ _, q, fun y hy e => no ⟨y, hy, e⟩⟩))
    have cE : E.card ≤ 15 := (card_union_le _ _).trans (add_le_add (card_steps n (by omega)) (mM d))
    have cJ : J.card = 4 * s + 1 := by simp only [J, Int.card_Icc]; omega
    have : (univ.filter fun r => cf n r.val ≠ W d ∧ cload w d r < 1).card ≤ (4 * s + 1) * 15 := by
      refine (card_le_card sub).trans (card_biUnion_le.trans ((sum_le_sum fun j _ => card_image_le.trans cE).trans ?_))
      rw [sum_const, smul_eq_mul, cJ]
    have : ((univ.filter fun r => cf n r.val ≠ W d ∧ cload w d r < 1).card : ℝ) ≤ (4 * s + 1) * 15 := by exact_mod_cast this
    linarith

end MetricDimension.Thirds

namespace MetricDimension

/-- **Groups with a large cyclic quotient**, of order not divisible by three. -/
theorem large_cyclic {ε : ℝ} (hε : 0 < ε) : ∃ N : ℕ, ∀ (G : Type) [AddCommGroup G] [Fintype G] [DecidableEq G]
    (n : ℕ) [NeZero n], N ≤ n → n % 3 ≠ 0 → ∀ π : G →+ ZMod n, Function.Surjective π →
      ⌊(2 / 3 + ε) * (Fintype.card G : ℝ)⌋₊ ∈ probeNumbers (latinGraph (table G)) := by
  set e := min (ε / 2) 1 with he
  have e0 : 0 < e := by positivity
  set η := e / (200 * 200) with hη
  have η0 : 0 < η := by positivity
  obtain ⟨n1, h1⟩ := last_abelian hε
  obtain ⟨n2, h2⟩ := round_wide e0 (2 / η)
  obtain ⟨n3, h3⟩ := exists_nat_ge (1 / η)
  refine ⟨max (max n1 n2) (max n3 30), fun G _ _ _ n _ hn r3 π hπ => ?_⟩
  have cG : n ≤ Fintype.card G := by have := Fintype.card_le_of_surjective π hπ; rwa [ZMod.card] at this
  have n30 : 30 ≤ n := (le_max_right _ _).trans ((le_max_right _ _).trans hn)
  have n3' : 1 / η ≤ n := h3.trans (by exact_mod_cast (le_max_left _ _).trans ((le_max_right _ _).trans hn))
  have nη : 1 ≤ η * n := by rw [div_le_iff₀ η0] at n3'; linarith
  have npos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have sumk : ∀ t : Fin 3 → ZMod n, t 0 + t 1 + t 2 = 0 → okType fun d => Thirds.cf n (t d).val := fun t ht => by
    obtain ⟨x, hx⟩ := Thirds.cell' n t (by rw [ht]; simp [Thirds.kap, r3])
    have := Thirds.ok_col n (by omega) x
    have q : (fun d => Thirds.col n d (lab (Seven.add n) d x)) = fun d => Thirds.cf n (t d).val := by
      funext d; rw [← hx d]; rfl
    rwa [q] at this
  refine colour_rounds table_latin (fun d i => Thirds.cf n (clas π d i).val) (fun x => sumk _ (by
      have e : clas π 1 (lab (table G) 1 x) + clas π 2 (lab (table G) 2 x) = -clas π 0 (lab (table G) 0 x) := clas_sum π x 0
      rw [add_assoc, e, add_neg_cancel])) (fun W hW => ?_) (win_six fun K cK => ?_)
  · set s := ⌊η * n⌋₊ with hs
    have s1 : (s : ℝ) ≤ η * n := Nat.floor_le (by positivity)
    have s0 : 0 < s := Nat.floor_pos.mpr nη
    have s2 : η * n < s + 1 := Nat.lt_floor_add_one _
    have sp : (1 : ℝ) ≤ s := by exact_mod_cast s0
    have e1 : η * 40000 = e := by rw [hη]; ring
    have e2 : e ≤ 1 := min_le_right _ _
    have e3 : e ≤ ε / 2 := min_le_left _ _
    have e4 : e * n = η * n * 40000 := by rw [← e1]; ring
    obtain ⟨w, w0, w1, w2, w3, w4⟩ := Thirds.weights n n30 r3 W hW s0 (by
      have : (s : ℝ) ≤ n := by nlinarith
      exact_mod_cast this)
    have r := h2 G (ZMod n) (((le_max_right _ _).trans (le_max_left _ _)).trans (hn.trans cG)) π hπ w w0 (fun t _ => by
        rw [ZMod.card, le_div_iff₀ η0]
        have a := w1 t
        have b := w0 t
        nlinarith) w2 (by rw [ZMod.card]; nlinarith) (fun d => univ.filter fun r => Thirds.cf n r.val ≠ W d ∧ cload w d r < 1) (fun d => by
        rw [ZMod.card]; refine (w4 d).trans ?_; nlinarith)
    have cap : ⌊(2 / 3 + 2 * e) * (Fintype.card G : ℝ)⌋₊ ≤ ⌊(2 / 3 + ε) * (Fintype.card G : ℝ)⌋₊ :=
      Nat.floor_le_floor (mul_le_mul_of_nonneg_right (by linarith) (Nat.cast_nonneg _))
    have r := r.map (fun _ r => Thirds.cf n r.val) (fun d => {W d}) {t | okType t} (fun d r ⟨r1, r2⟩ => by
      by_contra q
      exact r2 (mem_filter.mpr ⟨mem_univ _, q, r1⟩)) fun t ht => sumk t ht.1
    intro N cN
    obtain ⟨P, H, a1, a2⟩ := r N cN
    exact ⟨P, H, a1.trans cap, a2⟩
  · obtain ⟨P, cP, hP⟩ := h1 G (((le_max_left _ _).trans (le_max_left _ _)).trans (hn.trans cG)) K cK
    exact ⟨P, Nat.le_floor cP, hP⟩

end MetricDimension

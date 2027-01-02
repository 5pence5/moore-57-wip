import MetricDimension.Cover

/-! Small sets of lines such that every line has three cells whose two other lines are in these sets.
The sets are found by a count over all colourings of the lines with `k` colours. -/

open Finset Filter

namespace MetricDimension

variable {I : Type} [Fintype I] [DecidableEq I]

/-- Two colourings, read along a permutation, are one colouring with pairs of colours. -/
lemma pair_sum (k : ℕ) [NeZero k] (σ : Equiv.Perm I) :
    ∑ g : I → Fin k, ∑ h : I → Fin k, ∏ y, (if g y = 0 ∧ h (σ y) = 0 then (1 / 2 : ℝ) else 1) =
      ((k : ℝ) ^ 2 - 1 / 2) ^ Fintype.card I := by
  have h1 : ∀ g : I → Fin k, ∑ h : I → Fin k, ∏ y, (if g y = 0 ∧ h (σ y) = 0 then (1 / 2 : ℝ) else 1) =
      ∑ h : I → Fin k, ∏ y, (if g y = 0 ∧ h y = 0 then (1 / 2 : ℝ) else 1) := fun g =>
    Fintype.sum_equiv (σ.symm.arrowCongr (Equiv.refl _)) _ _ fun h => by simp [Equiv.arrowCongr]
  have h2 : ∑ a : Fin k × Fin k, (if a.1 = 0 ∧ a.2 = 0 then (1 / 2 : ℝ) else 1) = (k : ℝ) ^ 2 - 1 / 2 := by
    have : ∀ a : Fin k × Fin k, (if a.1 = 0 ∧ a.2 = 0 then (1 / 2 : ℝ) else 1) =
        1 - if a = (0, 0) then 1 / 2 else 0 := fun a => by
      simp only [Prod.ext_iff]; split_ifs <;> norm_num
    rw [sum_congr rfl fun a _ => this a, sum_sub_distrib, sum_ite_eq' univ]
    simp [sq]
  rw [sum_congr rfl fun g _ => h1 g, ← h2, ← card_univ, ← prod_const, prod_univ_sum, Fintype.piFinset_univ,
    ← Fintype.sum_prod_type']
  exact Fintype.sum_equiv (Equiv.arrowProdEquivProdArrow I (fun _ => Fin k) fun _ => Fin k).symm _ _ fun _ => rfl

/-- The number of colourings times the average size of a colour class. -/
lemma zero_sum (k : ℕ) [NeZero k] : ∑ g : I → Fin k, ((univ.filter fun i => g i = 0).card : ℝ) * k =
    Fintype.card I * (k : ℝ) ^ Fintype.card I := by
  have h1 : ∀ i : I, (univ.filter fun g : I → Fin k => g i = 0).card * k = k ^ Fintype.card I := fun i => by
    have h2 : ∀ c : Fin k, (univ.filter fun g : I → Fin k => g i = c).card =
        (univ.filter fun g : I → Fin k => g i = 0).card := fun c =>
      card_equiv ((Equiv.refl I).arrowCongr (Equiv.swap c 0)) fun g => by
        simp [Equiv.arrowCongr, Equiv.swap_apply_eq_iff]
    have h3 := card_eq_sum_card_fiberwise (s := (univ : Finset (I → Fin k))) (t := univ) (f := fun g => g i)
      fun _ _ => mem_coe.mpr (mem_univ _)
    rw [sum_congr rfl fun c _ => h2 c, sum_const, card_univ, card_univ, Fintype.card_fun, Fintype.card_fin] at h3
    rw [h3, smul_eq_mul, mul_comm]
  rw [← sum_mul]
  have h4 : ∑ g : I → Fin k, ((univ.filter fun i => g i = 0).card : ℝ) =
      ∑ i : I, ((univ.filter fun g : I → Fin k => g i = 0).card : ℝ) := by
    simp only [card_filter]; push_cast; exact sum_comm
  rw [h4, sum_mul, sum_congr rfl fun i _ => (show ((univ.filter fun g : I → Fin k => g i = 0).card : ℝ) * k =
    (k : ℝ) ^ Fintype.card I by exact_mod_cast h1 i)]
  simp

lemma three_sum {A : Type} [Fintype A] (φ : A → A → A → ℝ) :
    ∑ F : Fin 3 → A, φ (F 0) (F 1) (F 2) = ∑ a, ∑ b, ∑ c, φ a b c := by
  have : ∑ F : Fin 3 → A, φ (F 0) (F 1) (F 2) = ∑ q : A × A × A, φ q.1 q.2.1 q.2.2 :=
    Fintype.sum_equiv ⟨fun F => (F 0, F 1, F 2), fun q => ![q.1, q.2.1, q.2.2],
      fun F => by funext d; fin_cases d <;> rfl, fun _ => rfl⟩ _ _ fun _ => rfl
  rw [this, Fintype.sum_prod_type]
  exact sum_congr rfl fun a _ => Fintype.sum_prod_type _

/-- **Reserve.** For large `n` there are sets `R d` of at most `4 n / k` lines such that each line has
at least three cells with both other lines in these sets. -/
theorem reserve (k : ℕ) (k1 : 1 ≤ k) : ∃ n0 : ℕ, ∀ (I : Type) [Fintype I] [DecidableEq I] (L : I → I → I),
    IsLatin L → n0 ≤ Fintype.card I → ∃ R : Fin 3 → Finset I,
      (∀ d, ((R d).card : ℝ) ≤ 4 * Fintype.card I / k) ∧
      ∀ d i, 3 ≤ (univ.filter fun x => lab L d x = i ∧ ∀ e, e ≠ d → lab L e x ∈ R e).card := by
  haveI : NeZero k := ⟨by omega⟩
  have k0 : (1 : ℝ) ≤ k := by exact_mod_cast k1
  set r : ℝ := 1 - 1 / (2 * k ^ 2) with hr
  have hk2 : 1 / (2 * (k : ℝ) ^ 2) ≤ 1 / 2 := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith
  have r0 : 0 ≤ r := by linarith
  have r1 : r < 1 := by have : 0 < 1 / (2 * (k : ℝ) ^ 2) := by positivity
                        linarith
  have lim := (tendsto_self_mul_const_pow_of_lt_one r0 r1).eventually (gt_mem_nhds (show (0 : ℝ) < 1 / 48 by norm_num))
  obtain ⟨n0, hn0⟩ := eventually_atTop.mp (lim.and (eventually_ge_atTop 1))
  refine ⟨n0, fun I _ _ L h hn => ?_⟩
  obtain ⟨small, n1⟩ := hn0 _ hn
  set n := Fintype.card I with hnd
  have n1' : (0 : ℝ) < n := by exact_mod_cast n1
  -- cells of a line, along the next direction
  let cnt : (Fin 3 → I → Fin k) → Fin 3 → I → ℕ := fun F d i =>
    (univ.filter fun x => lab L d x = i ∧ ∀ e, e ≠ d → F e (lab L e x) = 0).card
  let Φ : (Fin 3 → I → Fin k) → ℝ := fun F =>
    ∑ d, ((univ.filter fun i => F d i = 0).card : ℝ) * k / (4 * n) + ∑ d, ∑ i, 4 * (1 / 2 : ℝ) ^ cnt F d i
  have e1 : ∀ d, ∑ F : Fin 3 → I → Fin k, ((univ.filter fun i => F d i = 0).card : ℝ) * k / (4 * n) =
      (k : ℝ) ^ n * (k : ℝ) ^ n * (k : ℝ) ^ n / 4 := fun d => by
    have z := zero_sum (I := I) k
    have cA : ((univ : Finset (I → Fin k)).card : ℝ) = (k : ℝ) ^ n := by simp [hnd]
    have q : ∀ x : ℝ, x = n * (k : ℝ) ^ n → x / (4 * n) = (k : ℝ) ^ n / 4 := fun x hx => by rw [hx]; field_simp
    have z' : ∑ g : I → Fin k, ((univ.filter fun i => g i = 0).card : ℝ) * k / (4 * n) = (k : ℝ) ^ n / 4 := by
      rw [← sum_div]; exact q _ z
    fin_cases d
    · show ∑ F : Fin 3 → I → Fin k, ((univ.filter fun i => F 0 i = 0).card : ℝ) * k / (4 * n) = _
      rw [three_sum (A := I → Fin k) fun a _ _ => ((univ.filter fun i => a i = 0).card : ℝ) * k / (4 * n)]
      simp only [sum_const, nsmul_eq_mul, cA, ← mul_sum, z']; ring
    · show ∑ F : Fin 3 → I → Fin k, ((univ.filter fun i => F 1 i = 0).card : ℝ) * k / (4 * n) = _
      rw [three_sum (A := I → Fin k) fun _ a _ => ((univ.filter fun i => a i = 0).card : ℝ) * k / (4 * n)]
      simp only [sum_const, nsmul_eq_mul, cA, ← mul_sum, z']; ring
    · show ∑ F : Fin 3 → I → Fin k, ((univ.filter fun i => F 2 i = 0).card : ℝ) * k / (4 * n) = _
      rw [three_sum (A := I → Fin k) fun _ _ a => ((univ.filter fun i => a i = 0).card : ℝ) * k / (4 * n)]
      simp only [sum_const, nsmul_eq_mul, cA, z']; ring
  -- the count on one line
  have perm : ∀ (d e f : Fin 3), d ≠ e → d ≠ f → e ≠ f → (∀ c, c ≠ d → c = e ∨ c = f) → ∀ i,
      ∃ σ : Equiv.Perm I, ∀ F : Fin 3 → I → Fin k, (1 / 2 : ℝ) ^ cnt F d i =
        ∏ y, (if F e y = 0 ∧ F f (σ y) = 0 then (1 / 2 : ℝ) else 1) := by
    intro d e f de df ef cov i
    choose x x1 x2 using fun y => h.meet de i y
    have inj : Function.Injective fun y => lab L f (x y) := fun y z q => by
      have := h.lab_inj df ((x1 y).trans (x1 z).symm) q
      rw [← x2 y, ← x2 z, this]
    refine ⟨Equiv.ofBijective _ (Finite.injective_iff_bijective.mp inj), fun F => ?_⟩
    rw [prod_ite, prod_const_one, mul_one, prod_const]
    congr 1
    symm
    refine card_bij (fun y _ => x y) (fun y hy => ?_) (fun y _ z _ q => by rw [← x2 y, ← x2 z, q]) fun z hz => ?_
    · simp only [mem_filter, mem_univ, true_and, Equiv.ofBijective_apply] at hy ⊢
      refine ⟨x1 y, fun c hc => ?_⟩
      rcases cov c hc with rfl | rfl
      · rw [x2]; exact hy.1
      · exact hy.2
    · simp only [mem_filter, mem_univ, true_and] at hz
      have q : x (lab L e z) = z := h.lab_inj de ((x1 _).trans hz.1.symm) (x2 _)
      exact ⟨lab L e z, by simp [q, hz.2 e de.symm, hz.2 f df.symm], q⟩
  have pw : ((k : ℝ) ^ 2 - 1 / 2) ^ n = (k : ℝ) ^ n * (k : ℝ) ^ n * r ^ n := by
    rw [← mul_pow, ← mul_pow]; congr 1; rw [hr]; field_simp
  have e2 : ∀ d i, ∑ F : Fin 3 → I → Fin k, 4 * (1 / 2 : ℝ) ^ cnt F d i =
      4 * ((k : ℝ) ^ n * (k : ℝ) ^ n * (k : ℝ) ^ n * r ^ n) := fun d i => by
    have cA : ((univ : Finset (I → Fin k)).card : ℝ) = (k : ℝ) ^ n := by simp [hnd]
    rw [← mul_sum]
    congr 1
    fin_cases d
    · obtain ⟨σ, hσ⟩ := perm 0 1 2 (by decide) (by decide) (by decide) (by decide) i
      refine (sum_congr rfl fun F _ => hσ F).trans ?_
      rw [three_sum (A := I → Fin k) fun _ a b => ∏ y, (if a y = 0 ∧ b (σ y) = 0 then (1 / 2 : ℝ) else 1)]
      simp only [pair_sum, sum_const, nsmul_eq_mul, cA, ← hnd, pw]; ring
    · obtain ⟨σ, hσ⟩ := perm 1 0 2 (by decide) (by decide) (by decide) (by decide) i
      refine (sum_congr rfl fun F _ => hσ F).trans ?_
      rw [three_sum (A := I → Fin k) fun a _ b => ∏ y, (if a y = 0 ∧ b (σ y) = 0 then (1 / 2 : ℝ) else 1)]
      simp only [sum_const, nsmul_eq_mul, cA, ← mul_sum, pair_sum, ← hnd, pw]; ring
    · obtain ⟨σ, hσ⟩ := perm 2 0 1 (by decide) (by decide) (by decide) (by decide) i
      refine (sum_congr rfl fun F _ => hσ F).trans ?_
      rw [three_sum (A := I → Fin k) fun a b _ => ∏ y, (if a y = 0 ∧ b (σ y) = 0 then (1 / 2 : ℝ) else 1)]
      simp only [sum_const, nsmul_eq_mul, cA, ← mul_sum, pair_sum, ← hnd, pw]; ring
  have tot : ∑ F, Φ F < ∑ _F : Fin 3 → I → Fin k, (1 : ℝ) := by
    have c1 : ∑ _F : Fin 3 → I → Fin k, (1 : ℝ) = (k : ℝ) ^ n * (k : ℝ) ^ n * (k : ℝ) ^ n := by
      rw [sum_const, card_univ, Fintype.card_fun, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin, ← hnd]
      push_cast; simp; ring
    have kn : (0 : ℝ) < (k : ℝ) ^ n * (k : ℝ) ^ n * (k : ℝ) ^ n := by positivity
    rw [c1, sum_add_distrib, sum_comm, sum_congr rfl fun d _ => e1 d, sum_comm,
      sum_congr rfl fun d _ => (sum_comm.trans (sum_congr rfl fun i _ => e2 d i))]
    simp only [sum_const, nsmul_eq_mul, card_univ, Fintype.card_fin, ← hnd]
    push_cast
    nlinarith
  obtain ⟨F, -, hF⟩ := exists_lt_of_sum_lt tot
  have p1 : ∀ d, 0 ≤ ((univ.filter fun i => F d i = 0).card : ℝ) * k / (4 * n) := fun d => by positivity
  have p2 : ∀ d, 0 ≤ ∑ i, 4 * (1 / 2 : ℝ) ^ cnt F d i := fun d => sum_nonneg fun i _ => by positivity
  refine ⟨fun d => univ.filter fun i => F d i = 0, fun d => ?_, fun d i => ?_⟩
  · have a := single_le_sum (fun d _ => p1 d) (mem_univ d)
    have b := sum_nonneg fun d (_ : d ∈ univ) => p2 d
    have c : ((univ.filter fun i => F d i = 0).card : ℝ) * k / (4 * n) ≤ 1 := by simp only [Φ] at hF; linarith
    rw [div_le_one (by positivity)] at c
    rw [le_div_iff₀ (by linarith)]; exact c
  · have a := single_le_sum (fun d _ => p2 d) (mem_univ d)
    have a' := single_le_sum (f := fun i => 4 * (1 / 2 : ℝ) ^ cnt F d i) (fun i _ => by positivity) (mem_univ i)
    have b := sum_nonneg fun d (_ : d ∈ univ) => p1 d
    have c : 4 * (1 / 2 : ℝ) ^ cnt F d i < 1 := by simp only [Φ] at hF a'; linarith
    have e : cnt F d i = (univ.filter fun x => lab L d x = i ∧
        ∀ e, e ≠ d → lab L e x ∈ univ.filter fun i => F e i = 0).card := by simp [cnt]
    rw [← e]
    by_contra q
    have : (1 / 2 : ℝ) ^ 2 ≤ (1 / 2 : ℝ) ^ cnt F d i := pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
    linarith

end MetricDimension

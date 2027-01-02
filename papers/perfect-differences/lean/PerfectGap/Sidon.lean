import PerfectGap.Gap

/-!
# Distinct differences: the gap is about `sqrt n`

For a set whose nonzero differences are all distinct the same proof works with much better
constants: `n + 1 < (e + 2)²` whenever `e ≥ 1` elements are not differences.
-/

open Finset

set_option linter.unusedSectionVars false

namespace PerfectGap

variable {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]

lemma err_nonpos (D : Finset G) (hS : ∀ g ≠ 0, rep D g ≤ 1) (g : G) : err D g ≤ 0 := by
  unfold err; split_ifs with h
  · exact le_rfl
  · have := hS g h; omega

lemma card_pos_sidon (D : Finset G) (hS : ∀ g ≠ 0, rep D g ≤ 1) :
    ({g | 1 ≤ err D g} : Finset G) = ∅ := by
  refine Finset.filter_eq_empty_iff.mpr fun g _ h => ?_
  have := err_nonpos D hS g
  omega

lemma card_sum_sidon (D : Finset G) (hS : ∀ g ≠ 0, rep D g ≤ 1) (h : G) :
    #{x ∈ D | h - x ∈ D} ≤ 2 := by
  rcases Finset.eq_empty_or_nonempty {x ∈ D | h - x ∈ D} with h0 | ⟨x0, hx0⟩
  · simp [h0]
  have hx0' := mem_filter.mp hx0
  have hsub : {x ∈ D | h - x ∈ D} ⊆ {x0, h - x0} := by
    intro x hx
    have hx' := mem_filter.mp hx
    simp only [mem_insert, mem_singleton]
    by_contra hc
    push Not at hc
    have h1 := one_le_err D (p := (x, x0)) (q := (h - x0, h - x)) ⟨hx'.1, hx0'.1⟩ ⟨hx0'.2, hx'.2⟩
      (fun e => hc.2 (congrArg Prod.fst e)) (by simp) hc.1
    have := err_nonpos D hS (x - x0)
    simp only at h1
    omega
  exact (Finset.card_le_card hsub).trans Finset.card_le_two

lemma double_inj_sidon (D : Finset G) (hS : ∀ g ≠ 0, rep D g ≤ 1) :
    Set.InjOn (fun a : G => a + a) D := by
  intro a ha b hb hab
  by_contra hne
  simp only at hab
  have h1 := one_le_err D (p := (a, b)) (q := (b, a)) ⟨ha, hb⟩ ⟨hb, ha⟩
    (fun e => hne (congrArg Prod.fst e)) (by rw [sub_eq_sub_iff_add_eq_add]; exact hab) hne
  have := err_nonpos D hS (a - b)
  simp only at h1
  omega

/-- Indicator of the translates that contain no double. -/
def zl (D : Finset G) (t : G) : ℤ := if F D t = 0 then 1 else 0

lemma zl_nonneg (D : Finset G) (t : G) : 0 ≤ zl D t := by unfold zl; split_ifs <;> simp

lemma zl_le_W (D : Finset G) {n : ℕ} (hk : #D = n + 1) (hn : Even n) (t : G) :
    zl D t ≤ W D t := by
  have h1 := one_sub_W_le D hk hn t
  have h2 := W_nonneg D t
  unfold zl; split_ifs with h <;> omega

lemma core_sidon (D : Finset G) {n : ℕ} (hk : #D = n + 1) (hS : ∀ g ≠ 0, rep D g ≤ 1) (g z : G)
    (hz : z - g ∈ D) (hz' : ∀ a ∈ D, a + a ≠ z) :
    F D g - 1 ≤ ∑ t ∈ univ.erase g, ind D (z - t) * zl D t := by
  have h1 : ∑ t, ind D (z - t) * F D t = ∑ a ∈ D, (rep D (a + a - z) : ℤ) := by
    unfold F
    simp only [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [rep_sum, ← sum_ind_mul D (fun b => ind D (b + (a + a - z))), ← sum_sub_left _ z]
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [show z - (z - t) = t by abel, show a + a - (z - t) = t + (a + a - z) by abel]
  have h2 : ∑ a ∈ D, (rep D (a + a - z) : ℤ) ≤ n + 1 := by
    have : ((n : ℤ) + 1) = ∑ a ∈ D, (1 : ℤ) := by simp [hk]
    rw [this]
    exact Finset.sum_le_sum fun a ha => by exact_mod_cast hS _ (sub_ne_zero.mpr (hz' a ha))
  have h3 : ∑ t, ind D (z - t) = n + 1 := by
    rw [sum_sub_left (ind D), sum_ind, hk]; push_cast; ring
  have h4 : ∑ t, ind D (z - t) * (F D t - 1) ≤ 0 := by
    simp only [mul_sub, mul_one, Finset.sum_sub_distrib]
    linarith
  rw [← Finset.add_sum_erase _ _ (mem_univ g)] at h4
  have h5 : ind D (z - g) = 1 := by simp [ind, hz]
  have h6 : ∑ t ∈ univ.erase g, -(ind D (z - t) * zl D t) ≤
      ∑ t ∈ univ.erase g, ind D (z - t) * (F D t - 1) := by
    refine Finset.sum_le_sum fun t _ => ?_
    have h7 : -zl D t ≤ F D t - 1 := by
      have := F_nonneg D t
      unfold zl; split_ifs <;> omega
    have h0 := ind_nonneg D (z - t)
    nlinarith
  rw [Finset.sum_neg_distrib] at h6
  rw [h5] at h4
  linarith

lemma core_point_sidon (D : Finset G) {n : ℕ} (hk : #D = n + 1) (hn : Even n)
    (hS : ∀ g ≠ 0, rep D g ≤ 1) (g z : G) :
    ∑ t ∈ univ.erase g, ind D (z - t) * zl D t ≤ 2 * (defect D : ℤ) := by
  calc _ ≤ ∑ t, ind D (z - t) * W D t :=
        (Finset.sum_le_sum fun t _ => mul_le_mul_of_nonneg_left (zl_le_W D hk hn t)
          (ind_nonneg _ _)).trans (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
          fun t _ _ => mul_nonneg (ind_nonneg _ _) (W_nonneg _ _))
    _ = ∑ m, |err D m| * (#{x ∈ D | z + m - x ∈ D} : ℤ) := by
        unfold W
        simp only [Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun m _ => ?_
        have : (#{x ∈ D | z + m - x ∈ D} : ℤ) = ∑ x ∈ D, ind D (z + m - x) := by
          simp only [ind]; rw [Finset.sum_boole]
        rw [this, ← sum_ind_mul D (fun x => ind D (z + m - x)), ← sum_sub_left _ z,
          Finset.mul_sum]
        refine Finset.sum_congr rfl fun t _ => ?_
        rw [show z - (z - t) = t by abel, show z - t + m = z + m - t by abel]; ring
    _ ≤ ∑ m, |err D m| * 2 := Finset.sum_le_sum fun p _ =>
        mul_le_mul_of_nonneg_left (by exact_mod_cast card_sum_sidon D hS (z + p)) (abs_nonneg _)
    _ = _ := by rw [← Finset.sum_mul, abs_sum]; ring

/-- Number of translates with no double. -/
def N0 (D : Finset G) : ℤ := ∑ t, zl D t

lemma N0_le (D : Finset G) {n : ℕ} (hk : #D = n + 1) (hn : Even n) :
    N0 D ≤ ((n : ℤ) + 1) * defect D := by
  rw [← sum_W D hk]; exact Finset.sum_le_sum fun t _ => zl_le_W D hk hn t

lemma core_average_sidon (D : Finset G) {n : ℕ} (hk : #D = n + 1)
    (hS : ∀ g ≠ 0, rep D g ≤ 1) (g : G) (hF : 1 ≤ F D g) :
    ((n : ℤ) + 1 - F D g) * (F D g - 1) ≤ N0 D := by
  set Z : Finset G := {z | z - g ∈ D ∧ ∀ a ∈ D, a + a ≠ z} with hZ
  have hcard : (n : ℤ) + 1 - F D g ≤ #Z := by
    have h1 : D.image (· + g) ⊆ Z ∪ ({a ∈ D | a + a - g ∈ D}).image (fun a => a + a) := by
      intro z hz
      obtain ⟨d, hd, rfl⟩ := mem_image.mp hz
      by_cases h : ∀ a ∈ D, a + a ≠ d + g
      · exact mem_union_left _ (by simp [hZ, hd]; exact h)
      · push Not at h
        obtain ⟨a, ha, e⟩ := h
        exact mem_union_right _ (mem_image.mpr ⟨a, mem_filter.mpr ⟨ha, by rw [e]; simpa using hd⟩, e⟩)
    have h2 := (Finset.card_le_card h1).trans (Finset.card_union_le _ _)
    rw [Finset.card_image_of_injective _ (add_left_injective g), hk] at h2
    have h3 := Finset.card_image_le (s := {a ∈ D | a + a - g ∈ D}) (f := fun a => a + a)
    rw [F_card]
    have : n + 1 ≤ #Z + #{a ∈ D | a + a - g ∈ D} := by omega
    have : (n : ℤ) + 1 ≤ #Z + #{a ∈ D | a + a - g ∈ D} := by exact_mod_cast this
    linarith
  have h1 : (#Z : ℤ) * (F D g - 1) ≤ ∑ z ∈ Z, ∑ t ∈ univ.erase g, ind D (z - t) * zl D t := by
    rw [← nsmul_eq_mul, ← Finset.sum_const]
    exact Finset.sum_le_sum fun z hz =>
      core_sidon D hk hS g z (mem_filter.mp hz).2.1 (mem_filter.mp hz).2.2
  have h3 : ∑ z ∈ Z, ∑ t ∈ univ.erase g, ind D (z - t) * zl D t ≤ N0 D := by
    calc _ ≤ ∑ z, ind D (z - g) * ∑ t ∈ univ.erase g, ind D (z - t) * zl D t := by
          have : ∀ z ∈ Z, ∑ t ∈ univ.erase g, ind D (z - t) * zl D t =
              ind D (z - g) * ∑ t ∈ univ.erase g, ind D (z - t) * zl D t := fun z hz => by
            simp [ind, (mem_filter.mp hz).2.1]
          rw [Finset.sum_congr rfl this]
          exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
            fun _ _ _ => mul_nonneg (ind_nonneg _ _) (Finset.sum_nonneg fun _ _ =>
              mul_nonneg (ind_nonneg _ _) (zl_nonneg _ _))
      _ = ∑ t ∈ univ.erase g, zl D t * (rep D (g - t) : ℤ) := by
          simp only [Finset.mul_sum]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun t _ => ?_
          rw [rep_sum, ← sum_ind_mul D (fun b => ind D (b + (g - t))), ← sum_add_right _ g,
            Finset.mul_sum]
          refine Finset.sum_congr rfl fun z _ => ?_
          rw [show z + g - g = z by abel, show z + g - t = z + (g - t) by abel]; ring
      _ ≤ ∑ t ∈ univ.erase g, zl D t := by
          refine Finset.sum_le_sum fun t ht => ?_
          have hne : g - t ≠ 0 := sub_ne_zero.mpr (Finset.ne_of_mem_erase ht).symm
          have h1 : (rep D (g - t) : ℤ) ≤ 1 := by exact_mod_cast hS _ hne
          exact mul_le_of_le_one_right (zl_nonneg _ _) h1
      _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
            fun t _ _ => zl_nonneg _ _
  have : ((n : ℤ) + 1 - F D g) * (F D g - 1) ≤ (#Z : ℤ) * (F D g - 1) :=
    mul_le_mul_of_nonneg_right hcard (by linarith)
  linarith

lemma small_or_all_sidon (D : Finset G) {n : ℕ} (hk : #D = n + 1) (hn : Even n)
    (hS : ∀ g ≠ 0, rep D g ≤ 1) (h : (defect D + 2) ^ 2 ≤ n + 1) (g : G) :
    F D g = n + 1 ∨ F D g ≤ defect D + 1 := by
  by_contra hcon
  push Not at hcon
  obtain ⟨h1, h2⟩ := hcon
  have h3 := lt_of_le_of_ne (F_le D hk g) h1
  have h' : ((defect D : ℤ) + 2) ^ 2 ≤ n + 1 := by exact_mod_cast h
  have he : (0 : ℤ) ≤ defect D := by positivity
  have hav := (core_average_sidon D hk hS g (by linarith)).trans (N0_le D hk hn)
  have hpt : F D g - 1 ≤ 2 * (defect D : ℤ) := by
    obtain ⟨z, hz, hz'⟩ : ∃ z, z - g ∈ D ∧ ∀ a ∈ D, a + a ≠ z := by
      by_contra hno
      push Not at hno
      have hsub : D.image (· + g) ⊆ ({a ∈ D | a + a - g ∈ D}).image (fun a => a + a) := by
        intro z hz
        obtain ⟨d, hd, rfl⟩ := mem_image.mp hz
        obtain ⟨a, ha, e⟩ := hno (d + g) (by simpa using hd)
        exact mem_image.mpr ⟨a, mem_filter.mpr ⟨ha, by rw [e]; simpa using hd⟩, e⟩
      have h4 := (Finset.card_le_card hsub).trans Finset.card_image_le
      rw [Finset.card_image_of_injective _ (add_left_injective g), hk] at h4
      have h5 := F_card D g
      have : (n : ℤ) + 1 ≤ #{a ∈ D | a + a - g ∈ D} := by exact_mod_cast h4
      linarith
    exact (core_sidon D hk hS g z hz hz').trans (core_point_sidon D hk hn hS g z)
  generalize (defect D : ℤ) = e at *
  generalize F D g = s at *
  -- `e + 2 ≤ s ≤ 2e + 1`, so `(K - s)(s - 1) > K e`
  have h4 : (0 : ℤ) ≤ (s - (e + 2)) * (2 * e + 1 - s) := mul_nonneg (by linarith) (by linarith)
  have h5 : (0 : ℤ) ≤ (s - (e + 2)) * (n + 1 - (e + 2) ^ 2) := mul_nonneg (by linarith) (by linarith)
  have h6 : (0 : ℤ) ≤ (s - (e + 2)) * e := mul_nonneg (by linarith) he
  have h7 : (0 : ℤ) ≤ (s - (e + 2)) * (e * e) := mul_nonneg (by linarith) (by positivity)
  nlinarith

theorem exists_translate_sidon (D : Finset G) {n : ℕ} (hk : #D = n + 1) (hn : Even n)
    (hS : ∀ g ≠ 0, rep D g ≤ 1) (h : (defect D + 2) ^ 2 ≤ n + 1) :
    ∃ g, ∀ a ∈ D, a + a - g ∈ D := by
  by_cases hex : ∃ g, F D g = n + 1
  · obtain ⟨g, hg⟩ := hex
    refine ⟨g, ?_⟩
    rw [F_card] at hg
    have h1 : #D ≤ #{a ∈ D | a + a - g ∈ D} := by rw [hk]; exact_mod_cast hg.ge
    have := Finset.eq_of_subset_of_card_le (Finset.filter_subset _ _) h1
    exact fun a ha => (Finset.filter_eq_self.mp this) a ha
  exfalso
  push Not at hex
  have hs : ∀ g, F D g ≤ defect D + 1 := fun g =>
    (small_or_all_sidon D hk hn hS h g).resolve_left (hex g)
  have h1 : ∑ t, F D t * F D t ≤ ∑ t, (F D t + (defect D + 1) * (F D t - 1 + zl D t)) := by
    refine Finset.sum_le_sum fun t _ => ?_
    have h2 := hs t
    have h4 := F_nonneg D t
    by_cases h7 : F D t = 0
    · simp [h7, zl]
    · have : 1 ≤ F D t := by omega
      simp only [zl, h7, ite_false]
      nlinarith
  have hsum : ∑ t, zl D t = N0 D := rfl
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_sub_distrib,
    sum_F D hk, hsum] at h1
  simp only [Finset.sum_const, card_univ, nsmul_eq_mul, mul_one] at h1
  have h2 : ∑ t, F D t * F D t = ∑ b ∈ D, ∑ a ∈ D, (rep D (a + a - (b + b)) : ℤ) := by
    unfold F
    simp only [Finset.sum_mul_sum]
    rw [Finset.sum_comm]
    have h9 : ∀ a ∈ D, ∑ t, ∑ b ∈ D, ind D (a + a - t) * ind D (b + b - t) =
        ∑ b ∈ D, (rep D (a + a - (b + b)) : ℤ) := fun a _ => by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [rep_sum, ← sum_ind_mul D (fun x => ind D (x + (a + a - (b + b)))), ← sum_sub_left _ (b + b)]
      refine Finset.sum_congr rfl fun t _ => ?_
      rw [show a + a - (b + b - t) = t + (a + a - (b + b)) by abel,
        show b + b - (b + b - t) = t by abel]; ring
    rw [Finset.sum_congr rfl h9, Finset.sum_comm]
  have hinj := double_inj_sidon D hS
  have h3 : ∑ b ∈ D, ((n + 1 : ℤ) + n - defect D) ≤
      ∑ b ∈ D, ∑ a ∈ D, (rep D (a + a - (b + b)) : ℤ) := by
    refine Finset.sum_le_sum fun b hb => ?_
    have h5 : ∑ a ∈ D, |err D (a + a - (b + b))| ≤ defect D := by
      rw [← abs_sum, ← Finset.sum_image (s := D) (g := fun a => a + a - (b + b))
        (f := fun g => |err D g|) (fun a ha c hc e => hinj ha hc (sub_left_injective e))]
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ => abs_nonneg _
    have h4 : ∑ a ∈ D, ((1 : ℤ) - |err D (a + a - (b + b))| + if a = b then (n : ℤ) else 0) ≤
        ∑ a ∈ D, (rep D (a + a - (b + b)) : ℤ) := by
      refine Finset.sum_le_sum fun a _ => ?_
      rw [rep_eq D hk]
      have := neg_abs_le (err D (a + a - (b + b)))
      by_cases hab : a = b
      · simp [hab]; have := neg_abs_le (err D 0); linarith
      · rw [ite_eq_right hab]
        split_ifs <;> [(have : (0 : ℤ) ≤ n := by positivity); skip] <;> linarith
    rw [Finset.sum_add_distrib, Finset.sum_sub_distrib] at h4
    simp only [Finset.sum_const, hk, Finset.sum_ite_eq', hb, ite_true, nsmul_eq_mul] at h4
    push_cast at h4
    linarith
  simp only [Finset.sum_const, hk, nsmul_eq_mul] at h3
  push_cast at h3
  rw [← h2] at h3
  have h4 := card_group D hk
  have h5 : ∑ g, err D g = -(defect D : ℤ) := by
    rw [← abs_sum, ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun g _ => by rw [abs_of_nonpos (err_nonpos D hS g), neg_neg]
  have h6 := N0_le D hk hn
  have h' : ((defect D : ℤ) + 2) ^ 2 ≤ n + 1 := by exact_mod_cast h
  have he : (0 : ℤ) ≤ defect D := by positivity
  generalize (defect D : ℤ) = e at *
  generalize ∑ g, err D g = ε at *
  generalize (Fintype.card G : ℤ) = v at *
  generalize ∑ t, F D t * F D t = X at *
  generalize N0 D = N at *
  subst h5
  have h7 : (e + 1) * (((n : ℤ) + 1) ^ 2 - v + N) ≤ (e + 1) * (n - e + (n + 1) * e) :=
    mul_le_mul_of_nonneg_left (by linarith) (by linarith)
  have h8 : ((n : ℤ) + 1) * (n - e) ≤ (e + 1) * (n - e + (n + 1) * e) := by linarith
  have h9 : (0 : ℤ) ≤ (n + 1) * (n + 1 - (e + 2) ^ 2) := mul_nonneg (by positivity) (by linarith)
  nlinarith [mul_nonneg (show (0 : ℤ) ≤ n + 1 by positivity) he]

/-- Step 3 with the constants that distinct differences allow. -/
theorem four_dvd_tau_sidon (D : Finset G) {n : ℕ} (hk : #D = n + 1)
    (hS : ∀ g ≠ 0, rep D g ≤ 1) (h : (defect D + 2) ^ 2 ≤ n + 1)
    (hD : D.image (fun a => a + a) = D) (hinj : Set.InjOn (fun a : G => a + a) D) (m : G) :
    (4 : ℤ) ∣ τ D n m := by
  obtain ⟨c, hc⟩ := mod_four D hk hD hinj
  set e := defect D with he
  let U : Finset G := insert 0 ({g | err D g ≠ 0} : Finset G)
  have hU : #U ≤ e + 1 := by
    refine (Finset.card_insert_le _ _).trans (Nat.add_le_add_right ?_ 1)
    rw [he, defect, Finset.card_eq_sum_ones]
    calc ∑ g with err D g ≠ 0, 1 ≤ ∑ g with err D g ≠ 0, (err D g).natAbs :=
          Finset.sum_le_sum fun g hg => by have := (mem_filter.mp hg).2; omega
      _ ≤ _ := Finset.sum_le_sum_of_subset (Finset.subset_univ _)
  have hτ : ∀ g, g ∉ U → τ D n g = 0 := fun g hg => by
    simp only [U, mem_insert, mem_filter, mem_univ, true_and, not_or, not_not] at hg
    simp [τ, hg.1, hg.2]
  let S : Finset G := U.sym2.image (Sym2.lift ⟨fun a b => a + b, fun a b => add_comm a b⟩)
  have hSm : ∀ a ∈ U, ∀ b ∈ U, a + b ∈ S := fun a ha b hb =>
    mem_image.mpr ⟨s(a, b), Finset.mk_mem_sym2_iff.mpr ⟨ha, hb⟩, by simp⟩
  have hSc : 2 * #S ≤ (e + 1) * (e + 2) := by
    have h1 : #S ≤ (#U + 1).choose 2 := Finset.card_image_le.trans (Finset.card_sym2 U).le
    have h2 : (#U + 1).choose 2 ≤ (e + 2).choose 2 := Nat.choose_le_choose 2 (by omega)
    have h3 : (e + 2).choose 2 * 2 = (e + 2) * (e + 1) := by
      rw [Nat.choose_two_right]
      exact Nat.div_mul_cancel (Nat.even_mul_pred_self (e + 2)).two_dvd
    nlinarith
  have hUS : ∀ g, g ∉ S → g ∉ U := fun g hg h' =>
    hg (by simpa using hSm g h' 0 (mem_insert_self _ _))
  have hconv : ∀ g, g ∉ S → ∑ m, τ D n m * τ D n (g - m) = 0 := fun g hg => by
    refine Finset.sum_eq_zero fun m _ => ?_
    by_cases h1 : m ∈ U
    · by_cases h2 : g - m ∈ U
      · exact absurd (by simpa using hSm m h1 (g - m) h2) hg
      · rw [hτ _ h2, mul_zero]
    · rw [hτ _ h1, zero_mul]
  -- an element where everything vanishes
  have hc0 : (4 : ℤ) ∣ c := by
    let B : Finset G := S ∪ ((U ×ˢ D).image (fun p => p.1 - p.2) ∪ (U ×ˢ D).image (fun p => p.1 + p.2))
    have hB : #B ≤ #S + ((e + 1) * (n + 1) + (e + 1) * (n + 1)) := by
      refine (Finset.card_union_le _ _).trans (Nat.add_le_add le_rfl
        ((Finset.card_union_le _ _).trans (Nat.add_le_add ?_ ?_))) <;>
      · refine Finset.card_image_le.trans ?_
        rw [Finset.card_product, hk]; exact Nat.mul_le_mul_right _ hU
    have hlt : #B < #(univ : Finset G) := by
      refine hB.trans_lt ?_
      rw [Finset.card_univ]
      have hv := card_group D hk
      have h4 : ∑ g, err D g ≤ e := by
        rw [he, ← abs_sum]; exact Finset.sum_le_sum fun g _ => le_abs_self _
      have h' : ((e : ℤ) + 2) ^ 2 ≤ n + 1 := by exact_mod_cast h
      have h5 : 2 * (#S : ℤ) ≤ (e + 1) * (e + 2) := by exact_mod_cast hSc
      have h6 : (#S : ℤ) + ((e + 1) * (n + 1) + (e + 1) * (n + 1)) < Fintype.card G := by
        have h7 : (0 : ℤ) ≤ e := by positivity
        have h8 : (2 * e + 5 : ℤ) ≤ n + 1 + 1 := by nlinarith
        have h9 : (Fintype.card G : ℤ) ≥ (n + 1) ^ 2 - n - e := by linarith
        have h10 : ((n : ℤ) + 1) * (2 * e + 5 - 1) ≤ (n + 1) * (n + 1) :=
          mul_le_mul_of_nonneg_left (by linarith) (by positivity)
        nlinarith
      exact_mod_cast h6
    obtain ⟨g, -, hg⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
    simp only [B, mem_union, not_or] at hg
    obtain ⟨g1, g2, g3⟩ := hg
    have h1 := hc g
    have h2 : ∑ m, τ D n m * (ind D (m - g) + ind D (g - m)) = 0 := by
      refine Finset.sum_eq_zero fun m _ => ?_
      by_cases hm : m ∈ U
      · have a1 : m - g ∉ D := fun hd => g2 (mem_image.mpr ⟨(m, m - g), mem_product.mpr ⟨hm, hd⟩, by simp⟩)
        have a2 : g - m ∉ D := fun hd => g3 (mem_image.mpr ⟨(m, g - m), mem_product.mpr ⟨hm, hd⟩, by simp⟩)
        simp [ind, a1, a2]
      · rw [hτ _ hm, zero_mul]
    rw [hconv g g1, h2, hτ g (hUS g g1)] at h1
    simpa using h1
  by_contra hm
  have hmU : m ∈ U := by
    by_contra h1; rw [hτ m h1] at hm; exact hm (dvd_zero _)
  -- a point `d` of `D` for which `d + m` sees only the term of `m`
  let B1 : Finset G := (U.erase m).biUnion fun u => {d ∈ D | d + (m - u) ∈ D}
  let B2 : Finset G := U.biUnion fun u => {d ∈ D | u - m - d ∈ D}
  let B3 : Finset G := S.image (· - m)
  have hB1 : #B1 ≤ e := by
    refine Finset.card_biUnion_le.trans ?_
    calc ∑ u ∈ U.erase m, #{d ∈ D | d + (m - u) ∈ D} ≤ ∑ u ∈ U.erase m, 1 := by
          refine Finset.sum_le_sum fun u hu => ?_
          have h1 := rep_sum D (m - u)
          have h2 : ∑ b ∈ D, ind D (b + (m - u)) = (#{d ∈ D | d + (m - u) ∈ D} : ℤ) := by
            simp only [ind]; rw [Finset.sum_boole]
          rw [h2] at h1
          have h3 : rep D (m - u) = #{d ∈ D | d + (m - u) ∈ D} := by exact_mod_cast h1
          rw [← h3]
          exact hS _ (sub_ne_zero.mpr (Finset.ne_of_mem_erase hu).symm)
      _ = #(U.erase m) := by simp
      _ ≤ _ := by rw [Finset.card_erase_of_mem hmU]; omega
  have hB2 : #B2 ≤ (e + 1) * 2 := by
    refine Finset.card_biUnion_le.trans ?_
    calc ∑ u ∈ U, #{d ∈ D | u - m - d ∈ D} ≤ ∑ u ∈ U, 2 :=
          Finset.sum_le_sum fun u _ => card_sum_sidon D hS (u - m)
      _ = #U * 2 := by simp
      _ ≤ _ := Nat.mul_le_mul_right _ hU
  have hB3 : #B3 ≤ #S := Finset.card_image_le
  obtain ⟨d, hd, hdB⟩ : ∃ d ∈ D, d ∉ B1 ∪ (B2 ∪ B3) := by
    apply Finset.exists_mem_notMem_of_card_lt_card
    have h1 := Finset.card_union_le B1 (B2 ∪ B3)
    have h2 := Finset.card_union_le B2 B3
    have h3 : e ≤ e * e := Nat.le_mul_self e
    have h4 : (e + 2) ^ 2 = e * e + 4 * e + 4 := by ring
    have h5 : (e + 1) * (e + 2) = e * e + 3 * e + 2 := by ring
    rw [h4] at h
    rw [h5] at hSc
    rw [hk]
    omega
  simp only [mem_union, not_or] at hdB
  obtain ⟨b1, b2, b3⟩ := hdB
  have hgS : d + m ∉ S := fun h' => b3 (mem_image.mpr ⟨d + m, h', by simp⟩)
  have h1 := hc (d + m)
  have h2 : ∑ u, τ D n u * (ind D (u - (d + m)) + ind D (d + m - u)) = τ D n m := by
    rw [Finset.sum_eq_single m]
    · have a1 : m - (d + m) ∉ D := fun h' => b2 (mem_biUnion.mpr ⟨m, hmU, mem_filter.mpr ⟨hd, by
        have : m - m - d = m - (d + m) := by abel
        rwa [this]⟩⟩)
      have a2 : d + m - m ∈ D := by simpa using hd
      simp only [ind, a1, a2, ite_true, ite_false]; ring
    · intro u _ hu
      by_cases huU : u ∈ U
      · have a1 : u - (d + m) ∉ D := fun h' => b2 (mem_biUnion.mpr ⟨u, huU, mem_filter.mpr ⟨hd, by
          have : u - m - d = u - (d + m) := by abel
          rwa [this]⟩⟩)
        have a2 : d + m - u ∉ D := fun h' => b1 (mem_biUnion.mpr
          ⟨u, mem_erase.mpr ⟨hu, huU⟩, mem_filter.mpr ⟨hd, by rwa [← add_sub_assoc]⟩⟩)
        simp [ind, a1, a2]
      · rw [hτ _ huU, zero_mul]
    · simp
  rw [hconv _ hgS, h2, hτ _ (hUS _ hgS)] at h1
  apply hm
  have h3 := (dvd_sub hc0 h1)
  have : c - (c + 0 + 0 - τ D n m) = τ D n m := by ring
  rwa [this] at h3

/-- **Distinct differences, sharp form of the method.**  `n` even, `n + 1` elements with distinct
nonzero differences.  If `e ≥ 1` nonzero elements are not differences, then `n + 1 < (e + 2)²`. -/
theorem sidon_defect (D : Finset G) {n : ℕ} (hk : #D = n + 1) (hn : Even n)
    (hS : ∀ g ≠ 0, rep D g ≤ 1) {g : G} (hg : g ≠ 0) (h0 : rep D g = 0) :
    n + 1 < (defect D + 2) ^ 2 := by
  by_contra h
  push Not at h
  obtain ⟨x, hx⟩ := exists_translate_sidon D hk hn hS h
  have herr : ∀ g, err (D.image (· - x)) g = err D g := fun g => by simp [err, rep_translate]
  have hdef : defect (D.image (· - x)) = defect D := by simp [defect, herr]
  have hk' : #(D.image (· - x)) = n + 1 := by
    rw [Finset.card_image_of_injective _ (sub_left_injective), hk]
  have hS' : ∀ g ≠ 0, rep (D.image (· - x)) g ≤ 1 := fun g hg => by
    rw [rep_translate]; exact hS g hg
  have hdbl : ∀ a ∈ D.image (· - x), a + a ∈ D.image (· - x) := by
    intro a ha
    obtain ⟨b, hb, rfl⟩ := mem_image.mp ha
    exact mem_image.mpr ⟨b + b - x, hx b hb, by abel⟩
  have hinj := double_inj_sidon _ hS'
  have himg : (D.image (· - x)).image (fun a => a + a) = D.image (· - x) := by
    apply Finset.eq_of_subset_of_card_le
    · intro y hy
      obtain ⟨a, ha, rfl⟩ := mem_image.mp hy
      exact hdbl a ha
    · rw [Finset.card_image_of_injOn hinj]
  have := four_dvd_tau_sidon _ hk' hS' (by rw [hdef]; exact h) himg hinj g
  simp only [τ, hg, ite_false, add_zero, err, rep_translate, h0] at this
  omega

/-- In terms of the order of the group. -/
theorem sidon_gap_strong (D : Finset G) {n : ℕ} (hk : #D = n + 1) (hn : Even n)
    (hS : ∀ g ≠ 0, rep D g ≤ 1) :
    (Fintype.card G = n ^ 2 + n + 1 ∧ ∀ g ≠ 0, rep D g = 1) ∨
      ∃ e, 1 ≤ e ∧ Fintype.card G = n ^ 2 + n + 1 + e ∧ n + 1 < (e + 2) ^ 2 := by
  have hv := card_group D hk
  have hs : ∑ g, err D g = -(defect D : ℤ) := by
    rw [← abs_sum, ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun g _ => by rw [abs_of_nonpos (err_nonpos D hS g), neg_neg]
  rw [hs] at hv
  have hv' : Fintype.card G = n ^ 2 + n + 1 + defect D := by
    have : (Fintype.card G : ℤ) = n ^ 2 + n + 1 + defect D := by linarith
    exact_mod_cast this
  by_cases h0 : ∀ g ≠ 0, rep D g = 1
  · left
    refine ⟨?_, h0⟩
    have : defect D = 0 := Finset.sum_eq_zero fun g _ => by
      by_cases hg : g = 0
      · simp [err, hg]
      · simp [err, hg, h0 g hg]
    omega
  · right
    push Not at h0
    obtain ⟨g, hg, h1⟩ := h0
    have h2 : rep D g = 0 := by have := hS g hg; omega
    refine ⟨defect D, ?_, hv', sidon_defect D hk hn hS hg h2⟩
    have : (err D g).natAbs ≤ defect D :=
      Finset.single_le_sum (f := fun g => (err D g).natAbs) (fun _ _ => Nat.zero_le _) (mem_univ g)
    have h3 : err D g = -1 := by simp [err, hg, h2]
    rw [h3] at this
    simpa using this

/-- No such set misses exactly one difference once `n ≥ 8`. -/
theorem not_miss_one (D : Finset G) {n : ℕ} (hk : #D = n + 1) (hn : Even n) (h8 : 8 ≤ n)
    (hS : ∀ g ≠ 0, rep D g ≤ 1) : Fintype.card G ≠ n ^ 2 + n + 2 := by
  intro h
  rcases sidon_gap_strong D hk hn hS with ⟨h1, _⟩ | ⟨e, _, h1, h2⟩
  · omega
  · have : e = 1 := by omega
    subst this; omega

end PerfectGap

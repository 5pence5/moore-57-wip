import PerfectGap.Basic

/-!
# Step 1: the doubles of `D` lie in one translate of `D`

`F D t` counts the `a` in `D` with `2a - t` in `D`.  For even order it is odd unless `W D t ≥ 1`,
so the set of doubles meets almost every translate of `D`.  A set of `n + 1` points meeting
almost every line of a near-plane is a line.
-/

open Finset

set_option linter.unusedSectionVars false

namespace PerfectGap

variable {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]

def F (D : Finset G) (t : G) : ℤ := ∑ a ∈ D, ind D (a + a - t)
def W (D : Finset G) (t : G) : ℤ := ∑ g, |err D g| * ind D (t + g)

lemma F_nonneg (D : Finset G) (t : G) : 0 ≤ F D t := Finset.sum_nonneg fun _ _ => ind_nonneg _ _
lemma W_nonneg (D : Finset G) (t : G) : 0 ≤ W D t :=
  Finset.sum_nonneg fun _ _ => mul_nonneg (abs_nonneg _) (ind_nonneg _ _)

lemma W_le (D : Finset G) (t : G) : W D t ≤ defect D := by
  rw [← abs_sum]
  exact Finset.sum_le_sum fun g _ => mul_le_of_le_one_right (abs_nonneg _) (ind_le _ _)

lemma sum_sub_left (f : G → ℤ) (x : G) : ∑ t, f (x - t) = ∑ t, f t :=
  Equiv.sum_comp (Equiv.subLeft x) f
lemma sum_add_right (f : G → ℤ) (x : G) : ∑ t, f (t + x) = ∑ t, f t :=
  Equiv.sum_comp (Equiv.addRight x) f
lemma sum_add_left (f : G → ℤ) (x : G) : ∑ t, f (x + t) = ∑ t, f t :=
  Equiv.sum_comp (Equiv.addLeft x) f
lemma sum_sub_right (f : G → ℤ) (x : G) : ∑ t, f (t - x) = ∑ t, f t :=
  Equiv.sum_comp (Equiv.subRight x) f

lemma F_card (D : Finset G) (t : G) : F D t = (#{a ∈ D | a + a - t ∈ D} : ℤ) := by
  simp only [F, ind]
  rw [Finset.sum_boole]

/-- Reflecting a sum over `D`. -/
lemma sum_shift (D : Finset G) (x : G) : ∑ b ∈ D, ind D (b + x) = ∑ c ∈ D, ind D (c - x) := by
  rw [← sum_ind_mul D (fun b => ind D (b + x)), ← sum_ind_mul D (fun c => ind D (c - x)),
    ← sum_sub_right _ x]
  exact Finset.sum_congr rfl fun c _ => by simp [mul_comm]

lemma rep_sum (D : Finset G) (h : G) : (rep D h : ℤ) = ∑ b ∈ D, ind D (b + h) := by
  have := sum_rep D (fun g => if g = h then 1 else 0)
  simp only [mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', mem_univ, ite_true] at this
  rw [← this, Finset.sum_comm]
  refine Finset.sum_congr rfl fun b _ => ?_
  simp [ind, sub_eq_iff_eq_add']

lemma rep_neg (D : Finset G) (h : G) : rep D (-h) = rep D h := by
  have := rep_sum D h
  rw [sum_shift] at this
  have h2 := rep_sum D (-h)
  simp only [← sub_eq_add_neg] at h2
  exact_mod_cast h2.trans this.symm

lemma one_sub_W_le (D : Finset G) {n : ℕ} (hk : #D = n + 1) (hn : Even n) (t : G) :
    1 - W D t ≤ F D t := by
  by_cases hW : W D t = 0
  · obtain ⟨P, hP⟩ := exists_pairs D
    have h1 := hP (fun a b => ind D (a + b - t)) (fun a b => by rw [add_comm])
    have h2 : ∑ a ∈ D, ∑ b ∈ D, ind D (a + b - t) = ∑ c ∈ D, ∑ a ∈ D, ind D (t + (c - a)) := by
      rw [Finset.sum_comm (s := D) (t := D) (f := fun c a => ind D (t + (c - a)))]
      refine Finset.sum_congr rfl fun a _ => ?_
      have := sum_shift D (a - t)
      calc _ = ∑ b ∈ D, ind D (b + (a - t)) :=
            Finset.sum_congr rfl fun b _ => by congr 1; abel
        _ = _ := this
        _ = _ := Finset.sum_congr rfl fun b _ => by congr 1; abel
    have h3 := sum_diff D hk (fun g => ind D (t + g))
    have h4 : ∑ g, err D g * ind D (t + g) = 0 := by
      refine Finset.sum_eq_zero fun g _ => ?_
      have := (Finset.sum_eq_zero_iff_of_nonneg
        (fun g _ => mul_nonneg (abs_nonneg (err D g)) (ind_nonneg D (t + g)))).mp hW g (mem_univ _)
      rcases mul_eq_zero.mp this with h | h
      · simp [abs_eq_zero.mp h]
      · simp [h]
    have h5 : ∑ g, ind D (t + g) = n + 1 := by
      rw [sum_add_left (ind D), sum_ind, hk]; push_cast; ring
    have h6 := F_nonneg D t
    obtain ⟨m, rfl⟩ := hn
    have h7 : F D t = ∑ a ∈ D, ind D (a + a - t) := rfl
    rw [h2, h3, h4, h5, ← h7] at h1
    rcases (show ind D (t + 0) = 0 ∨ ind D (t + 0) = 1 by unfold ind; split_ifs <;> simp) with h | h
    · rw [h] at h1; push_cast at h1; omega
    · rw [h] at h1; push_cast at h1; omega
  · have := W_nonneg D t
    have := F_nonneg D t
    omega

lemma sum_F (D : Finset G) {n : ℕ} (hk : #D = n + 1) : ∑ t, F D t = ((n : ℤ) + 1) ^ 2 := by
  unfold F
  rw [Finset.sum_comm]
  have : ∀ a ∈ D, ∑ t, ind D (a + a - t) = n + 1 := fun a _ => by
    rw [sum_sub_left (ind D), sum_ind, hk]; push_cast; ring
  rw [Finset.sum_congr rfl this]
  simp [hk]; ring

lemma sum_W (D : Finset G) {n : ℕ} (hk : #D = n + 1) :
    ∑ t, W D t = ((n : ℤ) + 1) * defect D := by
  unfold W
  rw [Finset.sum_comm, ← abs_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun g _ => ?_
  rw [← Finset.mul_sum, sum_add_right (ind D), sum_ind, hk]
  push_cast; ring

/-- Counting through a point `z` of the line `D + g` that is not a double. -/
lemma core (D : Finset G) {n : ℕ} (hk : #D = n + 1) (hn : Even n) (g z : G)
    (hz : z - g ∈ D) (hz' : ∀ a ∈ D, a + a ≠ z) :
    F D g - 1 ≤ ∑ a ∈ D, |err D (a + a - z)| + ∑ t ∈ univ.erase g, ind D (z - t) * W D t := by
  have h1 : ∑ t, ind D (z - t) * F D t = ∑ a ∈ D, (rep D (a + a - z) : ℤ) := by
    unfold F
    simp only [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [rep_sum, ← sum_ind_mul D (fun b => ind D (b + (a + a - z))), ← sum_sub_left _ z]
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [show z - (z - t) = t by abel, show a + a - (z - t) = t + (a + a - z) by abel]
  have h2 : ∑ a ∈ D, (rep D (a + a - z) : ℤ) ≤ (n + 1) + ∑ a ∈ D, |err D (a + a - z)| := by
    have : ((n : ℤ) + 1) = ∑ a ∈ D, (1 : ℤ) := by simp [hk]
    rw [this, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun a ha => ?_
    rw [rep_eq D hk, ite_eq_right (sub_ne_zero.mpr (hz' a ha))]
    have := le_abs_self (err D (a + a - z))
    linarith
  have h3 : ∑ t, ind D (z - t) = n + 1 := by
    rw [sum_sub_left (ind D), sum_ind, hk]; push_cast; ring
  have h4 : ∑ t, ind D (z - t) * (F D t - 1) ≤ ∑ a ∈ D, |err D (a + a - z)| := by
    simp only [mul_sub, mul_one, Finset.sum_sub_distrib]
    linarith
  rw [← Finset.add_sum_erase _ _ (mem_univ g)] at h4
  have h5 : ind D (z - g) = 1 := by simp [ind, hz]
  have h6 : ∑ t ∈ univ.erase g, -(ind D (z - t) * W D t) ≤
      ∑ t ∈ univ.erase g, ind D (z - t) * (F D t - 1) := by
    refine Finset.sum_le_sum fun t _ => ?_
    have := one_sub_W_le D hk hn t
    have h0 := ind_nonneg D (z - t)
    nlinarith
  rw [Finset.sum_neg_distrib] at h6
  rw [h5] at h4
  linarith

/-- Pointwise bound on the right side of `core`. -/
lemma core_point (D : Finset G) (g z : G) :
    ∑ a ∈ D, |err D (a + a - z)| + ∑ t ∈ univ.erase g, ind D (z - t) * W D t ≤
      (defect D : ℤ) * (defect D + 1) + defect D * (defect D + 2) := by
  have h1 : ∑ a ∈ D, |err D (a + a - z)| ≤ (defect D : ℤ) * (defect D + 1) := by
    have : ∑ a ∈ D, |err D (a + a - z)| = ∑ p, |err D p| * (#{x ∈ D | x + x = p + z} : ℤ) := by
      simp only [Finset.card_filter, Nat.cast_sum, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [Finset.sum_eq_single (a + a - z)]
      · simp
      · intro b _ hb
        have : a + a ≠ b + z := fun h => hb (by rw [h]; abel)
        simp [this]
      · simp
    rw [this, ← abs_sum, Finset.sum_mul]
    refine Finset.sum_le_sum fun p _ => mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
    rw [abs_sum]
    exact_mod_cast card_double_le D (p + z)
  have h2 : ∑ t ∈ univ.erase g, ind D (z - t) * W D t ≤ (defect D : ℤ) * (defect D + 2) := by
    calc _ ≤ ∑ t, ind D (z - t) * W D t :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
            fun t _ _ => mul_nonneg (ind_nonneg _ _) (W_nonneg _ _)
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
      _ ≤ _ := by
          rw [← abs_sum, Finset.sum_mul]
          refine Finset.sum_le_sum fun p _ => mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
          rw [abs_sum]
          exact_mod_cast card_sum_le D (z + p)
  linarith

/-- Average of `core` over the points of the line that are not doubles. -/
lemma core_average (D : Finset G) {n : ℕ} (hk : #D = n + 1) (hn : Even n) (g : G)
    (hF : 1 ≤ F D g) :
    ((n : ℤ) + 1 - F D g) * (F D g - 1) ≤
      2 * ((n : ℤ) + 1) * defect D + (defect D : ℤ) * defect D := by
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
    have h4 : F D g = (#{a ∈ D | a + a - g ∈ D} : ℤ) := F_card D g
    rw [h4]
    have : n + 1 ≤ #Z + #{a ∈ D | a + a - g ∈ D} := by omega
    have : (n : ℤ) + 1 ≤ #Z + #{a ∈ D | a + a - g ∈ D} := by exact_mod_cast this
    linarith
  have h1 : (#Z : ℤ) * (F D g - 1) ≤ ∑ z ∈ Z, (∑ a ∈ D, |err D (a + a - z)| +
      ∑ t ∈ univ.erase g, ind D (z - t) * W D t) := by
    rw [← nsmul_eq_mul, ← Finset.sum_const]
    exact Finset.sum_le_sum fun z hz =>
      core D hk hn g z (mem_filter.mp hz).2.1 (mem_filter.mp hz).2.2
  have h2 : ∑ z ∈ Z, ∑ a ∈ D, |err D (a + a - z)| ≤ ((n : ℤ) + 1) * defect D := by
    calc _ ≤ ∑ z, ∑ a ∈ D, |err D (a + a - z)| :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
            fun _ _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _
      _ = ∑ a ∈ D, (defect D : ℤ) := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun a _ => ?_
          rw [sum_sub_left (fun g => |err D g|), abs_sum]
      _ = _ := by simp [hk]
  have h3 : ∑ z ∈ Z, ∑ t ∈ univ.erase g, ind D (z - t) * W D t ≤
      ((n : ℤ) + 1) * defect D + (defect D : ℤ) * defect D := by
    calc _ ≤ ∑ z, ind D (z - g) * ∑ t ∈ univ.erase g, ind D (z - t) * W D t := by
          have : ∀ z ∈ Z, ∑ t ∈ univ.erase g, ind D (z - t) * W D t =
              ind D (z - g) * ∑ t ∈ univ.erase g, ind D (z - t) * W D t := fun z hz => by
            simp [ind, (mem_filter.mp hz).2.1]
          rw [Finset.sum_congr rfl this]
          exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
            fun _ _ _ => mul_nonneg (ind_nonneg _ _) (Finset.sum_nonneg fun _ _ =>
              mul_nonneg (ind_nonneg _ _) (W_nonneg _ _))
      _ = ∑ t ∈ univ.erase g, W D t * (rep D (g - t) : ℤ) := by
          simp only [Finset.mul_sum]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun t _ => ?_
          rw [rep_sum, ← sum_ind_mul D (fun b => ind D (b + (g - t))), ← sum_add_right _ g,
            Finset.mul_sum]
          refine Finset.sum_congr rfl fun z _ => ?_
          rw [show z + g - g = z by abel, show z + g - t = z + (g - t) by abel]; ring
      _ ≤ ∑ t ∈ univ.erase g, (W D t + defect D * |err D (g - t)|) := by
          refine Finset.sum_le_sum fun t ht => ?_
          have hne : g - t ≠ 0 := sub_ne_zero.mpr (Finset.ne_of_mem_erase ht).symm
          rw [rep_eq D hk, ite_eq_right hne]
          have h1 := le_abs_self (err D (g - t))
          have h2 := W_le D t
          have h3 := W_nonneg D t
          have h4 := abs_nonneg (err D (g - t))
          nlinarith
      _ ≤ ∑ t, (W D t + defect D * |err D (g - t)|) :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun t _ _ =>
            add_nonneg (W_nonneg _ _) (mul_nonneg (by positivity) (abs_nonneg _))
      _ = _ := by
          rw [Finset.sum_add_distrib, sum_W D hk, ← Finset.mul_sum,
            sum_sub_left (fun g => |err D g|), abs_sum]
  rw [Finset.sum_add_distrib] at h1
  have : ((n : ℤ) + 1 - F D g) * (F D g - 1) ≤ (#Z : ℤ) * (F D g - 1) :=
    mul_le_mul_of_nonneg_right hcard (by linarith)
  linarith

lemma F_le (D : Finset G) {n : ℕ} (hk : #D = n + 1) (g : G) : F D g ≤ n + 1 := by
  calc F D g ≤ ∑ a ∈ D, (1 : ℤ) := Finset.sum_le_sum fun _ _ => ind_le _ _
    _ = _ := by simp [hk]

/-- Each translate contains all doubles or few of them. -/
lemma small_or_all (D : Finset G) {n : ℕ} (hk : #D = n + 1) (hn : Even n)
    (h : 8 * (defect D + 1) ^ 2 ≤ n + 1) (g : G) :
    F D g = n + 1 ∨ F D g ≤ 4 * defect D + 1 := by
  by_contra hcon
  push Not at hcon
  obtain ⟨h1, h2⟩ := hcon
  have h3 := lt_of_le_of_ne (F_le D hk g) h1
  have h' : 8 * ((defect D : ℤ) + 1) ^ 2 ≤ n + 1 := by exact_mod_cast h
  have he : (0 : ℤ) ≤ defect D := by positivity
  have hav := core_average D hk hn g (by linarith)
  have hpt : F D g - 1 ≤ (defect D : ℤ) * (defect D + 1) + defect D * (defect D + 2) := by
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
      have h5 : F D g = (#{a ∈ D | a + a - g ∈ D} : ℤ) := F_card D g
      have : (n : ℤ) + 1 ≤ #{a ∈ D | a + a - g ∈ D} := by exact_mod_cast h4
      linarith
    exact (core D hk hn g z hz hz').trans (core_point D g z)
  generalize (defect D : ℤ) = e at *
  generalize F D g = s at *
  have hK : ((n : ℤ) + 1) < 2 * s ∨ 2 * s ≤ n + 1 := by omega
  rcases hK with hK | hK
  · nlinarith
  · -- `(K - s)(s - 1) ≥ (K / 2)(4e + 1)`
    have h5 : ((n : ℤ) + 1) * (s - 1) ≤ 2 * ((n + 1 - s) * (s - 1)) := by nlinarith
    have h6 : ((n : ℤ) + 1) * (4 * e + 1) ≤ (n + 1) * (s - 1) :=
      mul_le_mul_of_nonneg_left (by linarith) (by linarith)
    nlinarith

lemma sum_F_sq (D : Finset G) {n : ℕ} (hk : #D = n + 1) :
    ((n : ℤ) + 1) ^ 2 + n * (n + 1) - (n + 1) * (defect D * (defect D + 1)) ≤
      ∑ t, F D t * F D t := by
  have h1 : ∑ t, F D t * F D t = ∑ a ∈ D, ∑ b ∈ D, (rep D (a + a - (b + b)) : ℤ) := by
    unfold F
    simp only [Finset.sum_mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [rep_sum, ← sum_ind_mul D (fun x => ind D (x + (a + a - (b + b)))), ← sum_sub_left _ (b + b)]
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [show a + a - (b + b - t) = t + (a + a - (b + b)) by abel,
      show b + b - (b + b - t) = t by abel]; ring
  have h2 : ∀ b ∈ D, ∑ a ∈ D, |err D (a + a - (b + b))| ≤ (defect D : ℤ) * (defect D + 1) := by
    intro b _
    have := core_point D 0 (b + b)
    have h3 : ∑ a ∈ D, |err D (a + a - (b + b))| =
        ∑ p, |err D p| * (#{x ∈ D | x + x = p + (b + b)} : ℤ) := by
      simp only [Finset.card_filter, Nat.cast_sum, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [Finset.sum_eq_single (a + a - (b + b))]
      · simp
      · intro c _ hb
        have : a + a ≠ c + (b + b) := fun h => hb (by rw [h]; abel)
        simp [this]
      · simp
    rw [h3, ← abs_sum, Finset.sum_mul]
    refine Finset.sum_le_sum fun p _ => mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
    rw [abs_sum]
    exact_mod_cast card_double_le D (p + (b + b))
  have h3 : ∑ b ∈ D, ((n + 1 : ℤ) + n - defect D * (defect D + 1)) ≤
      ∑ b ∈ D, ∑ a ∈ D, (rep D (a + a - (b + b)) : ℤ) := by
    refine Finset.sum_le_sum fun b hb => ?_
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
    have := h2 b hb
    linarith
  rw [h1, Finset.sum_comm]
  simp only [Finset.sum_const, hk, nsmul_eq_mul] at h3
  push_cast at h3
  linarith

/-- **Step 1.**  All doubles of elements of `D` lie in a single translate of `D`. -/
theorem exists_translate (D : Finset G) {n : ℕ} (hk : #D = n + 1) (hn : Even n)
    (h : 8 * (defect D + 1) ^ 2 ≤ n + 1) : ∃ g, ∀ a ∈ D, a + a - g ∈ D := by
  by_cases hex : ∃ g, F D g = n + 1
  · obtain ⟨g, hg⟩ := hex
    refine ⟨g, ?_⟩
    rw [F_card] at hg
    have h1 : #D ≤ #{a ∈ D | a + a - g ∈ D} := by rw [hk]; exact_mod_cast hg.ge
    have := Finset.eq_of_subset_of_card_le (Finset.filter_subset _ _) h1
    exact fun a ha => (Finset.filter_eq_self.mp this) a ha
  exfalso
  push Not at hex
  have hs : ∀ g, F D g ≤ 4 * defect D + 1 := fun g =>
    (small_or_all D hk hn h g).resolve_left (hex g)
  have h1 : ∑ t, F D t * F D t ≤
      ∑ t, (F D t + (4 * defect D + 1) * (F D t - 1 + W D t)) := by
    refine Finset.sum_le_sum fun t _ => ?_
    have h2 := hs t
    have h3 := one_sub_W_le D hk hn t
    have h4 := F_nonneg D t
    have h5 := W_nonneg D t
    have h6 : (0 : ℤ) ≤ defect D := by positivity
    by_cases h7 : F D t = 0
    · rw [h7]; rw [h7] at h3; nlinarith
    · have : 1 ≤ F D t := by omega
      nlinarith
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_sub_distrib,
    sum_F D hk, sum_W D hk] at h1
  simp only [Finset.sum_const, card_univ, nsmul_eq_mul, mul_one] at h1
  have h2 := card_group D hk
  have h3 := sum_F_sq D hk
  have h4 : ∑ g, err D g ≤ defect D := by
    rw [← abs_sum]; exact Finset.sum_le_sum fun g _ => le_abs_self _
  have h' : 8 * ((defect D : ℤ) + 1) ^ 2 ≤ n + 1 := by exact_mod_cast h
  have he : (0 : ℤ) ≤ defect D := by positivity
  generalize (defect D : ℤ) = e at *
  generalize ∑ g, err D g = ε at *
  generalize (Fintype.card G : ℤ) = v at *
  have h5 : ((n : ℤ) + 1) ^ 2 - v ≤ n + e := by linarith
  have h6 : (4 * e + 1) * (((n : ℤ) + 1) ^ 2 - v + (n + 1) * e) ≤
      (4 * e + 1) * (n + e + (n + 1) * e) := mul_le_mul_of_nonneg_left (by linarith) (by linarith)
  have h7 : (n : ℤ) * (n + 1) - (n + 1) * (e * (e + 1)) ≤ (4 * e + 1) * (n + e + (n + 1) * e) := by
    linarith
  have h8 : ((n : ℤ) + 1) * (n - e * (e + 1) - (4 * e + 1) * (e + 1)) ≤ (4 * e + 1) * (e - 1) := by
    linarith
  have h9 : 3 * e ^ 2 + 9 * e + 6 ≤ n - e * (e + 1) - (4 * e + 1) * (e + 1) := by nlinarith
  have h10 : ((n : ℤ) + 1) * (3 * e ^ 2 + 9 * e + 6) ≤ (4 * e + 1) * (e - 1) :=
    (mul_le_mul_of_nonneg_left h9 (by positivity)).trans h8
  nlinarith [mul_nonneg he he]

end PerfectGap

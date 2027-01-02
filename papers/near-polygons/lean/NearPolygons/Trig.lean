import Mathlib

/-!
# The sequence `W`, its roots and the weights

`W q x n` is the shifted Chebyshev sequence. For `k ≥ 2` the roots of `W 1 · k` are
`c j = 2 cos (π (j+1) / k)`, and `w j = (2/k) sin² (π (j+1) / k)` are the weights.
-/

open Finset Real

namespace NearPolygons

section ring
variable {R : Type*} [CommRing R]

def W (q x : R) : ℕ → R
  | 0 => 0
  | 1 => 1
  | n + 2 => x * W q x (n + 1) - q * W q x n

lemma W_succ (q x : R) (n : ℕ) : W q x (n + 2) = x * W q x (n + 1) - q * W q x n := rfl

lemma map_W {S : Type*} [CommRing S] (f : R →+* S) (q x : R) (n : ℕ) :
    f (W q x n) = W (f q) (f x) n := by
  induction n using Nat.twoStepInduction with
  | zero => simp [W]
  | one => simp [W]
  | more n h1 h2 => rw [W, W, map_sub, map_mul, map_mul, h1, h2]

lemma W_scale (s y : R) (n : ℕ) : W (s ^ 2) (s * y) (n + 1) = s ^ n * W 1 y (n + 1) := by
  induction n using Nat.twoStepInduction with
  | zero => simp [W]
  | one => simp [W]
  | more n h1 h2 =>
    rw [W_succ _ _ (n + 1), W_succ 1 y (n + 1), h1, h2]; ring
end ring

lemma W_sin (t : ℝ) (n : ℕ) : W 1 (2 * cos t) n * sin t = sin (n * t) := by
  induction n using Nat.twoStepInduction with
  | zero => simp [W]
  | one => simp [W]
  | more n h1 h2 =>
    have a : ((n + 2 : ℕ) : ℝ) * t = (n + 1 : ℕ) * t + t := by push_cast; ring
    have b : (n : ℝ) * t = (n + 1 : ℕ) * t - t := by push_cast; ring
    have h1' := h1
    rw [b, sin_sub] at h1'
    rw [a, sin_add, W_succ]
    linear_combination 2 * cos t * h2 - h1'

/-- The sum of `cos (i a)` over `i < k`, when `k a` is a multiple of `π`. -/
lemma sum_cos (k m : ℕ) (hk : 0 < k) (hm : 0 < m) (hm2 : m < 2 * k) :
    ∑ i ∈ range k, cos (i * (π * m / k)) = (1 - (-1) ^ m) / 2 := by
  set a := π * m / k with ha
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  have hs : 0 < sin (a / 2) := by
    apply sin_pos_of_pos_of_lt_pi
    · positivity
    · rw [ha, div_div, div_lt_iff₀ (by positivity)]
      have : (m : ℝ) < 2 * k := by exact_mod_cast hm2
      nlinarith [pi_pos]
  have tel : ∀ N : ℕ, 2 * sin (a / 2) * ∑ i ∈ range N, cos (i * a)
      = sin (N * a - a / 2) + sin (a / 2) := by
    intro N
    induction N with
    | zero => simp
    | succ N ih =>
      rw [sum_range_succ, mul_add, ih]
      have e1 : ((N + 1 : ℕ) : ℝ) * a - a / 2 = N * a + a / 2 := by push_cast; ring
      rw [e1, sin_add, sin_sub]; ring
  have h := tel k
  have e2 : (k : ℝ) * a = m * π := by rw [ha]; field_simp
  have e3 : sin (k * a - a / 2) = - (-1) ^ m * sin (a / 2) := by
    rw [e2, sin_sub, sin_nat_mul_pi, cos_nat_mul_pi]; ring
  rw [e3] at h
  have : 2 * sin (a / 2) * (∑ i ∈ range k, cos (i * a) - (1 - (-1) ^ m) / 2) = 0 := by
    rw [mul_sub, h]; ring
  have := (mul_eq_zero.1 this).resolve_left (by positivity)
  linarith

/-- Orthogonality of sines. -/
lemma sum_sin (k j l : ℕ) (hj : 0 < j) (hl : 0 < l) (hjk : j < k) (hlk : l < k) :
    ∑ i ∈ range k, sin (i * (π * j / k)) * sin (i * (π * l / k)) = if j = l then (k : ℝ) / 2 else 0 := by
  have main : ∀ j l : ℕ, 0 < j → l < k → j ≤ l →
      ∑ i ∈ range k, sin (i * (π * j / k)) * sin (i * (π * l / k))
        = if j = l then (k : ℝ) / 2 else 0 := by
    intro j l hj hlk hjl
    have e : ∀ i ∈ range k, sin (i * (π * j / k)) * sin (i * (π * l / k))
        = (cos (i * (π * (l - j : ℕ) / k)) - cos (i * (π * (l + j : ℕ) / k))) / 2 := by
      intro i _
      have e1 : (i : ℝ) * (π * (l - j : ℕ) / k) = i * (π * l / k) - i * (π * j / k) := by
        rw [Nat.cast_sub hjl]; ring
      have e2 : (i : ℝ) * (π * (l + j : ℕ) / k) = i * (π * l / k) + i * (π * j / k) := by
        push_cast; ring
      rw [e1, e2, cos_sub, cos_add]; ring
    rw [sum_congr rfl e, ← sum_div, sum_sub_distrib,
      sum_cos k (l + j) (by omega) (by omega) (by omega)]
    split_ifs with h
    · subst h
      have : (-1 : ℝ) ^ (j + j) = 1 := by rw [← two_mul, pow_mul]; norm_num
      simp [this]
    · rw [sum_cos k (l - j) (by omega) (by omega) (by omega)]
      have : (-1 : ℝ) ^ (l + j) = (-1) ^ (l - j) := by
        have : l + j = (l - j) + 2 * j := by omega
        rw [this, pow_add, pow_mul]; norm_num
      rw [this]; ring
  rcases le_total j l with h | h
  · exact main j l hj hlk h
  · have := main l j hl hjk h
    rw [show (if j = l then (k : ℝ) / 2 else 0) = if l = j then (k : ℝ) / 2 else 0 by
      simp only [eq_comm], ← this]
    exact sum_congr rfl fun _ _ => mul_comm _ _

/-- The angle of cluster `j`. -/
noncomputable def ang (k : ℕ) (j : Fin (k - 1)) : ℝ := π * (j + 1 : ℕ) / k

/-- The centre of cluster `j`, in units of `√z`. -/
noncomputable def c (k : ℕ) (j : Fin (k - 1)) : ℝ := 2 * cos (ang k j)

/-- The weight of cluster `j`. -/
noncomputable def w (k : ℕ) (j : Fin (k - 1)) : ℝ := 2 / k * sin (ang k j) ^ 2

variable {k : ℕ}

lemma ang_pos (j : Fin (k - 1)) : 0 < ang k j := by
  have : 0 < k := by have := j.2; omega
  unfold ang; positivity

lemma ang_lt (j : Fin (k - 1)) : ang k j < π := by
  have h := j.2
  have hk : (0 : ℝ) < k := by exact_mod_cast (by omega : 0 < k)
  have : ((j + 1 : ℕ) : ℝ) < k := by exact_mod_cast (by omega : (j : ℕ) + 1 < k)
  unfold ang
  rw [div_lt_iff₀ hk]
  exact mul_lt_mul_of_pos_left this pi_pos

lemma sin_ang_pos (j : Fin (k - 1)) : 0 < sin (ang k j) :=
  sin_pos_of_pos_of_lt_pi (ang_pos j) (ang_lt j)

lemma w_pos (j : Fin (k - 1)) : 0 < w k j := by
  have : 0 < k := by have := j.2; omega
  have := sin_ang_pos j
  unfold w; positivity

lemma ang_inj : Function.Injective (ang k) := by
  intro i j h
  have hk : (k : ℝ) ≠ 0 := by
    have := i.2
    exact_mod_cast (by omega : k ≠ 0)
  unfold ang at h
  rw [div_left_inj₀ hk] at h
  have := mul_left_cancel₀ pi_ne_zero h
  have : (i : ℕ) + 1 = j + 1 := by exact_mod_cast this
  exact Fin.ext (by omega)

lemma c_inj : Function.Injective (c k) := by
  intro i j h
  unfold c at h
  have := injOn_cos ⟨(ang_pos i).le, (ang_lt i).le⟩ ⟨(ang_pos j).le, (ang_lt j).le⟩
    (by linarith : cos (ang k i) = cos (ang k j))
  exact ang_inj this

lemma W_c (j : Fin (k - 1)) : W 1 (c k j) k = 0 := by
  have h := W_sin (ang k j) k
  have hk : (k : ℝ) ≠ 0 := by
    have := j.2
    exact_mod_cast (by omega : k ≠ 0)
  have e : (k : ℝ) * ang k j = (j + 1 : ℕ) * π := by unfold ang; field_simp
  rw [e, sin_nat_mul_pi] at h
  exact (mul_eq_zero.1 h).resolve_right (sin_ang_pos j).ne'

/-- The values of `W` at the centres are orthogonal. -/
lemma orth (j l : Fin (k - 1)) :
    w k j * ∑ i : Fin (k - 1), W 1 (c k j) (i + 1) * W 1 (c k l) (i + 1)
      = if j = l then 1 else 0 := by
  have hj := j.2
  have hl := l.2
  have hk : (k : ℝ) ≠ 0 := by exact_mod_cast (by omega : k ≠ 0)
  have h := sum_sin k (j + 1) (l + 1) (by omega) (by omega) (by omega) (by omega)
  have e : k = (k - 1) + 1 := by omega
  have h2 : ∑ i ∈ range k, sin (i * (π * (j + 1 : ℕ) / k)) * sin (i * (π * (l + 1 : ℕ) / k))
      = (∑ i : Fin (k - 1), W 1 (c k j) (i + 1) * W 1 (c k l) (i + 1))
        * (sin (ang k j) * sin (ang k l)) := by
    rw [Fin.sum_univ_eq_sum_range (fun i => W 1 (c k j) (i + 1) * W 1 (c k l) (i + 1)) (k - 1),
      sum_mul]
    have e' : range k = range (k - 1 + 1) := by rw [← e]
    rw [e', sum_range_succ']
    simp only [Nat.cast_zero, zero_mul, sin_zero, add_zero]
    refine sum_congr rfl fun i _ => ?_
    change sin (((i + 1 : ℕ) : ℝ) * ang k j) * sin (((i + 1 : ℕ) : ℝ) * ang k l) = _
    rw [← W_sin, ← W_sin]
    change W 1 (c k j) (i + 1) * _ * (W 1 (c k l) (i + 1) * _) = _
    ring
  rw [h2] at h
  have sj := (sin_ang_pos j).ne'
  have sl := (sin_ang_pos l).ne'
  by_cases hjl : j = l
  · subst hjl
    simp only [ite_true] at h ⊢
    unfold w
    have : 2 / (k : ℝ) * sin (ang k j) ^ 2 * (∑ i : Fin (k - 1), W 1 (c k j) (i + 1) * W 1 (c k j) (i + 1))
        = 2 / k * ((∑ i : Fin (k - 1), W 1 (c k j) (i + 1) * W 1 (c k j) (i + 1))
          * (sin (ang k j) * sin (ang k j))) := by ring
    rw [this, h]; field_simp
  · rw [ite_eq_right (by intro h; exact hjl (Fin.ext (by omega)))] at h
    rw [ite_eq_right hjl, (mul_eq_zero.1 h).resolve_right (mul_ne_zero sj sl), mul_zero]

/-- The weights add up to one. -/
lemma sum_w (hk : 2 ≤ k) : ∑ j, w k j = 1 := by
  classical
  let B : Matrix (Fin (k - 1)) (Fin (k - 1)) ℝ := fun j i => W 1 (c k j) (i + 1)
  let D : Matrix (Fin (k - 1)) (Fin (k - 1)) ℝ := fun i j => w k j * W 1 (c k j) (i + 1)
  have h1 : B * D = 1 := by
    ext j l
    have := orth l j
    rw [Matrix.mul_apply, Matrix.one_apply]
    simp only [B, D]
    rw [show (if j = l then (1 : ℝ) else 0) = if l = j then 1 else 0 by simp only [eq_comm], ← this,
      mul_sum]
    exact sum_congr rfl fun _ _ => by ring
  have h2 : D * B = 1 := mul_eq_one_comm.1 h1
  have h3 := congrFun (congrFun h2 ⟨0, by omega⟩) ⟨0, by omega⟩
  rw [Matrix.mul_apply, Matrix.one_apply, ite_eq_left rfl] at h3
  simpa [B, D, W] using h3

/-- Recover a distribution on clusters from its moments against `W`. -/
lemma invert (N : Fin (k - 1) → ℝ) (j : Fin (k - 1)) :
    N j = w k j * ∑ i : Fin (k - 1), W 1 (c k j) (i + 1) * ∑ l, N l * W 1 (c k l) (i + 1) := by
  have : ∀ l, w k j * ∑ i : Fin (k - 1), W 1 (c k j) (i + 1) * (N l * W 1 (c k l) (i + 1))
      = if j = l then N l else 0 := by
    intro l
    have h := orth j l
    have e : w k j * ∑ i : Fin (k - 1), W 1 (c k j) (i + 1) * (N l * W 1 (c k l) (i + 1))
        = N l * (w k j * ∑ i : Fin (k - 1), W 1 (c k j) (i + 1) * W 1 (c k l) (i + 1)) := by
      rw [mul_sum, mul_sum, mul_sum]; exact sum_congr rfl fun _ _ => by ring
    rw [e, h]; split_ifs <;> simp
  have e : ∑ i : Fin (k - 1), W 1 (c k j) (i + 1) * ∑ l, N l * W 1 (c k l) (i + 1)
      = ∑ l, ∑ i : Fin (k - 1), W 1 (c k j) (i + 1) * (N l * W 1 (c k l) (i + 1)) := by
    rw [sum_comm]; exact sum_congr rfl fun i _ => mul_sum _ _ _
  rw [e, mul_sum, sum_congr rfl fun l _ => this l]
  simp

/-- The middle cluster, at angle `π ⌊k/2⌋ / k`. -/
def mid (k : ℕ) (hk : 2 ≤ k) : Fin (k - 1) := ⟨k / 2 - 1, by omega⟩

lemma sin_mid_lt (hk : 2 ≤ k) (j : Fin (k - 1)) (h1 : (j : ℕ) + 1 ≠ k / 2)
    (h2 : (j : ℕ) + 1 ≠ k - k / 2) : sin (ang k j) < sin (ang k (mid k hk)) := by
  have hj := j.2
  have hk' : (0 : ℝ) < k := by exact_mod_cast (by omega : 0 < k)
  have em : ang k (mid k hk) = π * (k / 2 : ℕ) / k := by
    unfold ang mid
    rw [show k / 2 - 1 + 1 = k / 2 by omega]
  have hmid : ang k (mid k hk) ≤ π / 2 := by
    rw [em, div_le_iff₀ hk']
    have : ((k / 2 : ℕ) : ℝ) * 2 ≤ k := by exact_mod_cast Nat.div_mul_le_self k 2
    nlinarith [pi_pos]
  have key : ∀ m : ℕ, 0 < m → m < k / 2 → sin (π * m / k) < sin (ang k (mid k hk)) := by
    intro m hm hmk
    have h3 : π * m / k < ang k (mid k hk) := by
      rw [em]
      have : (m : ℝ) < (k / 2 : ℕ) := by exact_mod_cast hmk
      gcongr
    have h4 : 0 < π * m / k := by positivity
    exact sin_lt_sin_of_lt_of_le_pi_div_two (by linarith [pi_pos]) hmid h3
  rcases lt_or_ge ((j : ℕ) + 1) (k / 2) with h | h
  · exact key (j + 1) (by omega) h
  · have h3 := key (k - (j + 1)) (by omega) (by omega)
    have : π * ((k - (j + 1) : ℕ) : ℝ) / k = π - ang k j := by
      unfold ang
      rw [Nat.cast_sub (by omega)]; field_simp
    rwa [this, sin_pi_sub] at h3

lemma w_lt_mid (hk : 2 ≤ k) (j : Fin (k - 1)) (h1 : (j : ℕ) + 1 ≠ k / 2)
    (h2 : (j : ℕ) + 1 ≠ k - k / 2) : w k j < w k (mid k hk) := by
  have hk' : (0 : ℝ) < k := by exact_mod_cast (by omega : 0 < k)
  have := sin_mid_lt hk j h1 h2
  have := sin_ang_pos j
  unfold w; gcongr

/-- The weights are not all equal. -/
lemma energy_pos (hk : 4 ≤ k) : 1 < ((k : ℝ) - 1) * ∑ j, w k j ^ 2 := by
  have hs := sum_w (k := k) (by omega)
  set m : ℝ := 1 / (k - 1) with hm
  have hk1 : (0 : ℝ) < k - 1 := by
    have : (4 : ℝ) ≤ k := by exact_mod_cast hk
    linarith
  have hlt := w_lt_mid (k := k) (by omega) ⟨0, by omega⟩ (by simp; omega) (by simp; omega)
  have hpos : 0 < ∑ j, (w k j - m) ^ 2 := by
    refine sum_pos' (fun _ _ => sq_nonneg _) ?_
    by_cases h0 : w k ⟨0, by omega⟩ = m
    · exact ⟨mid k (by omega), mem_univ _, by
        have : w k (mid k (by omega)) - m ≠ 0 := by rw [← h0]; linarith
        positivity⟩
    · exact ⟨⟨0, by omega⟩, mem_univ _, by
        have := sub_ne_zero.2 h0
        positivity⟩
  have e : ∑ j, (w k j - m) ^ 2 = ∑ j, w k j ^ 2 - m := by
    have : ∀ j, (w k j - m) ^ 2 = w k j ^ 2 - 2 * m * w k j + m ^ 2 := fun j => by ring
    simp_rw [this]
    rw [sum_add_distrib, sum_sub_distrib, ← mul_sum, hs]
    simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    rw [Nat.cast_sub (by omega), hm]; field_simp; push_cast; ring
  rw [e] at hpos
  have h3 : m < ∑ j, w k j ^ 2 := by linarith
  rw [hm, div_lt_iff₀ hk1] at h3
  linarith

open Polynomial in
lemma W_monic (n : ℕ) : (W 1 (X : ℝ[X]) (n + 1)).Monic ∧ (W 1 (X : ℝ[X]) (n + 1)).natDegree = n := by
  induction n using Nat.twoStepInduction with
  | zero => simp [W]
  | one => simp [W, monic_X]
  | more n h1 h2 =>
    have h3 : (X * W 1 (X : ℝ[X]) (n + 1 + 1)).Monic := monic_X.mul h2.1
    have h4 : (X * W 1 (X : ℝ[X]) (n + 1 + 1)).natDegree = n + 2 := by
      rw [monic_X.natDegree_mul h2.1, h2.2, natDegree_X]; omega
    have h5 : (1 * W 1 (X : ℝ[X]) (n + 1)).degree < (X * W 1 (X : ℝ[X]) (n + 1 + 1)).degree := by
      rw [one_mul, degree_eq_natDegree h1.1.ne_zero, degree_eq_natDegree h3.ne_zero, h1.2, h4]
      exact_mod_cast (by omega : n < n + 2)
    rw [W_succ]
    exact ⟨h3.sub_of_left h5, by rw [natDegree_sub_eq_left_of_natDegree_lt (natDegree_lt_natDegree
      (by rw [one_mul]; exact h1.1.ne_zero) h5), h4]⟩

open Polynomial in
/-- `W 1 y k` is the product of the distances to the centres. -/
lemma W_prod (hk : 2 ≤ k) (y : ℝ) : W 1 y k = ∏ j, (y - c k j) := by
  have hm := W_monic (k - 1)
  rw [show k - 1 + 1 = k by omega] at hm
  have ev : ∀ x : ℝ, (W 1 (X : ℝ[X]) k).eval x = W 1 x k := by
    intro x
    have := map_W (evalRingHom x) 1 (X : ℝ[X]) k
    simpa using this
  have h2 : W 1 (X : ℝ[X]) k = ∏ j : Fin (k - 1), (X - C (c k j)) := by
    refine (eq_of_monic_of_dvd_of_natDegree_le (monic_prod_of_monic _ _ fun i _ => monic_X_sub_C _)
      hm.1 ?_ ?_)
    · refine Finset.prod_dvd_of_coprime ?_ fun i _ => dvd_iff_isRoot.2 ?_
      · intro i _ j _ hij
        exact pairwise_coprime_X_sub_C c_inj hij
      · rw [IsRoot.def, ev, W_c]
    · rw [hm.2, natDegree_prod_of_monic _ _ fun i _ => monic_X_sub_C _]; simp
  rw [← ev, h2, eval_prod]; simp

/-- Where `W 1 y k` is small, `y` is close to a centre. -/
lemma near_centre (hk : 2 ≤ k) : ∃ K > 0, ∀ y : ℝ, ∃ j, |y - c k j| ≤ K * |W 1 y k| := by
  have : Nonempty (Fin (k - 1)) := ⟨⟨0, by omega⟩⟩
  obtain ⟨g, hg, hgap⟩ : ∃ g > 0, ∀ i j, i ≠ j → g ≤ |c k i - c k j| := by
    by_cases h : ∃ p : Fin (k - 1) × Fin (k - 1), p.1 ≠ p.2
    · obtain ⟨p, hp, hmin⟩ := exists_min_image
        (univ.filter fun p : Fin (k - 1) × Fin (k - 1) => p.1 ≠ p.2)
        (fun p => |c k p.1 - c k p.2|) (by obtain ⟨p, hp⟩ := h; exact ⟨p, by simpa using hp⟩)
      refine ⟨_, abs_pos.2 (sub_ne_zero.2 fun e => (mem_filter.1 hp).2 (c_inj e)), fun i j hij => ?_⟩
      exact hmin (i, j) (by simpa using hij)
    · push Not at h
      exact ⟨1, one_pos, fun i j hij => absurd (h (i, j)) hij⟩
  refine ⟨(2 / g) ^ (k - 2), by positivity, fun y => ?_⟩
  obtain ⟨j, -, hj⟩ := exists_min_image univ (fun j => |y - c k j|) univ_nonempty
  refine ⟨j, ?_⟩
  have h1 : ∀ i ∈ univ.erase j, g / 2 ≤ |y - c k i| := by
    intro i hi
    have a := hgap i j (ne_of_mem_erase hi)
    have b := hj i (mem_univ _)
    have : |c k i - c k j| ≤ |y - c k i| + |y - c k j| := by
      rw [abs_sub_comm y (c k i)]
      have := abs_add_le (c k i - y) (y - c k j)
      simpa using this
    linarith
  have h2 : |W 1 y k| = |y - c k j| * ∏ i ∈ univ.erase j, |y - c k i| := by
    rw [W_prod hk, abs_prod]; exact (mul_prod_erase _ (fun i => |y - c k i|) (mem_univ j)).symm
  have h3 : (g / 2) ^ (k - 2) ≤ ∏ i ∈ univ.erase j, |y - c k i| := by
    have := prod_le_prod₀ (s := univ.erase j) (f := fun _ => g / 2) (g := fun i => |y - c k i|)
      (fun i _ => by positivity) h1
    rw [prod_const, card_erase_of_mem (mem_univ j), card_univ, Fintype.card_fin,
      show k - 1 - 1 = k - 2 by omega] at this
    exact this
  rw [h2]
  have h4 : (2 / g) ^ (k - 2) * (g / 2) ^ (k - 2) = 1 := by
    rw [← mul_pow]; field_simp; simp
  calc |y - c k j| = (2 / g) ^ (k - 2) * (|y - c k j| * (g / 2) ^ (k - 2)) := by
        linear_combination -|y - c k j| * h4
    _ ≤ _ := by gcongr

end NearPolygons

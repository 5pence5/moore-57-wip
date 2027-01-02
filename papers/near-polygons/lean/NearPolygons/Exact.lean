import NearPolygons.MatrixMain
import Mathlib.NumberTheory.Niven

/-!
# No gap at all: then `k` is 4 or 6

This is the case of equal orders in the theorem of Feit and Higman, for large degree. The proof is the
last step of `integral`, with the first cluster in place of the middle one.
-/

open Finset Polynomial Matrix

namespace NearPolygons

lemma c_rational {k : ℕ} (hk : 4 ≤ k) (q : ℚ) (h : c k ⟨0, by omega⟩ ^ 2 = q) : k = 4 ∨ k = 6 := by
  have hk0 : (k : ℝ) ≠ 0 := by exact_mod_cast (by omega : k ≠ 0)
  have hkq : (k : ℚ) ≠ 0 := by exact_mod_cast (by omega : k ≠ 0)
  have h1 : Real.cos (((2 / k : ℚ) : ℝ) * Real.pi) = ((q / 2 - 1 : ℚ) : ℝ) := by
    have h2 : ((2 / k : ℚ) : ℝ) * Real.pi = 2 * ang k ⟨0, by omega⟩ := by
      unfold ang; push_cast; field_simp
    rw [h2, Real.cos_two_mul]
    unfold c at h
    push_cast; linarith
  have h3 := niven_angle_div_pi_eq ⟨_, h1⟩ ⟨by positivity, by
    rw [div_le_one (by positivity)]; exact_mod_cast (by omega : 2 ≤ k)⟩
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at h3
  rcases h3 with h3 | h3 | h3 | h3 | h3 <;> field_simp at h3
  · norm_num at h3
  · right; have : (k : ℚ) = 6 := by linarith
    exact_mod_cast this
  · left; have : (k : ℚ) = 4 := by linarith
    exact_mod_cast this
  · have : (k : ℚ) = 3 := by linarith
    have : k = 3 := by exact_mod_cast this
    omega
  · have : k = 2 := by exact_mod_cast h3.symm
    omega

set_option maxHeartbeats 1000000 in
theorem exact_main {k : ℕ} (hk : 4 ≤ k) (K : ℕ) :
    ∃ Z ≥ 2, ∀ {V : Type*} [Fintype V] [DecidableEq V] {z : ℕ} {A J : Matrix V V ℤ} {s : ℤ}, Z ≤ z →
    NearData k 1 K z A J 0 s → k = 4 ∨ k = 6 := by
  classical
  have hk2 : 2 ≤ k := by omega
  obtain ⟨D, hD, hex⟩ := exists_clu (k := k) (by omega) 1
  obtain ⟨C₁, hC₁, hsl⟩ := slice (k := k) (by omega) 1 K D hD 1
  let j₀ : Fin (k - 1) := ⟨0, by omega⟩
  -- the gap between the first weight and the others
  obtain ⟨g, hg, hgw, hgap⟩ : ∃ g > 0, g ≤ w k j₀ ∧ ∀ j, w k j ≠ w k j₀ → g ≤ |w k j - w k j₀| := by
    by_cases he : ∃ j, w k j ≠ w k j₀
    · obtain ⟨j, hj, hmin⟩ := exists_min_image (univ.filter fun j => w k j ≠ w k j₀) (fun j => |w k j - w k j₀|)
        (by obtain ⟨j, hj⟩ := he; exact ⟨j, by simpa using hj⟩)
      have hj := (mem_filter.1 hj).2
      refine ⟨min (w k j₀) |w k j - w k j₀|, lt_min (w_pos _) (abs_pos.2 (sub_ne_zero.2 hj)), min_le_left _ _,
        fun i hi => (min_le_right _ _).trans (hmin i (by simpa using hi))⟩
    · push Not at he
      exact ⟨w k j₀, w_pos _, le_rfl, fun j hj => absurd (he j) hj⟩
  obtain ⟨ι, hι, hinj⟩ := W_inj k hk2
  obtain ⟨Z₁, hZ12, hZ₁⟩ := small 2 (g / 16) (by positivity)
  obtain ⟨Z₂, -, hZ₂⟩ := small C₁ (g / 16) (by positivity)
  obtain ⟨Z₃, -, hZ₃⟩ := small D ι hι
  refine ⟨max Z₁ (max Z₂ Z₃), hZ12.trans (le_max_left _ _), ?_⟩
  intro V _ _ z A J s hz DD
  have hz1 : Z₁ ≤ z := (le_max_left _ _).trans hz
  have hz2 : Z₂ ≤ z := ((le_max_left _ _).trans (le_max_right _ _)).trans hz
  have hz3 : Z₃ ≤ z := ((le_max_right _ _).trans (le_max_right _ _)).trans hz
  have hz22 : 2 ≤ z := hZ12.trans hz1
  have hz0 : (0 : ℝ) < z := by exact_mod_cast (by omega : 0 < z)
  have hne : Nonempty V := by
    refine Fintype.card_pos_iff.1 (lt_of_lt_of_le ?_ DD.card_ge)
    exact pow_pos (by omega) _
  obtain ⟨θ, μ, T, S⟩ := DD.spec
  obtain ⟨cl, hcl, hcc⟩ := hex (by omega) S
  have hnz := S.card_z (by omega) (by omega)
  set n : ℝ := (Fintype.card V : ℝ) with hn
  have hn0 : 0 < n := by linarith
  have h2n : 2 ≤ g / 16 * n := by
    have b := (hZ₁ z hz1).2.2
    rw [div_le_iff₀ hz0] at b
    exact b.trans (by gcongr)
  set r := √(z : ℝ) with hr
  have hr1 : 1 ≤ r := Real.one_le_sqrt.2 (by exact_mod_cast (by omega : 1 ≤ z))
  have hr0 : 0 < r := by linarith
  have hr2 : r ^ 2 = z := Real.sq_sqrt (by positivity)
  have hμ0 : ∀ v, μ v = 0 := by
    have h := S.sq 0
    simp at h
    have h1 := (sum_eq_zero_iff_of_nonneg fun v _ => sq_nonneg (μ v)).1 h.symm
    intro v
    exact pow_eq_zero_iff two_ne_zero |>.1 (h1 v (mem_univ v))
  -- the eigenvalues are exactly the centres
  have hθ : ∀ v, v ∉ T → θ v = r * c k (cl v) := by
    intro v hv
    have h1 := S.hμ v hv
    rw [hμ0 v] at h1
    have h2 : W (z : ℝ) (θ v) k = 0 := by
      have hs1 := S.hs
      rcases mul_eq_zero.1 h1.symm with h3 | h3
      · exfalso; rw [neg_eq_zero] at h3; rw [h3] at hs1; simp at hs1
      · exact h3
    have h3 := W_scale r (θ v / r) (k - 1)
    rw [hr2, mul_div_cancel₀ _ hr0.ne', show k - 1 + 1 = k by omega, h2] at h3
    have h4 : W 1 (θ v / r) k = 0 := (mul_eq_zero.1 h3.symm).resolve_left (by positivity)
    have h5 : |θ v / r - c k (cl v)| ≤ ι := by
      have e : θ v / r - c k (cl v) = (θ v - r * c k (cl v)) / r := by field_simp
      rw [e, abs_div, abs_of_pos hr0]
      have hDr : D / r ^ (k - 2) ≤ D / r := by
        have : r ^ 1 ≤ r ^ (k - 2) := pow_le_pow_right₀ hr1 (by omega)
        rw [pow_one] at this
        gcongr
      calc _ ≤ |θ v - r * c k (cl v)| := div_le_self (abs_nonneg _) hr1
        _ ≤ D / r := (hcl v hv).trans hDr
        _ ≤ _ := (hZ₃ z hz3).1
    have h6 := hinj (cl v) _ _ h5 (by simpa using hι.le) (h4.trans (W_c (cl v)).symm)
    field_simp at h6; linarith
  let N : Fin (k - 1) → ℝ := fun j => (((univ \ T).filter fun v => cl v = j).card : ℝ)
  have hN : ∀ j, |N j - w k j * n| ≤ 3 * (g / 16) * n := by
    intro j
    have h := hsl (by omega) S hcl j
    simp only [eval_one, sum_const, nsmul_eq_mul, mul_one] at h
    have h2 : C₁ * n / √z ≤ g / 16 * n := by
      rw [mul_div_right_comm]; exact mul_le_mul_of_nonneg_right (hZ₂ z hz2).1 hn0.le
    have h4 : ((univ \ T).card : ℝ) = n - 2 := by
      rw [cast_card_sdiff (subset_univ T), S.cardT, card_univ]; push_cast; rfl
    rw [h4, abs_le] at h
    have h5 := w_le_one (k := k) hk2 j
    have h6 := w_pos j
    rw [abs_le]
    constructor <;> nlinarith [h.1, h.2]
  have hv : ∃ v, v ∉ T ∧ cl v = j₀ := by
    have h1 := (abs_le.1 (hN j₀)).1
    have h2 : g * n ≤ w k j₀ * n := by gcongr
    have h3 : 0 < N j₀ := by nlinarith [mul_pos hg hn0]
    have h3' : (0 : ℝ) < (((univ \ T).filter fun v => cl v = j₀).card : ℝ) := h3
    obtain ⟨v, hv⟩ := card_pos.1 (by exact_mod_cast h3' : 0 < ((univ \ T).filter fun v => cl v = j₀).card)
    exact ⟨v, (Finset.mem_sdiff.1 (mem_filter.1 hv).1).2, (mem_filter.1 hv).2⟩
  obtain ⟨v, hvT, hvc⟩ := hv
  have hcount : ∀ u, u ∉ T → N (cl u) ≤ (univ.filter fun x => θ x = θ u).card ∧
      ((univ.filter fun x => θ x = θ u).card : ℝ) - 2 ≤ N (cl u) := by
    intro u hu
    constructor
    · refine Nat.cast_le.2 (card_le_card fun x hx => ?_)
      obtain ⟨h1, h2⟩ := mem_filter.1 hx
      refine mem_filter.2 ⟨mem_univ _, ?_⟩
      rw [hθ x (Finset.mem_sdiff.1 h1).2, hθ u hu, h2]
    · refine (card_sdiff_le S fun x => θ x = θ u).trans ?_
      refine Nat.cast_le.2 (card_le_card fun x hx => ?_)
      obtain ⟨h1, h2⟩ := mem_filter.1 hx
      exact mem_filter.2 ⟨h1, hcc _ _ h2⟩
  have hθint : IsIntegral ℤ (θ v) := by
    obtain ⟨R, hR, hRe⟩ := S.pA
    refine ⟨R, hR, ?_⟩
    have : aeval (θ v) R = 0 := by
      rw [← eval_map_cast, hRe, eval_prod]; exact prod_eq_zero (mem_univ v) (by simp)
    exact this
  have hgn : 0 < g * n := mul_pos hg hn0
  obtain ⟨M, hM⟩ := sq_int hθint (by
    intro y hy
    obtain ⟨u₀, hu₀, -, hmult⟩ := S.conj v y hy
    have hmult : ((univ.filter fun j => θ j = θ v).card : ℝ) = (univ.filter fun j => θ j = θ u₀).card := by
      exact_mod_cast hmult
    have a1 := hcount v hvT
    rw [hvc] at a1
    have a2 := abs_le.1 (hN j₀)
    have a3 : g * n ≤ w k j₀ * n := by gcongr
    have h1 := card_sdiff_le S (fun u => θ u = θ u₀)
    have h2 : (0 : ℝ) < ((univ \ T).filter fun u => θ u = θ u₀).card := by linarith [a1.1, a2.1]
    obtain ⟨u, hu⟩ := card_pos.1 (by exact_mod_cast h2)
    obtain ⟨huT, huu⟩ := mem_filter.1 hu
    have huT := (Finset.mem_sdiff.1 huT).2
    have a4 := hcount u huT
    rw [huu] at a4
    have a5 := abs_le.1 (hN (cl u))
    have hwe : w k (cl u) = w k j₀ := by
      by_contra hne
      have h3 := hgap _ hne
      have h4 : g * n ≤ |w k (cl u) * n - w k j₀ * n| := by
        rw [← sub_mul, abs_mul, abs_of_pos hn0]; gcongr
      have h5 : |w k (cl u) * n - w k j₀ * n| ≤ 10 * (g / 16) * n := by
        rw [abs_le]; constructor <;> linarith [a1.1, a1.2, a2.1, a2.2, a4.1, a4.2, a5.1, a5.2]
      linarith
    have hce : c k (cl u) ^ 2 = c k j₀ ^ 2 := by
      have hk' : (0 : ℝ) < 2 / k := by
        have : (0 : ℝ) < k := by exact_mod_cast (by omega : 0 < k)
        positivity
      unfold w at hwe
      have h3 := mul_left_cancel₀ hk'.ne' hwe
      unfold c
      have a := Real.sin_sq_add_cos_sq (ang k (cl u))
      have b := Real.sin_sq_add_cos_sq (ang k j₀)
      linear_combination 4 * a - 4 * b - 4 * h3
    have : θ u₀ ^ 2 = θ v ^ 2 := by
      rw [← huu, hθ u huT, hθ v hvT, hvc, mul_pow, mul_pow, hce]
    rw [hu₀, ← Complex.ofReal_pow, ← Complex.ofReal_pow, this]
    simp)
  rw [hθ v hvT, hvc, mul_pow, hr2] at hM
  refine c_rational hk (M / z) ?_
  push_cast
  rw [eq_div_iff hz0.ne']
  linarith

end NearPolygons

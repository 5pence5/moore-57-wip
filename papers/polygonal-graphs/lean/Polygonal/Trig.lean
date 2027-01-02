import Polygonal.Ineq

/-! # The numbers `U n = sin (n θ) / sin θ` for `θ = 2π/m`, and finite rings that keep them apart -/
namespace Polygonal
open Real

lemma U_map {A B : Type*} [CommRing A] [CommRing B] (σ : A →+* B) (q : A) (n : ℕ) :
    σ (U q n) = U (σ q) n := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n with
    | 0 => simp [U]
    | 1 => simp [U]
    | n + 2 => simp only [U, map_sub, map_mul]; rw [ih _ (by omega), ih _ (by omega)]

lemma U_mul_sin (θ : ℝ) (n : ℕ) : U (2 * cos θ) n * sin θ = sin (n * θ) := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n with
    | 0 => simp [U]
    | 1 => simp [U]
    | n + 2 =>
      have h1 := ih (n + 1) (by omega)
      have h0 := ih n (by omega)
      simp only [U]
      have e1 : ((n + 2 : ℕ) : ℝ) * θ = (n + 1 : ℕ) * θ + θ := by push_cast; ring
      have e0 : (n : ℝ) * θ = (n + 1 : ℕ) * θ - θ := by push_cast; ring
      rw [e0, sin_sub] at h0
      rw [e1, sin_add]
      linear_combination (2 * cos θ) * h1 - h0

/-- the angle -/
noncomputable def ang (m : ℕ) : ℝ := 2 * π / m
noncomputable def qr (m : ℕ) : ℝ := 2 * cos (ang m)

variable {m : ℕ}

lemma ang_mul (hm : 3 ≤ m) : (m : ℝ) * ang m = 2 * π := by
  have : (m : ℝ) ≠ 0 := by positivity
  unfold ang; field_simp

lemma ang_pos (hm : 3 ≤ m) : 0 < ang m := by unfold ang; positivity

lemma ang_lt (hm : 3 ≤ m) : ang m < π := by
  have h := ang_mul hm
  have h3 : (3 : ℝ) ≤ m := by exact_mod_cast hm
  nlinarith [ang_pos hm, pi_pos]

lemma sin_ang_pos (hm : 3 ≤ m) : 0 < sin (ang m) := sin_pos_of_pos_of_lt_pi (ang_pos hm) (ang_lt hm)

lemma U_pos (hm : 3 ≤ m) {s : ℕ} (h1 : 1 ≤ s) (h2 : 2 * s < m) : 0 < U (qr m) s := by
  have h := U_mul_sin (ang m) s
  have hp : 0 < sin (s * ang m) := by
    apply sin_pos_of_pos_of_lt_pi
    · have : (0:ℝ) < s := by exact_mod_cast h1
      exact mul_pos this (ang_pos hm)
    · have : (2 * s : ℝ) < m := by exact_mod_cast h2
      nlinarith [ang_mul hm, ang_pos hm]
  rw [← h] at hp
  exact pos_of_mul_pos_left hp (sin_ang_pos hm).le

lemma sin_half_pos (hm : 3 ≤ m) : 0 < sin (ang m / 2) :=
  sin_pos_of_pos_of_lt_pi (by linarith [ang_pos hm]) (by linarith [ang_lt hm, ang_pos hm])
lemma cos_half_pos (hm : 3 ≤ m) : 0 < cos (ang m / 2) :=
  cos_pos_of_mem_Ioo ⟨by linarith [ang_pos hm, pi_pos], by linarith [ang_lt hm]⟩

/-- sum of two values -/
lemma U_add (_ : 3 ≤ m) (a b : ℕ) :
    (U (qr m) (a + b) + U (qr m) a) * sin (ang m)
      = 2 * sin ((2 * a + b) * (ang m / 2)) * cos (b * (ang m / 2)) := by
  rw [add_mul, qr, U_mul_sin, U_mul_sin, sin_add_sin]
  push_cast
  congr 3 <;> ring_nf

lemma W_ge (hm : 3 ≤ m) {s : ℕ} (h : 2 * (s + 1) ≤ m) : 1 ≤ W (qr m) s := by
  have h0 := U_add hm s 1
  have hs2 : sin (ang m) = 2 * sin (ang m / 2) * cos (ang m / 2) := by
    rw [← sin_two_mul]; ring_nf
  have hc := cos_half_pos hm
  have hs := sin_half_pos hm
  have hh : (2 * (s + 1) : ℝ) ≤ m := by exact_mod_cast h
  have ha := ang_pos hm
  have hm' := ang_mul hm
  have key : sin (ang m / 2) ≤ sin ((2 * s + 1) * (ang m / 2)) := by
    have hs0 : (0 : ℝ) ≤ s := by positivity
    rcases le_total ((2 * s + 1) * (ang m / 2)) (π / 2) with h1 | h1
    · apply sin_le_sin_of_le_of_le_pi_div_two _ h1
      · nlinarith
      · linarith [pi_pos]
    · rw [← sin_pi_sub ((2 * s + 1) * (ang m / 2))]
      apply sin_le_sin_of_le_of_le_pi_div_two
      · linarith [pi_pos]
      · linarith
      · nlinarith
  have e : W (qr m) s * sin (ang m / 2) = sin ((2 * s + 1) * (ang m / 2)) := by
    have : W (qr m) s * sin (ang m) = 2 * sin ((2 * s + 1) * (ang m / 2)) * cos (ang m / 2) := by
      have := h0; push_cast at this; rw [one_mul] at this; exact this
    rw [hs2] at this
    have h2 : (2 * cos (ang m / 2)) ≠ 0 := by positivity
    apply mul_right_cancel₀ h2
    linear_combination this
  by_contra hlt
  push Not at hlt
  nlinarith

lemma U_sum_pos (hm : 3 ≤ m) {a b : ℕ} (hb : b ≤ 1) (h0 : 0 < 2 * a + b) (h : 2 * a + b < m) :
    0 < U (qr m) (a + b) + U (qr m) a := by
  have e := U_add hm a b
  have h1 : 0 < sin ((2 * a + b) * (ang m / 2)) := by
    apply sin_pos_of_pos_of_lt_pi
    · have : (0 : ℝ) < 2 * a + b := by exact_mod_cast h0
      exact mul_pos this (by linarith [ang_pos hm])
    · have : (2 * a + b : ℝ) < m := by exact_mod_cast h
      nlinarith [ang_mul hm, ang_pos hm]
  have h2 : 0 < cos (b * (ang m / 2)) := by
    interval_cases b
    · simp
    · simpa using cos_half_pos hm
  have : 0 < (U (qr m) (a + b) + U (qr m) a) * sin (ang m) := by rw [e]; positivity
  exact pos_of_mul_pos_left this (sin_ang_pos hm).le

lemma U_sum_zero (hm : 3 ≤ m) {a b : ℕ} (h : 2 * a + b = m) :
    U (qr m) (a + b) + U (qr m) a = 0 := by
  have e := U_add hm a b
  have : ((2 * a + b : ℝ)) * (ang m / 2) = π := by
    have : (2 * a + b : ℝ) = m := by exact_mod_cast h
    rw [this]; linarith [ang_mul hm]
  rw [this, sin_pi] at e
  have h2 := sin_ang_pos hm
  have : (U (qr m) (a + b) + U (qr m) a) * sin (ang m) = 0 := by rw [e]; ring
  exact (mul_eq_zero.1 this).resolve_right h2.ne'

lemma U_m (hm : 3 ≤ m) : U (qr m) m = 0 := by
  have := U_sum_zero hm (a := 0) (b := m) (by omega)
  simpa [U] using this

lemma U_pred (hm : 3 ≤ m) : U (qr m) (m - 1) = -1 := by
  have := U_sum_zero hm (a := 1) (b := m - 2) (by omega)
  rw [show 1 + (m - 2) = m - 1 by omega] at this
  have h1 : U (qr m) 1 = 1 := rfl
  linarith

lemma U_succ (hm : 3 ≤ m) : U (qr m) (m + 1) = 1 := by
  obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
  have h1 : U (qr (k + 1)) (k + 1 + 1)
      = qr (k + 1) * U (qr (k + 1)) (k + 1) - U (qr (k + 1)) k := rfl
  have := U_pred hm
  simp only [Nat.add_sub_cancel] at this
  rw [h1, U_m hm, this]; ring

lemma U_sum_range (hm : 3 ≤ m) : ∑ i ∈ Finset.range m, U (qr m) i = 0 := by
  have h : ∀ n, (2 - qr m) * ∑ i ∈ Finset.range n, U (qr m) i
      = 1 - U (qr m) (n + 1) + (qr m - 1) * U (qr m) n := by
    intro n
    induction n with
    | zero => simp [U]
    | succ n ih =>
      rw [Finset.sum_range_succ, mul_add, ih]
      simp only [U]; ring
  have h1 := h m
  rw [U_m hm, U_succ hm] at h1
  have hq : 2 - qr m ≠ 0 := by
    have : cos (ang m) < 1 := by
      rw [← cos_zero]
      exact cos_lt_cos_of_nonneg_of_le_pi le_rfl (ang_lt hm).le (ang_pos hm)
    unfold qr; linarith
  have h2 : (2 - qr m) * ∑ i ∈ Finset.range m, U (qr m) i = 0 := by rw [h1]; ring
  exact (mul_eq_zero.1 h2).resolve_left hq

/-! ### Finite quotients -/

/-- the ring `ℤ[2 cos (2π/m)]` -/
noncomputable abbrev Ar (m : ℕ) : Subalgebra ℤ ℝ := Algebra.adjoin ℤ {qr m}
noncomputable def qA (m : ℕ) : Ar m := ⟨qr m, Algebra.subset_adjoin rfl⟩

lemma qr_int (m : ℕ) : IsIntegral ℤ (qr m) := by
  have := Real.isIntegral_two_mul_cos_rat_mul_pi (2 / m)
  unfold qr ang
  convert this using 3
  push_cast; ring

instance : Module.Finite ℤ (Ar m) :=
  Module.Finite.iff_fg.2 (IsIntegral.fg_adjoin_singleton (qr_int m))
instance : Module.Free ℤ (Ar m) := Module.free_of_finite_type_torsion_free'

lemma not_dvd (a : Ar m) (ha : a ≠ 0) : ∀ᶠ n : ℕ in Filter.atTop, ¬ ((n : Ar m) ∣ a) := by
  let b := Module.Free.chooseBasis ℤ (Ar m)
  have : ∃ i, b.repr a i ≠ 0 := by
    by_contra h; push Not at h
    exact ha (b.repr.map_eq_zero_iff.1 (Finsupp.ext h))
  obtain ⟨i, hi⟩ := this
  filter_upwards [Filter.eventually_gt_atTop (b.repr a i).natAbs] with n hn
  rintro ⟨c, hc⟩
  have h1 : a = (n : ℤ) • c := by rw [hc]; simp
  have h2 : b.repr a i = n * b.repr c i := by rw [h1, map_smul, Finsupp.smul_apply, smul_eq_mul]
  have h3 : n ∣ (b.repr a i).natAbs := by
    rw [h2, Int.natAbs_mul, Int.natAbs_natCast]; exact dvd_mul_right _ _
  exact absurd (Nat.le_of_dvd (Int.natAbs_pos.2 hi) h3) (by omega)

/-- A finite ring to which `ℤ[2 cos (2π/m)]` maps so that a given finite set of
elements stays apart. -/
theorem exists_ring (S : Set (Ar m)) (hS : S.Finite) :
    ∃ (R : Type) (_ : CommRing R) (_ : Finite R) (_ : Nontrivial R) (σ : Ar m →+* R),
      ∀ a ∈ S, ∀ b ∈ S, σ a = σ b → a = b := by
  have h : ∀ᶠ n : ℕ in Filter.atTop, ∀ p ∈ (S ×ˢ S), p.1 - p.2 ≠ 0 → ¬ ((n : Ar m) ∣ p.1 - p.2) := by
    rw [Filter.eventually_all_finite (hS.prod hS)]
    intro p _
    by_cases h : p.1 - p.2 = 0
    · exact Filter.Eventually.of_forall fun n h' => absurd h h'
    · filter_upwards [not_dvd _ h] with n hn _ using hn
  obtain ⟨n, hn, h1, h2⟩ := (h.and ((not_dvd (1 : Ar m) one_ne_zero).and
    (Filter.eventually_gt_atTop 0))).exists
  let I : Ideal (Ar m) := Ideal.span {(n : Ar m)}
  have hI : I ≠ ⊥ := by
    intro h
    rw [Ideal.span_singleton_eq_bot] at h
    exact h2.ne' (by exact_mod_cast h)
  refine ⟨Ar m ⧸ I, inferInstance, ?_, ?_, Ideal.Quotient.mk I, ?_⟩
  · have := Ideal.finiteQuotientOfFreeOfNeBot I hI; exact this
  · apply Ideal.Quotient.nontrivial_iff.2
    rw [Ne, Ideal.eq_top_iff_one, Ideal.mem_span_singleton]; exact h1
  · intro a ha b hb hab
    rw [Ideal.Quotient.eq, Ideal.mem_span_singleton] at hab
    by_contra hne
    exact hn (a, b) ⟨ha, hb⟩ (sub_ne_zero.2 hne) hab
end Polygonal

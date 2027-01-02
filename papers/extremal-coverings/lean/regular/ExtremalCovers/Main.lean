import ExtremalCovers.Sign

open Matrix Finset

set_option linter.unusedSectionVars false

namespace ExtremalCovers

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]

local notation "χ" => quadraticChar F

/-- `X`: the vectors over the interior points. -/
abbrev X (c : F) := {I : M2 F // Unit2 c I}

noncomputable instance (c : F) : Fintype (X c) := Fintype.ofFinite _
noncomputable instance (c : F) : DecidableEq (X c) := Classical.decEq _

variable {c : F} {P₀ A₀ : M2 F}

local notation "q" => (Fintype.card F : ℤ)

theorem zz_inj {P : M2 F} (hc : ∀ x : F, x * x ≠ -c) (h : Unit2 c P) {s t s' t' : F}
    (e : zz P s t = zz P s' t') : s = s' ∧ t = t' := by
  obtain ⟨h1, h2⟩ := ent h
  have hd : P 1 0 ≠ 0 := by
    intro h0; apply hc (P 0 0); rw [h0] at h2; linear_combination -h2
  have e1 := congrFun (congrFun e 1) 0
  have e0 := congrFun (congrFun e 0) 0
  simp [zz] at e1 e0
  have ht : t = t' := e1.resolve_right hd
  subst ht
  exact ⟨by linear_combination e0, rfl⟩

open Classical in
/-- Averaging over the vectors perpendicular to `P`. -/
theorem sum_perp (R : Ref c P₀ A₀) {P B : M2 F} (hP : Unit2 c P) (hB : Unit2 c B)
    (hPB : P * B = -(B * P)) (G : X c → ℤ) (H : F × F → ℤ) (H0 : H (0, 0) = 0)
    (hH : ∀ v : F × F, v ≠ (0, 0) → ∀ A : X c, zz P v.1 v.2 * B = A.1 * zz P v.1 v.2 → H v = G A) :
    ∑ v, H v = (q - 1) * ∑ A : X c, if P * A.1 = -(A.1 * P) then G A else 0 := by
  have hv : ∀ v : F × F, v ≠ (0, 0) ↔ (v.1 ≠ 0 ∨ v.2 ≠ 0) := by
    rintro ⟨a, b⟩; simp only [ne_eq, Prod.mk.injEq]; tauto
  have step : ∀ v : F × F, H v = ∑ A : X c,
      if v ≠ (0, 0) ∧ zz P v.1 v.2 * B = A.1 * zz P v.1 v.2 then G A else 0 := by
    intro v
    by_cases h0 : v = (0, 0)
    · subst h0; simp [H0]
    · obtain ⟨g, hg⟩ := zz_unit R.ns hP ((hv v).1 h0)
      let A : X c := ⟨g * B * (↑g⁻¹ : M2 F), conj_unit hB g⟩
      have hA : zz P v.1 v.2 * B = A.1 * zz P v.1 v.2 := by
        rw [← hg]; simp [A, mul_assoc]
      rw [Finset.sum_eq_single A]
      · rw [if_pos ⟨h0, hA⟩]; exact hH v h0 A hA
      · intro A' _ hne
        rw [if_neg]
        rintro ⟨_, h'⟩
        apply hne
        apply Subtype.ext
        rw [hA, ← hg] at h'
        exact (Units.mul_left_inj g).1 h'.symm
      · simp
  rw [Finset.sum_congr rfl (fun v _ => step v), Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_congr rfl fun A _ => ?_
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  by_cases hA : P * A.1 = -(A.1 * P)
  · rw [if_pos hA]
    congr 1
    obtain ⟨s, t, hst, hz⟩ := exists_zz R.ns hP hB A.2 hPB hA
    have : (Finset.univ.filter fun v : F × F => v ≠ (0, 0) ∧ zz P v.1 v.2 * B = A.1 * zz P v.1 v.2)
        = (Finset.univ.erase (0 : F)).image fun l => (l * s, l * t) := by
      ext ⟨a, b⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, Finset.mem_erase,
        and_true]
      constructor
      · rintro ⟨h0, h1⟩
        obtain ⟨g, hg⟩ := zz_unit R.ns hP hst
        obtain ⟨k, hk⟩ := zz_unit R.ns hP ((hv (a, b)).1 h0)
        simp only at hk h1
        have inv : ∀ U U' : M2 F, (g : M2 F) * U = U' * g →
            (↑g⁻¹ : M2 F) * U' = U * (↑g⁻¹ : M2 F) := by
          intro U U' e
          rw [Units.inv_mul_eq_iff_eq_mul, ← mul_assoc, e, mul_assoc, Units.mul_inv, mul_one]
        rw [← hg] at hz
        rw [← hk] at h1
        have gP : (g : M2 F) * P = P * g := by rw [hg]; exact zz_comm _ _ _
        have kP : (k : M2 F) * P = P * k := by rw [hk]; exact zz_comm _ _ _
        obtain ⟨l, hl⟩ := scalar_of_comm R.ns R.h2 hP hB hPB (z := (↑g⁻¹ : M2 F) * k)
          (by rw [mul_assoc, kP, ← mul_assoc, inv _ _ gP, mul_assoc])
          (by rw [mul_assoc, h1, ← mul_assoc, inv _ _ hz, mul_assoc])
        have hk2 : (k : M2 F) = g * (l • 1) := by rw [← hl, Units.mul_inv_cancel_left]
        have e : zz P (l * s) (l * t) = zz P a b := by
          rw [← hk, hk2, hg]; simp [zz, mul_smul, smul_add]
        obtain ⟨e1, e2⟩ := zz_inj R.ns hP e
        refine ⟨l, ?_, by rw [e1, e2]⟩
        rintro rfl
        apply h0; rw [← e1, ← e2]; simp
      · rintro ⟨l, hl, hab⟩
        simp only [Prod.mk.injEq] at hab
        obtain ⟨rfl, rfl⟩ := hab
        refine ⟨?_, ?_⟩
        · rw [hv]; rcases hst with h | h
          · left; exact mul_ne_zero hl h
          · right; exact mul_ne_zero hl h
        · have : zz P (l * s) (l * t) = l • zz P s t := by simp [zz, mul_smul, smul_add]
          simp only [this, smul_mul_assoc, mul_smul_comm, hz]
    rw [this, Finset.card_image_of_injective, Finset.card_erase_of_mem (mem_univ _),
      Finset.card_univ]
    · have : 1 ≤ Fintype.card F := Fintype.card_pos
      simp [Nat.cast_sub this]
    · intro l l' h
      simp only [Prod.mk.injEq] at h
      rcases hst with h' | h'
      · exact mul_right_cancel₀ h' h.1
      · exact mul_right_cancel₀ h' h.2
  · rw [if_neg hA, mul_zero]
    convert zero_mul _
    rw [Nat.cast_eq_zero, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    rintro ⟨a, b⟩ _ ⟨h0, h1⟩
    apply hA
    obtain ⟨k, hk⟩ := zz_unit R.ns hP ((hv (a, b)).1 h0)
    simp only at hk h1
    have kP : (k : M2 F) * P = P * k := by rw [hk]; exact zz_comm _ _ _
    rw [← hk] at h1
    apply (Units.mul_left_inj k).1
    rw [mul_assoc, ← h1, ← mul_assoc, ← kP, mul_assoc, hPB, neg_mul, mul_assoc, ← kP, ← mul_assoc,
      ← h1]; simp [mul_assoc]

open Classical in
theorem card_perp (R : Ref c P₀ A₀) {P : M2 F} (hP : Unit2 c P) :
    (∑ A : X c, if P * A.1 = -(A.1 * P) then (1 : ℤ) else 0) = q + 1 := by
  obtain ⟨B, hB, hPB⟩ := exists_perp R hP
  have h := sum_perp R hP hB hPB (fun _ => 1) (fun v => if v = (0, 0) then 0 else 1)
    (by simp) (by intro v hv _ _; simp only [if_neg hv])
  have h1 : (∑ v : F × F, if v = (0, 0) then (0 : ℤ) else 1) = q * q - 1 := by
    have : ∀ v : F × F, (if v = (0, 0) then (0 : ℤ) else 1) = 1 - if v = (0, 0) then 1 else 0 := by
      intro v; split_ifs <;> simp
    simp only [this, Finset.sum_sub_distrib]
    simp
  rw [h1] at h
  have hq : (1 : ℤ) < q := by exact_mod_cast Fintype.one_lt_card
  have : (q - 1) * (q + 1) = (q - 1) * ∑ A : X c, if P * A.1 = -(A.1 * P) then (1 : ℤ) else 0 := by
    rw [← h]; ring
  exact (mul_left_cancel₀ (by omega) this).symm

end ExtremalCovers

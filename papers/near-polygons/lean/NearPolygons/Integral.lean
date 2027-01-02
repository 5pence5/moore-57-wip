import NearPolygons.Core

/-!
# A frequent eigenvalue of `E` is a whole number
-/

open Finset Polynomial Matrix

namespace NearPolygons

section
variable {V : Type*} [Fintype V] [DecidableEq V] {k f K z : ℕ} {E : Matrix V V ℤ} {s : ℝ}
  {θ μ : V → ℝ} {T : Finset V} {cl : V → Fin (k - 1)}

lemma card_sdiff_le (S : Spec k f K z E s θ μ T) (p : V → Prop) [DecidablePred p] :
    ((univ.filter p).card : ℝ) - 2 ≤ ((univ \ T).filter p).card := by
  have h : univ.filter p ⊆ (univ \ T).filter p ∪ T := by
    intro v hv
    by_cases hT : v ∈ T
    · exact mem_union_right _ hT
    · exact mem_union_left _ (by simp only [mem_filter, Finset.mem_sdiff, mem_univ, true_and]
                                 exact ⟨hT, (mem_filter.1 hv).2⟩)
  have := (card_le_card h).trans (card_union_le _ _)
  rw [S.cardT] at this
  have : ((univ.filter p).card : ℝ) ≤ ((univ \ T).filter p).card + 2 := by exact_mod_cast this
  linarith

lemma Spec.sign (S : Spec k f K z E s θ μ T) : ∃ σ : ℤ, s = σ ∧ σ * σ = 1 := by
  rcases (abs_eq (zero_le_one' ℝ)).1 S.hs with h | h
  · exact ⟨1, by simp [h], by norm_num⟩
  · exact ⟨-1, by simp [h], by norm_num⟩

/-- Every complex conjugate of an eigenvalue is an eigenvalue of the same multiplicity. -/
lemma Spec.conj (S : Spec k f K z E s θ μ T) (v : V) (y : ℂ) (hy : aeval y (minpoly ℤ (θ v)) = 0) :
    ∃ u, y = θ u ∧ aeval (θ u) (minpoly ℤ (θ v)) = 0 ∧
      (univ.filter fun j => θ j = θ v).card = (univ.filter fun j => θ j = θ u).card := by
  obtain ⟨R, hR, hRe⟩ := S.pA
  have hroot : aeval (θ v) R = 0 := by
    rw [← eval_map_cast, hRe, eval_prod]; exact prod_eq_zero (mem_univ v) (by simp)
  have hint : IsIntegral ℤ (θ v) := ⟨R, hR, hroot⟩
  have hdvd := minpoly.isIntegrallyClosed_dvd hint hroot
  have hRy : aeval y R = 0 := by
    obtain ⟨g, hg⟩ := hdvd; rw [hg, map_mul, hy, zero_mul]
  have h2 : aeval y R = ∏ u, (y - (θ u : ℂ)) := by
    have e : aeval y R = ((R.map (Int.castRingHom ℝ)).map Complex.ofRealHom).eval y := by
      rw [Polynomial.map_map, eval_map, aeval_def]; congr 1
    rw [e, hRe, Polynomial.map_prod, eval_prod]; simp
  rw [h2] at hRy
  obtain ⟨u, -, hu⟩ := prod_eq_zero_iff.1 hRy
  have hyu : y = (θ u : ℂ) := sub_eq_zero.1 hu
  have h3 : aeval (θ u) (minpoly ℤ (θ v)) = 0 := by
    have : ((aeval (θ u) (minpoly ℤ (θ v)) : ℝ) : ℂ) = 0 := by
      rw [← hy, hyu]
      exact (aeval_algHom_apply (Complex.ofRealAm.restrictScalars ℤ) (θ u) (minpoly ℤ (θ v))).symm
    exact_mod_cast this
  exact ⟨u, hyu, h3, card_conj R θ hRe hR v h3⟩

lemma Spec.int_E (S : Spec k f K z E s θ μ T) (v : V) : IsIntegral ℤ (μ v) := by
  obtain ⟨R, hR, hRe⟩ := S.pE
  refine ⟨R, hR, ?_⟩
  have : aeval (μ v) R = 0 := by
    rw [← eval_map_cast, hRe, eval_prod]; exact prod_eq_zero (mem_univ v) (by simp)
  exact this

lemma mid_c (hk : 2 ≤ k) (j : Fin (k - 1)) (h : (j : ℕ) + 1 = k / 2 ∨ (j : ℕ) + 1 = k - k / 2) :
    c k j ^ 2 = c k (mid k hk) ^ 2 := by
  have hk0 : (k : ℝ) ≠ 0 := by exact_mod_cast (by omega : k ≠ 0)
  have em : ang k (mid k hk) = Real.pi * (k / 2 : ℕ) / k := by
    unfold ang mid; rw [show k / 2 - 1 + 1 = k / 2 by omega]
  rcases h with h | h
  · have : ang k j = ang k (mid k hk) := by rw [em]; unfold ang; rw [h]
    unfold c; rw [this]
  · have : ang k j = Real.pi - ang k (mid k hk) := by
      rw [em]; unfold ang; rw [h, Nat.cast_sub (by omega)]; field_simp
    unfold c; rw [this, Real.cos_pi_sub]; ring

lemma mid_c_even (hk : 2 ≤ k) (h : Even k) : c k (mid k hk) = 0 := by
  have hk0 : (k : ℝ) ≠ 0 := by exact_mod_cast (by omega : k ≠ 0)
  obtain ⟨m, hm⟩ := h
  have : ang k (mid k hk) = Real.pi / 2 := by
    unfold ang mid
    rw [show k / 2 - 1 + 1 = m by omega]
    have : (k : ℝ) = 2 * m := by rw [hm]; push_cast; ring
    have hm0 : (m : ℝ) ≠ 0 := by rintro h0; exact hk0 (by rw [this, h0, mul_zero])
    rw [this]; field_simp
  unfold c; rw [this, Real.cos_pi_div_two, mul_zero]
end

set_option maxHeartbeats 2000000 in
/-- A number that is an eigenvalue of `E` with positive frequency is whole, for large `z`. -/
theorem integral {k : ℕ} (hk : 4 ≤ k) (f K : ℕ) (hf : 1 ≤ f) (D : ℝ) (hD : 0 < D) (c₁ : ℝ) (hc₁ : 0 < c₁)
    (ρ : ℝ) :
    ∃ Z ≥ 2, ∀ {V : Type*} [Fintype V] [DecidableEq V]
    {z : ℕ} {E : Matrix V V ℤ} {s : ℝ} {θ μ : V → ℝ} {T : Finset V} {cl : V → Fin (k - 1)}, Z ≤ z →
    Spec k f K z E s θ μ T → Clu k z D θ T cl → (∀ u v, θ u = θ v → cl u = cl v) →
    c₁ * Fintype.card V ≤ ((univ.filter fun v => μ v = ρ).card : ℝ) → ∃ m : ℤ, ρ = m := by
  classical
  by_cases hρ : IsIntegral ℤ ρ ∧ |ρ| ≤ f
  swap
  · refine ⟨2, le_rfl, ?_⟩
    intro V _ _ z E s θ μ T cl hz S hcl hcc hcard
    exfalso
    have hz0 : (0 : ℝ) < z := by exact_mod_cast (by omega : 0 < z)
    have hn := S.card_z (by omega) (by omega)
    have : 0 < ((univ.filter fun v => μ v = ρ).card : ℝ) := lt_of_lt_of_le (mul_pos hc₁ (by linarith)) hcard
    obtain ⟨v, hv⟩ := card_pos.1 (by exact_mod_cast this)
    have hv := (mem_filter.1 hv).2
    exact hρ ⟨hv ▸ S.int_E v, hv ▸ S.hμf v⟩
  obtain ⟨hint, hρf⟩ := hρ
  set h := minpoly ℤ ρ with hh
  have h0 : h ≠ 0 := (minpoly.monic hint).ne_zero
  -- the gap between the middle weight and the others
  have hk2 : 2 ≤ k := by omega
  let md : Fin (k - 1) → Prop := fun j => (j : ℕ) + 1 = k / 2 ∨ (j : ℕ) + 1 = k - k / 2
  obtain ⟨g, hg, hgap⟩ : ∃ g > 0, ∀ j, ¬ md j → w k j + g ≤ w k (mid k hk2) := by
    by_cases hex : ∃ j, ¬ md j
    · obtain ⟨j, hj, hmax⟩ := exists_max_image (univ.filter fun j => ¬ md j) (w k)
        (by obtain ⟨j, hj⟩ := hex; exact ⟨j, by simpa using hj⟩)
      have hj := (mem_filter.1 hj).2
      simp only [md, not_or] at hj
      refine ⟨w k (mid k hk2) - w k j, sub_pos.2 (w_lt_mid hk2 j hj.1 hj.2), fun i hi => ?_⟩
      have := hmax i (by simpa using hi)
      linarith
    · push Not at hex
      exact ⟨1, one_pos, fun j hj => absurd (hex j) hj⟩
  have hwm := w_pos (mid k hk2)
  set g' := min g (w k (mid k hk2)) with hg'
  have hg'0 : 0 < g' := lt_min hg hwm
  set ε := g' * c₁ / 8 with hε
  have hε0 : 0 < ε := by positivity
  -- slices at all conjugates of `ρ`
  let S₀ : Finset ℝ := (h.map (Int.castRingHom ℝ)).roots.toFinset.filter fun x => |x| ≤ f
  have hS : ∀ x ∈ S₀, ∃ Z ≥ 2, ∀ {V : Type _} [Fintype V] [DecidableEq V]
      {z : ℕ} {E : Matrix V V ℤ} {s : ℝ} {θ μ : V → ℝ} {T : Finset V} {cl : V → Fin (k - 1)}, Z ≤ z →
      Spec k f K z E s θ μ T → Clu k z D θ T cl → ∀ j,
      |(((univ \ T).filter fun v => μ v = x ∧ cl v = j).card : ℝ)
        - w k j * ((univ \ T).filter fun v => μ v = x).card| ≤ ε * Fintype.card V := by
    intro x hx
    obtain ⟨hx1, hx2⟩ := mem_filter.1 hx
    rw [Multiset.mem_toFinset, mem_roots ((minpoly.monic hint).map _).ne_zero, IsRoot.def,
      eval_map_cast] at hx1
    exact slice_at (by omega) f K hf D hD h h0 x hx1 hx2 ε hε0
  choose! Zs hZs2 hZs using hS
  obtain ⟨ι, hι, hinj⟩ := W_inj k hk2
  obtain ⟨Z₁, hZ12, hZ₁⟩ := small 4 (min ε 1) (lt_min hε0 one_pos)
  obtain ⟨Z₂, -, hZ₂⟩ := small D (min ι (1 / 2)) (lt_min hι (by norm_num))
  obtain ⟨Z₃, -, hZ₃⟩ := small (D * (4 + D)) (1 / 8) (by norm_num)
  refine ⟨max (S₀.sup Zs) (max Z₁ (max Z₂ Z₃)), hZ12.trans ((le_max_left _ _).trans (le_max_right _ _)), ?_⟩
  intro V _ _ z E s θ μ T cl hz S hcl hcc hcard
  have hz1 : Z₁ ≤ z := ((le_max_left _ _).trans (le_max_right _ _)).trans hz
  have hz2 : Z₂ ≤ z := ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))).trans hz
  have hz3 : Z₃ ≤ z := ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))).trans hz
  have hzS : ∀ x ∈ S₀, Zs x ≤ z := fun x hx => (le_sup hx).trans ((le_max_left _ _).trans hz)
  have hz22 : 2 ≤ z := hZ12.trans hz1
  have hz0 : (0 : ℝ) < z := by exact_mod_cast (by omega : 0 < z)
  have hz1' : (1 : ℝ) ≤ z := by exact_mod_cast (by omega : 1 ≤ z)
  have hnz := S.card_z hk2 (by omega)
  set r := √(z : ℝ) with hr
  have hr1 : 1 ≤ r := Real.one_le_sqrt.2 hz1'
  have hr0 : 0 < r := by linarith
  have hr2 : r ^ 2 = z := Real.sq_sqrt (by positivity)
  set n : ℝ := (Fintype.card V : ℝ) with hn
  have hn0 : 0 < n := by linarith
  have hεn : 4 ≤ ε * n := by
    have b := ((hZ₁ z hz1).2.2).trans (min_le_left _ _)
    rw [div_le_iff₀ hz0] at b
    exact b.trans (by gcongr)
  obtain ⟨σ, hσ, hσ2⟩ := S.sign
  have hσ2' : (σ : ℝ) * σ = 1 := by exact_mod_cast hσ2
  -- `H (θ v) = 0` if and only if `h (μ v) = 0`
  let H : ℤ[X] := h.comp (C (-σ) * W (C (z : ℤ)) X k)
  have hH : ∀ v, v ∉ T → aeval (θ v) H = aeval (μ v) h := by
    intro v hv
    simp only [H]
    rw [aeval_comp, map_mul, aeval_C, S.hμ v hv, hσ]
    congr 2
    have := map_W (aeval (θ v) : ℤ[X] →ₐ[ℤ] ℝ).toRingHom (C (z : ℤ)) X k
    simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, aeval_C, aeval_X] at this
    rw [this]; simp
  -- conjugates of `ρ` are equally frequent
  have hM : ∀ x, aeval x h = 0 → (univ.filter fun v => μ v = x).card = (univ.filter fun v => μ v = ρ).card := by
    intro x hx
    have : 0 < ((univ.filter fun v => μ v = ρ).card : ℝ) := lt_of_lt_of_le (by positivity) hcard
    obtain ⟨v, hv⟩ := card_pos.1 (by exact_mod_cast this)
    have hv := (mem_filter.1 hv).2
    obtain ⟨R, hR, hRe⟩ := S.pE
    have := card_conj R μ hRe hR v (y := x) (by rw [hv]; exact hx)
    rw [hv] at this; exact this.symm
  have hmemS : ∀ v, aeval (μ v) h = 0 → μ v ∈ S₀ := by
    intro v hv
    refine mem_filter.2 ⟨?_, S.hμf v⟩
    rw [Multiset.mem_toFinset, mem_roots ((minpoly.monic hint).map _).ne_zero, IsRoot.def, eval_map_cast]
    exact hv
  set M : ℝ := ((univ.filter fun v => μ v = ρ).card : ℝ) with hMdef
  have hρS : ρ ∈ S₀ := by
    refine mem_filter.2 ⟨?_, hρf⟩
    rw [Multiset.mem_toFinset, mem_roots ((minpoly.monic hint).map _).ne_zero, IsRoot.def, eval_map_cast]
    exact minpoly.aeval _ _
  -- the middle cluster at `ρ`
  set A₀ := (univ \ T).filter fun v => μ v = ρ ∧ cl v = mid k hk2 with hA₀
  have hA : w k (mid k hk2) * M - ε * n - 2 ≤ A₀.card := by
    have h1 := hZs ρ hρS (hzS ρ hρS) S hcl (mid k hk2)
    have h2 := card_sdiff_le S (fun v => μ v = ρ)
    have h3 := w_le_one (k := k) hk2 (mid k hk2)
    rw [abs_le] at h1
    have h4 : w k (mid k hk2) * (M - 2) ≤ w k (mid k hk2) * ((univ \ T).filter fun v => μ v = ρ).card := by
      gcongr
    nlinarith [h1.1]
  have hM1 : c₁ * n ≤ M := hcard
  have hgM : 8 * ε * n ≤ g' * M := by
    calc 8 * ε * n = g' * (c₁ * n) := by rw [hε]; ring
      _ ≤ _ := by gcongr
  have hwM : g' * M ≤ w k (mid k hk2) * M := by gcongr; exact min_le_right _ _
  have hApos : 0 < A₀.card := by
    have : (0 : ℝ) < A₀.card := by linarith
    exact_mod_cast this
  obtain ⟨v, hv⟩ := card_pos.1 hApos
  obtain ⟨hvT, hvρ, hvc⟩ := mem_filter.1 hv
  have hvT := (Finset.mem_sdiff.1 hvT).2
  have hDr : D / r ^ (k - 2) ≤ D / r := by
    have : r ^ 1 ≤ r ^ (k - 2) := pow_le_pow_right₀ hr1 (by omega)
    rw [pow_one] at this
    gcongr
  have hnear : ∀ u, u ∉ T → |θ u - r * c k (cl u)| ≤ D / r := fun u hu => (hcl u hu).trans hDr
  -- all of the middle cluster at `ρ` is one eigenvalue
  have hone : ∀ u ∈ A₀, θ u = θ v := by
    intro u hu
    obtain ⟨huT, huρ, huc⟩ := mem_filter.1 hu
    have huT := (Finset.mem_sdiff.1 huT).2
    have hsc : ∀ x, W (z : ℝ) x k = r ^ (k - 1) * W 1 (x / r) k := by
      intro x
      have := W_scale r (x / r) (k - 1)
      rw [hr2, mul_div_cancel₀ _ hr0.ne', show k - 1 + 1 = k by omega] at this
      exact this
    have hcent : ∀ x, x ∉ T → cl x = mid k hk2 → |θ x / r - c k (mid k hk2)| ≤ ι := by
      intro x hx hxc
      have h1 := hnear x hx
      rw [hxc] at h1
      have e : θ x / r - c k (mid k hk2) = (θ x - r * c k (mid k hk2)) / r := by field_simp
      rw [e, abs_div, abs_of_pos hr0]
      calc _ ≤ |θ x - r * c k (mid k hk2)| := div_le_self (abs_nonneg _) hr1
        _ ≤ D / r := h1
        _ ≤ _ := (hZ₂ z hz2).1.trans (min_le_left _ _)
    have h2 : W 1 (θ u / r) k = W 1 (θ v / r) k := by
      have a := S.hμ u huT
      have b := S.hμ v hvT
      rw [huρ, ← hvρ, b, hσ, hsc, hsc] at a
      have h3 : (σ : ℝ) ≠ 0 := by rintro h0; rw [h0, mul_zero] at hσ2'; exact zero_ne_one hσ2'
      have h4 : r ^ (k - 1) ≠ 0 := by positivity
      exact (mul_left_cancel₀ h4 (mul_left_cancel₀ (neg_ne_zero.2 h3) a)).symm
    have h5 := hinj (mid k hk2) _ _ (hcent u huT huc) (hcent v hvT hvc) h2
    field_simp at h5; exact h5
  have hmv : (A₀.card : ℝ) ≤ (univ.filter fun u => θ u = θ v).card := by
    exact_mod_cast card_le_card fun u hu => mem_filter.2 ⟨mem_univ _, hone u hu⟩
  have hHv : aeval (θ v) H = 0 := by rw [hH v hvT, hvρ]; exact minpoly.aeval _ _
  have hθint : IsIntegral ℤ (θ v) := by
    obtain ⟨R, hR, hRe⟩ := S.pA
    refine ⟨R, hR, ?_⟩
    have : aeval (θ v) R = 0 := by
      rw [← eval_map_cast, hRe, eval_prod]; exact prod_eq_zero (mem_univ v) (by simp)
    exact this
  -- all conjugates of `θ v` are in middle clusters
  have hconj : ∀ y : ℂ, aeval y (minpoly ℤ (θ v)) = 0 → ∃ u, y = θ u ∧ u ∉ T ∧ md (cl u) := by
    intro y hy
    obtain ⟨u₀, hu₀, hu₀', hmult⟩ := S.conj v y hy
    have h1 := card_sdiff_le S (fun u => θ u = θ u₀)
    have h2 : (0 : ℝ) < ((univ \ T).filter fun u => θ u = θ u₀).card := by
      have : ((univ.filter fun j => θ j = θ v).card : ℝ) = (univ.filter fun j => θ j = θ u₀).card := by
        exact_mod_cast hmult
      linarith
    obtain ⟨u, hu⟩ := card_pos.1 (by exact_mod_cast h2)
    obtain ⟨huT, huu⟩ := mem_filter.1 hu
    have huT := (Finset.mem_sdiff.1 huT).2
    refine ⟨u, by rw [hu₀, huu], huT, ?_⟩
    by_contra hmd
    have hHu : aeval (μ u) h = 0 := by
      rw [← hH u huT, huu]
      obtain ⟨q, hq⟩ := minpoly.isIntegrallyClosed_dvd hθint hHv
      rw [hq, map_mul, hu₀', zero_mul]
    have h3 := hZs (μ u) (hmemS u hHu) (hzS _ (hmemS u hHu)) S hcl (cl u)
    have h4 : ((univ \ T).filter fun x => θ x = θ u₀).card
        ≤ ((univ \ T).filter fun x => μ x = μ u ∧ cl x = cl u).card := by
      refine card_le_card fun x hx => ?_
      obtain ⟨hxT, hxu⟩ := mem_filter.1 hx
      refine mem_filter.2 ⟨hxT, ?_, hcc _ _ (hxu.trans huu.symm)⟩
      rw [S.hμ x (Finset.mem_sdiff.1 hxT).2, S.hμ u huT, hxu, huu]
    have h4' : (((univ \ T).filter fun x => θ x = θ u₀).card : ℝ)
        ≤ ((univ \ T).filter fun x => μ x = μ u ∧ cl x = cl u).card := by exact_mod_cast h4
    have h5 : (((univ \ T).filter fun x => μ x = μ u).card : ℝ) ≤ M := by
      rw [hMdef, ← hM _ hHu]
      have : ((univ \ T).filter fun x => μ x = μ u) ⊆ univ.filter fun x => μ x = μ u := fun x hx =>
        mem_filter.2 ⟨mem_univ _, (mem_filter.1 hx).2⟩
      exact Nat.cast_le.2 (card_le_card this)
    have h6 := hgap (cl u) hmd
    have h7 : w k (cl u) * ((univ \ T).filter fun x => μ x = μ u).card ≤ w k (cl u) * M := by
      have := (w_pos (cl u)).le; gcongr
    have h8 : (w k (cl u) + g') * M ≤ w k (mid k hk2) * M := by
      have : g' ≤ g := min_le_left _ _
      gcongr; linarith
    have h9 : ((univ.filter fun j => θ j = θ v).card : ℝ) = (univ.filter fun j => θ j = θ u₀).card := by
      exact_mod_cast hmult
    have h10 := (abs_le.1 h3).2
    nlinarith
  -- squares of middle eigenvalues are close to each other
  have hsq : ∀ u, u ∉ T → md (cl u) → |θ u ^ 2 - (r * c k (mid k hk2)) ^ 2| ≤ 1 / 8 := by
    intro u huT hu
    have h1 : |θ u - r * c k (cl u)| ≤ D / r ^ 2 := by
      refine (hcl u huT).trans ?_
      have : r ^ 2 ≤ r ^ (k - 2) := pow_le_pow_right₀ hr1 (by omega)
      gcongr
    have e : (r * c k (mid k hk2)) ^ 2 = (r * c k (cl u)) ^ 2 := by rw [mul_pow, mul_pow, mid_c hk2 _ hu]
    rw [e, sq_sub_sq, abs_mul]
    have h2 : |θ u + r * c k (cl u)| ≤ r * (4 + D) := by
      have a := abs_add_le (θ u - r * c k (cl u)) (2 * (r * c k (cl u)))
      rw [show θ u - r * c k (cl u) + 2 * (r * c k (cl u)) = θ u + r * c k (cl u) by ring, abs_mul, abs_mul,
        abs_two, abs_of_pos hr0] at a
      have b := abs_c_le (cl u)
      have b2 : r * |c k (cl u)| ≤ r * 2 := by gcongr
      have b3 : D / r ^ 2 ≤ D := div_le_self hD.le (one_le_pow₀ hr1)
      nlinarith
    calc _ ≤ (r * (4 + D)) * (D / r ^ 2) := by gcongr
      _ = D * (4 + D) / r := by field_simp
      _ ≤ _ := (hZ₃ z hz3).1
  have hvmd : md (cl v) := Or.inl (by rw [hvc]; simp only [mid]; omega)
  obtain ⟨N, hN⟩ := sq_int hθint (by
    intro y hy
    obtain ⟨u, hu, huT, hmd⟩ := hconj y hy
    have a := abs_le.1 (hsq u huT hmd)
    have b := abs_le.1 (hsq v hvT hvmd)
    have : |θ u ^ 2 - θ v ^ 2| < 1 / 2 := by rw [abs_lt]; constructor <;> linarith [a.1, a.2, b.1, b.2]
    rw [hu, ← Complex.ofReal_pow, ← Complex.ofReal_pow, ← Complex.ofReal_sub, Complex.norm_real]
    exact this)
  have hμv := S.hμ v hvT
  rw [hvρ, hσ] at hμv
  rcases Nat.even_or_odd k with he | ho
  · have h1 := hsq v hvT hvmd
    rw [mid_c_even hk2 he, mul_zero, zero_pow two_ne_zero, sub_zero, hN] at h1
    have h2 : N = 0 := by
      have : |(N : ℝ)| < 1 := by linarith
      rw [← Int.cast_abs] at this
      have : |N| < 1 := by exact_mod_cast this
      exact Int.abs_lt_one_iff.1 this
    rw [h2, Int.cast_zero] at hN
    have h3 : θ v = 0 := pow_eq_zero_iff two_ne_zero |>.1 hN
    obtain ⟨m, hm⟩ := he
    refine ⟨0, ?_⟩
    rw [hμv, h3, hm, ← two_mul, W_even_zero]; simp
  · obtain ⟨m, hm⟩ := ho
    obtain ⟨a, ha⟩ := (W_odd_int hN z m).1
    exact ⟨-σ * a, by rw [hμv, hm, ha]; push_cast; ring⟩

end NearPolygons

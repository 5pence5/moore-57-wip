import NearPolygons.Energy

/-!
# An eigenvalue of large multiplicity, and the split by an integer eigenvalue of `E`
-/

open Finset Polynomial Matrix Filter

namespace NearPolygons

lemma small (a ε : ℝ) (hε : 0 < ε) : ∃ Z : ℕ, 2 ≤ Z ∧ ∀ z : ℕ, Z ≤ z →
    a / √z ≤ ε ∧ a / Real.log √z ≤ ε ∧ a / z ≤ ε := by
  have h0 : Tendsto (fun z : ℕ => (z : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have h1 : Tendsto (fun z : ℕ => √(z : ℝ)) atTop atTop := Real.tendsto_sqrt_atTop.comp h0
  have h2 : Tendsto (fun z : ℕ => Real.log √(z : ℝ)) atTop atTop := Real.tendsto_log_atTop.comp h1
  have e := ((h1.const_div_atTop a).eventually_le_const hε).and
    (((h2.const_div_atTop a).eventually_le_const hε).and ((h0.const_div_atTop a).eventually_le_const hε))
  obtain ⟨Z, hZ⟩ := eventually_atTop.1 e
  exact ⟨max Z 2, le_max_right _ _, fun z hz => hZ z ((le_max_left _ _).trans hz)⟩

section
variable {V : Type*} [Fintype V] [DecidableEq V] {k f K z : ℕ} {E : Matrix V V ℤ} {s : ℝ}
  {θ μ : V → ℝ} {T : Finset V} {cl : V → Fin (k - 1)}

lemma Spec.card_z (S : Spec k f K z E s θ μ T) (hk : 2 ≤ k) (hz : 1 ≤ z) :
    (z : ℝ) ≤ Fintype.card V := by
  have hz' : (1 : ℝ) ≤ z := by exact_mod_cast hz
  calc (z : ℝ) = (z : ℝ) ^ 1 := (pow_one _).symm
    _ ≤ (z : ℝ) ^ (k - 1) := pow_le_pow_right₀ hz' (by omega)
    _ ≤ _ := S.card_ge

lemma w_le_one (hk : 2 ≤ k) (j : Fin (k - 1)) : w k j ≤ 1 := by
  rw [← sum_w hk]; exact single_le_sum (fun j _ => (w_pos j).le) (mem_univ j)

omit [DecidableEq V] in
lemma card_eq_pairs (θ : V → ℝ) : (univ.filter fun p : V × V => θ p.1 = θ p.2).card
    = ∑ v, (univ.filter fun u => θ u = θ v).card := by
  simp only [card_filter]
  rw [Fintype.sum_prod_type_right]

lemma prod_distinct (S : Spec k f K z E s θ μ T) :
    1 ≤ ∏ p ∈ univ.filter (fun p : V × V => θ p.1 ≠ θ p.2), |θ p.1 - θ p.2| := by
  refine S.pair.trans_eq ?_
  rw [prod_filter]
  refine prod_congr rfl fun p _ => ?_
  by_cases h : θ p.1 = θ p.2
  · simp [h]
  · simp [h, sub_eq_zero]

/-- The pairs of indices with equal clusters, counted by clusters. -/
lemma card_same (P Q : Finset V) :
    ((P ×ˢ Q).filter fun p => p.1 ∉ T ∧ p.2 ∉ T ∧ cl p.1 = cl p.2).card
      = ∑ j, ((P \ T).filter fun v => cl v = j).card * ((Q \ T).filter fun v => cl v = j).card := by
  have h : (P ×ˢ Q).filter (fun p => p.1 ∉ T ∧ p.2 ∉ T ∧ cl p.1 = cl p.2)
      = univ.biUnion fun j => ((P \ T).filter fun v => cl v = j) ×ˢ ((Q \ T).filter fun v => cl v = j) := by
    ext p
    simp only [mem_filter, mem_product, mem_biUnion, mem_univ, true_and, Finset.mem_sdiff]
    constructor
    · rintro ⟨⟨a, b⟩, c, d, e⟩; exact ⟨cl p.2, ⟨⟨a, c⟩, e⟩, ⟨b, d⟩, rfl⟩
    · rintro ⟨j, ⟨⟨a, c⟩, e⟩, ⟨b, d⟩, e2⟩; exact ⟨⟨a, b⟩, c, d, e.trans e2.symm⟩
  rw [h, card_biUnion]
  · simp [card_product]
  · intro i _ j _ hij
    rw [Function.onFun, disjoint_left]
    intro p hp hq
    simp only [mem_filter, mem_product] at hp hq
    exact hij (hp.1.2.symm.trans hq.1.2)

/-- The product over the two sides of a split by an integer polynomial. -/
lemma prod_cross (S : Spec k f K z E s θ μ T) (H : ℤ[X]) :
    1 ≤ ∏ p ∈ (univ.filter fun v => aeval (θ v) H = 0) ×ˢ (univ.filter fun v => aeval (θ v) H ≠ 0),
      |θ p.1 - θ p.2| := by
  obtain ⟨R, hR, hRe⟩ := S.pA
  obtain ⟨P₁, P₂, m1, m2, hP, h1, h2⟩ := split_poly H _ R hR rfl
  have hroot : ∀ v, aeval (θ v) P₁ = 0 ∨ aeval (θ v) P₂ = 0 := by
    intro v
    rw [← mul_eq_zero, ← map_mul, ← hP, ← eval_map_cast, hRe, eval_prod]
    exact prod_eq_zero (mem_univ v) (by simp)
  set Q := univ.filter fun v => aeval (θ v) H ≠ 0 with hQ
  have hne : P₁.map (Int.castRingHom ℝ) * P₂.map (Int.castRingHom ℝ) ≠ 0 :=
    mul_ne_zero (m1.map _).ne_zero (m2.map _).ne_zero
  have hmul : P₁.map (Int.castRingHom ℝ) * P₂.map (Int.castRingHom ℝ) = ∏ v, (X - C (θ v)) := by
    rw [← Polynomial.map_mul, ← hP, hRe]
  have hroots : (P₂.map (Int.castRingHom ℝ)).roots = Q.val.map θ := by
    have e1 : (P₁.map (Int.castRingHom ℝ)).roots + (P₂.map (Int.castRingHom ℝ)).roots
        = (univ : Finset V).val.map θ := by
      rw [← roots_mul hne, hmul, roots_prod _ _ (by rw [← hmul]; exact hne)]
      simp [Multiset.bind_singleton]
    classical
    have e2 := congrArg (Multiset.filter fun x : ℝ => aeval x H ≠ 0) e1
    rw [Multiset.filter_add, Multiset.filter_eq_nil.2, zero_add, Multiset.filter_eq_self.2,
      Multiset.filter_map] at e2
    · rw [e2]; rfl
    · intro x hx
      have := isRoot_of_mem_roots hx
      rw [IsRoot.def, eval_map_cast] at this
      exact h2 x this
    · intro x hx
      have := isRoot_of_mem_roots hx
      rw [IsRoot.def, eval_map_cast] at this
      simp [h1 x this]
  have hspl : (P₂.map (Int.castRingHom ℝ)).Splits := by
    refine Splits.of_dvd ?_ (by rw [← hmul]; exact hne) (Dvd.intro_left _ hmul)
    exact Splits.prod fun v _ => Splits.X_sub_C _
  have hev : ∀ x : ℝ, aeval x P₂ = ∏ u ∈ Q, (x - θ u) := by
    intro x
    rw [← eval_map_cast, hspl.eval_eq_prod_roots, (m2.map _).leadingCoeff, one_mul, hroots]
    simp [Multiset.map_map]
  refine (S.prodA P₂).trans_eq ?_
  rw [prod_product, prod_filter]
  refine prod_congr rfl fun v _ => ?_
  by_cases hv : aeval (θ v) H = 0
  · have : aeval (θ v) P₂ ≠ 0 := fun h => h2 _ h hv
    rw [ite_eq_right this, ite_eq_left hv, hev, abs_prod]
  · have : aeval (θ v) P₂ = 0 := (hroot v).resolve_left fun h => hv (h1 _ h)
    rw [ite_eq_left this, ite_eq_right hv]
end

/-- For large `z` some eigenvalue of `A` has multiplicity proportional to the number of vertices. -/
theorem atom {k : ℕ} (hk : 4 ≤ k) (f K : ℕ) (D : ℝ) (hD : 0 < D) :
    ∃ c₀ > 0, ∃ Z ≥ 2, ∀ {V : Type*} [Fintype V] [DecidableEq V]
    {z : ℕ} {E : Matrix V V ℤ} {s : ℝ} {θ μ : V → ℝ} {T : Finset V} {cl : V → Fin (k - 1)}, Z ≤ z →
    Spec k f K z E s θ μ T → Clu k z D θ T cl →
    ∃ v, c₀ * Fintype.card V ≤ ((univ.filter fun u => θ u = θ v).card : ℝ) := by
  have hen := energy_pos hk
  set δ := ((k : ℝ) - 1) * ∑ j, w k j ^ 2 - 1 with hδ
  have hδ0 : 0 < δ := by linarith
  have hk1 : (0 : ℝ) < k - 1 := by
    have : (4 : ℝ) ≤ k := by exact_mod_cast hk
    linarith
  obtain ⟨C, hC, hsl⟩ := slice (k := k) (by omega) f K D hD 1
  set ε := δ / (2 * (4 * (k - 1) + 2)) with hε
  have hε0 : 0 < ε := by positivity
  have hεe : (4 * ((k : ℝ) - 1) + 2) * ε = δ / 2 := by rw [hε]; field_simp
  obtain ⟨Z₁, h21, hZ₁⟩ := small C ε hε0
  obtain ⟨Z₂, -, hZ₂⟩ := small (Real.log (4 + 2 * D)) ε hε0
  obtain ⟨Z₃, -, hZ₃⟩ := small 4 ε hε0
  refine ⟨δ / (2 * (k - 1)), by positivity, max Z₁ (max Z₂ Z₃), h21.trans (le_max_left _ _), ?_⟩
  intro V _ _ z E s θ μ T cl hz S hcl
  have b1 := (hZ₁ z ((le_max_left _ _).trans hz)).1
  have b2 := (hZ₂ z (((le_max_left _ _).trans (le_max_right _ _)).trans hz)).2.1
  have b3 := (hZ₃ z (((le_max_right _ _).trans (le_max_right _ _)).trans hz)).2.2
  have hz2 : 2 ≤ z := h21.trans ((le_max_left _ _).trans hz)
  have hz0 : (0 : ℝ) < z := by exact_mod_cast (by omega : 0 < z)
  have hnz := S.card_z (by omega) (by omega)
  set n : ℝ := (Fintype.card V : ℝ) with hn
  have hn0 : 0 < n := by linarith
  have b4 : 4 ≤ ε * n := by
    rw [div_le_iff₀ hz0] at b3
    exact b3.trans (by gcongr)
  have hTle : ((univ \ T).card : ℝ) = n - 2 := by
    rw [cast_card_sdiff (subset_univ T), S.cardT, card_univ]; push_cast; rfl
  have hN : ∀ j, w k j ^ 2 * n ^ 2 - 4 * ε * w k j * n ^ 2
      ≤ (((univ \ T).filter fun v => cl v = j).card : ℝ) ^ 2 := by
    intro j
    have h := hsl (by omega) S hcl j
    simp only [eval_one, sum_const, nsmul_eq_mul, mul_one] at h
    rw [hTle] at h
    have h2 : C * n / √z ≤ ε * n := by rw [mul_div_right_comm]; gcongr
    have h3 := neg_abs_le ((((univ \ T).filter fun v => cl v = j).card : ℝ) - w k j * (n - 2))
    have h4 := w_le_one (k := k) (by omega) j
    have h5 := (w_pos j).le
    set N := (((univ \ T).filter fun v => cl v = j).card : ℝ)
    have hN0 : 0 ≤ N := by positivity
    have h6 : w k j * n - 2 * ε * n ≤ N := by nlinarith
    rcases le_total (w k j * n) (2 * ε * n) with h7 | h7
    · have : w k j ^ 2 * n ^ 2 - 4 * ε * w k j * n ^ 2 = (w k j * n) * (w k j * n - 4 * ε * n) := by ring
      rw [this]
      have : (w k j * n) * (w k j * n - 4 * ε * n) ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos (by positivity) (by nlinarith [mul_pos hε0 hn0])
      nlinarith
    · have : (w k j * n - 2 * ε * n) ^ 2 ≤ N ^ 2 := pow_le_pow_left₀ (by linarith) h6 2
      nlinarith [sq_nonneg (2 * ε * n)]
  have hsum : (∑ j, w k j ^ 2 - 4 * ε) * n ^ 2
      ≤ ∑ j, (((univ \ T).filter fun v => cl v = j).card : ℝ) ^ 2 := by
    refine le_trans (le_of_eq ?_) (sum_le_sum fun j _ => hN j)
    rw [sum_sub_distrib, ← sum_mul, ← sum_mul, ← mul_sum, sum_w (by omega)]; ring
  have hen2 := pair_energy (by omega) D hD hz2 S hcl _ (fun p hp => (mem_filter.1 hp).2) (prod_distinct S)
  rw [← hn] at hen2
  have hen3 : Real.log (4 + 2 * D) * n ^ 2 / Real.log √z ≤ ε * n ^ 2 := by
    rw [mul_div_right_comm]; gcongr
  set Eq := univ.filter fun p : V × V => θ p.1 = θ p.2
  set X := (univ.filter fun p : V × V => θ p.1 ≠ θ p.2).filter
    fun p => p.1 ∉ T ∧ p.2 ∉ T ∧ cl p.1 = cl p.2
  have c1 : ((univ.filter fun p : V × V => θ p.1 ≠ θ p.2).card : ℝ) = n ^ 2 - Eq.card := by
    have := card_filter_add_card_filter_not (s := univ) (fun p : V × V => θ p.1 = θ p.2)
    rw [card_univ, Fintype.card_prod] at this
    have h : (Eq.card : ℝ) + (univ.filter fun p : V × V => θ p.1 ≠ θ p.2).card = n * n := by
      rw [hn]; exact_mod_cast this
    linarith
  have c2 : ∑ j, (((univ \ T).filter fun v => cl v = j).card : ℝ) ^ 2 ≤ X.card + Eq.card := by
    have h := card_same (T := T) (cl := cl) (univ : Finset V) univ
    have h2 : ((univ : Finset V) ×ˢ (univ : Finset V)).filter (fun p => p.1 ∉ T ∧ p.2 ∉ T ∧ cl p.1 = cl p.2)
        ⊆ X ∪ Eq := by
      intro p hp
      have := (mem_filter.1 hp).2
      by_cases he : θ p.1 = θ p.2
      · exact mem_union_right _ (by simpa [Eq] using he)
      · exact mem_union_left _ (by simp only [X, mem_filter, mem_univ, true_and]; exact ⟨he, this⟩)
    have h3 := (card_le_card h2).trans (card_union_le _ _)
    rw [h] at h3
    have h4 : (∑ j, ((univ \ T).filter fun v => cl v = j).card ^ 2 : ℕ) ≤ X.card + Eq.card := by
      simpa only [pow_two] using h3
    exact_mod_cast h4
  by_contra hcon
  push Not at hcon
  have c3 : (Eq.card : ℝ) ≤ δ / (2 * (k - 1)) * n * n := by
    have h1 : Eq.card = ∑ v, (univ.filter fun u => θ u = θ v).card := card_eq_pairs θ
    rw [h1]
    push_cast
    calc _ ≤ ∑ _v : V, δ / (2 * (k - 1)) * n := sum_le_sum fun v _ => (hcon v).le
      _ = _ := by rw [sum_const, nsmul_eq_mul, card_univ]; ring
  have hne : Nonempty V := Fintype.card_pos_iff.1 (by rw [hn] at hn0; exact_mod_cast hn0)
  have c3' : (Eq.card : ℝ) < δ / (2 * (k - 1)) * n * n := by
    refine lt_of_le_of_ne c3 fun he => ?_
    have h1 : Eq.card = ∑ v, (univ.filter fun u => θ u = θ v).card := card_eq_pairs θ
    rw [h1] at he
    push_cast at he
    have : ∑ v, ((univ.filter fun u => θ u = θ v).card : ℝ) < ∑ _v : V, δ / (2 * (k - 1)) * n :=
      sum_lt_sum_of_nonempty univ_nonempty fun v _ => hcon v
    rw [he, sum_const, nsmul_eq_mul, card_univ] at this
    linarith
  have c4 : (k - 1) * (Eq.card : ℝ) < δ / 2 * n ^ 2 := by
    calc _ < (k - 1) * (δ / (2 * (k - 1)) * n * n) := by gcongr
      _ = _ := by field_simp
  have c5 : 0 ≤ (Eq.card : ℝ) := by positivity
  rw [c1] at hen2
  have c6 : ((k : ℝ) - 1) * ((∑ j, w k j ^ 2 - 4 * ε) * n ^ 2) ≤ (k - 1) * (X.card + Eq.card) := by
    gcongr; exact hsum.trans c2
  have c7 : 4 * n ≤ ε * n ^ 2 := by nlinarith
  have c8 : ((k : ℝ) - 1) * ((∑ j, w k j ^ 2 - 4 * ε) * n ^ 2)
      = (1 + δ) * n ^ 2 - 4 * (k - 1) * ε * n ^ 2 := by rw [hδ]; ring
  have c9 : (4 * ((k : ℝ) - 1) * ε + 2 * ε) * n ^ 2 = δ / 2 * n ^ 2 := by rw [← hεe]; ring
  nlinarith

end NearPolygons

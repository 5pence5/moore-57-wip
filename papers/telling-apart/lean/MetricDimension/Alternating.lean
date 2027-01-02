import MetricDimension.Symmetric

/-! **Alternating groups**: for `m` large, almost as many probes are needed as the group has elements. -/

open Finset Equiv

set_option linter.unusedSectionVars false
set_option linter.deprecated false

namespace MetricDimension

/-- A subgroup of index two, all of whose elements are in the first class, has no sparse boxes: its own table needs almost all probes. -/
theorem kernel_lower {ε : ℝ} (hε : 0 < ε) : ∃ D n0 : ℕ, ∀ (G : Type) [Group G] [Fintype G] [DecidableEq G] (φ : G → Bool),
    (∀ x y, φ (x * y) = (φ x ^^ φ y)) → (∃ g, φ g = true) → Rich φ D →
    ∀ (A : Type) [Group A] [Fintype A] [DecidableEq A] (ι : A →* G), Function.Injective ι → (∀ a, φ (ι a) = false) →
    Fintype.card G = 2 * Fintype.card A → n0 ≤ Fintype.card A →
    ∀ m ∈ probeNumbers (latinGraph (mt A)), (1 - ε) * (Fintype.card A : ℝ) ≤ m := by
  classical
  set η : ℝ := min (ε / 20) (1 / 2) with hη
  have h0 : 0 < η := by positivity
  have h1 : 20 * η ≤ ε := by linarith [min_le_left (ε / 20) (1 / 2)]
  have h2 : η ≤ 1 / 2 := min_le_right _ _
  -- now the sides of a box are `a = η² n / 2`
  obtain ⟨D, hD⟩ := exists_nat_gt (100 / η ^ 4)
  obtain ⟨n0, hn0⟩ := exists_nat_ge (4 / η ^ 2)
  refine ⟨D, n0, fun G _ _ _ φ hφ ⟨g, hg⟩ R A _ _ _ ι ιi ι0 cG hn m hm => ?_⟩
  have h := cls_sign hφ hg
  set n := Fintype.card A with hnd
  have nn : (0 : ℝ) < n := by exact_mod_cast Fintype.card_pos
  have big : 4 ≤ η ^ 2 * n := by
    have : 4 / η ^ 2 ≤ n := hn0.trans (by exact_mod_cast hn)
    rwa [div_le_iff₀ (by positivity), mul_comm] at this
  set a := ⌊η ^ 2 * n / 2⌋₊ with ha
  set δ := ⌈η * n⌉₊ with hd
  have a1 : (a : ℝ) ≤ η ^ 2 * n / 2 := Nat.floor_le (by positivity)
  have a2 : 2 ≤ a := Nat.le_floor (by push_cast; linarith)
  have a3 : η ^ 2 * n / 4 ≤ a := by
    have := Nat.lt_floor_add_one (η ^ 2 * (n : ℝ) / 2)
    rw [← ha] at this
    linarith
  have d1 : η * n ≤ δ := Nat.le_ceil _
  have d2 : (δ : ℝ) ≤ η * n + 1 := (Nat.ceil_lt_add_one (by positivity)).le
  have sq2 : η ^ 2 ≤ η / 2 := by nlinarith
  have mix : ClassMixing (fun x y : A => x * y) (fun _ _ => (0 : ZMod 1)) a δ := by
    intro d U p _ _ cU dU
    set X : ℝ := (U 0).card * (U 1).card * (U 2).card with hX
    have low : a * (η * n) ^ 2 ≤ X := by
      have gen : ∀ x y : ℕ, δ ≤ x → δ ≤ y → (a : ℝ) * (η * n) ^ 2 ≤ a * (x * y) := fun x y hx hy => by
        have hx : η * n ≤ x := d1.trans (by exact_mod_cast hx)
        have hy : η * n ≤ y := d1.trans (by exact_mod_cast hy)
        rw [pow_two]; gcongr
      fin_cases d
      · have := gen _ _ (dU 1 (by decide)) (dU 2 (by decide))
        have e : (U 0).card = a := cU
        rw [hX, e]; linarith
      · have := gen _ _ (dU 0 (by decide)) (dU 2 (by decide))
        have e : (U 1).card = a := cU
        rw [hX, e]; linarith
      · have := gen _ _ (dU 0 (by decide)) (dU 1 (by decide))
        have e : (U 2).card = a := cU
        rw [hX, e]; linarith
    have a0 : (0 : ℝ) < a := by exact_mod_cast (by omega : 0 < a)
    have Xp : 0 < X := lt_of_lt_of_le (by positivity) low
    have im : ∀ i, ∀ x ∈ (U i).image ι, φ x = false := fun i x hx => by
      obtain ⟨y, _, rfl⟩ := mem_image.mp hx; exact ι0 y
    have pr := products hφ (fun q => h.half 0 q) R ((U 0).image ι) ((U 1).image ι) ((U 2).image ι) false false (im 0) (im 1) (im 2)
    have ci : ∀ i, ((U i).image ι).card = (U i).card := fun i => card_image_of_injective _ ιi
    have bx : (((U 0).image ι ×ˢ (U 1).image ι).filter fun x => x.1 * x.2 ∈ (U 2).image ι).card = (box (fun x y : A => x * y) U).card := by
      refine (card_bij (fun (x : A × A) _ => (ι x.1, ι x.2)) (fun x hx => ?_) (fun x _ y _ e => ?_) fun y hy => ?_).symm
      · have := (mem_filter.mp hx).2
        refine mem_filter.mpr ⟨mem_product.mpr ⟨mem_image_of_mem _ (this 0), mem_image_of_mem _ (this 1)⟩, ?_⟩
        show ι x.1 * ι x.2 ∈ _
        rw [← map_mul]; exact mem_image_of_mem _ (this 2)
      · exact Prod.ext (ιi (congrArg Prod.fst e)) (ιi (congrArg Prod.snd e))
      · obtain ⟨y1, y2⟩ := mem_filter.mp hy
        obtain ⟨u, hu, eu⟩ := mem_image.mp (mem_product.mp y1).1
        obtain ⟨v, hv, ev⟩ := mem_image.mp (mem_product.mp y1).2
        obtain ⟨w, hw, ew⟩ := mem_image.mp y2
        rw [← eu, ← ev, ← map_mul] at ew
        have ew := ιi ew
        refine ⟨(u, v), mem_filter.mpr ⟨mem_univ _, fun d => ?_⟩, Prod.ext eu ev⟩
        fin_cases d
        · exact hu
        · exact hv
        · show u * v ∈ U 2
          rw [← ew]; exact hw
    rw [bx, ci, ci, ci, cG] at pr
    by_contra c
    push Not at c
    have c : ((box (fun x y : A => x * y) U).card : ℝ) ≤ a * a := by
      exact_mod_cast c.trans (Nat.mul_le_mul_left _ (Nat.sub_le _ _))
    have t : (a : ℝ) * a ≤ X / n / 2 := by
      rw [le_div_iff₀ (by norm_num), le_div_iff₀ nn]
      refine le_trans ?_ low
      have := mul_le_mul_of_nonneg_left a1 a0.le
      have := mul_le_mul_of_nonneg_right this nn.le
      calc _ = 2 * (↑a * ↑a * ↑n) := by ring
        _ ≤ 2 * (a * (η ^ 2 * n / 2) * n) := by linarith
        _ = _ := by ring
    have f : X / n / 2 ≤ 2 * (U 0).card * (U 1).card * (U 2).card / ((2 * n : ℕ) : ℝ) - (box (fun x y : A => x * y) U).card := by
      have : 2 * ((U 0).card : ℝ) * (U 1).card * (U 2).card / ((2 * n : ℕ) : ℝ) = X / n := by rw [hX]; push_cast; field_simp
      rw [this]; linarith
    have g1 : D * (X / n / 2) ^ 2 ≤ 2 * n * X := by
      refine le_trans ?_ (pr.trans (le_of_eq (by rw [hX]; push_cast; ring)))
      refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
      rw [← neg_sq (((box (fun x y : A => x * y) U).card : ℝ) - _), neg_sub]
      exact pow_le_pow_left₀ (by positivity) f 2
    have g2 : D * X ≤ 8 * n ^ 3 := by
      have e : (D : ℝ) * (X / n / 2) ^ 2 = D * X * (X / (4 * n ^ 2)) := by ring
      have e' : 2 * (n : ℝ) * X = 8 * n ^ 3 * (X / (4 * n ^ 2)) := by field_simp; ring
      rw [e, e'] at g1
      exact le_of_mul_le_mul_right g1 (by positivity)
    have g3 : η ^ 4 * n ^ 3 / 4 ≤ X := by
      refine le_trans ?_ low
      have := mul_le_mul_of_nonneg_right a3 (show 0 ≤ (η * n) ^ 2 by positivity)
      refine le_trans (le_of_eq ?_) this; ring
    have g4 : (D : ℝ) * (η ^ 4 * n ^ 3 / 4) ≤ 8 * n ^ 3 := (mul_le_mul_of_nonneg_left g3 (Nat.cast_nonneg _)).trans g2
    rw [div_lt_iff₀ (by positivity)] at hD
    have n3 : (0 : ℝ) < n ^ 3 := by positivity
    nlinarith
  have fin := group_lower (G := A) (φ := fun _ => (0 : ZMod 1)) (r := 0) (a := a) (δ := δ) (m := m) (fun _ _ => by decide) (fun q => ⟨1, Subsingleton.elim _ _⟩)
    (fun _ => Subsingleton.elim _ _) (by simp) a2 (by
      have : ((2 ^ 0 * a : ℕ) : ℝ) ≤ n := by push_cast; nlinarith
      exact_mod_cast this) mix hm
  norm_num at fin
  nlinarith

/-- In every large group `(1 + ε) n` probes are enough: all lines are hit, and two rounds leave two cells on a line. -/
theorem group_upper {ε : ℝ} (hε : 0 < ε) : ∃ n0 : ℕ, ∀ (G : Type) [Group G] [Fintype G] [DecidableEq G], n0 ≤ Fintype.card G →
    ⌊(1 + ε) * (Fintype.card G : ℝ)⌋₊ ∈ probeNumbers (latinGraph (mt G)) := by
  classical
  obtain ⟨n1, h1⟩ := last_pair hε
  obtain ⟨τ0, t0, hD⟩ := deal Unit hε (show (0 : ℝ) ≤ 1 by norm_num) 0
  obtain ⟨n2, hD⟩ := hD 1 one_pos
  obtain ⟨n3, hn3⟩ := exists_nat_ge (6 / τ0)
  refine ⟨n1 + n2 + n3, fun G _ _ _ hn => ?_⟩
  have h := mt_latin (G := G)
  set m := ⌊(1 + ε) * (Fintype.card G : ℝ)⌋₊ with hm
  have nn : (0 : ℝ) ≤ Fintype.card G := Nat.cast_nonneg _
  have E2 : PairWins (mt G) m := fun k k' hk => by
    obtain ⟨P, cP, hP⟩ := h1 G (by omega) k k' hk
    refine .probe _ P (Nat.le_floor (cP.trans (mul_le_mul_of_nonneg_right (by linarith) nn))) fun v hv hc => ?_
    obtain ⟨u, hu, w, hw, ne⟩ := one_lt_card.mp hc
    exact absurd (hP u (mem_cls.mp hu).1 w (mem_cls.mp hw).1 fun p hp => ((mem_cls.mp hu).2 p hp).trans ((mem_cls.mp hw).2 p hp).symm) ne
  have hp : ∑ _a : Unit, (1 : ℝ) = 1 := by simp
  have mm : ∀ d i c, mu (fun _ : Unit => (1 : ℝ)) (fun (_ : Empty → Unit) (_ : Fin 3) (_ : G) => ()) d i c = 1 := fun d i c => by
    unfold mu; simp only [if_true]; exact Ex_const hp _
  have rd : ∀ N : Fin 3 → Finset G, (∀ d, (N d).card ≤ 6) → ∃ (P : Finset (G × G)) (H : Fin 3 → Finset G), P.card ≤ m ∧ (∀ d, N d ⊆ H d) ∧
      Answers (mt G) (fun _ _ => ()) (fun _ => True) (fun _ _ => True) P H := fun N cN => by
    obtain ⟨ω, P, H, cP, ZH, -, hv, li, po, hi, -⟩ := hD G (mt G) h (by omega) Empty Unit (fun _ => 1) (fun _ => by norm_num) hp (fun _ _ _ => ()) (fun _ _ => ∅)
      ⟨fun _ _ _ _ _ => rfl, fun _ _ => by simp, fun _ v => v.elim⟩ (fun _ => 1) (fun _ => by norm_num) (fun _ => le_rfl)
      (fun _ _ => True) (fun _ _ _ => trivial) (fun _ => ∅) (fun d => by rw [card_empty]; push_cast; positivity)
      (fun d i _ c _ _ => by
        have : ∑ c' : Unit, ∑ c'' : Unit, (1 : ℝ) * eocc (mt G) (fun _ : Unit => (1 : ℝ)) (fun (_ : Empty → Unit) _ _ => ()) d i c' c'' = Fintype.card G := by
          unfold eocc; simp only [mm]; simp [line_full h]
        rw [this, sub_self, abs_zero]; positivity)
      1 (fun q _ hq => by
        have : univ.filter q = {()} := by ext c; rw [mem_filter, hq]; simp
        rw [this]; simp only [sum_singleton, mm]; simp) N (fun d => by
        have a : ((N d).card : ℝ) ≤ 6 := by exact_mod_cast cN d
        have b : 6 / τ0 ≤ Fintype.card G := hn3.trans (by exact_mod_cast (by omega : n3 ≤ Fintype.card G))
        rw [div_le_iff₀ t0] at b; linarith)
    exact ⟨P, H, Nat.le_floor cP, ZH, hv, li, fun _ _ _ _ _ _ => trivial, hi⟩
  have six : ∀ K : Finset (G × G), K.card ≤ 6 → Win (latinGraph (mt G)) m (cl (latinGraph (mt G)) K) := fun K cK => by
    obtain ⟨P, H, cP, NH, R⟩ := rd (fun d => K.image (lab (mt G) d)) fun d => card_image_le.trans cK
    exact finish h E2 R cP (fun q hq d => NH d (mem_image_of_mem _ hq)) fun q _ d x _ => ⟨d + 1, three_one d, .inr trivial⟩
  obtain ⟨P, H, cP, -, R⟩ := rd (fun _ => ∅) fun _ => by simp
  have all : ∀ u d, Seen (mt G) P d (lab (mt G) d u) := fun u d => seen_hit R (.inr trivial)
  refine .probe _ P cP fun v hv _ => ?_
  have vK : v ∈ cls (latinGraph (mt G)) univ P v := mem_cls.mpr ⟨hv, fun _ _ => rfl⟩
  rcases read h R.hv R.li univ v ⟨0, all v 0⟩ with ⟨K, cK, hK⟩ | ⟨d, i, _, q⟩ | ⟨p, _, q⟩
  · exact (six K cK).mono _ (cl_mono hK)
  · exact absurd (all v _) ((q v vK).2 (d + 1) (three_one d))
  · obtain ⟨d, _, _, r⟩ := q v vK
    exact absurd (all v _) (r (d + 1) (three_one d))

/-- **The theorem for alternating groups.** -/
theorem alternating_lower {ε : ℝ} (hε : 0 < ε) : ∃ m0 : ℕ, ∀ m ≥ m0,
    ∀ j ∈ probeNumbers (latinGraph (mt (alternatingGroup (Fin m)))), (1 - ε) * (Fintype.card (alternatingGroup (Fin m)) : ℝ) ≤ j := by
  obtain ⟨D, n0, h⟩ := kernel_lower hε
  refine ⟨n0 + 4 * D + 5, fun m hm j hj => ?_⟩
  haveI : Nontrivial (Fin m) := Fin.nontrivial_iff_two_le.mpr (by omega)
  have c : Fintype.card (Perm (Fin m)) = 2 * Fintype.card (alternatingGroup (Fin m)) := two_mul_card_alternatingGroup.symm
  have c' : Fintype.card (Perm (Fin m)) = m.factorial := by rw [Fintype.card_perm, Fintype.card_fin]
  refine h (Perm (Fin m)) sgc sgc_mul ⟨swap ⟨0, by omega⟩ ⟨1, by omega⟩, by
      unfold sgc; rw [Perm.sign_swap (by intro q; exact absurd (congrArg Fin.val q) (by norm_num))]; decide⟩
    (fun W a b d => (by omega : D ≤ m / 4).trans (sym_rich (by omega) W a b d)) (alternatingGroup (Fin m)) (alternatingGroup (Fin m)).subtype
    Subtype.val_injective (fun a => ?_) c ?_ j hj
  · have : Perm.sign (a : Perm (Fin m)) = 1 := Perm.mem_alternatingGroup.mp a.2
    show sgc (a : Perm (Fin m)) = false
    unfold sgc; rw [this]; decide
  · obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 + 1 := ⟨m - 2, by omega⟩
    have f := Nat.self_le_factorial (k + 1)
    rw [c, Nat.factorial_succ] at c'
    nlinarith

/-- The number for alternating groups is `(1 + o(1)) |A_m|`. -/
theorem alternating_number {ε : ℝ} (hε : 0 < ε) : ∃ m0 : ℕ, ∀ m ≥ m0,
    ⌊(1 + ε) * (Fintype.card (alternatingGroup (Fin m)) : ℝ)⌋₊ ∈ probeNumbers (latinGraph (mt (alternatingGroup (Fin m)))) ∧
    ∀ j ∈ probeNumbers (latinGraph (mt (alternatingGroup (Fin m)))), (1 - ε) * (Fintype.card (alternatingGroup (Fin m)) : ℝ) ≤ j := by
  obtain ⟨n0, h1⟩ := group_upper hε
  obtain ⟨m1, h2⟩ := alternating_lower hε
  refine ⟨m1 + n0 + 3, fun m hm => ⟨h1 _ ?_, h2 m (by omega)⟩⟩
  haveI : Nontrivial (Fin m) := Fin.nontrivial_iff_two_le.mpr (by omega)
  have c : 2 * Fintype.card (alternatingGroup (Fin m)) = Fintype.card (Perm (Fin m)) := two_mul_card_alternatingGroup
  obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 + 1 := ⟨m - 2, by omega⟩
  rw [Fintype.card_perm, Fintype.card_fin, Nat.factorial_succ] at c
  have f := Nat.self_le_factorial (k + 1)
  nlinarith

end MetricDimension

import MetricDimension.SixCells
import MetricDimension.Carve
import MetricDimension.Balance

/-! **The last round in an abelian group.** If the target is at one of at most six cells of the addition
table of a large abelian group of order `n`, then after its next move `(2/3 + ε) n` probes find it. -/

open Finset Filter

namespace MetricDimension

variable {G : Type} [AddCommGroup G]

/-- The coordinate of a line. The three coordinates of a cell have sum zero. -/
def co (d : Fin 3) (i : G) : G := if d = 2 then -i else i

lemma co_inj (d : Fin 3) : Function.Injective (co d : G → G) := by
  intro i j e; unfold co at e; split_ifs at e
  · exact neg_injective e
  · exact e

/-- The addition table. -/
def table (G : Type) [AddCommGroup G] : G → G → G := fun x y => x + y

lemma table_latin : IsLatin (table G) :=
  ⟨fun r => (Equiv.addLeft r).bijective, fun c => (Equiv.addRight c).bijective⟩

lemma co_sum (x : G × G) : ∀ d : Fin 3, co (d + 1) (lab (table G) (d + 1) x) + co (d + 2) (lab (table G) (d + 2) x) =
    -co d (lab (table G) d x) := by
  intro d
  fin_cases d <;> simp [co, lab, table]

/-- Words in the maps `x ↦ κ - x`. -/
lemma grows_abelian [DecidableEq G] (J : Type) [Fintype J] [DecidableEq J] (κ : J → G) :
    Grows (fun j x => κ j - x) fun r => 2 * (2 * r + 1) ^ Fintype.card J := by
  intro x0
  let wd : ℕ → Bool × (J → ℤ) → G := fun _ q => (if q.1 then x0 else -x0) + ∑ j, q.2 j • κ j
  refine ⟨fun r => ((univ : Finset Bool) ×ˢ Fintype.piFinset fun _ : J => Icc (-(r : ℤ)) r).image (wd r), ?_, ?_, ?_⟩
  · exact mem_image.mpr ⟨(true, fun _ => 0), by simp, by simp [wd]⟩
  · intro r x hx
    obtain ⟨⟨b, m⟩, hm, rfl⟩ := mem_image.mp hx
    have hm' : ∀ j, -(r : ℤ) ≤ m j ∧ m j ≤ r := fun j => by
      have := (mem_product.mp hm).2
      exact mem_Icc.mp (Fintype.mem_piFinset.mp this j)
    refine ⟨mem_image.mpr ⟨(b, m), mem_product.mpr ⟨mem_univ _, Fintype.mem_piFinset.mpr fun j => ?_⟩, rfl⟩, fun j => ?_⟩
    · have := hm' j; rw [mem_Icc]; push_cast; constructor <;> omega
    · refine mem_image.mpr ⟨(!b, fun i => (if i = j then 1 else 0) - m i),
        mem_product.mpr ⟨mem_univ _, Fintype.mem_piFinset.mpr fun i => ?_⟩, ?_⟩
      · have := hm' i; rw [mem_Icc]; push_cast; split_ifs <;> constructor <;> omega
      · simp only [wd, sub_smul, sum_sub_distrib, ite_smul, one_smul, zero_smul]
        rw [sum_ite_eq' univ]
        cases b <;> simp <;> abel
  · intro r
    refine card_image_le.trans ?_
    rw [card_product, Fintype.card_piFinset]
    simp only [Int.card_Icc, prod_const, card_univ, Fintype.card_bool]
    apply le_of_eq; congr 2; omega

lemma poly_lt (k : ℕ) (c : ℝ) (hc : 1 < c) : ∃ R : ℕ, ((2 * (2 * R + 1) ^ k : ℕ) : ℝ) < c ^ R := by
  have h := (tendsto_pow_const_div_const_pow_of_one_lt k hc).eventually
    (gt_mem_nhds (show (0 : ℝ) < 1 / (2 * 3 ^ k) by positivity))
  obtain ⟨R, h1, h2⟩ := (h.and (eventually_ge_atTop 1)).exists
  refine ⟨R, ?_⟩
  have c0 : (0 : ℝ) < c ^ R := by positivity
  rw [div_lt_div_iff₀ c0 (by positivity), one_mul] at h1
  have h3 : (1 : ℝ) ≤ R := by exact_mod_cast h2
  have h4 : ((2 * R + 1 : ℝ)) ^ k ≤ (3 * R) ^ k := pow_le_pow_left₀ (by positivity) (by linarith) _
  push_cast
  rw [mul_pow] at h4
  nlinarith

set_option maxHeartbeats 1000000 in
theorem last_abelian {ε : ℝ} (hε : 0 < ε) : ∃ n0 : ℕ, ∀ (G : Type) [AddCommGroup G] [Fintype G] [DecidableEq G],
    n0 ≤ Fintype.card G → ∀ K : Finset (G × G), K.card ≤ 6 → ∃ P : Finset (G × G),
      (P.card : ℝ) ≤ (2 / 3 + ε) * Fintype.card G ∧
      ∀ x ∈ cl (latinGraph (table G)) K, ∀ y ∈ cl (latinGraph (table G)) K,
        (∀ p ∈ P, (latinGraph (table G)).dist x p = (latinGraph (table G)).dist y p) → x = y := by
  classical
  set η : ℝ := min (ε / 100) (1 / 100) with hη
  have h0 : 0 < η := by positivity
  have h1 : η ≤ ε / 100 := min_le_left _ _
  have h2 : η ≤ 1 / 100 := min_le_right _ _
  let J := Fin 6 × Fin 3
  obtain ⟨N, hN⟩ := carve J (fun r => 2 * (2 * r + 1) ^ Fintype.card J) (poly_lt _) h0
  obtain ⟨δ, hδ, n1, hP⟩ := place h0 9
  set τ : ℝ := min (δ / 100) (1 / 100) with hτ
  have t0 : 0 < τ := by positivity
  have t1 : τ ≤ δ / 100 := min_le_left _ _
  have t2 : τ ≤ 1 / 100 := min_le_right _ _
  -- a bound for the number of bad values
  set b : ℝ := 900 * N / τ ^ 2 with hb
  have b0 : 0 ≤ b := by positivity
  obtain ⟨n2, hn2⟩ := exists_nat_ge ((b + 6) / δ + b / τ + 100 * N / η ^ 2 + 1)
  refine ⟨max n1 n2, fun G _ _ _ hn K cK => ?_⟩
  set n := Fintype.card G with hnd
  have nr : (b + 6) / δ + b / τ + 100 * N / η ^ 2 + 1 ≤ n := hn2.trans (by exact_mod_cast (le_max_right _ _).trans hn)
  have q1 : 0 ≤ (b + 6) / δ := by positivity
  have q2 : 0 ≤ b / τ := by positivity
  have q3 : 0 ≤ 100 * N / η ^ 2 := by positivity
  have n0 : (1 : ℝ) ≤ n := by linarith
  have m1 : b + 6 ≤ δ * n := by
    have : (b + 6) / δ ≤ n := by linarith
    rwa [div_le_iff₀ hδ, mul_comm] at this
  have m2 : b ≤ τ * n := by
    have : b / τ ≤ n := by linarith
    rwa [div_le_iff₀ t0, mul_comm] at this
  have m3 : 100 * N ≤ η ^ 2 * n := by
    have : 100 * N / η ^ 2 ≤ n := by linarith
    rw [div_le_iff₀ (by positivity)] at this; linarith
  have h := table_latin (G := G)
  set L := table G with hL
  rcases K.eq_empty_or_nonempty with rfl | neK
  · refine ⟨∅, by rw [card_empty, Nat.cast_zero]; positivity, fun x hx => ?_⟩
    simp [mem_cl] at hx
  have : ∃ k : Fin 6 → G × G, (∀ x ∈ K, ∃ j, k j = x) := by
    haveI : Nonempty K := neK.to_subtype
    have e : Fintype.card K ≤ Fintype.card (Fin 6) := by simpa using cK
    obtain ⟨g⟩ := Function.Embedding.nonempty_of_card_le e
    exact ⟨fun j => (Function.invFun g j : K), fun x hx =>
      ⟨g ⟨x, hx⟩, by show ((Function.invFun g (g ⟨x, hx⟩) : K) : G × G) = x; rw [Function.leftInverse_invFun g.injective]⟩⟩
  obtain ⟨k, hk⟩ := this
  let κ : J → G := fun j => -co j.2 (lab L j.2 (k j.1))
  obtain ⟨part, pN, cut⟩ := hN G (fun j x => κ j - x) (fun j => ⟨j, fun x => by simp⟩) (grows_abelian J κ)
  obtain ⟨g, g1, g2⟩ := balance N part pN
  let f0 : G → Fin 3 := fun x => g (part x)
  let F : Fin 3 → G → Fin 3 := fun d i => f0 (co d i)
  -- bad values
  let B : Finset G := univ.filter fun a => ∃ c d, τ * n < |(pairs f0 c d a : ℝ) - n / 9|
  have cB : (B.card : ℝ) ≤ b := by
    have sub : B ⊆ univ.biUnion fun q : Fin 3 × Fin 3 => univ.filter fun a => τ * n < |(pairs f0 q.1 q.2 a : ℝ) - n / 9| := fun a ha => by
      obtain ⟨-, c, d, hh⟩ := mem_filter.mp ha
      exact mem_biUnion.mpr ⟨(c, d), mem_univ _, mem_filter.mpr ⟨mem_univ _, hh⟩⟩
    have one : ∀ q : Fin 3 × Fin 3, ((univ.filter fun a => τ * n < |(pairs f0 q.1 q.2 a : ℝ) - n / 9|).card : ℝ) ≤ 100 * N / τ ^ 2 := fun q => by
      rw [le_div_iff₀ (by positivity)]
      have s1 : ((univ.filter fun a => τ * n < |(pairs f0 q.1 q.2 a : ℝ) - n / 9|).card : ℝ) * (τ * n) ^ 2 ≤ 100 * N * n ^ 2 := by
        refine le_trans ?_ (g2 q.1 q.2)
        rw [← nsmul_eq_mul, ← sum_const]
        refine (sum_le_sum fun a ha => ?_).trans (sum_le_sum_of_subset_of_nonneg (subset_univ _) fun a _ _ => sq_nonneg _)
        rw [← sq_abs ((pairs _ _ _ a : ℝ) - _)]
        exact pow_le_pow_left₀ (by positivity) (mem_filter.mp ha).2.le 2
      have s2 : (0 : ℝ) < n ^ 2 := by positivity
      refine le_of_mul_le_mul_right ?_ s2
      calc _ = _ := by ring
        _ ≤ _ := s1
    have := (card_le_card sub).trans card_biUnion_le
    have t : (B.card : ℝ) ≤ ∑ q : Fin 3 × Fin 3, ((univ.filter fun a => τ * n < |(pairs f0 q.1 q.2 a : ℝ) - n / 9|).card : ℝ) := by
      exact_mod_cast this
    refine t.trans ((sum_le_sum fun q _ => one q).trans (le_of_eq ?_))
    rw [sum_const, card_univ]; simp [hb]; ring
  have good : ∀ a ∉ B, ∀ c d, |(pairs f0 c d a : ℝ) - n / 9| ≤ τ * n := fun a ha c d => by
    by_contra q; exact ha (mem_filter.mpr ⟨mem_univ _, c, d, not_le.mp q⟩)
  let ok : Fin 3 → G → Prop := fun d i => -co d i ∉ B
  let bad : Fin 3 → Finset G := fun d => univ.filter fun i => ¬ ok d i
  have cbad : ∀ d, ((bad d).card : ℝ) ≤ b := fun d => by
    refine le_trans ?_ cB
    exact_mod_cast card_le_card_of_injOn (fun i => -co d i) (fun i hi => by simpa [bad, ok] using hi)
      fun i _ j _ e => co_inj d (neg_injective e)
  let T : G × G → Prop := fun x => (∀ e, F e (lab L e x) = e + 1) ∨ ∀ e, F e (lab L e x) = e + 2
  let w : ℝ := 9 / ((1 + 9 * τ) * n)
  have w0 : 0 < w := by positivity
  let W : G × G → ℝ := fun x => if T x ∧ ∀ e, ok e (lab L e x) then w else 0
  have W0 : ∀ x, 0 ≤ W x := fun x => by simp only [W]; split_ifs <;> linarith
  -- cells of a line with given colours of the other two lines
  have cnt : ∀ d i c c', (univ.filter fun x => lab L d x = i ∧ F (d + 1) (lab L (d + 1) x) = c ∧ F (d + 2) (lab L (d + 2) x) = c').card =
      pairs f0 c c' (-co d i) := fun d i c c' => by
    unfold pairs
    have d1 : d ≠ d + 1 := by revert d; decide
    refine card_bij (fun x _ => co (d + 1) (lab L (d + 1) x)) (fun x hx => ?_) (fun x hx y hy e => ?_) fun y hy => ?_
    · obtain ⟨-, a1, a2, a3⟩ := mem_filter.mp hx
      refine mem_filter.mpr ⟨mem_univ _, a2, ?_⟩
      rw [← a1, ← co_sum, add_sub_cancel_left]; exact a3
    · exact h.lab_inj d1 ((mem_filter.mp hx).2.1.trans (mem_filter.mp hy).2.1.symm) (co_inj _ e)
    · obtain ⟨-, a2, a3⟩ := mem_filter.mp hy
      obtain ⟨x, x1, x2⟩ := h.meet d1 i (co (d + 1) y)
      have cc : co (d + 1) (co (d + 1) y) = y := by unfold co; split_ifs <;> simp
      have cs : co (d + 2) (lab L (d + 2) x) = -co d i - y := by
        have := co_sum x d
        rw [← hL, x1, x2, cc] at this
        rw [← this, add_sub_cancel_left]
      refine ⟨x, mem_filter.mpr ⟨mem_univ _, x1, ?_, ?_⟩, by rw [x2, cc]⟩
      · show f0 _ = c; rw [x2, cc]; exact a2
      · show f0 _ = c'; rw [cs]; exact a3
  -- the two colours that the other lines have
  have other : ∀ d i x, lab L d x = i → T x → ∀ c, F d i = c →
      (F (d + 1) (lab L (d + 1) x) = (if c = d + 1 then d + 2 else d) ∧ F (d + 2) (lab L (d + 2) x) = if c = d + 1 then d else d + 1) := by
    intro d i x e t c hc
    subst e
    rcases t with t | t
    · have a := t d; have a1 := t (d + 1); have a2 := t (d + 2)
      rw [hc] at a; rw [a1, a2, a]; clear * -; revert d; decide
    · have a := t d; have a1 := t (d + 1); have a2 := t (d + 2)
      rw [hc] at a; rw [a1, a2, a]; clear * -; revert d; decide
  have back : ∀ d x, F d (lab L d x) ≠ d → F (d + 1) (lab L (d + 1) x) = (if F d (lab L d x) = d + 1 then d + 2 else d) →
      F (d + 2) (lab L (d + 2) x) = (if F d (lab L d x) = d + 1 then d else d + 1) → T x := by
    intro d x a a1 a2
    have al : ∀ (Q : Fin 3 → Prop), Q d → Q (d + 1) → Q (d + 2) → ∀ e, Q e := by
      intro Q z0 z1 z2 e
      have : e = d ∨ e = d + 1 ∨ e = d + 2 := by clear * -; revert d e; decide
      rcases this with rfl | rfl | rfl <;> assumption
    by_cases c : F d (lab L d x) = d + 1
    · rw [if_pos c] at a1 a2
      refine .inl (al _ c ?_ ?_)
      · rw [a1]; clear * -; revert d; decide
      · rw [a2]; clear * -; revert d; decide
    · rw [if_neg c] at a1 a2
      have c' : F d (lab L d x) = d + 2 := by
        revert a c; generalize F d (lab L d x) = u; clear * -; revert d u; decide
      refine .inr (al _ c' ?_ ?_)
      · rw [a1]; clear * -; revert d; decide
      · rw [a2]; clear * -; revert d; decide
  have ld : ∀ d i, load L W d i = w * ((univ.filter fun x => lab L d x = i ∧ T x ∧ ∀ e, ok e (lab L e x)).card : ℝ) := fun d i => by
    unfold load
    simp only [W]
    rw [← sum_filter, filter_filter, sum_const, nsmul_eq_mul, mul_comm]
  have up : ∀ d i, load L W d i ≤ if F d i = d then 0 else 1 := fun d i => by
    rw [ld]
    by_cases em : (univ.filter fun x => lab L d x = i ∧ T x ∧ ∀ e, ok e (lab L e x)) = ∅
    · rw [em]; split_ifs <;> simp
    obtain ⟨x, hx⟩ := nonempty_iff_ne_empty.mpr em
    obtain ⟨-, x1, x2, x3⟩ := mem_filter.mp hx
    have fd : F d i ≠ d := by
      rw [← x1]
      rcases x2 with t | t <;> rw [t d] <;> (clear * -; revert d; decide)
    rw [if_neg fd]
    have l1 : (univ.filter fun x => lab L d x = i ∧ T x ∧ ∀ e, ok e (lab L e x)).card ≤
        pairs f0 (if F d i = d + 1 then d + 2 else d) (if F d i = d + 1 then d else d + 1) (-co d i) := by
      rw [← cnt]
      refine card_le_card fun y hy => ?_
      obtain ⟨-, y1, y2, -⟩ := mem_filter.mp hy
      exact mem_filter.mpr ⟨mem_univ _, y1, other d i y y1 y2 _ rfl⟩
    have l2 := (abs_le.mp (good _ (x1 ▸ x3 d) (if F d i = d + 1 then d + 2 else d) (if F d i = d + 1 then d else d + 1))).2
    have l3 : ((univ.filter fun x => lab L d x = i ∧ T x ∧ ∀ e, ok e (lab L e x)).card : ℝ) ≤ (1 + 9 * τ) * n / 9 := by
      have : ((univ.filter fun x => lab L d x = i ∧ T x ∧ ∀ e, ok e (lab L e x)).card : ℝ) ≤
        pairs f0 (if F d i = d + 1 then d + 2 else d) (if F d i = d + 1 then d else d + 1) (-co d i) := by exact_mod_cast l1
      linarith
    calc _ ≤ w * ((1 + 9 * τ) * n / 9) := mul_le_mul_of_nonneg_left l3 w0.le
      _ = 1 := by simp only [w]; field_simp
  have lo : ∀ d i, ok d i → F d i ≠ d → 1 - δ ≤ load L W d i := fun d i oi fd => by
    rw [ld]
    have l1 : pairs f0 (if F d i = d + 1 then d + 2 else d) (if F d i = d + 1 then d else d + 1) (-co d i) ≤
        (univ.filter fun x => lab L d x = i ∧ T x ∧ ∀ e, ok e (lab L e x)).card + ((bad (d + 1)).card + (bad (d + 2)).card) := by
      rw [← cnt]
      have on : ∀ e, e ≠ d → ((univ.filter fun x => lab L d x = i ∧ lab L e x ∈ bad e).card ≤ (bad e).card) := fun e ed =>
        card_le_card_of_injOn (lab L e) (fun x hx => (mem_filter.mp hx).2.2) fun x hx y hy q =>
          h.lab_inj ed q ((mem_filter.mp hx).2.1.trans (mem_filter.mp hy).2.1.symm)
      have a1 := on (d + 1) (by clear * -; revert d; decide)
      have a2 := on (d + 2) (by clear * -; revert d; decide)
      refine le_trans (card_le_card fun x hx => ?_) ((card_union_le _ _).trans (Nat.add_le_add_left ((card_union_le _ _).trans (add_le_add a1 a2)) _))
      obtain ⟨-, y1, y2, y3⟩ := mem_filter.mp hx
      by_cases c1 : ok (d + 1) (lab L (d + 1) x)
      · by_cases c2 : ok (d + 2) (lab L (d + 2) x)
        · refine mem_union_left _ (mem_filter.mpr ⟨mem_univ _, y1, back d x (by rw [y1]; exact fd) (by rw [y1]; exact y2) (by rw [y1]; exact y3), fun e => ?_⟩)
          have : e = d ∨ e = d + 1 ∨ e = d + 2 := by clear * -; revert d e; decide
          rcases this with rfl | rfl | rfl
          · rw [y1]; exact oi
          · exact c1
          · exact c2
        · exact mem_union_right _ (mem_union_right _ (mem_filter.mpr ⟨mem_univ _, y1, mem_filter.mpr ⟨mem_univ _, c2⟩⟩))
      · exact mem_union_right _ (mem_union_left _ (mem_filter.mpr ⟨mem_univ _, y1, mem_filter.mpr ⟨mem_univ _, c1⟩⟩))
    have l2 := (abs_le.mp (good _ oi (if F d i = d + 1 then d + 2 else d) (if F d i = d + 1 then d else d + 1))).1
    have l3 : (pairs f0 (if F d i = d + 1 then d + 2 else d) (if F d i = d + 1 then d else d + 1) (-co d i) : ℝ) ≤
        (univ.filter fun x => lab L d x = i ∧ T x ∧ ∀ e, ok e (lab L e x)).card + ((bad (d + 1)).card + (bad (d + 2)).card) := by
      exact_mod_cast l1
    have l4 : (1 / 9 - 3 * τ) * n ≤ ((univ.filter fun x => lab L d x = i ∧ T x ∧ ∀ e, ok e (lab L e x)).card : ℝ) := by
      have := cbad (d + 1); have := cbad (d + 2); nlinarith
    refine le_trans ?_ (mul_le_mul_of_nonneg_left l4 w0.le)
    have : w * ((1 / 9 - 3 * τ) * n) = (1 - 27 * τ) / (1 + 9 * τ) := by simp only [w]; field_simp; ring
    rw [this, le_div_iff₀ (by positivity)]
    nlinarith
  let Z : Fin 3 → Finset G := fun d => bad d ∪ K.image (lab L d)
  obtain ⟨P, H, cP, ZH, cH, hv, li, po, hi⟩ := hP G L h ((le_max_left _ _).trans hn) W W0
    (fun x => by
      simp only [W]; split_ifs
      · have : w * n = 9 / (1 + 9 * τ) := by simp only [w]; field_simp
        rw [this, div_le_iff₀ (by positivity)]; nlinarith
      · simp)
    (fun d i => (up d i).trans (by split_ifs <;> norm_num)) Z (fun d => by
      have a : ((Z d).card : ℝ) ≤ (bad d).card + K.card := by
        exact_mod_cast (card_union_le _ _).trans (Nat.add_le_add_left card_image_le _)
      have a' : (K.card : ℝ) ≤ 6 := by exact_mod_cast cK
      linarith [cbad d])
  -- cells on special lines that are not regular
  let Q : Finset (G × G) := univ.biUnion fun j : J => univ.filter fun x => lab L j.2 x = lab L j.2 (k j.1) ∧
    (lab L (j.2 + 1) x ∈ H (j.2 + 1) ∨ lab L (j.2 + 2) x ∈ H (j.2 + 2) ∨
      F (j.2 + 1) (lab L (j.2 + 1) x) ≠ F (j.2 + 2) (lab L (j.2 + 2) x))
  have cQ : (Q.card : ℝ) ≤ 37 * η * n := by
    have one : ∀ j : J, ((univ.filter fun x => lab L j.2 x = lab L j.2 (k j.1) ∧
        (lab L (j.2 + 1) x ∈ H (j.2 + 1) ∨ lab L (j.2 + 2) x ∈ H (j.2 + 2) ∨
          F (j.2 + 1) (lab L (j.2 + 1) x) ≠ F (j.2 + 2) (lab L (j.2 + 2) x))).card : ℝ) ≤
        2 * η * n + ((univ.filter fun x => part (κ j - x) ≠ part x).card : ℝ) := fun ⟨j, d⟩ => by
      simp only
      have on : ∀ e, e ≠ d → ((univ.filter fun x => lab L d x = lab L d (k j) ∧ lab L e x ∈ H e).card ≤ (H e).card) := fun e ed =>
        card_le_card_of_injOn (lab L e) (fun x hx => (mem_filter.mp hx).2.2) fun x hx y hy q =>
          h.lab_inj ed q ((mem_filter.mp hx).2.1.trans (mem_filter.mp hy).2.1.symm)
      have a1 := on (d + 1) (by clear * -; revert d; decide)
      have a2 := on (d + 2) (by clear * -; revert d; decide)
      have a3 : (univ.filter fun x => lab L d x = lab L d (k j) ∧ F (d + 1) (lab L (d + 1) x) ≠ F (d + 2) (lab L (d + 2) x)).card ≤
          (univ.filter fun x => part (κ (j, d) - x) ≠ part x).card := by
        refine card_le_card_of_injOn (fun x => co (d + 1) (lab L (d + 1) x)) (fun x hx => ?_) fun x hx y hy q =>
          h.lab_inj (by clear * -; revert d; decide) (co_inj _ q) ((mem_filter.mp hx).2.1.trans (mem_filter.mp hy).2.1.symm)
        obtain ⟨-, b1, b2⟩ := mem_filter.mp hx
        refine mem_coe.mpr (mem_filter.mpr ⟨mem_univ _, fun c => b2 ?_⟩)
        have : κ (j, d) - co (d + 1) (lab L (d + 1) x) = co (d + 2) (lab L (d + 2) x) := by
          show -co d (lab L d (k j)) - _ = _
          rw [← b1, ← co_sum, add_sub_cancel_left]
        rw [this] at c
        show g (part _) = g (part _)
        rw [c]
      have a4 : (univ.filter fun x => lab L d x = lab L d (k j) ∧ (lab L (d + 1) x ∈ H (d + 1) ∨ lab L (d + 2) x ∈ H (d + 2) ∨
          F (d + 1) (lab L (d + 1) x) ≠ F (d + 2) (lab L (d + 2) x))).card ≤
          (H (d + 1)).card + ((H (d + 2)).card + (univ.filter fun x => part (κ (j, d) - x) ≠ part x).card) := by
        refine le_trans (card_le_card fun x hx => ?_) ((card_union_le _ _).trans (add_le_add a1 ((card_union_le _ _).trans (add_le_add a2 a3))))
        obtain ⟨-, b1, b2 | b2 | b2⟩ := mem_filter.mp hx
        · exact mem_union_left _ (mem_filter.mpr ⟨mem_univ _, b1, b2⟩)
        · exact mem_union_right _ (mem_union_left _ (mem_filter.mpr ⟨mem_univ _, b1, b2⟩))
        · exact mem_union_right _ (mem_union_right _ (mem_filter.mpr ⟨mem_univ _, b1, b2⟩))
      have a5 := (Nat.cast_le (α := ℝ)).mpr a4
      push_cast at a5
      linarith [cH (d + 1), cH (d + 2)]
    have t := (Nat.cast_le (α := ℝ)).mpr (card_biUnion_le : Q.card ≤ _)
    rw [Nat.cast_sum] at t
    refine t.trans ((sum_le_sum fun j _ => one j).trans ?_)
    rw [sum_add_distrib, sum_const, card_univ]
    have : Fintype.card J = 18 := by simp [J]
    rw [this, nsmul_eq_mul]; push_cast
    linarith
  have tot : ∑ x, W x ≤ (2 / 3 + η) * n := by
    rw [← sum_load (L := L) W 0]
    have e1 : ∑ i, load L W 0 i ≤ ∑ i : G, (1 - if f0 i = 0 then (1 : ℝ) else 0) := sum_le_sum fun i _ => by
      refine (up 0 i).trans (le_of_eq ?_)
      have : F 0 i = f0 i := rfl
      rw [this]; split_ifs <;> norm_num
    refine e1.trans ?_
    rw [sum_sub_distrib, Finset.sum_boole, sum_const, card_univ, nsmul_eq_mul, mul_one, ← hnd]
    have e2 := g1 0
    have e3 : (((univ.filter fun x => g (part x) = 0).card : ℝ) - n / 3) ^ 2 ≤ (η * n) ^ 2 := e2.trans (by nlinarith)
    have e4 := (abs_le.mp (abs_le_of_sq_le_sq e3 (by positivity))).1
    linarith
  refine ⟨P ∪ Q, ?_, resolve h F hv (fun d i hi x hx e => ?_) (fun d i hh fd => ?_) (fun q hq d => ?_) fun q hq d v e => ?_⟩
  · have a : ((P ∪ Q).card : ℝ) ≤ P.card + Q.card := by exact_mod_cast card_union_le _ _
    nlinarith
  · have := po d i hi x hx e
    simp only [W] at this
    split_ifs at this with c
    · exact c.1
    · exact absurd this (lt_irrefl _)
  · refine hi d i hh (lo d i ?_ fd)
    by_contra c
    exact hh (ZH d (mem_union_left _ (mem_filter.mpr ⟨mem_univ _, fun o => o c⟩)))
  · exact ZH d (mem_union_right _ (mem_image_of_mem _ hq))
  · by_cases c : v ∈ Q
    · exact .inl (mem_union_right _ c)
    right
    obtain ⟨j, rfl⟩ := hk q hq
    have c' : ¬ (lab L (d + 1) v ∈ H (d + 1) ∨ lab L (d + 2) v ∈ H (d + 2) ∨
      F (d + 1) (lab L (d + 1) v) ≠ F (d + 2) (lab L (d + 2) v)) := fun z =>
      c (mem_biUnion.mpr ⟨(j, d), mem_univ _, mem_filter.mpr ⟨mem_univ _, e, z⟩⟩)
    push Not at c'
    refine ⟨F (d + 1) (lab L (d + 1) v), fun e ed => ?_⟩
    have : e = d + 1 ∨ e = d + 2 := by revert ed; clear * -; revert d e; decide
    rcases this with rfl | rfl
    · exact ⟨c'.1, rfl⟩
    · exact ⟨c'.2.1, c'.2.2.symm⟩

end MetricDimension

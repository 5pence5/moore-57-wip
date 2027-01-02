import MetricDimension.SignThree

/-! **All answers from one type of probe**: the cells that are left have lines of one class pattern, with at most three lines in
each direction. The lines that are left out come from random seeds: a symbol is left out if it is next to a seed, and a row or
column only if there is no seed nearby. -/

open Finset

set_option linter.unusedSectionVars false
set_option linter.deprecated false

namespace MetricDimension

/-- The probability that all coins of `D` have given properties. -/
lemma Ex_all {V Ω : Type} [Fintype V] [DecidableEq V] [Fintype Ω] {p : Ω → ℝ} (hp : ∑ a, p a = 1) (D : Finset V) (f : V → Ω → Prop)
    [∀ v, DecidablePred (f v)] [DecidablePred fun ω : V → Ω => ∀ v ∈ D, f v (ω v)] :
    Ex p (fun ω : V → Ω => if ∀ v ∈ D, f v (ω v) then 1 else 0) = ∏ v ∈ D, ∑ a, p a * if f v a then 1 else 0 := by
  classical
  have e : ∀ ω : V → Ω, (∏ v, p (ω v)) * (if ∀ v ∈ D, f v (ω v) then 1 else 0) = ∏ v, p (ω v) * if v ∈ D → f v (ω v) then 1 else 0 := fun ω => by
    rw [prod_mul_distrib]; congr 1
    by_cases q : ∀ v ∈ D, f v (ω v)
    · rw [if_pos q, prod_eq_one fun v _ => if_pos (q v)]
    · rw [if_neg q]; push Not at q
      obtain ⟨v, hv, q⟩ := q
      exact (prod_eq_zero (mem_univ v) (if_neg fun r => q (r hv))).symm
  unfold Ex
  rw [sum_congr rfl fun ω _ => e ω, ← Fintype.prod_sum fun v a => p a * if v ∈ D → f v a then 1 else 0]
  rw [← prod_subset (subset_univ D) fun v _ hv => ?_]
  · refine prod_congr rfl fun v hv => sum_congr rfl fun a _ => ?_
    congr 1; simp [hv]
  · simp [hv, hp]

/-- Four times the probability of a colour. -/
def m4 (d : Fin 3) (c : Co) : ℕ :=
  if d = 2 then (if c.2 then 3 else 1) else if (d = 0 ∧ c.1 = true) ∨ (d = 1 ∧ c.1 = false) then 2 else if c.2 then 4 else 0

/-- Three times the weight of a type. -/
def wm (t : Fin 3 → Co) : ℕ := if (∀ e, (t e).2 = true) ∧ ((t 0).1 ^^ (t 1).1 ^^ (t 2).1) = false then
  (if (t 0).1 then (if (t 1).1 then 6 else 4) else (if (t 1).1 then 5 else 6)) else 0

def TM (d : Fin 3) (c : Co) (a a' : Bool) : ℕ := ∑ c' : Co, ∑ c'' : Co, wm (tr d c c' c'') *
  ((if a = c'.1 then m4 (d + 1) c' else 0) * (if a' = c''.1 then m4 (d + 2) c'' else 0))

lemma TM_sum : ∀ d, ∀ c : Co, c.2 = true → TM d c false c.1 + TM d c true (!c.1) = 96 := by decide +kernel

lemma m4_row : ∀ a : Bool, ∑ c : Co with c.2 = true, (if a = c.1 then m4 0 c else 0) = 2 + if a = false then 2 else 0 := by decide

theorem mono_round {ε : ℝ} (hε : 0 < ε) : ∃ n0 : ℕ, ∀ (G : Type) [Group G] [Fintype G] [DecidableEq G] (κ : Fin 3 → G → Bool),
    Signed (mt G) κ → n0 ≤ Fintype.card G →
    ∀ m : ℕ, (∀ P : Finset (G × G), (P.card : ℝ) ≤ (3 / 4 + ε) * Fintype.card G → P.card ≤ m) → PairWins (mt G) m →
    ∀ (K : Finset (G × G)), (∀ x ∈ K, ∀ e, κ e (lab (mt G) e x) = false) → (∀ e, (K.image (lab (mt G) e)).card ≤ 3) →
    Win (latinGraph (mt G)) m (cl (latinGraph (mt G)) K) := by
  classical
  obtain ⟨τ0, t0, hD⟩ := deal Co hε (show (0 : ℝ) ≤ 2 by norm_num) 9
  obtain ⟨n1, hD⟩ := hD 1 one_pos
  obtain ⟨n2, hn2⟩ := exists_nat_ge (3 / τ0)
  refine ⟨max n1 (max n2 6), fun G _ _ _ κ h hn m hm E2 K hK c3 => ?_⟩
  set n := Fintype.card G with hnd
  have n6 : 6 ≤ n := (le_max_right _ _).trans ((le_max_right _ _).trans hn)
  have m1 : 3 ≤ τ0 * n := by
    have : 3 / τ0 ≤ n := hn2.trans (by exact_mod_cast (le_max_left _ _).trans ((le_max_right _ _).trans hn))
    rwa [div_le_iff₀ t0, mul_comm] at this
  have nn : (0 : ℝ) ≤ n := Nat.cast_nonneg _
  -- exactly three rows and three columns
  have ext : ∀ d, ∃ A : Finset G, K.image (lab (mt G) d) ⊆ A ∧ (∀ i ∈ A, κ d i = false) ∧ A.card = 3 := fun d => by
    have := h.half d false
    obtain ⟨A, a1, a2, a3⟩ := exists_subsuperset_card_eq (s := K.image (lab (mt G) d)) (t := univ.filter fun i => κ d i = false) (n := 3) (fun i hi => by
      obtain ⟨x, hx, rfl⟩ := mem_image.mp hi
      exact mem_filter.mpr ⟨mem_univ _, hK x hx d⟩) (c3 d) (by omega)
    exact ⟨A, a1, fun i hi => (mem_filter.mp (a2 hi)).2, a3⟩
  obtain ⟨A, KA, Ak, cA⟩ := ext 0
  obtain ⟨B, KB, Bk, cB⟩ := ext 1
  -- nearby rows, columns; the neighbours of a symbol
  let D0 : G → Finset G := fun x => (B ×ˢ B).image fun b => x * b.1 * b.2⁻¹
  let D1 : G → Finset G := fun y => (A ×ˢ A).image fun a => a.2⁻¹ * a.1 * y
  let NB : G → Finset G := fun s => B.image fun b => s * b⁻¹
  let NA : G → Finset G := fun s => A.image fun a => a⁻¹ * s
  have seven : ∀ (S : Finset G) (f : G × G → G), S.card = 3 → (∀ b, f (b, b) = 1) → ((S ×ˢ S).image f).card ≤ 7 := fun S f cS hf => by
    have : (S ×ˢ S).image f ⊆ insert 1 (S.offDiag.image f) := fun z hz => by
      obtain ⟨⟨a, b⟩, hab, rfl⟩ := mem_image.mp hz
      by_cases q : a = b
      · subst q; rw [hf]; exact mem_insert_self _ _
      · exact mem_insert_of_mem (mem_image_of_mem _ (mem_offDiag.mpr ⟨(mem_product.mp hab).1, (mem_product.mp hab).2, q⟩))
    refine (card_le_card this).trans ((card_insert_le _ _).trans (Nat.succ_le_succ (card_image_le.trans ?_)))
    rw [offDiag_card, cS]
  have c0 : ∀ x, (D0 x).card = (D0 1).card := fun x => by
    have : D0 x = (D0 1).image (x * ·) := by
      simp only [D0, image_image]; refine image_congr fun b _ => ?_; simp [mul_assoc]
    rw [this, card_image_of_injective _ (mul_right_injective x)]
  have c1 : ∀ y, (D1 y).card = (D1 1).card := fun y => by
    have : D1 y = (D1 1).image (· * y) := by
      simp only [D1, image_image]; refine image_congr fun b _ => ?_; simp
    rw [this, card_image_of_injective _ (mul_left_injective y)]
  have s0 : (D0 1).card ≤ 7 := seven B _ cB fun b => by simp
  have s1 : (D1 1).card ≤ 7 := seven A _ cA fun b => by simp
  have cNB : ∀ s, (NB s).card = 3 := fun s => by
    rw [← cB]; exact card_image_of_injective _ fun a b e => by simpa using e
  have cNA : ∀ s, (NA s).card = 3 := fun s => by
    rw [← cA]; exact card_image_of_injective _ fun a b e => by simpa using e
  obtain ⟨b0, hb0⟩ := card_pos.mp (by rw [cB]; norm_num : 0 < B.card)
  obtain ⟨a0, ha0⟩ := card_pos.mp (by rw [cA]; norm_num : 0 < A.card)
  have x0 : ∀ x, x ∈ D0 x := fun x => mem_image.mpr ⟨(b0, b0), mem_product.mpr ⟨hb0, hb0⟩, by simp⟩
  have y0 : ∀ y, y ∈ D1 y := fun y => mem_image.mpr ⟨(a0, a0), mem_product.mpr ⟨ha0, ha0⟩, by simp⟩
  -- the coins
  obtain ⟨q, q0, q3⟩ : ∃ q : ℝ, 0 < q ∧ q ^ 3 = 3 / 4 := ⟨(3 / 4 : ℝ) ^ (((3 : ℕ) : ℝ)⁻¹), by positivity, Real.rpow_inv_natCast_pow (by norm_num) (by norm_num)⟩
  have q1 : q ≤ 1 := by
    by_contra c; push Not at c
    have : 1 < q ^ 3 := one_lt_pow₀ c (by norm_num)
    linarith
  have q7 : 1 / 2 ≤ q ^ 7 := by
    have e : (q ^ 7) ^ 3 = (3 / 4) ^ 7 := by rw [← q3]; ring
    by_contra c; push Not at c
    have : (q ^ 7) ^ 3 < (1 / 2) ^ 3 := pow_lt_pow_left₀ c (by positivity) (by norm_num)
    rw [e] at this; norm_num at this
  have half : ∀ k ≤ 7, 1 / 2 ≤ q ^ k := fun k hk => q7.trans (pow_le_pow_of_le_one q0.le q1 hk)
  set θ := (1 / 2) / q ^ (D0 1).card with hθ
  set θ' := (1 / 2) / q ^ (D1 1).card with hθ'
  have t1 : 0 ≤ θ ∧ θ ≤ 1 := ⟨by positivity, by rw [hθ, div_le_one (by positivity)]; exact half _ s0⟩
  have t1' : 0 ≤ θ' ∧ θ' ≤ 1 := ⟨by positivity, by rw [hθ', div_le_one (by positivity)]; exact half _ s1⟩
  let p : Bool × Bool × Bool → ℝ := fun a => (if a.1 then 1 - q else q) * ((if a.2.1 then θ else 1 - θ) * (if a.2.2 then θ' else 1 - θ'))
  have p0 : ∀ a, 0 ≤ p a := fun a => by
    simp only [p]
    refine mul_nonneg ?_ (mul_nonneg ?_ ?_) <;> split_ifs <;> linarith [t1.1, t1.2, t1'.1, t1'.2]
  have hp : ∑ a, p a = 1 := by
    simp only [p, Fintype.sum_prod_type, Fintype.sum_bool, if_true, Bool.false_eq_true, if_false]; ring
  let f0 : G → G → Bool × Bool × Bool → Prop := fun x v a => a.1 = false ∧ (v = x → a.2.1 = true)
  let f1 : G → G → Bool × Bool × Bool → Prop := fun x v a => a.1 = false ∧ (v = x → a.2.2 = true)
  let f2 : G → Bool × Bool × Bool → Prop := fun _ a => a.1 = false
  have P2 : ∀ D : Finset G, D.card = 3 → Ex p (fun ω : G → Bool × Bool × Bool => if ∀ v ∈ D, f2 v (ω v) then 1 else 0) = 3 / 4 := fun D cD => by
    rw [Ex_all hp, prod_congr rfl (g := fun _ => q) fun v _ => ?_, prod_const, cD, q3]
    simp only [p, f2, Fintype.sum_prod_type, Fintype.sum_bool, if_true, Bool.false_eq_true, if_false]; simp; ring
  have P0 : ∀ x, Ex p (fun ω : G → Bool × Bool × Bool => if ∀ v ∈ D0 x, f0 x v (ω v) then 1 else 0) = 1 / 2 := fun x => by
    have : ∀ v ∈ D0 x, ∑ a, p a * (if f0 x v a then 1 else 0) = q * if v = x then θ else 1 := fun v _ => by
      by_cases r : v = x
      · simp only [p, f0, r, Fintype.sum_prod_type, Fintype.sum_bool]; simp; ring
      · simp only [p, f0, r, Fintype.sum_prod_type, Fintype.sum_bool]; simp; ring
    rw [Ex_all hp, prod_congr rfl this, prod_mul_distrib, prod_const, prod_ite_eq' (D0 x) x fun _ => θ, if_pos (x0 x), c0, hθ]
    field_simp
  have P1 : ∀ x, Ex p (fun ω : G → Bool × Bool × Bool => if ∀ v ∈ D1 x, f1 x v (ω v) then 1 else 0) = 1 / 2 := fun x => by
    have : ∀ v ∈ D1 x, ∑ a, p a * (if f1 x v a then 1 else 0) = q * if v = x then θ' else 1 := fun v _ => by
      by_cases r : v = x
      · simp only [p, f1, r, Fintype.sum_prod_type, Fintype.sum_bool]; simp; ring
      · simp only [p, f1, r, Fintype.sum_prod_type, Fintype.sum_bool]; simp; ring
    rw [Ex_all hp, prod_congr rfl this, prod_mul_distrib, prod_const, prod_ite_eq' (D1 x) x fun _ => θ', if_pos (y0 x), c1, hθ']
    field_simp
  -- the colours
  let N2 : G → Finset G := fun s => if κ 2 s = true then NB s else NA s
  have cN2 : ∀ s, (N2 s).card = 3 := fun s => by simp only [N2]; split_ifs; exacts [cNB s, cNA s]
  let bt : (G → Bool × Bool × Bool) → Fin 3 → G → Bool := fun ω d i =>
    if d = 2 then decide (∀ v ∈ N2 i, f2 v (ω v)) else if d = 0 then (if κ 0 i = true then !decide (∀ v ∈ D0 i, f0 i v (ω v)) else true)
      else (if κ 1 i = false then !decide (∀ v ∈ D1 i, f1 i v (ω v)) else true)
  have B0 : ∀ ω i, bt ω 0 i = if κ 0 i = true then !decide (∀ v ∈ D0 i, f0 i v (ω v)) else true := fun _ _ => rfl
  have B1 : ∀ ω i, bt ω 1 i = if κ 1 i = false then !decide (∀ v ∈ D1 i, f1 i v (ω v)) else true := fun _ _ => rfl
  have B2 : ∀ ω i, bt ω 2 i = decide (∀ v ∈ N2 i, f2 v (ω v)) := fun _ _ => rfl
  let X : (G → Bool × Bool × Bool) → Fin 3 → G → Co := fun ω d i => (κ d i, bt ω d i)
  let S : Fin 3 → G → Finset G := fun d i => if d = 2 then N2 i else if d = 0 then D0 i else D1 i
  have hX : Loc X S 9 := by
    refine ⟨fun d i ω ω' e => ?_, fun d i => ?_, fun d v => ?_⟩
    · fin_cases d
      · have : (∀ v ∈ D0 i, f0 i v (ω v)) ↔ ∀ v ∈ D0 i, f0 i v (ω' v) := forall₂_congr fun v hv => by rw [e v hv]
        show (κ 0 i, if κ 0 i = true then !decide (∀ v ∈ D0 i, f0 i v (ω v)) else true) = (κ 0 i, if κ 0 i = true then !decide (∀ v ∈ D0 i, f0 i v (ω' v)) else true)
        simp only [this]
      · have : (∀ v ∈ D1 i, f1 i v (ω v)) ↔ ∀ v ∈ D1 i, f1 i v (ω' v) := forall₂_congr fun v hv => by rw [e v hv]
        show (κ 1 i, if κ 1 i = false then !decide (∀ v ∈ D1 i, f1 i v (ω v)) else true) = (κ 1 i, if κ 1 i = false then !decide (∀ v ∈ D1 i, f1 i v (ω' v)) else true)
        simp only [this]
      · have : (∀ v ∈ N2 i, f2 v (ω v)) ↔ ∀ v ∈ N2 i, f2 v (ω' v) := forall₂_congr fun v hv => by rw [e v hv]
        show (κ 2 i, decide (∀ v ∈ N2 i, f2 v (ω v))) = (κ 2 i, decide (∀ v ∈ N2 i, f2 v (ω' v)))
        simp only [this]
    · simp only [S]; split_ifs
      · rw [cN2]; norm_num
      · rw [c0]; omega
      · rw [c1]; omega
    · fin_cases d
      · refine (card_le_card (t := (B ×ˢ B).image fun b => v * b.2 * b.1⁻¹) fun i hi => ?_).trans (card_image_le.trans (by rw [card_product, cB]))
        have hi : v ∈ D0 i := (mem_filter.mp hi).2
        obtain ⟨b, hb, rfl⟩ := mem_image.mp hi
        exact mem_image.mpr ⟨b, hb, by simp⟩
      · refine (card_le_card (t := (A ×ˢ A).image fun b => b.1⁻¹ * b.2 * v) fun i hi => ?_).trans (card_image_le.trans (by rw [card_product, cA]))
        have hi : v ∈ D1 i := (mem_filter.mp hi).2
        obtain ⟨b, hb, rfl⟩ := mem_image.mp hi
        exact mem_image.mpr ⟨b, hb, by simp [mul_assoc]⟩
      · refine (card_le_card (t := (B.image fun b => v * b) ∪ A.image fun a => a * v) fun i hi => ?_).trans ((card_union_le _ _).trans ((add_le_add card_image_le card_image_le).trans (by rw [cA, cB]; norm_num)))
        have hi : v ∈ N2 i := (mem_filter.mp hi).2
        simp only [N2] at hi; split_ifs at hi
        · obtain ⟨b, hb, rfl⟩ := mem_image.mp hi
          exact mem_union_left _ (mem_image.mpr ⟨b, hb, by simp⟩)
        · obtain ⟨b, hb, rfl⟩ := mem_image.mp hi
          exact mem_union_right _ (mem_image.mpr ⟨b, hb, by simp⟩)
  have neg : ∀ E : (G → Bool × Bool × Bool) → Prop, ∀ [DecidablePred E], ∀ r, Ex p (fun ω => if E ω then 1 else 0) = r →
      ∀ c : Bool, Ex p (fun ω => if decide (E ω) = c then 1 else 0) = if c then r else 1 - r := fun E _ r hr c => by
    cases c
    · have : (fun ω : G → Bool × Bool × Bool => if decide (E ω) = false then (1 : ℝ) else 0) = fun ω => 1 - if E ω then 1 else 0 := by
        funext ω; by_cases e : E ω <;> simp [e]
      rw [this, Ex_sub, Ex_const hp, hr]; simp
    · simp only [decide_eq_true_eq]; rw [hr]; simp
  have mm : ∀ d i c, mu p X d i c = ((if κ d i = c.1 then m4 d c else 0 : ℕ) : ℝ) / 4 := fun d i ⟨c1, c2⟩ => by
    unfold mu
    by_cases k : κ d i = c1
    swap
    · have : ∀ ω, ¬ X ω d i = (c1, c2) := fun ω e => k (congrArg Prod.fst e)
      simp only [this, k, if_false]; rw [Ex_const hp]; norm_num
    have e : ∀ ω, (X ω d i = (c1, c2)) ↔ bt ω d i = c2 := fun ω => by simp only [X, Prod.mk.injEq, k, true_and]
    simp only [e, k, if_true]
    have nt : ∀ x c : Bool, ((!x) = c) ↔ x = !c := by decide
    have tr1 : ∀ c : Bool, Ex p (fun _ : G → Bool × Bool × Bool => if true = c then (1 : ℝ) else 0) = if c then 1 else 0 := fun c => by rw [Ex_const hp]; cases c <;> simp
    fin_cases d
    · cases c1
      · have : ∀ ω, bt ω 0 i = true := fun ω => by have k : κ 0 _ = false := k; rw [B0, if_neg (by rw [k]; decide)]
        show Ex p (fun ω => if bt ω 0 i = c2 then 1 else 0) = _
        simp only [this]; rw [tr1]; cases c2 <;> simp [m4]
      · have : ∀ ω, bt ω 0 i = !decide (∀ v ∈ D0 i, f0 i v (ω v)) := fun ω => by have k : κ 0 _ = true := k; rw [B0, if_pos k]
        show Ex p (fun ω => if bt ω 0 i = c2 then 1 else 0) = _
        simp only [this, nt]; rw [neg _ _ (P0 i)]; cases c2 <;> norm_num [m4]
    · cases c1
      · have : ∀ ω, bt ω 1 i = !decide (∀ v ∈ D1 i, f1 i v (ω v)) := fun ω => by have k : κ 1 _ = false := k; rw [B1, if_pos k]
        show Ex p (fun ω => if bt ω 1 i = c2 then 1 else 0) = _
        simp only [this, nt]; rw [neg _ _ (P1 i)]; cases c2 <;> norm_num [m4]
      · have : ∀ ω, bt ω 1 i = true := fun ω => by have k : κ 1 _ = true := k; rw [B1, if_neg (by rw [k]; decide)]
        show Ex p (fun ω => if bt ω 1 i = c2 then 1 else 0) = _
        simp only [this]; rw [tr1]; cases c2 <;> simp [m4]
    · have : ∀ ω, bt ω 2 i = decide (∀ v ∈ N2 i, f2 v (ω v)) := fun ω => B2 ω i
      show Ex p (fun ω => if bt ω 2 i = c2 then 1 else 0) = _
      simp only [this]; rw [neg _ _ (P2 _ (cN2 i))]; cases c2 <;> norm_num [m4]
  let w : (Fin 3 → Co) → ℝ := fun t => (wm t : ℝ) / 3
  have wm6 : ∀ t, wm t ≤ 6 := fun t => by unfold wm; split_ifs <;> norm_num
  obtain ⟨ω, P, H, cP, ZH, -, hv, li, po, hi, -⟩ := hD G (mt G) h.lat ((le_max_left _ _).trans hn) G _ p p0 hp X S hX w
    (fun s => by positivity) (fun s => by
      have : ((wm s : ℕ) : ℝ) ≤ 6 := by exact_mod_cast wm6 s
      simp only [w]; linarith)
    (fun _ c => c.2 = true) (fun s hs d => by
      by_contra c
      have : wm s = 0 := by unfold wm; rw [if_neg fun r => c (r.1 d)]
      simp only [w, this] at hs; norm_num at hs)
    (fun _ => ∅) (fun d => by rw [card_empty]; push_cast; positivity)
    (fun d i _ c hc ⟨ω, hω⟩ => by
      have k : κ d i = c.1 := congrArg Prod.fst hω
      have : ∑ c', ∑ c'', w (tr d c c' c'') * eocc (mt G) p X d i c' c'' = n := by
        unfold eocc
        simp only [mul_sum, mm]
        rw [sum_congr rfl fun c' _ => sum_comm, sum_comm]
        have pt : ∀ x ∈ univ.filter fun x => lab (mt G) d x = i, ∑ c', ∑ c'', w (tr d c c' c'') *
            (((if κ (d + 1) (lab (mt G) (d + 1) x) = c'.1 then m4 (d + 1) c' else 0 : ℕ) : ℝ) / 4 * (((if κ (d + 2) (lab (mt G) (d + 2) x) = c''.1 then m4 (d + 2) c'' else 0 : ℕ) : ℝ) / 4)) =
            (TM d c false c.1 : ℝ) / 48 * (if κ (d + 1) (lab (mt G) (d + 1) x) = false then 1 else 0) +
            (TM d c true (!c.1) : ℝ) / 48 * (if κ (d + 1) (lab (mt G) (d + 1) x) = true then 1 else 0) := fun x hx => by
          have pr := h.par d x
          rw [(mem_filter.mp hx).2, k] at pr
          have e : ∑ c', ∑ c'', w (tr d c c' c'') *
            (((if κ (d + 1) (lab (mt G) (d + 1) x) = c'.1 then m4 (d + 1) c' else 0 : ℕ) : ℝ) / 4 * (((if κ (d + 2) (lab (mt G) (d + 2) x) = c''.1 then m4 (d + 2) c'' else 0 : ℕ) : ℝ) / 4)) =
            (TM d c (κ (d + 1) (lab (mt G) (d + 1) x)) (κ (d + 2) (lab (mt G) (d + 2) x)) : ℝ) / 48 := by
            unfold TM
            rw [Nat.cast_sum, sum_div]; refine sum_congr rfl fun c' _ => ?_
            rw [Nat.cast_sum, sum_div]; refine sum_congr rfl fun c'' _ => ?_
            rw [Nat.cast_mul, Nat.cast_mul]; simp only [w]; ring
          rw [e]
          cases r : κ (d + 1) (lab (mt G) (d + 1) x)
          · rw [r] at pr
            have : κ (d + 2) (lab (mt G) (d + 2) x) = c.1 := by simpa using pr.symm
            rw [this]; simp
          · rw [r] at pr
            have : κ (d + 2) (lab (mt G) (d + 2) x) = !c.1 := by rw [pr]; simp
            rw [this]; simp
        rw [sum_congr rfl pt, sum_add_distrib, ← mul_sum, ← mul_sum,
          line_sum h.lat (three_one d) i fun j => if κ (d + 1) j = false then (1 : ℝ) else 0,
          line_sum h.lat (three_one d) i fun j => if κ (d + 1) j = true then (1 : ℝ) else 0, h.half', h.half']
        have := congrArg (Nat.cast (R := ℝ)) (TM_sum d c hc)
        push_cast at this
        have e : (TM d c false c.1 : ℝ) = 96 - TM d c true (!c.1) := by linarith
        rw [e]; ring
      rw [this, sub_self, abs_zero]; positivity)
    (3 / 4) (fun r _ hr => by
      have e : univ.filter r = univ.filter fun c : Co => c.2 = true := by ext c; simp only [mem_filter, hr]
      have : ∀ i, ∑ c with r c, mu p X 0 i c = 1 / 2 + 1 / 2 * if κ 0 i = false then 1 else 0 := fun i => by
        rw [e]; simp only [mm]
        rw [← sum_div, ← Nat.cast_sum, m4_row]; push_cast; split_ifs <;> norm_num
      rw [sum_congr rfl fun i _ => this i, sum_add_distrib, ← mul_sum, h.half', sum_const, card_univ, nsmul_eq_mul, ← hnd]
      apply le_of_eq; ring)
    (fun d => K.image (lab (mt G) d)) (fun d => by
      have : ((K.image (lab (mt G) d)).card : ℝ) ≤ 3 := by exact_mod_cast c3 d
      linarith)
  have R : Answers (mt G) (X ω) (fun t => 0 < w t) (fun _ c => c.2 = true) P H := ⟨hv, li, po, hi⟩
  refine finish h.lat E2 R (hm P cP) (fun r hr d => ZH d (mem_image_of_mem _ hr)) fun r hr d x hx => ?_
  have pr := h.zero x
  obtain ⟨x1, x2⟩ := x
  have pr : (κ 0 x1 ^^ κ 1 x2 ^^ κ 2 (x1 * x2)) = false := pr
  have bt0 : κ 0 x1 = false → (X ω 0 x1).2 = true := fun k => by
    show bt ω 0 x1 = true
    have k : κ 0 _ = false := k; rw [B0, if_neg (by rw [k]; decide)]
  have bt1 : κ 1 x2 = true → (X ω 1 x2).2 = true := fun k => by
    show bt ω 1 x2 = true
    have k : κ 1 _ = true := k; rw [B1, if_neg (by rw [k]; decide)]
  have bt2 : (∀ v ∈ N2 (x1 * x2), (ω v).1 = false) → (X ω 2 (x1 * x2)).2 = true := fun k => by
    show bt ω 2 (x1 * x2) = true
    rw [B2]; exact decide_eq_true k
  fin_cases d
  · have a : x1 ∈ A := KA (mem_image.mpr ⟨r, hr, hx.symm⟩)
    cases k : κ 1 x2
    swap
    · exact ⟨1, by decide, .inr (bt1 k)⟩
    have k2 : κ 2 (x1 * x2) = false := by rw [Ak _ a, k] at pr; simpa using pr
    by_cases u : ∀ v ∈ D1 x2, f1 x2 v (ω v)
    · refine ⟨2, by decide, .inr (bt2 fun v hv => ?_)⟩
      simp only [N2] at hv; rw [if_neg (by rw [k2]; decide)] at hv
      obtain ⟨b, hb, rfl⟩ := mem_image.mp hv
      exact (u _ (mem_image.mpr ⟨(x1, b), mem_product.mpr ⟨a, hb⟩, by simp [mul_assoc]⟩)).1
    · refine ⟨1, by decide, .inr ?_⟩
      show bt ω 1 x2 = true
      rw [B1, if_pos k, decide_eq_false u]; rfl
  · have a : x2 ∈ B := KB (mem_image.mpr ⟨r, hr, hx.symm⟩)
    cases k : κ 0 x1
    · exact ⟨0, by decide, .inr (bt0 k)⟩
    have k2 : κ 2 (x1 * x2) = true := by rw [Bk _ a, k] at pr; simpa using pr
    by_cases u : ∀ v ∈ D0 x1, f0 x1 v (ω v)
    · refine ⟨2, by decide, .inr (bt2 fun v hv => ?_)⟩
      simp only [N2] at hv; rw [if_pos k2] at hv
      obtain ⟨b, hb, rfl⟩ := mem_image.mp hv
      exact (u _ (mem_image.mpr ⟨(x2, b), mem_product.mpr ⟨a, hb⟩, rfl⟩)).1
    · refine ⟨0, by decide, .inr ?_⟩
      show bt ω 0 x1 = true
      rw [B0, if_pos k, decide_eq_false u]; rfl
  · have k2 : κ 2 (x1 * x2) = false := by
      have hx : x1 * x2 = lab (mt G) 2 r := hx
      rw [hx]; exact hK r hr 2
    cases k : κ 0 x1
    · exact ⟨0, by decide, .inr (bt0 k)⟩
    · exact ⟨1, by decide, .inr (bt1 (by rw [k, k2] at pr; simpa using pr))⟩

end MetricDimension

import MetricDimension.Deal
import MetricDimension.SixCells
import MetricDimension.Carve
import MetricDimension.LastAbelian
import MetricDimension.ClassLower

/-! **The last round in any group.** If the target is at one of two cells on a common line of the multiplication
table of a large group of order `n`, then after its next move `(2/3 + ε) n` probes find it. -/

open Finset

set_option linter.unusedSectionVars false
set_option linter.deprecated false

namespace MetricDimension

variable {G : Type} [Group G]

/-- The multiplication table. -/
def mt (G : Type) [Group G] : G → G → G := fun x y => x * y

lemma mt_latin : IsLatin (mt G) := isLatin_mul G

/-- The maps `x ↦ gᵃ x gᵇ` and `x ↦ gᵃ x⁻¹ gᵇ` with `a, b ∈ {-1, 0, 1}`. -/
def tw (g : G) (j : Bool × Fin 3 × Fin 3) (x : G) : G :=
  g ^ ((j.2.1 : ℕ) - 1 : ℤ) * (if j.1 then x else x⁻¹) * g ^ ((j.2.2 : ℕ) - 1 : ℤ)

lemma tw_inv (g : G) (j : Bool × Fin 3 × Fin 3) : ∃ j', ∀ x, tw g j' (tw g j x) = x := by
  obtain ⟨s, a, b⟩ := j
  have e : ∀ a : Fin 3, ((Fin.rev a : Fin 3) : ℕ) - 1 = -(((a : ℕ) : ℤ) - 1) := by decide
  cases s
  · refine ⟨(false, b, a), fun x => ?_⟩
    simp [tw, mul_assoc]
  · refine ⟨(true, Fin.rev a, Fin.rev b), fun x => ?_⟩
    simp only [tw, e, if_true, zpow_neg]
    group

lemma grows_group [DecidableEq G] (g : G) : Grows (tw g) fun r => 2 * (2 * r + 1) ^ 2 := by
  intro x0
  let wd : Bool × ℤ × ℤ → G := fun q => g ^ q.2.1 * (if q.1 then x0 else x0⁻¹) * g ^ q.2.2
  refine ⟨fun r => ((univ : Finset Bool) ×ˢ (Icc (-(r : ℤ)) r) ×ˢ Icc (-(r : ℤ)) r).image wd, ?_, ?_, ?_⟩
  · exact mem_image.mpr ⟨(true, 0, 0), by simp, by simp [wd]⟩
  · intro r x hx
    obtain ⟨⟨s, a, b⟩, hm, rfl⟩ := mem_image.mp hx
    simp only [mem_product, mem_univ, true_and, mem_Icc] at hm
    refine ⟨mem_image.mpr ⟨(s, a, b), ?_, rfl⟩, fun ⟨t, a', b'⟩ => ?_⟩
    · simp only [mem_product, mem_univ, true_and, mem_Icc]; push_cast; omega
    have ha := a'.isLt; have hb := b'.isLt
    cases t
    · refine mem_image.mpr ⟨(!s, ((a' : ℕ) - 1 : ℤ) - b, ((b' : ℕ) - 1 : ℤ) - a), ?_, ?_⟩
      · simp only [mem_product, mem_univ, true_and, mem_Icc]; push_cast; omega
      · simp only [wd, tw]
        rw [zpow_sub, sub_eq_neg_add (((b' : ℕ) : ℤ) - 1) a, zpow_add, zpow_neg]
        cases s <;> simp [mul_assoc]
    · refine mem_image.mpr ⟨(s, ((a' : ℕ) - 1 : ℤ) + a, b + ((b' : ℕ) - 1 : ℤ)), ?_, ?_⟩
      · simp only [mem_product, mem_univ, true_and, mem_Icc]; push_cast; omega
      · simp only [wd, tw, if_true]
        rw [zpow_add, zpow_add]
        simp [mul_assoc]
  · intro r
    refine card_image_le.trans ?_
    rw [card_product, card_product, Int.card_Icc, card_univ, Fintype.card_bool]
    apply le_of_eq
    have : ((r : ℤ) + 1 - -(r : ℤ)).toNat = 2 * r + 1 := by omega
    rw [this, ← pow_two]

/-- Coordinates of the lines, such that the three lines of `k` have coordinate one. -/
def ph (k : G × G) (d : Fin 3) (i : G) : G := if d = 0 then k.1⁻¹ * i else if d = 1 then i * k.2⁻¹ else k.1⁻¹ * i * k.2⁻¹

lemma ph_inj (k : G × G) (d : Fin 3) : Function.Injective (ph k d) := by
  intro i j e; unfold ph at e; split_ifs at e <;> simpa using e

/-- Two cells on a common line: along each line of the two cells the other two coordinates are linked by one of the maps. -/
lemma linked (k k' : G × G) (hk : ∃ d, lab (mt G) d k = lab (mt G) d k') : ∃ g : G, ∀ q, (q = k ∨ q = k') → ∀ d, ∃ j,
    ∀ x, lab (mt G) d x = lab (mt G) d q → tw g j (ph k (d + 1) (lab (mt G) (d + 1) x)) = ph k (d + 2) (lab (mt G) (d + 2) x) := by
  obtain ⟨r, c⟩ := k
  obtain ⟨r', c'⟩ := k'
  obtain ⟨u, rfl⟩ : ∃ u, r' = r * u := ⟨r⁻¹ * r', by simp⟩
  obtain ⟨v, rfl⟩ : ∃ v, c' = v * c := ⟨c' * c⁻¹, by simp⟩
  have one : u = 1 ∨ v = 1 ∨ u * v = 1 := by
    obtain ⟨d, hd⟩ := hk
    fin_cases d <;> simp [lab, mt] at hd
    · exact .inl hd
    · exact .inr (.inl hd)
    · refine .inr (.inr ?_)
      have : r * c = r * (u * v) * c := by rw [hd]; simp only [mul_assoc]
      have := mul_right_cancel this
      simpa using this.symm
  -- the three kinds of lines
  have key : ∀ g a b : G, (∃ i : Fin 3, g ^ ((i : ℕ) - 1 : ℤ) = a) → (∃ i : Fin 3, g ^ ((i : ℕ) - 1 : ℤ) = b⁻¹) →
      (∃ i : Fin 3, g ^ ((i : ℕ) - 1 : ℤ) = a * b) → ∀ d, ∃ j, ∀ x, lab (mt G) d x = lab (mt G) d (r * a, b * c) →
        tw g j (ph (r, c) (d + 1) (lab (mt G) (d + 1) x)) = ph (r, c) (d + 2) (lab (mt G) (d + 2) x) := by
    rintro g a b ⟨i, hi⟩ ⟨i', hi'⟩ ⟨i'', hi''⟩ d
    have z : g ^ (((1 : Fin 3) : ℕ) - 1 : ℤ) = 1 := by simp
    fin_cases d
    · refine ⟨(true, i, 1), fun ⟨x, y⟩ e => ?_⟩
      have e : x = r * a := e
      show _ * _ * _ = _
      rw [hi, z, e]; simp [ph, lab, mt, mul_assoc]
    · refine ⟨(true, 1, i'), fun ⟨x, y⟩ e => ?_⟩
      have e : y = b * c := e
      show _ * _ * _ = _
      rw [hi', z, e]
      show _ = ph (r, c) 0 x
      have : ph (r, c) ((1 : Fin 3) + 1) (lab (mt G) ((1 : Fin 3) + 1) (x, b * c)) = r⁻¹ * (x * (b * c)) * c⁻¹ := rfl
      show 1 * (if true = true then ph (r, c) ((1 : Fin 3) + 1) (lab (mt G) ((1 : Fin 3) + 1) (x, b * c)) else _) * _ = _
      rw [this]; simp [ph, mul_assoc]
    · refine ⟨(false, 1, i''), fun ⟨x, y⟩ e => ?_⟩
      have e : x * y = r * a * (b * c) := e
      show _ * _ * _ = _
      rw [hi'', z]
      show 1 * (ph (r, c) 0 x)⁻¹ * _ = ph (r, c) 1 y
      have : y = x⁻¹ * (r * a * (b * c)) := by rw [← e]; simp
      rw [this]; simp [ph, mul_assoc]
  have z0 : ∀ g : G, g ^ (((0 : Fin 3) : ℕ) - 1 : ℤ) = g⁻¹ := fun g => by simp
  have z1 : ∀ g : G, g ^ (((1 : Fin 3) : ℕ) - 1 : ℤ) = 1 := fun g => by simp
  have z2 : ∀ g : G, g ^ (((2 : Fin 3) : ℕ) - 1 : ℤ) = g := fun g => by simp
  have k1 : ∀ g : G, ∀ d, ∃ j, ∀ x, lab (mt G) d x = lab (mt G) d (r, c) →
        tw g j (ph (r, c) (d + 1) (lab (mt G) (d + 1) x)) = ph (r, c) (d + 2) (lab (mt G) (d + 2) x) := fun g => by
    have := key g 1 1 ⟨1, z1 g⟩ ⟨1, by rw [z1]; simp⟩ ⟨1, by rw [z1]; simp⟩
    simpa using this
  rcases one with rfl | rfl | h
  · refine ⟨v, ?_⟩; rintro q (rfl | rfl)
    · exact k1 v
    · exact key v 1 v ⟨1, z1 v⟩ ⟨0, z0 v⟩ ⟨2, by rw [z2]; simp⟩
  · refine ⟨u, ?_⟩; rintro q (rfl | rfl)
    · exact k1 u
    · exact key u u 1 ⟨2, z2 u⟩ ⟨1, by rw [z1]; simp⟩ ⟨2, by rw [z2]; simp⟩
  · refine ⟨u, ?_⟩; rintro q (rfl | rfl)
    · exact k1 u
    · exact key u u v ⟨2, z2 u⟩ ⟨2, by rw [z2]; exact eq_inv_of_mul_eq_one_left h⟩ ⟨1, by rw [z1, h]⟩

lemma mu_third {V I : Type} [Fintype I] [DecidableEq I] [Fintype V] [DecidableEq V] (t : Fin 3 → I → V) (d : Fin 3) (i : I) (c : Fin 3) :
    mu (fun _ : Fin 3 => (1 / 3 : ℝ)) (fun ω : V → Fin 3 => fun d i => ω (t d i)) d i c = 1 / 3 := by
  have hp : ∑ _a : Fin 3, (1 / 3 : ℝ) = 1 := by simp
  have same : ∀ c c' : Fin 3, mu (fun _ : Fin 3 => (1 / 3 : ℝ)) (fun ω : V → Fin 3 => fun d i => ω (t d i)) d i c =
      mu (fun _ : Fin 3 => (1 / 3 : ℝ)) (fun ω : V → Fin 3 => fun d i => ω (t d i)) d i c' := fun c c' => by
    unfold mu Ex
    refine Fintype.sum_equiv (Equiv.arrowCongr (Equiv.refl V) (Equiv.swap c c')) _ _ fun ω => ?_
    have : ((Equiv.arrowCongr (Equiv.refl V) (Equiv.swap c c')) ω (t d i) = c') ↔ ω (t d i) = c := by
      simp [Equiv.swap_apply_eq_iff]
    simp only [this]
  have s := mu_sum hp (X := fun ω : V → Fin 3 => fun d i => ω (t d i)) d i
  rw [sum_congr rfl fun c' _ => same c' c, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at s
  push_cast at s; linarith

/-- The weights of the two types `(1, 2, 0)` and `(2, 0, 1)`. -/
noncomputable def w9 (t : Fin 3 → Fin 3) : ℝ := if (∀ e, t e = e + 1) ∨ ∀ e, t e = e + 2 then 9 else 0

lemma w9_sum (d c : Fin 3) (h : c ≠ d) : ∑ c', ∑ c'', w9 (tr d c c' c'') = 9 := by
  have : ∑ c' : Fin 3, ∑ c'' : Fin 3, (if (∀ e, tr d c c' c'' e = e + 1) ∨ ∀ e, tr d c c' c'' e = e + 2 then 9 else 0 : ℕ) = 9 := by
    revert d c; decide
  unfold w9
  exact_mod_cast this

set_option maxHeartbeats 1000000 in
theorem last_pair {ε : ℝ} (hε : 0 < ε) : ∃ n0 : ℕ, ∀ (G : Type) [Group G] [Fintype G] [DecidableEq G],
    n0 ≤ Fintype.card G → ∀ k k' : G × G, (∃ d, lab (mt G) d k = lab (mt G) d k') → ∃ P : Finset (G × G),
      (P.card : ℝ) ≤ (2 / 3 + ε) * Fintype.card G ∧
      ∀ x ∈ cl (latinGraph (mt G)) {k, k'}, ∀ y ∈ cl (latinGraph (mt G)) {k, k'},
        (∀ p ∈ P, (latinGraph (mt G)).dist x p = (latinGraph (mt G)).dist y p) → x = y := by
  classical
  set η : ℝ := ε / 100 with hη
  have h0 : 0 < η := by positivity
  let J := Bool × Fin 3 × Fin 3
  obtain ⟨N, hN⟩ := carve J (fun r => 2 * (2 * r + 1) ^ 2) (poly_lt _) h0
  obtain ⟨τ0, ht0, hD⟩ := deal (Fin 3) h0 (show (0 : ℝ) ≤ 9 by norm_num) (N + 1)
  obtain ⟨n1, hD⟩ := hD 1 one_pos
  obtain ⟨n2, hn2⟩ := exists_nat_ge (2 / τ0)
  refine ⟨max n1 n2, fun G _ _ _ hn k k' hk => ?_⟩
  set n := Fintype.card G with hnd
  have m1 : 2 ≤ τ0 * n := by
    have : 2 / τ0 ≤ n := hn2.trans (by exact_mod_cast (le_max_right _ _).trans hn)
    rwa [div_le_iff₀ ht0, mul_comm] at this
  have n0 : (0 : ℝ) < n := by exact_mod_cast Fintype.card_pos
  have h := mt_latin (G := G)
  set L := mt G with hL
  obtain ⟨g, hg⟩ := linked k k' hk
  obtain ⟨part, pN, cut⟩ := hN G (tw g) (tw_inv g) (grows_group g)
  let t : Fin 3 → G → G := fun d i => part (ph k d i)
  let K : Finset (G × G) := {k, k'}
  have cK : K.card ≤ 2 := card_le_two
  have mt3 := mu_third t
  have ec : ∀ d i c c', eocc L (fun _ : Fin 3 => (1 / 3 : ℝ)) (fun ω : G → Fin 3 => fun d i => ω (t d i)) d i c c' = n / 9 := fun d i c c' => by
    unfold eocc
    simp only [mt3]
    rw [sum_const, line_full h, nsmul_eq_mul]; ring
  obtain ⟨ω, P, H, cP, ZH, cH, hv, li, po, hi, -⟩ := hD G L h ((le_max_left _ _).trans hn) G (Fin 3) (fun _ => 1 / 3)
    (fun _ => by norm_num) (by simp) (fun ω d i => ω (t d i)) (fun d i => {t d i})
    ⟨fun d i ω ω' e => e _ (mem_singleton_self _), fun d i => by simp, fun d v => by
      refine le_trans ?_ ((pN v).trans (Nat.le_succ _))
      exact card_le_card_of_injOn (ph k d) (fun i hi => by
        have := (mem_filter.mp (mem_coe.mp hi)).2
        exact mem_coe.mpr (mem_filter.mpr ⟨mem_univ _, (mem_singleton.mp this).symm⟩)) fun i _ j _ e => ph_inj k d e⟩
    w9 (fun s => by unfold w9; split_ifs <;> norm_num) (fun s => by unfold w9; split_ifs <;> norm_num)
    (fun d c => c ≠ d) (fun s hs d => by
      unfold w9 at hs
      split_ifs at hs with q
      · rcases q with q | q <;> rw [q d] <;> (clear * -; revert d; decide)
      · exact absurd hs (lt_irrefl _))
    (fun _ => ∅) (fun d => by rw [card_empty]; push_cast; positivity)
    (fun d i _ c hc _ => by
      simp only [ec, ← sum_mul]
      rw [w9_sum d c hc]
      have : 9 * ((n : ℝ) / 9) - n = 0 := by ring
      rw [this, abs_zero]; positivity)
    (2 / 3) (fun q _ hq => by
      have : univ.filter q = {1, 2} := by
        ext c; rw [mem_filter, hq]; revert c; decide
      rw [this]
      simp only [mt3]
      rw [sum_congr rfl fun i _ => by rw [sum_const], sum_const, card_univ]
      rw [show (({1, 2} : Finset (Fin 3)).card) = 2 from rfl]
      simp only [nsmul_eq_mul]
      apply le_of_eq; push_cast; ring)
    (fun d => K.image (lab L d)) (fun d => by
      have : ((K.image (lab L d)).card : ℝ) ≤ 2 := by exact_mod_cast card_image_le.trans cK
      linarith)
  -- cells on the named lines that are not regular
  let F : Fin 3 → G → Fin 3 := fun d i => ω (t d i)
  let Q : Finset (G × G) := (K ×ˢ (univ : Finset (Fin 3))).biUnion fun j => univ.filter fun x => lab L j.2 x = lab L j.2 j.1 ∧
    (lab L (j.2 + 1) x ∈ H (j.2 + 1) ∨ lab L (j.2 + 2) x ∈ H (j.2 + 2) ∨
      F (j.2 + 1) (lab L (j.2 + 1) x) ≠ F (j.2 + 2) (lab L (j.2 + 2) x))
  have cQ : (Q.card : ℝ) ≤ 18 * η * n := by
    have one : ∀ j ∈ K ×ˢ (univ : Finset (Fin 3)), ((univ.filter fun x => lab L j.2 x = lab L j.2 j.1 ∧
        (lab L (j.2 + 1) x ∈ H (j.2 + 1) ∨ lab L (j.2 + 2) x ∈ H (j.2 + 2) ∨
          F (j.2 + 1) (lab L (j.2 + 1) x) ≠ F (j.2 + 2) (lab L (j.2 + 2) x))).card : ℝ) ≤ 3 * η * n := fun ⟨q, d⟩ hq => by
      have hq : q = k ∨ q = k' := by simpa [K] using (mem_product.mp hq).1
      obtain ⟨j, hj⟩ := hg q hq d
      simp only
      have on : ∀ e, e ≠ d → ((univ.filter fun x => lab L d x = lab L d q ∧ lab L e x ∈ H e).card ≤ (H e).card) := fun e ed =>
        card_le_card_of_injOn (lab L e) (fun x hx => (mem_filter.mp hx).2.2) fun x hx y hy r =>
          h.lab_inj ed r ((mem_filter.mp hx).2.1.trans (mem_filter.mp hy).2.1.symm)
      have a1 := on (d + 1) (three_one d)
      have a2 := on (d + 2) (three_two d)
      have a3 : (univ.filter fun x => lab L d x = lab L d q ∧ F (d + 1) (lab L (d + 1) x) ≠ F (d + 2) (lab L (d + 2) x)).card ≤
          (univ.filter fun x => part (tw g j x) ≠ part x).card := by
        refine card_le_card_of_injOn (fun x => ph k (d + 1) (lab L (d + 1) x)) (fun x hx => ?_) fun x hx y hy r =>
          h.lab_inj (three_one d) (ph_inj k _ r) ((mem_filter.mp hx).2.1.trans (mem_filter.mp hy).2.1.symm)
        obtain ⟨-, b1, b2⟩ := mem_filter.mp hx
        refine mem_coe.mpr (mem_filter.mpr ⟨mem_univ _, fun c => b2 ?_⟩)
        rw [hj x b1] at c
        show ω (part _) = ω (part _)
        rw [c]
      have a4 : (univ.filter fun x => lab L d x = lab L d q ∧ (lab L (d + 1) x ∈ H (d + 1) ∨ lab L (d + 2) x ∈ H (d + 2) ∨
          F (d + 1) (lab L (d + 1) x) ≠ F (d + 2) (lab L (d + 2) x))).card ≤
          (H (d + 1)).card + ((H (d + 2)).card + (univ.filter fun x => part (tw g j x) ≠ part x).card) := by
        refine le_trans (card_le_card fun x hx => ?_) ((card_union_le _ _).trans (add_le_add a1 ((card_union_le _ _).trans (add_le_add a2 a3))))
        obtain ⟨-, b1, b2 | b2 | b2⟩ := mem_filter.mp hx
        · exact mem_union_left _ (mem_filter.mpr ⟨mem_univ _, b1, b2⟩)
        · exact mem_union_right _ (mem_union_left _ (mem_filter.mpr ⟨mem_univ _, b1, b2⟩))
        · exact mem_union_right _ (mem_union_right _ (mem_filter.mpr ⟨mem_univ _, b1, b2⟩))
      have a5 := (Nat.cast_le (α := ℝ)).mpr a4
      have a6 : ((univ.filter fun x => part (tw g j x) ≠ part x).card : ℝ) ≤ η * n :=
        (single_le_sum (f := fun j => ((univ.filter fun x => part (tw g j x) ≠ part x).card : ℝ)) (fun _ _ => Nat.cast_nonneg _) (mem_univ j)).trans cut
      push_cast at a5
      linarith [cH (d + 1), cH (d + 2)]
    have t := (Nat.cast_le (α := ℝ)).mpr (card_biUnion_le : Q.card ≤ _)
    rw [Nat.cast_sum] at t
    refine t.trans ((sum_le_card_nsmul _ _ _ one).trans ?_)
    rw [card_product, card_univ, Fintype.card_fin, nsmul_eq_mul]
    have : ((K.card * 3 : ℕ) : ℝ) ≤ 6 := by exact_mod_cast Nat.mul_le_mul_right 3 cK
    have := mul_le_mul_of_nonneg_right this (show 0 ≤ 3 * η * n by positivity)
    linarith
  refine ⟨P ∪ Q, ?_, resolve h F hv (fun d i hi x hx e => ?_) (fun d i hh fd => hi d i hh fd)
    (fun q hq d => ZH d (mem_image_of_mem _ hq)) fun q hq d v e => ?_⟩
  · have a : ((P ∪ Q).card : ℝ) ≤ P.card + Q.card := by exact_mod_cast card_union_le _ _
    have : 19 * η * n ≤ ε * n := mul_le_mul_of_nonneg_right (by rw [hη]; linarith) n0.le
    linarith
  · have := po d i hi x hx e
    unfold w9 at this
    split_ifs at this with c
    · exact c
    · exact absurd this (lt_irrefl _)
  · by_cases c : v ∈ Q
    · exact .inl (mem_union_right _ c)
    right
    have c' : ¬ (lab L (d + 1) v ∈ H (d + 1) ∨ lab L (d + 2) v ∈ H (d + 2) ∨
      F (d + 1) (lab L (d + 1) v) ≠ F (d + 2) (lab L (d + 2) v)) := fun z =>
      c (mem_biUnion.mpr ⟨(q, d), mem_product.mpr ⟨hq, mem_univ _⟩, mem_filter.mpr ⟨mem_univ _, e, z⟩⟩)
    push Not at c'
    refine ⟨F (d + 1) (lab L (d + 1) v), fun e ed => ?_⟩
    rcases three_cov d e with rfl | rfl | rfl
    · exact absurd rfl ed
    · exact ⟨c'.1, rfl⟩
    · exact ⟨c'.2.1, c'.2.2.symm⟩

end MetricDimension

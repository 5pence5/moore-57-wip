import MetricDimension.Deal

/-! **Two classes of lines.** In a Latin square whose lines in each direction fall into two halves, such that each cell
has an even number of lines of the second class, colour each line by its class and a fair coin. Then `(3/4 + ε) n`
probes hit all lines of the second class and the lines of the first class with coin `true`. -/

open Finset

set_option linter.unusedSectionVars false
set_option linter.deprecated false

namespace MetricDimension

variable {I V Ω : Type} [Fintype I] [DecidableEq I] [Fintype V] [DecidableEq V] [Fintype Ω]
variable {L : I → I → I} {p : Ω → ℝ}

/-- Two classes of lines, `false` and `true`. -/
structure Signed (L : I → I → I) (κ : Fin 3 → I → Bool) : Prop where
  lat : IsLatin L
  zero : ∀ x : I × I, (κ 0 (lab L 0 x) ^^ κ 1 (lab L 1 x) ^^ κ 2 (lab L 2 x)) = false
  half : ∀ d q, 2 * (univ.filter fun i => κ d i = q).card = Fintype.card I

variable {κ : Fin 3 → I → Bool}

lemma Signed.par (h : Signed L κ) (d : Fin 3) (x : I × I) :
    κ d (lab L d x) = (κ (d + 1) (lab L (d + 1) x) ^^ κ (d + 2) (lab L (d + 2) x)) := by
  have : ∀ t : Fin 3 → Bool, (t 0 ^^ t 1 ^^ t 2) = false → ∀ d, t d = (t (d + 1) ^^ t (d + 2)) := by decide
  exact this (fun e => κ e (lab L e x)) (h.zero x) d

lemma line_sum (h : IsLatin L) {d e : Fin 3} (ed : e ≠ d) (i : I) (f : I → ℝ) :
    ∑ x with lab L d x = i, f (lab L e x) = ∑ j, f j := by
  refine sum_bij (fun x _ => lab L e x) (fun _ _ => mem_univ _) (fun x hx y hy q =>
    h.lab_inj ed q ((mem_filter.mp hx).2.trans (mem_filter.mp hy).2.symm)) (fun j _ => ?_) fun _ _ => rfl
  obtain ⟨x, x1, x2⟩ := h.meet ed j i
  exact ⟨x, mem_filter.mpr ⟨mem_univ _, x2⟩, x1⟩

lemma Signed.half' (h : Signed L κ) (d : Fin 3) (q : Bool) : ∑ j, (if κ d j = q then (1 : ℝ) else 0) = Fintype.card I / 2 := by
  rw [sum_boole]
  have := h.half d q
  have : (2 : ℝ) * (univ.filter fun i => κ d i = q).card = Fintype.card I := by exact_mod_cast this
  linarith

abbrev Co := Bool × Bool

/-- Fair coins. -/
def Fair (p : Ω → ℝ) (X : (V → Ω) → Fin 3 → I → Co) (κ : Fin 3 → I → Bool) : Prop :=
  ∀ d i c, mu p X d i c = if κ d i = c.1 then 1 / 2 else 0

lemma eocc_fair (h : Signed L κ) {X : (V → Ω) → Fin 3 → I → Co} (fa : Fair p X κ) (d : Fin 3) (i : I) (c c' : Co) :
    eocc L p X d i c c' = (if κ d i = (c.1 ^^ c'.1) then 1 else 0) * (Fintype.card I / 8 : ℝ) := by
  unfold eocc
  have : ∀ x ∈ univ.filter fun x => lab L d x = i, mu p X (d + 1) (lab L (d + 1) x) c * mu p X (d + 2) (lab L (d + 2) x) c' =
      ((if κ d i = (c.1 ^^ c'.1) then 1 else 0) / 4) * (if κ (d + 1) (lab L (d + 1) x) = c.1 then (1 : ℝ) else 0) := fun x hx => by
    have a := h.par d x
    rw [(mem_filter.mp hx).2] at a
    rw [fa, fa, a]
    generalize κ (d + 1) (lab L (d + 1) x) = u
    generalize κ (d + 2) (lab L (d + 2) x) = v
    obtain ⟨q, -⟩ := c; obtain ⟨q', -⟩ := c'
    cases u <;> cases v <;> cases q <;> cases q' <;> norm_num
  have l := line_sum h.lat (three_one d) i fun j => if κ (d + 1) j = c.1 then (1 : ℝ) else 0
  rw [sum_congr rfl this, ← mul_sum, l, h.half']; ring

/-- The types used: an even number of lines of the second class, not zero, and the lines of the first class have coin `true`. -/
def ty2 (t : Fin 3 → Co) : Prop := (∃ e, (t e).1 = true) ∧ ((t 0).1 ^^ (t 1).1 ^^ (t 2).1) = false ∧ ∀ e, (t e).1 = true ∨ (t e).2 = true

instance : DecidablePred ty2 := fun t => by unfold ty2; infer_instance

noncomputable def w2 (t : Fin 3 → Co) : ℝ := if ty2 t then 2 else 0

lemma w2_sum (d : Fin 3) (c : Co) (h : c.1 = true ∨ c.2 = true) :
    ∑ c', ∑ c'', w2 (tr d c c' c'') * (if c.1 = (c'.1 ^^ c''.1) then 1 else 0) = 8 := by
  have : ∑ c' : Co, ∑ c'' : Co, (if ty2 (tr d c c' c'') then 2 else 0) * (if c.1 = (c'.1 ^^ c''.1) then 1 else 0) = 8 := by
    revert d c; decide +kernel
  unfold w2
  exact_mod_cast this

/-- What a round gives: heavy lines have three probes, other lines at most one, of a given type, and each line that is to
be hit has one. -/
structure Answers {C : Type} (L : I → I → I) (F : Fin 3 → I → C) (ty : (Fin 3 → C) → Prop) (hit : Fin 3 → C → Prop)
    (P : Finset (I × I)) (H : Fin 3 → Finset I) : Prop where
  hv : ∀ d, ∀ i ∈ H d, 3 ≤ (P.filter fun x => lab L d x = i).card
  li : ∀ d, ∀ i ∉ H d, ∀ x ∈ P, ∀ y ∈ P, lab L d x = i → lab L d y = i → x = y
  po : ∀ d, ∀ i ∉ H d, ∀ x ∈ P, lab L d x = i → ty fun e => F e (lab L e x)
  hi : ∀ d, ∀ i ∉ H d, hit d (F d i) → ∃ x ∈ P, lab L d x = i

/-- The number of lines of a colour, from the counts on a line in another direction. -/
lemma colour_count {C : Type} [Fintype C] [DecidableEq C] (h : IsLatin L) (F : Fin 3 → I → C) (d : Fin 3) (j : I) (c : C) :
    ∑ c', occ L F d j c c' = (univ.filter fun i => F (d + 1) i = c).card ∧
    ∑ c', occ L F d j c' c = (univ.filter fun i => F (d + 2) i = c).card := by
  have bij : ∀ e, e ≠ d → (univ.filter fun x => lab L d x = j ∧ F e (lab L e x) = c).card = (univ.filter fun i => F e i = c).card := fun e ed => by
    refine card_bij (fun x _ => lab L e x) (fun x hx => mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hx).2.2⟩) (fun x hx y hy q =>
      h.lab_inj ed q ((mem_filter.mp hx).2.1.trans (mem_filter.mp hy).2.1.symm)) fun i hi => ?_
    obtain ⟨x, x1, x2⟩ := h.meet ed i j
    exact ⟨x, mem_filter.mpr ⟨mem_univ _, x2, by rw [x1]; exact (mem_filter.mp hi).2⟩, x1⟩
  constructor
  · rw [← bij _ (three_one d), card_eq_sum_card_fiberwise (f := fun x => F (d + 2) (lab L (d + 2) x)) (t := univ) fun _ _ => mem_coe.mpr (mem_univ _)]
    refine sum_congr rfl fun c' _ => ?_
    unfold occ; rw [filter_filter]; congr 1; ext x; simp only [mem_filter, and_assoc]
  · rw [← bij _ (three_two d), card_eq_sum_card_fiberwise (f := fun x => F (d + 1) (lab L (d + 1) x)) (t := univ) fun _ _ => mem_coe.mpr (mem_univ _)]
    refine sum_congr rfl fun c' _ => ?_
    unfold occ; rw [filter_filter]; congr 1; ext x; simp only [mem_filter, and_assoc]; tauto

/-- The lines of the first class that are not hit, in the two directions other than `d`, are well spread. -/
structure Nice (L : I → I → I) (κ : Fin 3 → I → Bool) (τ : ℝ) (d : Fin 3) (U U' : Finset I) : Prop where
  c1 : ∀ i ∈ U, κ (d + 1) i = false
  c2 : ∀ i ∈ U', κ (d + 2) i = false
  n1 : |(U.card : ℝ) - Fintype.card I / 4| ≤ τ * Fintype.card I
  n2 : |(U'.card : ℝ) - Fintype.card I / 4| ≤ τ * Fintype.card I
  n3 : ∃ E : Finset I, (E.card : ℝ) ≤ τ * Fintype.card I ∧ ∀ j ∉ E, κ d j = false →
    |((univ.filter fun x => lab L d x = j ∧ lab L (d + 1) x ∈ U ∧ lab L (d + 2) x ∈ U').card : ℝ) - Fintype.card I / 8| ≤ τ * Fintype.card I

theorem fair_round {ε : ℝ} (hε : 0 < ε) (b : ℕ) : ∃ τ0 > (0 : ℝ), ∀ τ > (0 : ℝ), ∃ n0 : ℕ,
    ∀ (I : Type) [Fintype I] [DecidableEq I] (L : I → I → I) (κ : Fin 3 → I → Bool), Signed L κ → n0 ≤ Fintype.card I →
    ∀ (V Ω : Type) [Fintype V] [DecidableEq V] [Fintype Ω] (p : Ω → ℝ), (∀ a, 0 ≤ p a) → ∑ a, p a = 1 →
    ∀ (X : (V → Ω) → Fin 3 → I → Co) (S : Fin 3 → I → Finset V), Loc X S b → Fair p X κ → (∀ ω d i, (X ω d i).1 = κ d i) →
    ∀ Z : Fin 3 → Finset I, (∀ d, ((Z d).card : ℝ) ≤ τ0 * Fintype.card I) →
      ∃ (ω : V → Ω) (P : Finset (I × I)) (H : Fin 3 → Finset I),
        (P.card : ℝ) ≤ (3 / 4 + ε) * Fintype.card I ∧ (∀ d, Z d ⊆ H d) ∧
        Answers L (X ω) ty2 (fun _ c => c.1 = true ∨ c.2 = true) P H ∧
        ∀ d, Nice L κ τ d (univ.filter fun i => X ω (d + 1) i = (false, false)) (univ.filter fun i => X ω (d + 2) i = (false, false)) := by
  obtain ⟨τ0, t0, hD⟩ := deal Co hε (show (0 : ℝ) ≤ 2 by norm_num) b
  refine ⟨τ0, t0, fun τ hτ => ?_⟩
  set τ' := min (τ / 4) (1 / 2) with hτ'
  have s0 : 0 < τ' := by positivity
  have s1 : 4 * τ' ≤ τ := by linarith [min_le_left (τ / 4) (1 / 2)]
  have s2 : τ' ≤ 1 / 2 := min_le_right _ _
  obtain ⟨n1, hD⟩ := hD τ' s0
  refine ⟨max n1 1, fun I _ _ L κ h hn V Ω _ _ _ p p0 hp X S hL fa fx Z cZ => ?_⟩
  set n := Fintype.card I with hnd
  have n0 : (0 : ℝ) < n := by exact_mod_cast lt_of_lt_of_le one_pos ((le_max_right _ _).trans hn)
  have ec := eocc_fair h fa
  obtain ⟨ω, P, H, cP, ZH, -, hv, li, po, hi, B, cB, hB⟩ := hD I L h.lat ((le_max_left _ _).trans hn) V Ω p p0 hp X S hL w2
    (fun s => by unfold w2; split_ifs <;> norm_num) (fun s => by unfold w2; split_ifs <;> norm_num)
    (fun _ c => c.1 = true ∨ c.2 = true) (fun s hs d => by
      unfold w2 at hs
      split_ifs at hs with q
      · exact q.2.2 d
      · exact absurd hs (lt_irrefl _))
    (fun _ => ∅) (fun d => by rw [card_empty]; push_cast; positivity)
    (fun d i _ c hc ⟨ω, hω⟩ => by
      have k : κ d i = c.1 := by rw [← fx ω, hω]
      have : ∑ c', ∑ c'', w2 (tr d c c' c'') * eocc L p X d i c' c'' = (∑ c', ∑ c'', w2 (tr d c c' c'') * (if c.1 = (c'.1 ^^ c''.1) then 1 else 0)) * ((n : ℝ) / 8) := by
        rw [sum_mul]
        refine sum_congr rfl fun c' _ => ?_
        rw [sum_mul]
        refine sum_congr rfl fun c'' _ => ?_
        rw [ec, k, mul_assoc]
      rw [this, w2_sum d c hc, show 8 * ((n : ℝ) / 8) - n = 0 by ring, abs_zero]; positivity)
    (3 / 4) (fun q _ hq => by
      have e : univ.filter q = {(true, true), (true, false), (false, true)} := by
        ext c; rw [mem_filter, hq]; revert c; decide
      have : ∀ i, ∑ c with q c, mu p X 0 i c = 1 / 2 + 1 / 2 * if κ 0 i = true then 1 else 0 := fun i => by
        rw [e]; simp only [fa 0 i]
        rw [sum_insert (by decide), sum_insert (by decide), sum_singleton]
        cases κ 0 i <;> norm_num
      rw [sum_congr rfl fun i _ => this i, sum_add_distrib, ← mul_sum, h.half', sum_const, card_univ, nsmul_eq_mul, ← hnd]
      apply le_of_eq; ring) Z cZ
  refine ⟨ω, P, H, cP, ZH, ⟨hv, li, fun d i hh x hx e => ?_, hi⟩, fun d => ?_⟩
  · have := po d i hh x hx e
    unfold w2 at this
    split_ifs at this with q
    · exact q
    · exact absurd this (lt_irrefl _)
  have ne : ∃ j, j ∉ B d := by
    by_contra q; push Not at q
    have : (n : ℝ) ≤ (B d).card := by exact_mod_cast card_le_card fun j _ => q j
    have := cB d
    nlinarith
  obtain ⟨j, hj⟩ := ne
  have cc := colour_count h.lat (X ω) d j (false, false)
  have four : ∀ g g' : Co → ℝ, (∀ c, |g c - g' c| ≤ τ' * n) → |∑ c, g c - ∑ c, g' c| ≤ 4 * (τ' * n) := fun g g' hg => by
    rw [← sum_sub_distrib]
    refine (abs_sum_le_sum_abs _ _).trans ((sum_le_card_nsmul _ _ _ fun c _ => hg c).trans ?_)
    rw [card_univ, nsmul_eq_mul]; simp
  have bd : 4 * (τ' * n) ≤ τ * n := by rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right s1 n0.le
  have sm : ∑ c' : Co, (if κ d j = (false ^^ c'.1) then 1 else 0) * ((n : ℝ) / 8) = n / 4 := by
    rw [← sum_mul, Fintype.sum_prod_type]
    cases κ d j <;> simp <;> ring
  have sm' : ∑ c' : Co, (if κ d j = (c'.1 ^^ false) then 1 else 0) * ((n : ℝ) / 8) = n / 4 := by
    rw [← sum_mul, Fintype.sum_prod_type]
    cases κ d j <;> simp <;> ring
  refine ⟨fun i hi => by rw [← fx ω, (mem_filter.mp hi).2], fun i hi => by rw [← fx ω, (mem_filter.mp hi).2], ?_, ?_, B d, (cB d).trans (by nlinarith), fun j hj kj => ?_⟩
  · have := four _ _ fun c' => hB d j hj (false, false) c'
    simp only [ec] at this
    rw [sm, ← Nat.cast_sum, cc.1] at this
    exact this.trans bd
  · have := four _ _ fun c' => hB d j hj c' (false, false)
    simp only [ec] at this
    rw [sm', ← Nat.cast_sum, cc.2] at this
    exact this.trans bd
  · have := hB d j hj (false, false) (false, false)
    rw [ec, kj] at this
    simp only [Bool.xor_false, if_true, one_mul] at this
    refine le_trans (le_of_eq ?_) (this.trans (by nlinarith))
    unfold occ
    simp only [mem_filter, mem_univ, true_and]

end MetricDimension

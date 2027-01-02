import MetricDimension.SignRound

/-! **The round for a target on a known line.** The target was on the line `i` of direction `d`, with its other two lines in
`U` and `U'`. Three types of cells are used, with weight `1/4` each. -/

open Finset

set_option linter.unusedSectionVars false
set_option linter.deprecated false

namespace MetricDimension

lemma Ex_coin {V : Type} [Fintype V] [DecidableEq V] (v : V) (c : Bool) :
    Ex (fun _ : Bool => (1 / 2 : ℝ)) (fun ω : V → Bool => if ω v = c then 1 else 0) = 1 / 2 := by
  have hp : ∑ _a : Bool, (1 / 2 : ℝ) = 1 := by simp
  have same : Ex (fun _ : Bool => (1 / 2 : ℝ)) (fun ω : V → Bool => if ω v = c then 1 else 0) =
      Ex (fun _ : Bool => (1 / 2 : ℝ)) (fun ω : V → Bool => if ω v = !c then 1 else 0) := by
    unfold Ex
    refine Fintype.sum_equiv (Equiv.arrowCongr (Equiv.refl V) Equiv.boolNot) _ _ fun ω => ?_
    have : ((Equiv.arrowCongr (Equiv.refl V) Equiv.boolNot) ω v = !c) ↔ ω v = c := by
      simp [Equiv.boolNot]
    simp only [this]
  have s := Ex_add (p := fun _ : Bool => (1 / 2 : ℝ)) (fun ω : V → Bool => if ω v = c then 1 else 0) (fun ω => if ω v = !c then 1 else 0)
  have one : (fun ω : V → Bool => (if ω v = c then (1 : ℝ) else 0) + if ω v = !c then 1 else 0) = fun _ => 1 := by
    funext ω; cases ω v <;> cases c <;> simp
  rw [one, Ex_const hp, ← same] at s
  linarith

/-- The three types `a`, `b`, `o`. -/
def ty3 (d : Fin 3) (t : Fin 3 → Co) : Prop :=
  (t d = (true, true) ∧ t (d + 1) = (false, true) ∧ t (d + 2) = (true, true)) ∨
  (t d = (true, false) ∧ t (d + 1) = (true, true) ∧ t (d + 2) = (false, true)) ∨
  (t d = (false, true) ∧ t (d + 1) = (false, false) ∧ t (d + 2) = (false, false))

instance (d : Fin 3) : DecidablePred (ty3 d) := fun t => by unfold ty3; infer_instance

/-- The colours that are hit. -/
def hit3 (d e : Fin 3) (c : Co) : Prop := if e = d then c.1 = true ∨ c.2 = true else c.1 = false ∨ c.2 = true

instance (d e : Fin 3) : DecidablePred (hit3 d e) := fun c => by unfold hit3; infer_instance

/-- Twice the probability of the colour `c` for a line with class `a.1`; `a.2` tells if the line is in `U` or `U'`. -/
def M3 (d e : Fin 3) (a c : Co) : ℕ :=
  if a.1 = c.1 then if e = d ∨ c.1 = true then 1 else if a.2 = c.2 then 2 else 0 else 0

def T3 (d e : Fin 3) (c a a' : Co) : ℕ := ∑ c' : Co, ∑ c'' : Co, (if ty3 d (tr e c c' c'') then 2 else 0) * (M3 d (e + 1) a c' * M3 d (e + 2) a' c'')

lemma T3_a : ∀ d, ∀ a a' : Co, (a.1 ^^ a'.1) = true → (a.1 = true → a.2 = false) → (a'.1 = true → a'.2 = false) →
    T3 d d (true, true) a a' = (if a.2 then 4 else 0) ∧ T3 d d (true, false) a a' = if a'.2 then 4 else 0 := by decide +kernel
lemma T3_o : ∀ d, ∀ a a' : Co, (a.1 ^^ a'.1) = false → (a.1 = true → a.2 = false) → (a'.1 = true → a'.2 = false) →
    T3 d d (false, true) a a' + (if a.2 then 8 else 0) + (if a'.2 then 8 else 0) =
      (if a.1 = false then 8 else 0) + if a.2 ∧ a'.2 then 8 else 0 := by decide +kernel
lemma T3_1 : ∀ d, ∀ a a' : Co, (a.1 ^^ a'.1) = true → (a.1 = true → a.2 = false) → (a'.1 = true → a'.2 = false) →
    T3 d (d + 1) (true, true) a a' = (if a.2 then 4 else 0) ∧ T3 d (d + 2) (true, true) a a' = if a'.2 then 4 else 0 := by decide +kernel
lemma T3_2 : ∀ d, ∀ a a' : Co, (a.1 ^^ a'.1) = false → (a.1 = true → a.2 = false) → (a'.1 = true → a'.2 = false) →
    T3 d (d + 1) (false, true) a a' = (if a'.1 = true then 2 else 0) ∧
    T3 d (d + 1) (false, false) a a' + (if a.2 then 4 else 0) = (if a.1 = false then 4 else 0) ∧
    T3 d (d + 2) (false, true) a a' = (if a.1 = true then 2 else 0) ∧
    T3 d (d + 2) (false, false) a a' + (if a'.2 then 4 else 0) = if a'.1 = false then 4 else 0 := by decide +kernel

lemma M3_sum : ∀ d e, ∀ a : Co, ∑ c with hit3 d e c, M3 d e a c = 1 + if a.1 = decide (e = d) then 1 else 0 := by decide +kernel

theorem known_round {ε : ℝ} (hε : 0 < ε) : ∃ τ > (0 : ℝ), ∃ n0 : ℕ,
    ∀ (I : Type) [Fintype I] [DecidableEq I] (L : I → I → I) (κ : Fin 3 → I → Bool), Signed L κ → n0 ≤ Fintype.card I →
    ∀ (d : Fin 3) (i0 : I) (U U' : Finset I), κ d i0 = false → Nice L κ τ d U U' →
      ∃ (F : Fin 3 → I → Co) (P : Finset (I × I)) (H : Fin 3 → Finset I),
        (P.card : ℝ) ≤ (3 / 4 + ε) * Fintype.card I ∧ i0 ∈ H d ∧ Answers L F (ty3 d) (hit3 d) P H ∧
        (∀ e i, (F e i).1 = κ e i) ∧ (∀ i, κ (d + 1) i = false → ((F (d + 1) i).2 = true ↔ i ∈ U)) ∧
        (∀ i, κ (d + 2) i = false → ((F (d + 2) i).2 = true ↔ i ∈ U')) ∧
        ∀ x, lab L d x = i0 → κ (d + 1) (lab L (d + 1) x) = true →
          (F (d + 1) (lab L (d + 1) x)).2 = true ∨ (F (d + 2) (lab L (d + 2) x)).2 = true := by
  classical
  obtain ⟨τ0, t0, hD⟩ := deal Co hε (show (0 : ℝ) ≤ 8 by norm_num) 1
  obtain ⟨n1, hD⟩ := hD 1 one_pos
  obtain ⟨n2, hn2⟩ := exists_nat_ge (1 / τ0)
  refine ⟨τ0 / 24, by positivity, max n1 (max n2 1), fun I _ _ L κ h hn d i0 U U' k0 N => ?_⟩
  set n := Fintype.card I with hnd
  have n0 : (0 : ℝ) < n := by exact_mod_cast lt_of_lt_of_le one_pos ((le_max_right _ _).trans ((le_max_right _ _).trans hn))
  have m1 : 1 ≤ τ0 * n := by
    have : 1 / τ0 ≤ n := hn2.trans (by exact_mod_cast (le_max_left _ _).trans ((le_max_right _ _).trans hn))
    rwa [div_le_iff₀ t0, mul_comm] at this
  have d12 : ∀ d : Fin 3, d + 1 ≠ d + 2 := by decide
  -- the partner of a line
  have par : ∀ s, ∃ x, lab L d x = i0 ∧ lab L (d + 2) x = s := fun s => h.lat.meet (three_two d).symm i0 s
  choose pa pa1 pa2 using par
  let at3 : Fin 3 → I → Co := fun e i => (κ e i, if e = d then false else if e = d + 1 then decide (i ∈ U) else decide (i ∈ U'))
  let src : Fin 3 → I → I × Bool := fun e i => if e = d then (i, false) else if e = d + 1 then (i, true) else (lab L (d + 1) (pa i), true)
  let X : (I × Bool → Bool) → Fin 3 → I → Co := fun ω e i => (κ e i, if e = d ∨ κ e i = true then (if e = d + 2 then !ω (src e i) else ω (src e i)) else (at3 e i).2)
  have hX : Loc X (fun e i => {src e i}) 1 := by
    refine ⟨fun e i ω ω' q => ?_, fun e i => by simp, fun e v => ?_⟩
    · simp only [X, q _ (mem_singleton_self _)]
    · refine card_le_one.mpr fun i hi j hj => ?_
      have e1 := (mem_singleton.mp (mem_filter.mp hi).2).symm.trans (mem_singleton.mp (mem_filter.mp hj).2)
      simp only [src] at e1
      split_ifs at e1
      · exact congrArg Prod.fst e1
      · exact congrArg Prod.fst e1
      · have a := congrArg Prod.fst e1
        have := h.lat.lab_inj (three_one d) a ((pa1 i).trans (pa1 j).symm)
        rw [← pa2 i, ← pa2 j, this]
  have hp : ∑ _a : Bool, (1 / 2 : ℝ) = 1 := by simp
  have mM : ∀ e i c, mu (fun _ : Bool => (1 / 2 : ℝ)) X e i c = (M3 d e (at3 e i) c : ℝ) / 2 := fun e i c => by
    obtain ⟨c1, c2⟩ := c
    unfold mu M3
    by_cases q : κ e i = c1
    · have a1 : (at3 e i).1 = c1 := q
      rw [if_pos a1]
      by_cases r : e = d ∨ c1 = true
      · rw [if_pos r]
        by_cases s : e = d + 2
        · have : ∀ ω : I × Bool → Bool, (X ω e i = (c1, c2)) ↔ ω (src e i) = !c2 := fun ω => by
            simp only [X, q, if_pos r, if_pos s, Prod.mk.injEq, true_and]
            cases ω (src e i) <;> cases c2 <;> decide
          simp only [this]; rw [Ex_coin]; norm_num
        · have : ∀ ω : I × Bool → Bool, (X ω e i = (c1, c2)) ↔ ω (src e i) = c2 := fun ω => by
            simp only [X, q, if_pos r, if_neg s, Prod.mk.injEq, true_and]
          simp only [this]; rw [Ex_coin]; norm_num
      · rw [if_neg r]
        have : ∀ ω : I × Bool → Bool, (X ω e i = (c1, c2)) ↔ (at3 e i).2 = c2 := fun ω => by
          simp only [X, q, if_neg r, Prod.mk.injEq, true_and]
        simp only [this]; rw [Ex_const hp]; split_ifs <;> norm_num
    · have a1 : ¬ (at3 e i).1 = c1 := q
      rw [if_neg a1]
      have : ∀ ω : I × Bool → Bool, ¬ (X ω e i = (c1, c2)) := fun ω r => q (congrArg Prod.fst r)
      simp only [this, if_false]; rw [Ex_const hp]; norm_num
  have val : ∀ e i, (at3 e i).1 = true → (at3 e i).2 = false := fun e i q => by
    have q : κ e i = true := q
    simp only [at3]; split_ifs with a b
    · rfl
    · subst b; exact decide_eq_false fun r => by rw [N.c1 i r] at q; exact Bool.false_ne_true q
    · have b : e = d + 2 := by rcases three_cov d e with r | r | r; exacts [absurd r a, absurd r b, r]
      subst b; exact decide_eq_false fun r => by rw [N.c2 i r] at q; exact Bool.false_ne_true q
  let w : (Fin 3 → Co) → ℝ := fun t => if ty3 d t then 8 else 0
  have ex : ∀ e i c, ∑ c', ∑ c'', w (tr e c c' c'') * eocc L (fun _ : Bool => (1 / 2 : ℝ)) X e i c' c'' =
      ∑ x with lab L e x = i, (T3 d e c (at3 (e + 1) (lab L (e + 1) x)) (at3 (e + 2) (lab L (e + 2) x)) : ℝ) := fun e i c => by
    unfold eocc T3
    simp only [mul_sum, mM]
    rw [sum_congr rfl fun c' _ => sum_comm, sum_comm]
    refine sum_congr rfl fun x _ => ?_
    push_cast
    refine sum_congr rfl fun c' _ => sum_congr rfl fun c'' _ => ?_
    simp only [w]; split_ifs <;> ring
  -- sums over a line
  have aU : ∀ i, (at3 (d + 1) i).2 = decide (i ∈ U) := fun i => by simp [at3, three_one]
  have aU' : ∀ i, (at3 (d + 2) i).2 = decide (i ∈ U') := fun i => by simp only [at3]; rw [if_neg (three_two d), if_neg (d12 d).symm]
  have sU : ∀ r : ℝ, ∑ j, (if (at3 (d + 1) j).2 = true then r else 0) = r * U.card := fun r => by
    simp only [aU, decide_eq_true_eq]; rw [sum_ite_mem, univ_inter, sum_const, nsmul_eq_mul, mul_comm]
  have sU' : ∀ r : ℝ, ∑ j, (if (at3 (d + 2) j).2 = true then r else 0) = r * U'.card := fun r => by
    simp only [aU', decide_eq_true_eq]; rw [sum_ite_mem, univ_inter, sum_const, nsmul_eq_mul, mul_comm]
  have sK : ∀ e q (r : ℝ), ∑ j, (if (at3 e j).1 = q then r else 0) = r * (n / 2) := fun e q r => by
    rw [← h.half' e q, mul_sum]; refine sum_congr rfl fun j _ => ?_
    show (if κ e j = q then r else 0) = _
    split_ifs <;> simp
  have parity : ∀ e x, ((at3 (e + 1) (lab L (e + 1) x)).1 ^^ (at3 (e + 2) (lab L (e + 2) x)).1) = κ e (lab L e x) := fun e x => (h.par e x).symm
  obtain ⟨E, cE, hE⟩ := N.n3
  have n1' := abs_le.mp N.n1
  have n2' := abs_le.mp N.n2
  have tn : τ0 / 24 * n = τ0 * n / 24 := by ring
  rw [tn] at n1' n2' cE
  have w3 : ∀ e : Fin 3, e + 1 + 1 = e + 2 ∧ e + 1 + 2 = e ∧ e + 2 + 1 = e ∧ e + 2 + 2 = e + 1 := by decide
  obtain ⟨r1, r2, r3, r4⟩ := w3 d
  obtain ⟨ω, P, H, cP, ZH, -, hv, li, po, hi, -⟩ := hD I L h.lat ((le_max_left _ _).trans hn) (I × Bool) Bool (fun _ => 1 / 2) (fun _ => by norm_num) hp X _ hX w
    (fun s => by simp only [w]; split_ifs <;> norm_num) (fun s => by simp only [w]; split_ifs <;> norm_num)
    (hit3 d) (fun s hs e => by
      simp only [w] at hs
      split_ifs at hs with q
      · clear * - q
        rcases three_cov d e with rfl | rfl | rfl
        · rcases q with q | q | q <;> simp [hit3, q.1]
        · rcases q with q | q | q <;> simp [hit3, q.2.1, three_one]
        · rcases q with q | q | q <;> simp [hit3, q.2.2, three_two]
      · exact absurd hs (lt_irrefl _))
    (fun e => if e = d then E else ∅) (fun e => by
      split_ifs
      · refine cE.trans ?_
        have : 0 < τ0 * n := by positivity
        linarith
      · rw [card_empty]; push_cast; positivity)
    (fun e i hi c hc ⟨ω, hω⟩ => by
      have k : κ e i = c.1 := congrArg Prod.fst hω
      rw [ex]
      have pr : ∀ x ∈ univ.filter fun x => lab L e x = i, ((at3 (e + 1) (lab L (e + 1) x)).1 ^^ (at3 (e + 2) (lab L (e + 2) x)).1) = c.1 := fun x hx => by
        rw [parity, (mem_filter.mp hx).2, k]
      have v1 : ∀ x, (at3 (e + 1) (lab L (e + 1) x)).1 = true → (at3 (e + 1) (lab L (e + 1) x)).2 = false := fun x => val _ _
      have v2 : ∀ x, (at3 (e + 2) (lab L (e + 2) x)).1 = true → (at3 (e + 2) (lab L (e + 2) x)).2 = false := fun x => val _ _
      obtain ⟨c1, c2⟩ := c
      rcases three_cov d e with rfl | rfl | rfl
      · have l1 := line_sum h.lat (three_one e) i
        have l2 := line_sum h.lat (three_two e) i
        cases c1
        · have c2 : c2 = true := by simpa [hit3] using hc
          subst c2
          rw [if_pos rfl] at hi
          have iE := abs_le.mp (hE i hi k)
          rw [tn] at iE
          have s : ∑ x with lab L e x = i, ((T3 e e (false, true) (at3 (e + 1) (lab L (e + 1) x)) (at3 (e + 2) (lab L (e + 2) x)) : ℕ) : ℝ) + 8 * U.card + 8 * U'.card =
              8 * (n / 2) + 8 * ((univ.filter fun x => lab L e x = i ∧ lab L (e + 1) x ∈ U ∧ lab L (e + 2) x ∈ U').card : ℝ) := by
            rw [← sU, ← sU', ← sK (e + 1) false, ← l1, ← l2 fun j => if (at3 (e + 2) j).2 = true then (8 : ℝ) else 0,
              ← l1 fun j => if (at3 (e + 1) j).1 = false then (8 : ℝ) else 0, ← sum_add_distrib, ← sum_add_distrib,
              ← filter_filter, card_eq_sum_ones, Nat.cast_sum, mul_sum, sum_filter (fun x => lab L (e + 1) x ∈ U ∧ lab L (e + 2) x ∈ U'), ← sum_add_distrib]
            refine sum_congr rfl fun x hx => ?_
            have := T3_o e _ _ (pr x hx) (v1 x) (v2 x)
            have := congrArg (Nat.cast (R := ℝ)) this
            push_cast at this
            rw [this, aU, aU']; simp
          rw [abs_le]; constructor <;> linarith
        · have s : ∀ x ∈ univ.filter fun x => lab L e x = i, ((T3 e e (true, c2) (at3 (e + 1) (lab L (e + 1) x)) (at3 (e + 2) (lab L (e + 2) x)) : ℕ) : ℝ) =
              if c2 then (if (at3 (e + 1) (lab L (e + 1) x)).2 = true then 4 else 0) else (if (at3 (e + 2) (lab L (e + 2) x)).2 = true then 4 else 0) := fun x hx => by
            have := T3_a e _ _ (pr x hx) (v1 x) (v2 x)
            cases c2
            · rw [this.2]; push_cast; rfl
            · rw [this.1]; push_cast; rfl
          rw [sum_congr rfl s]
          cases c2
          · simp only [Bool.false_eq_true, if_false]
            rw [l2 fun j => if (at3 (e + 2) j).2 = true then (4 : ℝ) else 0, sU', abs_le]; constructor <;> linarith
          · simp only [if_true]
            rw [l1 fun j => if (at3 (e + 1) j).2 = true then (4 : ℝ) else 0, sU, abs_le]; constructor <;> linarith
      · have l1 := line_sum h.lat (three_one (d + 1)) i
        have l2 := line_sum h.lat (three_two (d + 1)) i
        have q1 := sU' 4
        rw [← r1] at q1
        cases c1
        · have s := fun x hx => T3_2 d _ _ (pr x hx) (v1 x) (v2 x)
          cases c2
          · have : ∑ x with lab L (d + 1) x = i, ((T3 d (d + 1) (false, false) (at3 (d + 1 + 1) (lab L (d + 1 + 1) x)) (at3 (d + 1 + 2) (lab L (d + 1 + 2) x)) : ℕ) : ℝ) + 4 * U'.card = 4 * (n / 2) := by
              rw [← q1, ← sK (d + 1 + 1) false, ← l1, ← l1 fun j => if (at3 (d + 1 + 1) j).1 = false then (4 : ℝ) else 0, ← sum_add_distrib]
              refine sum_congr rfl fun x hx => ?_
              exact_mod_cast (s x hx).2.1
            rw [abs_le]; constructor <;> linarith
          · rw [sum_congr rfl fun x hx => by rw [(s x hx).1]]
            push_cast
            rw [l2 fun j => if (at3 (d + 1 + 2) j).1 = true then (2 : ℝ) else 0, sK, show 2 * ((n : ℝ) / 2) - n = 0 by ring, abs_zero]; positivity
        · have c2 : c2 = true := by simpa [hit3, three_one] using hc
          subst c2
          rw [sum_congr rfl fun x hx => by rw [(T3_1 d _ _ (pr x hx) (v1 x) (v2 x)).1]]
          push_cast
          rw [l1 fun j => if (at3 (d + 1 + 1) j).2 = true then (4 : ℝ) else 0, q1, abs_le]; constructor <;> linarith
      · have l1 := line_sum h.lat (three_one (d + 2)) i
        have l2 := line_sum h.lat (three_two (d + 2)) i
        have q1 := sU 4
        rw [← r4] at q1
        cases c1
        · have s := fun x hx => T3_2 d _ _ (pr x hx) (v1 x) (v2 x)
          cases c2
          · have : ∑ x with lab L (d + 2) x = i, ((T3 d (d + 2) (false, false) (at3 (d + 2 + 1) (lab L (d + 2 + 1) x)) (at3 (d + 2 + 2) (lab L (d + 2 + 2) x)) : ℕ) : ℝ) + 4 * U.card = 4 * (n / 2) := by
              rw [← q1, ← sK (d + 2 + 2) false, ← l2, ← l2 fun j => if (at3 (d + 2 + 2) j).1 = false then (4 : ℝ) else 0, ← sum_add_distrib]
              refine sum_congr rfl fun x hx => ?_
              exact_mod_cast (s x hx).2.2.2
            rw [abs_le]; constructor <;> linarith
          · rw [sum_congr rfl fun x hx => by rw [(s x hx).2.2.1]]
            push_cast
            rw [l1 fun j => if (at3 (d + 2 + 1) j).1 = true then (2 : ℝ) else 0, sK, show 2 * ((n : ℝ) / 2) - n = 0 by ring, abs_zero]; positivity
        · have c2 : c2 = true := by simpa [hit3, three_two] using hc
          subst c2
          rw [sum_congr rfl fun x hx => by rw [(T3_1 d _ _ (pr x hx) (v1 x) (v2 x)).2]]
          push_cast
          rw [l2 fun j => if (at3 (d + 2 + 2) j).2 = true then (4 : ℝ) else 0, q1, abs_le]; constructor <;> linarith)
    (3 / 4) (fun q _ hq => by
      have e : univ.filter q = univ.filter (hit3 d 0) := by ext c; simp only [mem_filter, hq]
      have : ∀ i, ∑ c with q c, mu (fun _ : Bool => (1 / 2 : ℝ)) X 0 i c = 1 / 2 + if (at3 0 i).1 = decide (0 = d) then 1 / 2 else 0 := fun i => by
        rw [e]; simp only [mM]
        rw [← sum_div, ← Nat.cast_sum, M3_sum]; push_cast; split_ifs <;> norm_num
      rw [sum_congr rfl fun i _ => this i, sum_add_distrib, sK, sum_const, card_univ, nsmul_eq_mul, ← hnd]
      apply le_of_eq; ring)
    (fun e => if e = d then {i0} else ∅) (fun e => by
      split_ifs
      · rw [card_singleton]; push_cast; exact m1
      · rw [card_empty]; push_cast; positivity)
  refine ⟨X ω, P, H, cP, ZH d (by simp), ⟨hv, li, fun e i hh x hx q => ?_, hi⟩, fun _ _ => rfl, fun i q => ?_, fun i q => ?_, fun x x1 x2 => ?_⟩
  · have := po e i hh x hx q
    simp only [w] at this
    split_ifs at this with q
    · exact q
    · exact absurd this (lt_irrefl _)
  · simp only [X]; rw [if_neg (by rw [q]; simp [three_one]), aU]; simp
  · simp only [X]; rw [if_neg (by rw [q]; simp [three_two]), aU']; simp
  · have x3 : κ (d + 2) (lab L (d + 2) x) = true := by
      have := h.par d x
      rw [x1, k0, x2] at this; simpa using this.symm
    have e : pa (lab L (d + 2) x) = x := h.lat.lab_inj (three_two d).symm ((pa1 _).trans x1.symm) (pa2 _)
    have s2 : src (d + 2) (lab L (d + 2) x) = (lab L (d + 1) x, true) := by
      simp only [src]; rw [if_neg (three_two d), if_neg (d12 d).symm, e]
    have s1 : src (d + 1) (lab L (d + 1) x) = (lab L (d + 1) x, true) := by
      simp [src, three_one]
    have y1 : (X ω (d + 1) (lab L (d + 1) x)).2 = ω (lab L (d + 1) x, true) := by rw [← s1]; simp [X, x2, d12 d]
    have y2 : (X ω (d + 2) (lab L (d + 2) x)).2 = !ω (lab L (d + 1) x, true) := by rw [← s2]; simp [X, x3]
    rw [y1, y2]
    cases ω (lab L (d + 1) x, true) <;> simp

end MetricDimension

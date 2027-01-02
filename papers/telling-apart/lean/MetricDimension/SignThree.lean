import MetricDimension.SignWin

/-! **Three cells in a chain**, in a group with a sign: only one line of the first class is named in each direction. The lines that
are left out come from a function `g` with `g x⁻¹ ≠ g x`, so few elements of order two are needed. Also the first round and the
general round. -/

open Finset

set_option linter.unusedSectionVars false
set_option linter.deprecated false

namespace MetricDimension

lemma Ex_coin_not {V : Type} [Fintype V] [DecidableEq V] (v : V) (s c : Bool) :
    Ex (fun _ : Bool => (1 / 2 : ℝ)) (fun ω : V → Bool => if (ω v ^^ s) = c then 1 else 0) = 1 / 2 := by
  have : ∀ ω : V → Bool, ((ω v ^^ s) = c) ↔ ω v = (c ^^ s) := fun ω => by cases ω v <;> cases s <;> cases c <;> decide
  simp only [this]; exact Ex_coin v _

/-- A colouring by class and a fair coin, possibly reversed. -/
lemma fair_loc {I V : Type} [Fintype I] [DecidableEq I] [Fintype V] [DecidableEq V] (κ : Fin 3 → I → Bool) (src : Fin 3 → I → V) (sw : Fin 3 → I → Bool) {b : ℕ} (b1 : 1 ≤ b)
    (few : ∀ d v, (univ.filter fun i => v = src d i).card ≤ b) :
    Loc (fun (ω : V → Bool) d i => ((κ d i, ω (src d i) ^^ sw d i) : Co)) (fun d i => {src d i}) b ∧
    Fair (fun _ : Bool => (1 / 2 : ℝ)) (fun (ω : V → Bool) d i => ((κ d i, ω (src d i) ^^ sw d i) : Co)) κ := by
  refine ⟨⟨fun d i ω ω' q => ?_, fun d i => by simpa using b1, fun d v => by simpa using few d v⟩, fun d i c => ?_⟩
  · simp only [q _ (mem_singleton_self _)]
  · obtain ⟨c1, c2⟩ := c
    unfold mu
    by_cases q : κ d i = c1
    · simp only [Prod.mk.injEq, q, true_and, if_true]; exact Ex_coin_not _ _ _
    · simp only [Prod.mk.injEq, q, false_and, if_false]; exact Ex_const (by simp) _

/-- The first round: the cells with three lines of the first class. -/
theorem start_round {ε : ℝ} (hε : 0 < ε) : ∃ n0 : ℕ, ∀ (I : Type) [Fintype I] [DecidableEq I] (L : I → I → I) (κ : Fin 3 → I → Bool),
    Signed L κ → n0 ≤ Fintype.card I → ∃ (P : Finset (I × I)) (H : Fin 3 → Finset I), (P.card : ℝ) ≤ (3 / 4 + ε) * Fintype.card I ∧
      Answers L κ (fun t => ∀ e, t e = false) (fun _ c => c = false) P H := by
  obtain ⟨τ0, t0, hD⟩ := deal Bool hε (show (0 : ℝ) ≤ 2 by norm_num) 0
  obtain ⟨n1, hD⟩ := hD 1 one_pos
  refine ⟨n1, fun I _ _ L κ h hn => ?_⟩
  set n := Fintype.card I with hnd
  let w : (Fin 3 → Bool) → ℝ := fun t => if ∀ e, t e = false then 2 else 0
  have hp : ∑ _a : Unit, (1 : ℝ) = 1 := by simp
  have mm : ∀ d i c, mu (fun _ : Unit => (1 : ℝ)) (fun (_ : Empty → Unit) => κ) d i c = if κ d i = c then 1 else 0 := fun d i c => Ex_const hp _
  have ws : ∀ d a a', (a ^^ a') = false → ∑ c', ∑ c'', w (tr d false c' c'') * ((if a = c' then 1 else 0) * (if a' = c'' then 1 else 0)) = 2 * if a = false then 1 else 0 := by
    have : ∀ d a a', (a ^^ a') = false → ∑ c' : Bool, ∑ c'' : Bool, (if ∀ e, tr d false c' c'' e = false then 2 else 0) * ((if a = c' then 1 else 0) * (if a' = c'' then 1 else 0)) = 2 * if a = false then 1 else 0 := by decide
    intro d a a' q
    have := congrArg (Nat.cast (R := ℝ)) (this d a a' q)
    push_cast at this; exact this
  obtain ⟨ω, P, H, cP, -, -, hv, li, po, hi, -⟩ := hD I L h.lat hn Empty Unit (fun _ => 1) (fun _ => by norm_num) hp (fun _ => κ) (fun _ _ => ∅)
    ⟨fun _ _ _ _ _ => rfl, fun _ _ => by simp, fun _ v => v.elim⟩ w (fun s => by simp only [w]; split_ifs <;> norm_num) (fun s => by simp only [w]; split_ifs <;> norm_num)
    (fun _ c => c = false) (fun s hs d => by
      simp only [w] at hs
      split_ifs at hs with q
      · exact q d
      · exact absurd hs (lt_irrefl _))
    (fun _ => ∅) (fun d => by rw [card_empty]; push_cast; positivity)
    (fun d i _ c hc ⟨_, hω⟩ => by
      subst hc
      have : ∑ c', ∑ c'', w (tr d false c' c'') * eocc L (fun _ : Unit => (1 : ℝ)) (fun (_ : Empty → Unit) => κ) d i c' c'' = n := by
        unfold eocc
        simp only [mul_sum, mm]
        rw [sum_congr rfl fun c' _ => sum_comm, sum_comm]
        have l := line_sum h.lat (three_one d) i fun j => if κ (d + 1) j = false then (1 : ℝ) else 0
        rw [sum_congr rfl fun x hx => ws d _ _ (by rw [← h.par d x, (mem_filter.mp hx).2, hω]), ← mul_sum, l, h.half']; ring
      rw [this, sub_self, abs_zero]; positivity)
    (3 / 4) (fun q _ hq => by
      have : univ.filter q = {false} := by ext c; rw [mem_filter, hq]; simp
      rw [this]; simp only [sum_singleton, mm]
      rw [h.half']
      have : (0 : ℝ) ≤ n := Nat.cast_nonneg _
      linarith) (fun _ => ∅) (fun d => by rw [card_empty]; push_cast; positivity)
  refine ⟨P, H, cP, hv, li, fun d i hh x hx e => ?_, hi⟩
  have := po d i hh x hx e
  simp only [w] at this
  split_ifs at this with q
  · exact q
  · exact absurd this (lt_irrefl _)

/-- The function `g`, from coins. -/
noncomputable def gsel {G : Type} [Group G] [Fintype G] (x : G) : Bool := decide (Fintype.equivFin G x ≤ Fintype.equivFin G x⁻¹)

theorem three_round {ε : ℝ} (hε : 0 < ε) : ∃ τ > (0 : ℝ), ∃ n0 : ℕ, ∀ (G : Type) [Group G] [Fintype G] [DecidableEq G] (κ : Fin 3 → G → Bool),
    Signed (mt G) κ → n0 ≤ Fintype.card G → ((univ.filter fun x : G => x⁻¹ = x).card : ℝ) ≤ τ * Fintype.card G →
    ∀ m : ℕ, (∀ P : Finset (G × G), (P.card : ℝ) ≤ (3 / 4 + ε) * Fintype.card G → P.card ≤ m) → PairWins (mt G) m →
    ∀ (K : Finset (G × G)) (k : G × G), K.card ≤ 3 → (∀ e, κ e (lab (mt G) e k) = false) →
    (∀ x ∈ K, ∀ e, κ e (lab (mt G) e x) = false → lab (mt G) e x = lab (mt G) e k) → Win (latinGraph (mt G)) m (cl (latinGraph (mt G)) K) := by
  classical
  obtain ⟨τ0, t0, hF⟩ := fair_round hε 2
  obtain ⟨n1, hF⟩ := hF 1 one_pos
  obtain ⟨n2, hn2⟩ := exists_nat_ge (6 / τ0)
  refine ⟨τ0 / 2, by positivity, max n1 n2, fun G _ _ _ κ h hn inv m hm E2 K k cK k0 hK => ?_⟩
  set n := Fintype.card G with hnd
  have m1 : 6 ≤ τ0 * n := by
    have : 6 / τ0 ≤ n := hn2.trans (by exact_mod_cast (le_max_right _ _).trans hn)
    rwa [div_le_iff₀ t0, mul_comm] at this
  let src : Fin 3 → G → G := fun d i => if gsel (ph k d i) then ph k d i else (ph k d i)⁻¹
  let sw : Fin 3 → G → Bool := fun d i => (!gsel (ph k d i)) ^^ decide (d = 2)
  obtain ⟨hX, fa⟩ := fair_loc (V := G) κ src sw (b := 2) (by norm_num) fun d v => by
    have : (univ.filter fun i => v = src d i) ⊆ (({v, v⁻¹} : Finset G).preimage (ph k d) (ph_inj k d).injOn) := fun i hi => by
      have hi := (mem_filter.mp hi).2
      rw [mem_preimage, mem_insert, mem_singleton]
      simp only [src] at hi; split_ifs at hi
      · exact .inl hi.symm
      · exact .inr (by rw [hi, inv_inv])
    refine (card_le_card this).trans ((card_le_card_of_injOn (ph k d) (fun i hi => mem_preimage.mp (mem_coe.mp hi)) (ph_inj k d).injOn).trans card_le_two)
  obtain ⟨ω, P, H, cP, ZH, R, -⟩ := hF G (mt G) κ h ((le_max_left _ _).trans hn) G Bool (fun _ => 1 / 2) (fun _ => by norm_num) (by simp) _ _ hX fa (fun _ _ _ => rfl)
    (fun d => K.image (lab (mt G) d) ∪ univ.filter fun i => (ph k d i)⁻¹ = ph k d i) (fun d => by
      have a : ((univ.filter fun i => (ph k d i)⁻¹ = ph k d i).card : ℝ) ≤ τ0 / 2 * n := by
        refine le_trans ?_ inv
        exact_mod_cast card_le_card_of_injOn (s := univ.filter fun i => (ph k d i)⁻¹ = ph k d i) (ph k d) (fun i hi => by
          have := (mem_filter.mp (mem_coe.mp hi)).2
          exact mem_coe.mpr (mem_filter.mpr ⟨mem_univ _, this⟩)) (ph_inj k d).injOn
      have b : ((K.image (lab (mt G) d)).card : ℝ) ≤ 3 := by exact_mod_cast card_image_le.trans cK
      have c : ((K.image (lab (mt G) d) ∪ univ.filter fun i => (ph k d i)⁻¹ = ph k d i).card : ℝ) ≤ (K.image (lab (mt G) d)).card + (univ.filter fun i => (ph k d i)⁻¹ = ph k d i).card := by
        exact_mod_cast card_union_le _ _
      linarith)
  let g : G → Bool := fun u => ω (if gsel u then u else u⁻¹) ^^ !gsel u
  have gi : ∀ u, u⁻¹ ≠ u → g u⁻¹ = !g u := fun u hu => by
    have : gsel u⁻¹ = !gsel u := by
      unfold gsel; rw [inv_inv]
      have : Fintype.equivFin G u⁻¹ ≠ Fintype.equivFin G u := fun q => hu ((Fintype.equivFin G).injective q)
      rw [← decide_not, decide_eq_decide, not_le]
      exact ⟨fun q => lt_of_le_of_ne q this, le_of_lt⟩
    simp only [g, this, inv_inv]
    cases gsel u <;> simp
  refine finish h.lat E2 R (hm P cP) (fun q hq d => ZH d (mem_union_left _ (mem_image_of_mem _ hq))) fun q hq d x hx => ?_
  cases c : κ d (lab (mt G) d q)
  swap
  · have p := h.par d x
    rw [hx, c] at p
    cases c' : κ (d + 1) (lab (mt G) (d + 1) x)
    · rw [c'] at p
      exact ⟨d + 2, three_two d, .inr (.inl (by simpa using p.symm))⟩
    · exact ⟨d + 1, three_one d, .inr (.inl c')⟩
  · have e := hx.trans (hK q hq d c)
    have bit : ∀ e i, (ω (src e i) ^^ sw e i) = (g (ph k e i) ^^ decide (e = 2)) := fun e i => by
      simp only [src, sw, g]; exact (Bool.xor_assoc _ _ _).symm
    have big : ∀ e, (ph k e (lab (mt G) e x))⁻¹ = ph k e (lab (mt G) e x) → lab (mt G) e x ∈ H e := fun e q =>
      ZH e (mem_union_right _ (mem_filter.mpr ⟨mem_univ _, q⟩))
    obtain ⟨x1, x2⟩ := x
    obtain ⟨r, s⟩ := k
    fin_cases d
    · have e : x1 = r := e
      subst e
      have y1 := bit 1 x2
      have y2 := bit 2 (x1 * x2)
      have z1 : ph (x1, s) 1 x2 = x2 * s⁻¹ := rfl
      have z2 : ph (x1, s) 2 (x1 * x2) = x2 * s⁻¹ := by simp [ph]
      rw [z1] at y1; rw [z2] at y2
      cases t : g (x2 * s⁻¹)
      · exact ⟨2, by decide, .inr (.inr (y2.trans (by rw [t]; decide)))⟩
      · exact ⟨1, by decide, .inr (.inr (y1.trans (by rw [t]; decide)))⟩
    · have e : x2 = s := e
      subst e
      have y1 := bit 0 x1
      have y2 := bit 2 (x1 * x2)
      have z1 : ph (r, x2) 0 x1 = r⁻¹ * x1 := rfl
      have z2 : ph (r, x2) 2 (x1 * x2) = r⁻¹ * x1 := by simp [ph, mul_assoc]
      rw [z1] at y1; rw [z2] at y2
      cases t : g (r⁻¹ * x1)
      · exact ⟨2, by decide, .inr (.inr (y2.trans (by rw [t]; decide)))⟩
      · exact ⟨0, by decide, .inr (.inr (y1.trans (by rw [t]; decide)))⟩
    · have e : x1 * x2 = r * s := e
      have y1 := bit 0 x1
      have y2 := bit 1 x2
      have z1 : ph (r, s) 0 x1 = r⁻¹ * x1 := rfl
      have z2 : ph (r, s) 1 x2 = (r⁻¹ * x1)⁻¹ := by
        have : x2 = x1⁻¹ * (r * s) := by rw [← e]; simp
        show x2 * s⁻¹ = _
        rw [this]; simp [mul_assoc]
      by_cases o : (r⁻¹ * x1)⁻¹ = r⁻¹ * x1
      · exact ⟨0, by decide, .inl (big 0 o)⟩
      rw [z1] at y1; rw [z2, gi _ o] at y2
      cases t : g (r⁻¹ * x1)
      · exact ⟨1, by decide, .inr (.inr (y2.trans (by rw [t]; decide)))⟩
      · exact ⟨0, by decide, .inr (.inr (y1.trans (by rw [t]; decide)))⟩

end MetricDimension

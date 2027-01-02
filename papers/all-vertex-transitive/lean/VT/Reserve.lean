import VT.Parts

/-!
# The removed vertices

One vertex is removed from every block, uniformly and independently. With probability at least
`7 / 8`, every union of blocks of the double cover keeps half of the weight that leaves it, and the
weight between a block and the removed vertices is at most `B`. The probability is stated as a count
of transversals.
-/

open Finset Classical

namespace VT

open UniformPaths

variable {V : Type} [Fintype V] (G H : SimpleGraph V)

/-- Exactly one vertex in every block. -/
def Transversal (W : Finset V) : Prop :=
  ∀ Q : H.ConnectedComponent, #{v ∈ W | H.connectedComponentMk v = Q} = 1

/-- The choices of one vertex in every block. -/
noncomputable def choices : Finset (H.ConnectedComponent → V) :=
  {ω | ∀ Q, H.connectedComponentMk (ω Q) = Q}

variable {G H}

lemma mem_choices {ω : H.ConnectedComponent → V} :
    ω ∈ choices H ↔ ∀ Q, H.connectedComponentMk (ω Q) = Q := by simp [choices]

lemma transversal_image {ω : H.ConnectedComponent → V} (h : ω ∈ choices H) :
    Transversal H (univ.image ω) := by
  intro Q
  rw [card_eq_one]
  refine ⟨ω Q, ?_⟩
  ext v
  simp only [mem_filter, mem_image, mem_univ, true_and, mem_singleton]
  constructor
  · rintro ⟨⟨Q', rfl⟩, h'⟩; rw [mem_choices.1 h] at h'; rw [h']
  · rintro rfl; exact ⟨⟨Q, rfl⟩, mem_choices.1 h Q⟩

/-- Choices and transversals are the same thing. -/
lemma card_choices (P : Finset V → Prop) :
    #{ω ∈ choices H | P (univ.image ω)} = #{W | Transversal H W ∧ P W} := by
  refine card_bij (fun ω _ => univ.image ω) ?_ ?_ ?_
  · intro ω h
    obtain ⟨h1, h2⟩ := mem_filter.1 h
    exact mem_filter.2 ⟨mem_univ _, transversal_image h1, h2⟩
  · intro ω h ω' h' e
    have h1 := mem_choices.1 (mem_filter.1 h).1
    have h2 := mem_choices.1 (mem_filter.1 h').1
    ext Q
    have : ω Q ∈ univ.image ω' := by rw [← e]; exact mem_image_of_mem _ (mem_univ _)
    obtain ⟨Q', -, h3⟩ := mem_image.1 this
    have : Q' = Q := by rw [← h2 Q', h3, h1]
    rw [← h3, this]
  · intro W h
    obtain ⟨h1, h2⟩ := (mem_filter.1 h).2
    have h3 : ∀ Q, ∃ v, ({v ∈ W | H.connectedComponentMk v = Q} : Finset V) = {v} := fun Q =>
      card_eq_one.1 (h1 Q)
    choose ω hω using h3
    have h4 : ∀ Q, ω Q ∈ W ∧ H.connectedComponentMk (ω Q) = Q := fun Q => by
      have : ω Q ∈ ({v ∈ W | H.connectedComponentMk v = Q} : Finset V) := by rw [hω]; simp
      exact mem_filter.1 this
    have h5 : univ.image ω = W := by
      ext v
      simp only [mem_image, mem_univ, true_and]
      constructor
      · rintro ⟨Q, rfl⟩; exact (h4 Q).1
      · intro hv
        refine ⟨H.connectedComponentMk v, ?_⟩
        have : v ∈ ({v' ∈ W | H.connectedComponentMk v' = H.connectedComponentMk v} : Finset V) :=
          mem_filter.2 ⟨hv, rfl⟩
        rw [hω] at this; exact (mem_singleton.1 this).symm
    exact ⟨ω, mem_filter.2 ⟨mem_choices.2 fun Q => (h4 Q).2, by rwa [h5]⟩, h5⟩

/-- The exponential moment of a sum over independent choices. -/
lemma moment {u : ℕ} (hu0 : 0 < u) (hu : ∀ Q : H.ConnectedComponent,
    #{v | H.connectedComponentMk v = Q} = u) (f : V → ℝ) (f0 : ∀ v, 0 ≤ f v) (f1 : ∀ v, f v ≤ 1) :
    ∑ ω ∈ choices H, Real.exp (∑ Q, f (ω Q)) ≤
      #(choices H) * Real.exp (2 / u * ∑ v, f v) := by
  have hu' : (0 : ℝ) < u := by exact_mod_cast hu0
  have e1 : choices H = Fintype.piFinset fun Q : H.ConnectedComponent =>
      ({v | H.connectedComponentMk v = Q} : Finset V) := by
    ext ω; rw [mem_choices, Fintype.mem_piFinset]; simp
  have e2 : (#(choices H) : ℝ) = ∏ _Q : H.ConnectedComponent, (u : ℝ) := by
    rw [e1, Fintype.card_piFinset, Nat.cast_prod]; exact prod_congr rfl fun Q _ => by rw [hu]
  have e3 : ∑ ω ∈ choices H, Real.exp (∑ Q, f (ω Q)) =
      ∏ Q : H.ConnectedComponent, ∑ v with H.connectedComponentMk v = Q, Real.exp (f v) := by
    rw [prod_univ_sum, e1]
    exact sum_congr rfl fun ω _ => Real.exp_sum _ _
  have e4 : 2 / u * ∑ v, f v = ∑ Q : H.ConnectedComponent,
      2 / u * ∑ v with H.connectedComponentMk v = Q, f v := by
    rw [← mul_sum]; congr 1
    exact (sum_fiberwise univ H.connectedComponentMk f).symm
  rw [e3, e2, e4, Real.exp_sum, ← prod_mul_distrib]
  refine Finset.prod_le_prod₀ (fun Q _ => sum_nonneg fun _ _ => (Real.exp_pos _).le) fun Q _ => ?_
  have h1 : ∀ v, Real.exp (f v) ≤ 1 + 2 * f v := by
    intro v
    have := Real.exp_bound' (f0 v) (f1 v) (n := 2) (by norm_num)
    refine this.trans ?_
    norm_num [Finset.sum_range_succ, Nat.factorial]
    nlinarith [f0 v, f1 v]
  calc _ ≤ ∑ v with H.connectedComponentMk v = Q, (1 + 2 * f v) := sum_le_sum fun v _ => h1 v
    _ = u * (2 / u * ∑ v with H.connectedComponentMk v = Q, f v + 1) := by
        rw [sum_add_distrib, ← mul_sum, sum_const, hu, nsmul_eq_mul]; field_simp; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (Real.add_one_le_exp _) hu'.le

/-- The weight across a cut. -/
noncomputable def fc (st : V → V → ℝ) (Z : Finset (V × Bool)) : ℝ :=
  ∑ e : V × V, if ((e.1, false) ∈ Z ↔ (e.2, true) ∈ Z) then 0 else st e.1 e.2

/-- The same, without the vertices of `W`. -/
noncomputable def fcW (st : V → V → ℝ) (W : Finset V) (Z : Finset (V × Bool)) : ℝ :=
  ∑ e : V × V, if e.1 ∉ W ∧ e.2 ∉ W ∧ ¬ ((e.1, false) ∈ Z ↔ (e.2, true) ∈ Z) then st e.1 e.2 else 0

/-- The set of removed vertices is good. -/
def GoodW (G H : SimpleGraph V) (st w : V → V → ℝ) (u : ℕ) (B : ℝ) (W : Finset V) : Prop :=
  (∀ Z, Closed (dbl H) Z → ¬ Closed (dbl G) Z → (u : ℝ) / 2 ≤ fcW st W Z) ∧
  ∀ v, ∑ x with H.Reachable v x, ∑ y ∈ W, w x y ≤ B

/-- The set of removed vertices is not good. -/
def BadW (G H : SimpleGraph V) (st w : V → V → ℝ) (u : ℕ) (B : ℝ) (W : Finset V) : Prop :=
  ¬ GoodW G H st w u B W

/-- **The random removed vertices.** -/
theorem reserve (hG : G.Connected) {u : ℕ} (hu16 : 16 ≤ u)
    (hu : ∀ x, #{y | H.Reachable x y} = u) (st w : V → V → ℝ) (st0 : ∀ x y, 0 ≤ st x y)
    (w0 : ∀ x y, 0 ≤ w x y) (adj : ∀ x y, st x y ≠ 0 → G.Adj x y) {s k B : ℝ} (hs : 0 < s) (hk : 0 < k)
    (sx : ∀ x, ∑ y, st x y ≤ s) (sy : ∀ y, ∑ x, st x y ≤ s)
    (wx : ∀ x, ∑ y, w x y ≤ k) (wy : ∀ y, ∑ x, w x y ≤ k)
    (stage : ∀ Z, Closed (dbl H) Z → ¬ Closed (dbl G) Z → (u : ℝ) ≤ fc st Z)
    (h1 : 1000 * (Fintype.card V * Real.exp (-(u / (32 * s)))) ≤ 1)
    (h2 : 25 * (Fintype.card V * Real.exp (2 - B / k)) ≤ 1) :
    8 * #{W | Transversal H W ∧ BadW G H st w u B W} ≤ #{W | Transversal H W} := by
  obtain ⟨v₀⟩ := hG.nonempty
  set n := Fintype.card V with hn
  have hu0 : 0 < u := by omega
  have hur : (16 : ℝ) ≤ u := by exact_mod_cast hu16
  have hu' : ∀ Q : H.ConnectedComponent, #{v | H.connectedComponentMk v = Q} = u := by
    intro Q
    obtain ⟨x, rfl⟩ := Q.exists_rep
    rw [← hu x]; congr 1; ext y
    simp only [mem_filter, mem_univ, true_and]
    exact ⟨fun h => (SimpleGraph.ConnectedComponent.eq.1 h).symm,
      fun h => SimpleGraph.ConnectedComponent.eq.2 h.symm⟩
  let D := (dbl H).ConnectedComponent
  let ZZ : Finset D → Finset (V × Bool) := fun Y => {b | (dbl H).connectedComponentMk b ∈ Y}
  have mZ : ∀ Y b, b ∈ ZZ Y ↔ (dbl H).connectedComponentMk b ∈ Y := fun Y b => by simp [ZZ]
  have cZ : ∀ Y, Closed (dbl H) (ZZ Y) := by
    intro Y a ha b hab
    rw [mZ] at ha ⊢
    rwa [← SimpleGraph.ConnectedComponent.eq.2 hab.reachable]
  have fc0 : ∀ Z, Closed (dbl G) Z → fc st Z = 0 := by
    intro Z hZ
    refine sum_eq_zero fun e _ => ?_
    split_ifs with h
    · rfl
    · by_contra h3
      have e' : (dbl G).Adj (e.1, false) (e.2, true) := ⟨adj _ _ h3, by simp⟩
      exact h ⟨fun h => hZ _ h _ e', fun h => hZ _ h _ e'.symm⟩
  let E := {e : V × V // 0 < st e.1 e.2}
  let pp : E → D := fun e => (dbl H).connectedComponentMk (e.1.1, false)
  let qq : E → D := fun e => (dbl H).connectedComponentMk (e.1.2, true)
  have cwf : ∀ Y, cw pp qq (fun e => st e.1.1 e.1.2) Y = fc st (ZZ Y) := by
    intro Y
    have h := sum_subtype (univ.filter fun e : V × V => 0 < st e.1 e.2)
      (p := fun e : V × V => 0 < st e.1 e.2) (by simp) (F := inferInstance)
      (f := fun e => if ((e.1, false) ∈ ZZ Y ↔ (e.2, true) ∈ ZZ Y) then 0 else st e.1 e.2)
    unfold cw fc
    have e1 : ∀ e : E, (if (pp e ∈ Y ↔ qq e ∈ Y) then 0 else st e.1.1 e.1.2) =
        if ((e.1.1, false) ∈ ZZ Y ↔ (e.1.2, true) ∈ ZZ Y) then 0 else st e.1.1 e.1.2 := by
      intro e; exact if_congr (by rw [mZ, mZ]) rfl rfl
    rw [sum_congr rfl fun e _ => e1 e]
    refine h.symm.trans ?_
    rw [sum_filter]
    refine sum_congr rfl fun e _ => ?_
    by_cases h3 : 0 < st e.1 e.2
    · simp [h3]
    · have : st e.1 e.2 = 0 := le_antisymm (not_lt.1 h3) (st0 _ _)
      simp [this]
  have big : ∀ Y, fc st (ZZ Y) = 0 ∨ (u : ℝ) ≤ fc st (ZZ Y) := fun Y => by
    by_cases h : Closed (dbl G) (ZZ Y)
    · exact Or.inl (fc0 _ h)
    · exact Or.inr (stage _ (cZ Y) h)
  have four : #{Y | fc st (ZZ Y) = 0} ≤ 4 := by
    have : #{Y | fc st (ZZ Y) = 0} ≤ #(univ : Finset (Bool × Bool)) := by
      refine card_le_card_of_injOn (fun Y => (decide ((v₀, false) ∈ ZZ Y), decide ((v₀, true) ∈ ZZ Y)))
        (by simp) ?_
      intro Y hY Y' hY' hYY
      have cl : ∀ Y, fc st (ZZ Y) = 0 → Closed (dbl G) (ZZ Y) := fun Y h0 => by
        by_contra hc
        have := stage _ (cZ Y) hc
        linarith
      have c1 := cl Y (by simpa using hY)
      have c2 := cl Y' (by simpa using hY')
      simp only [Prod.mk.injEq, decide_eq_decide] at hYY
      have both : ∀ j, (v₀, j) ∈ ZZ Y ↔ (v₀, j) ∈ ZZ Y' := by
        intro j; cases j
        · exact hYY.1
        · exact hYY.2
      ext z
      obtain ⟨⟨x, i⟩, rfl⟩ := z.exists_rep
      obtain ⟨j, hj⟩ := dbl_lift (hG.preconnected v₀ x) i
      change (dbl H).connectedComponentMk (x, i) ∈ Y ↔ (dbl H).connectedComponentMk (x, i) ∈ Y'
      rw [← mZ, ← mZ]
      constructor
      · intro k; exact closed_reach c2 ((both j).1 (closed_reach c1 k hj.symm)) hj
      · intro k; exact closed_reach c1 ((both j).2 (closed_reach c2 k hj.symm)) hj
    simpa using this
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast Fintype.card_pos_iff.2 ⟨v₀⟩
  have sum0 := cut_sum (fun e : E => st e.1.1 e.1.2) (fun e => st0 _ _) u (by linarith) _ D pp qq rfl
    (fun Y => by rw [cwf]; exact big Y) (by simpa only [cwf] using four) (1 / (8 * s)) (by positivity)
  rw [sum_congr (filter_congr fun Y _ => by rw [cwf]) fun Y _ => by rw [cwf]] at sum0
  set P := Real.exp (-(1 / (8 * s) * (u / 4))) with hPdef
  have hPe : P = Real.exp (-(u / (32 * s))) := by rw [hPdef]; congr 2; field_simp; ring
  have hp0 : 0 < P := Real.exp_pos _
  have hcardD : Fintype.card D ≤ 2 * n := by
    have := Fintype.card_le_of_surjective (dbl H).connectedComponentMk (fun z => z.exists_rep)
    rwa [Fintype.card_prod, Fintype.card_bool, mul_comm] at this
  have sum1 : ∑ Y with fc st (ZZ Y) ≠ 0, Real.exp (-(1 / (8 * s) * fc st (ZZ Y))) ≤ 8 / 100 := by
    refine sum0.trans ?_
    have h3 : ((2 * n : ℕ) : ℝ) * P ≤ 1 / 500 := by push_cast; rw [hPe]; linarith
    have h4 : (1 + P) ^ (2 * n) ≤ Real.exp ((2 * n : ℕ) * P) := by
      rw [Real.exp_natCast_mul]
      exact pow_le_pow_left₀ (by linarith) (by linarith [Real.add_one_le_exp P]) _
    have h5 : Real.exp (1 / 500) ≤ 1 + 1 / 100 := by
      have := Real.exp_bound' (x := 1 / 500) (by norm_num) (by norm_num) (n := 2) (by norm_num)
      refine this.trans ?_
      norm_num [Finset.sum_range_succ, Nat.factorial]
    have h6 : ∀ m : ℕ, m ≤ 2 * n → (1 + P) ^ m ≤ 1 + 1 / 100 := fun m hm =>
      (pow_le_pow_right₀ (by linarith) hm).trans (h4.trans ((Real.exp_le_exp.2 h3).trans h5))
    have h7 : ∀ m : ℕ, m ≤ 2 * n → 8 * ((1 + P) ^ m - 1) ≤ 8 / 100 := fun m hm => by
      linarith [h6 m hm]
    exact h7 _ ((card_le_univ _).trans hcardD)
  -- the weight at one vertex
  let cr : Finset D → V → V → ℝ := fun Y x y =>
    if ((x, false) ∈ ZZ Y ↔ (y, true) ∈ ZZ Y) then 0 else st x y
  have cr0 : ∀ Y x y, 0 ≤ cr Y x y := fun Y x y => by simp only [cr]; split_ifs <;> simp [st0]
  have cr1 : ∀ Y x y, cr Y x y ≤ st x y := fun Y x y => by simp only [cr]; split_ifs <;> simp [st0]
  let ℓ : Finset D → V → ℝ := fun Y v => ∑ y, cr Y v y + ∑ x, cr Y x v
  have ℓ0 : ∀ Y v, 0 ≤ ℓ Y v := fun Y v =>
    add_nonneg (sum_nonneg fun _ _ => cr0 _ _ _) (sum_nonneg fun _ _ => cr0 _ _ _)
  have ℓ1 : ∀ Y v, ℓ Y v ≤ 2 * s := fun Y v => by
    have h3 := (sum_le_sum fun y (_ : y ∈ univ) => cr1 Y v y).trans (sx v)
    have h4 := (sum_le_sum fun y (_ : y ∈ univ) => cr1 Y y v).trans (sy v)
    simp only [ℓ]; linarith
  have ℓs : ∀ Y, ∑ v, ℓ Y v = 2 * fc st (ZZ Y) := fun Y => by
    have h3 : fc st (ZZ Y) = ∑ x, ∑ y, cr Y x y := by unfold fc; rw [Fintype.sum_prod_type]
    simp only [ℓ]
    rw [sum_add_distrib, sum_comm (f := fun v x => cr Y x v), ← h3]; ring
  have loss : ∀ Y (W : Finset V), fc st (ZZ Y) ≤ fcW st W (ZZ Y) + ∑ v ∈ W, ℓ Y v := by
    intro Y W
    have h3 : ∑ v ∈ W, ℓ Y v = ∑ e : V × V, ((if e.1 ∈ W then cr Y e.1 e.2 else 0) +
        if e.2 ∈ W then cr Y e.1 e.2 else 0) := by
      rw [sum_add_distrib (s := univ), Fintype.sum_prod_type, Fintype.sum_prod_type_right]
      simp only [ℓ]
      rw [sum_add_distrib]
      have ite : ∀ (q : Prop) [Decidable q] (f : V → ℝ), ∑ y, (if q then f y else 0) =
          if q then ∑ y, f y else 0 := fun q _ f => by split_ifs <;> simp
      simp only [ite]
      congr 1
      · rw [← sum_filter]; exact sum_congr (by ext; simp) fun _ _ => rfl
      · rw [← sum_filter]; exact sum_congr (by ext; simp) fun _ _ => rfl
    rw [h3]
    unfold fc fcW
    rw [← sum_add_distrib]
    refine sum_le_sum fun e _ => ?_
    have h4 := st0 e.1 e.2
    by_cases k1 : e.1 ∈ W <;> by_cases k2 : e.2 ∈ W <;>
      by_cases k3 : ((e.1, false) ∈ ZZ Y ↔ (e.2, true) ∈ ZZ Y) <;>
      simp only [cr, k1, k2, k3, not_true, not_false_iff, true_and, false_and, and_false, if_true,
        if_false] <;> linarith
  -- the weight to a block
  let b : H.ConnectedComponent → V → ℝ := fun Q y => ∑ x with H.connectedComponentMk x = Q, w x y
  have b0 : ∀ Q y, 0 ≤ b Q y := fun Q y => sum_nonneg fun _ _ => w0 _ _
  have b1 : ∀ Q y, b Q y ≤ k := fun Q y =>
    (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun _ _ _ => w0 _ _).trans (wy y)
  have bs : ∀ Q, ∑ y, b Q y ≤ u * k := fun Q => by
    simp only [b]; rw [sum_comm]
    refine (sum_le_card_nsmul _ _ _ fun x _ => wx x).trans ?_
    rw [hu', nsmul_eq_mul]
  -- the sum of all probabilities
  let Φ : (H.ConnectedComponent → V) → ℝ := fun ω =>
    ∑ Y with fc st (ZZ Y) ≠ 0, Real.exp (∑ Q, ℓ Y (ω Q) / (2 * s)) *
      Real.exp (-(fc st (ZZ Y) / (4 * s))) +
    ∑ Q, Real.exp (∑ Q', b Q (ω Q') / k) * Real.exp (-(B / k))
  have N0 : (0 : ℝ) ≤ #(choices H) := Nat.cast_nonneg _
  have mean : ∑ ω ∈ choices H, Φ ω ≤ #(choices H) * (1 / 8) := by
    simp only [Φ]
    rw [sum_add_distrib, sum_comm, sum_comm (s := choices H) (t := univ)]
    have t1 : ∑ Y with fc st (ZZ Y) ≠ 0, ∑ ω ∈ choices H, Real.exp (∑ Q, ℓ Y (ω Q) / (2 * s)) *
        Real.exp (-(fc st (ZZ Y) / (4 * s))) ≤ #(choices H) * (8 / 100) := by
      refine le_trans (sum_le_sum (g := fun Y => #(choices H) *
        Real.exp (-(1 / (8 * s) * fc st (ZZ Y)))) fun Y hY => ?_) ?_
      · rw [← sum_mul]
        refine (mul_le_mul_of_nonneg_right (moment hu0 hu' (fun v => ℓ Y v / (2 * s))
          (fun v => div_nonneg (ℓ0 _ _) (by positivity))
          (fun v => (div_le_one (by positivity)).2 (ℓ1 _ _))) (Real.exp_pos _).le).trans ?_
        rw [mul_assoc, ← Real.exp_add]
        refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) N0
        rw [← sum_div, ℓs]
        have hz := (big Y).resolve_left (mem_filter.1 hY).2
        have hz0 : 0 ≤ fc st (ZZ Y) := by linarith
        have h3 : 2 / (u : ℝ) ≤ 1 / 8 := by rw [div_le_iff₀ (by linarith)]; linarith
        have h4 : 2 / (u : ℝ) * (2 * fc st (ZZ Y) / (2 * s)) ≤ 1 / 8 * (fc st (ZZ Y) / s) := by
          have : 2 * fc st (ZZ Y) / (2 * s) = fc st (ZZ Y) / s := by field_simp
          rw [this]
          exact mul_le_mul_of_nonneg_right h3 (by positivity)
        have h5 : fc st (ZZ Y) / (4 * s) = 1 / 4 * (fc st (ZZ Y) / s) := by field_simp
        have h6 : 1 / (8 * s) * fc st (ZZ Y) = 1 / 8 * (fc st (ZZ Y) / s) := by field_simp
        rw [h5, h6]; linarith
      · rw [← mul_sum]; exact mul_le_mul_of_nonneg_left sum1 N0
    have t2 : ∑ Q, ∑ ω ∈ choices H, Real.exp (∑ Q', b Q (ω Q') / k) * Real.exp (-(B / k)) ≤
        #(choices H) * (1 / 25) := by
      refine le_trans (sum_le_sum (g := fun _ => #(choices H) * Real.exp (2 - B / k))
        fun Q _ => ?_) ?_
      · rw [← sum_mul]
        refine (mul_le_mul_of_nonneg_right (moment hu0 hu' (fun v => b Q v / k)
          (fun v => div_nonneg (b0 _ _) hk.le)
          (fun v => (div_le_one hk).2 (b1 _ _))) (Real.exp_pos _).le).trans ?_
        rw [mul_assoc, ← Real.exp_add]
        refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) N0
        rw [← sum_div]
        have h3 : 2 / (u : ℝ) * ((∑ v, b Q v) / k) ≤ 2 / u * u := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          rw [div_le_iff₀ hk]; exact bs Q
        have h4 : 2 / (u : ℝ) * u = 2 := by field_simp
        linarith
      · rw [sum_const, card_univ, nsmul_eq_mul]
        have h3 : (Fintype.card H.ConnectedComponent : ℝ) ≤ n := by
          exact_mod_cast Fintype.card_le_of_surjective H.connectedComponentMk fun z => z.exists_rep
        have h4 := mul_le_mul_of_nonneg_right h3 (Real.exp_pos (2 - B / k)).le
        have h5 : (Fintype.card H.ConnectedComponent : ℝ) * Real.exp (2 - B / k) ≤ 1 / 25 := by linarith
        calc _ = #(choices H) * ((Fintype.card H.ConnectedComponent : ℝ) * Real.exp (2 - B / k)) := by
              ring
          _ ≤ _ := mul_le_mul_of_nonneg_left h5 N0
    linarith
  have Φ0 : ∀ ω, 0 ≤ Φ ω := fun ω => add_nonneg (sum_nonneg fun _ _ => by positivity)
    (sum_nonneg fun _ _ => by positivity)
  have bad : ∀ ω ∈ choices H, BadW G H st w u B (univ.image ω) → 1 ≤ Φ ω := by
    intro ω hω hb
    have inj : Set.InjOn ω (univ : Finset H.ConnectedComponent) := by
      intro Q _ Q' _ h; rw [← mem_choices.1 hω Q, ← mem_choices.1 hω Q', h]
    have p1 : 0 ≤ ∑ Y with fc st (ZZ Y) ≠ 0, Real.exp (∑ Q, ℓ Y (ω Q) / (2 * s)) *
      Real.exp (-(fc st (ZZ Y) / (4 * s))) := sum_nonneg fun _ _ => by positivity
    have p2 : 0 ≤ ∑ Q, Real.exp (∑ Q', b Q (ω Q') / k) * Real.exp (-(B / k)) :=
      sum_nonneg fun _ _ => by positivity
    unfold BadW GoodW at hb
    rw [not_and_or] at hb
    rcases hb with hb | hb
    · push Not at hb
      obtain ⟨Z, c1, c2, c3⟩ := hb
      let Y : Finset D := {z | ∃ b ∈ Z, (dbl H).connectedComponentMk b = z}
      have hZY : ZZ Y = Z := by
        ext a
        rw [mZ]
        simp only [Y, mem_filter, mem_univ, true_and]
        constructor
        · rintro ⟨b, h3, h4⟩
          exact closed_reach c1 h3 (SimpleGraph.ConnectedComponent.eq.1 h4)
        · intro h; exact ⟨a, h, rfl⟩
      have h3 := stage Z c1 c2
      have h4 := loss Y (univ.image ω)
      rw [sum_image inj, hZY] at h4
      have h5 : fc st Z / 2 ≤ ∑ Q, ℓ Y (ω Q) := by
        have : fcW st (univ.image ω) Z < u / 2 := c3
        linarith
      have hm : Y ∈ ({Y | fc st (ZZ Y) ≠ 0} : Finset (Finset D)) := by
        refine mem_filter.2 ⟨mem_univ _, ?_⟩; rw [hZY]; intro h; linarith
      have := single_le_sum (f := fun Y => Real.exp (∑ Q, ℓ Y (ω Q) / (2 * s)) *
        Real.exp (-(fc st (ZZ Y) / (4 * s)))) (fun _ _ => by positivity) hm
      refine le_trans ?_ ((this.trans (le_add_of_nonneg_right p2)))
      rw [← Real.exp_add, hZY, ← sum_div]
      refine Real.one_le_exp ?_
      have h6 : fc st Z / (4 * s) = fc st Z / 2 / (2 * s) := by field_simp; ring
      rw [h6]
      have := div_le_div_of_nonneg_right h5 (show 0 ≤ 2 * s by positivity)
      linarith
    · push Not at hb
      obtain ⟨v, hv⟩ := hb
      have h3 : ∑ x with H.Reachable v x, ∑ y ∈ univ.image ω, w x y =
          ∑ Q', b (H.connectedComponentMk v) (ω Q') := by
        rw [sum_comm, sum_image inj]
        refine sum_congr rfl fun Q' _ => sum_congr ?_ fun _ _ => rfl
        ext y; simp only [mem_filter, mem_univ, true_and]
        exact ⟨fun h => SimpleGraph.ConnectedComponent.eq.2 h.symm,
          fun h => (SimpleGraph.ConnectedComponent.eq.1 h).symm⟩
      rw [h3] at hv
      have := single_le_sum (f := fun Q => Real.exp (∑ Q', b Q (ω Q') / k) * Real.exp (-(B / k)))
        (fun _ _ => by positivity) (mem_univ (H.connectedComponentMk v))
      refine le_trans ?_ ((this.trans (le_add_of_nonneg_left p1)))
      rw [← Real.exp_add, ← sum_div]
      refine Real.one_le_exp ?_
      have := div_le_div_of_nonneg_right hv.le hk.le
      linarith
  have c1 := card_choices (H := H) (fun W => BadW G H st w u B W)
  have c2 := card_choices (H := H) (fun _ => True)
  simp only [and_true, filter_true] at c2
  have h3 : (#{ω ∈ choices H | BadW G H st w u B (univ.image ω)} : ℝ) ≤ ∑ ω ∈ choices H, Φ ω := by
    rw [card_filter, Nat.cast_sum]
    refine sum_le_sum fun ω hω => ?_
    split_ifs with h
    · simpa using bad ω hω h
    · simpa using Φ0 ω
  have : (8 * #{ω ∈ choices H | BadW G H st w u B (univ.image ω)} : ℝ) ≤ #(choices H) := by
    linarith
  have fin : 8 * #{ω ∈ choices H | BadW G H st w u B (univ.image ω)} ≤ #(choices H) := by
    exact_mod_cast this
  rw [c1, c2] at fin
  convert fin

end VT

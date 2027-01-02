import VT.Norm

/-!
# The rounding theorem

Every vertex `v` has `2 ^ R` slots `σ v b`, each with a label. Choose one slot for every vertex. We halve
the slots `R` times, with good signs each time. Then for every family `a` the norm of `M a` on the chosen
rows and columns is close to the norm with the fractional weights, and given sums are close to their averages.
-/

open Finset Matrix Classical

namespace VT

open HamExp

/-- Binary words of length `R`. -/
def Bt : ℕ → Type
  | 0 => Unit
  | R + 1 => Bool × Bt R

noncomputable instance instBt : ∀ R, Fintype (Bt R)
  | 0 => inferInstanceAs (Fintype Unit)
  | R + 1 => by have := instBt R; exact inferInstanceAs (Fintype (Bool × Bt R))

lemma card_bt : ∀ R, Fintype.card (Bt R) = 2 ^ R
  | 0 => rfl
  | R + 1 => by
    have : Fintype.card (Bt (R + 1)) = Fintype.card (Bool × Bt R) := rfl
    rw [this, Fintype.card_prod, card_bt R, Fintype.card_bool, pow_succ, mul_comm]

variable {V Λ : Type*} [Fintype V]

/-- The average over the slots. -/
noncomputable def av {R : ℕ} (σ : Bt R → Λ) (φ : Λ → ℝ) : ℝ := (∑ b, φ (σ b)) / 2 ^ R

lemma av_zero (σ : Bt 0 → Λ) (φ : Λ → ℝ) : av σ φ = φ (σ ()) := by
  have : ∑ b : Bt 0, φ (σ b) = φ (σ ()) := Fintype.sum_unique (ι := Unit) fun b => φ (σ b)
  simp [av, this]

lemma av_succ {R : ℕ} (σ : Bt (R + 1) → Λ) (φ : Λ → ℝ) :
    av σ φ = (av (fun b => σ (true, b)) φ + av (fun b => σ (false, b)) φ) / 2 := by
  have : ∑ b : Bt (R + 1), φ (σ b) = ∑ b, φ (σ (true, b)) + ∑ b, φ (σ (false, b)) := by
    have h := Fintype.sum_prod_type (fun b : Bool × Bt R => φ (σ b))
    rw [Fintype.sum_bool] at h; exact h
  unfold av; rw [this]; field_simp; ring

lemma av_sub {R : ℕ} (σ σ' : Bt R → Λ) (φ : Λ → ℝ) {c : ℝ} (h : ∀ b b', |φ (σ b) - φ (σ' b')| ≤ c) :
    |av σ φ - av σ' φ| ≤ c := by
  have e : av σ φ - av σ' φ = (∑ b, (φ (σ b) - φ (σ' b))) / 2 ^ R := by
    unfold av; rw [sum_sub_distrib]; ring
  rw [e, abs_div, abs_of_pos (by positivity : (0:ℝ) < 2 ^ R), div_le_iff₀ (by positivity)]
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum fun b _ => h b b).trans ?_)
  rw [sum_const, card_univ, card_bt, nsmul_eq_mul]; push_cast; linarith

/-- The share of slots with a property. -/
noncomputable def ms {R : ℕ} (σ : Bt R → Λ) (q : Λ → Prop) : ℝ := av σ fun l => if q l then 1 else 0

lemma ms_nonneg {R : ℕ} (σ : Bt R → Λ) (q : Λ → Prop) : 0 ≤ ms σ q :=
  div_nonneg (sum_nonneg fun b _ => by dsimp only; split_ifs <;> norm_num) (by positivity)

lemma ms_le {R : ℕ} (σ : Bt R → Λ) (q : Λ → Prop) : ms σ q ≤ 1 := by
  unfold ms av
  rw [div_le_one (by positivity)]
  refine (sum_le_sum (g := fun _ => (1:ℝ)) fun b _ => by dsimp only; split_ifs <;> norm_num).trans ?_
  simp [card_bt]

lemma Nm.congr {M : V → V → ℝ} {P Q : Finset V} {μ μ' ω ω' : V → ℝ} {ν : ℝ} (h : Nm M P Q μ ω ν)
    (h1 : ∀ v ∈ P, μ v = μ' v) (h2 : ∀ v ∈ Q, ω v = ω' v) : Nm M P Q μ' ω' ν := by
  intro g
  have := h g
  rw [Finset.sum_congr rfl fun u hu => by rw [h1 u hu, Finset.sum_congr rfl fun v hv => by rw [h2 v hv]],
    Finset.sum_congr (s₁ := Q) rfl fun v hv => by rw [h2 v hv]] at this
  exact this

/-- A change of a sum `W` by at most `√(8 p W)` changes `√W` by at most `√(8 p)`. -/
lemma sqrt_change {W W' k : ℝ} (h0 : 0 ≤ W) (hk : 0 ≤ k) (h : |W' - W| ≤ √(k * W)) :
    |√W' - √W| ≤ √k := by
  rw [Real.sqrt_mul hk] at h
  have h1 := abs_le.1 h
  have a := Real.sqrt_nonneg k; have b := Real.sqrt_nonneg W
  have c := Real.sq_sqrt h0
  have ab := mul_nonneg a b
  rw [abs_le]
  constructor
  · rcases le_total √W √k with h2 | h2
    · linarith [Real.sqrt_nonneg W']
    · have : √W - √k ≤ √W' := Real.le_sqrt_of_sq_le (by nlinarith)
      linarith
  · have : √W' ≤ √W + √k := Real.sqrt_le_iff.2 ⟨by positivity, by nlinarith⟩
    linarith

/-- A signed sum with squares bounded by `W`, and its exceptional set. -/
lemma bad_sum (μ y w : V → ℝ) (hμ1 : ∀ v, μ v ≤ 1) (hy : ∀ v, |y v| ≤ μ v)
    (w0 : ∀ v, 0 ≤ w v) (w1 : ∀ v, w v ≤ 1) (p : ℕ) :
    (#{e : V → Bool | ¬ |√(∑ v, (μ v + sg (e v) * y v) * w v) - √(∑ v, μ v * w v)| ≤ √(8 * p)} : ℝ) ≤
      2 * Real.exp (-(4 * p)) * 2 ^ Fintype.card V := by
  have hμ : ∀ v, 0 ≤ μ v := fun v => (abs_nonneg _).trans (hy v)
  refine le_trans (Nat.cast_le.2 (card_le_card fun e he => ?_))
    (bad_numbers' (fun v => y v * w v) (s := ∑ v, μ v * w v) (sum_le_sum fun v _ => ?_) p)
  · refine mem_filter.2 ⟨mem_univ _, ?_⟩
    by_contra hc
    refine (mem_filter.1 he).2 (sqrt_change (sum_nonneg fun v _ => mul_nonneg (hμ v) (w0 v)) (by positivity) ?_)
    rw [not_lt] at hc
    convert hc using 2
    rw [← sum_sub_distrib]; exact Finset.sum_congr rfl fun v _ => by ring
  · have h1 : y v ^ 2 ≤ μ v := by
      rw [← sq_abs]; have := hy v; have := hμ1 v; have := abs_nonneg (y v); nlinarith
    rw [mul_pow]
    exact mul_le_mul h1 (by have := w0 v; have := w1 v; nlinarith) (sq_nonneg _) (hμ v)

lemma union_le {I Ω : Type*} [Fintype I] (E : I → Finset Ω) (f : I → ℝ) (N : ℝ)
    (h : ∀ i, (#(E i) : ℝ) ≤ f i * N) : (#(univ.biUnion E) : ℝ) ≤ (∑ i, f i) * N := by
  rw [sum_mul]
  refine le_trans ?_ (sum_le_sum fun i _ => h i)
  exact_mod_cast card_biUnion_le

lemma avoid {J K T Ω : Type*} [Fintype J] [Fintype K] [Fintype T] [Fintype Ω] (E1 E2 : J → V → Finset Ω)
    (E3 : K → Finset Ω) (E4 : T → Finset Ω) (E5 E6 : J → Finset Ω) {N x z : ℝ} [Nonempty Ω] {f : T → ℝ}
    (hN : (Fintype.card Ω : ℝ) = N) (b1 : ∀ a u, (#(E1 a u) : ℝ) ≤ x * N) (b2 : ∀ a u, (#(E2 a u) : ℝ) ≤ x * N)
    (b3 : ∀ k, (#(E3 k) : ℝ) ≤ x * N) (b4 : ∀ τ, (#(E4 τ) : ℝ) ≤ f τ * N) (b5 : ∀ a, (#(E5 a) : ℝ) ≤ z * N)
    (b6 : ∀ a, (#(E6 a) : ℝ) ≤ z * N)
    (num : 2 * Fintype.card J * z + (2 * Fintype.card J * Fintype.card V + Fintype.card K) * x + ∑ τ, f τ < 1) :
    ∃ e, (∀ a u, e ∉ E1 a u) ∧ (∀ a u, e ∉ E2 a u) ∧ (∀ k, e ∉ E3 k) ∧ (∀ τ, e ∉ E4 τ) ∧
        (∀ a, e ∉ E5 a) ∧ ∀ a, e ∉ E6 a := by
  by_contra hcon
  push Not at hcon
  have cov : (univ : Finset Ω) ⊆ (univ.biUnion fun x : J × V => E1 x.1 x.2) ∪
      (univ.biUnion fun x : J × V => E2 x.1 x.2) ∪ univ.biUnion E3 ∪ univ.biUnion E4 ∪
      univ.biUnion E5 ∪ univ.biUnion E6 := by
    intro e _
    simp only [mem_union, mem_biUnion, mem_univ, true_and, Prod.exists]
    by_contra hh
    push Not at hh
    obtain ⟨⟨⟨⟨⟨g1, g2⟩, g3⟩, g4⟩, g5⟩, g6⟩ := hh
    obtain ⟨a, ha⟩ := hcon e g1 g2 g3 g4 g5
    exact g6 a ha
  have c0 := card_le_card cov
  rw [card_univ] at c0
  have d1 := union_le (fun x : J × V => E1 x.1 x.2) _ N fun x => b1 x.1 x.2
  have d2 := union_le (fun x : J × V => E2 x.1 x.2) _ N fun x => b2 x.1 x.2
  have d3 := union_le E3 _ N b3
  have d4 := union_le E4 _ N b4
  have d5 := union_le E5 _ N b5
  have d6 := union_le E6 _ N b6
  have c1 := c0.trans ((card_union_le _ _).trans (Nat.add_le_add_right ((card_union_le _ _).trans
    (Nat.add_le_add_right ((card_union_le _ _).trans (Nat.add_le_add_right ((card_union_le _ _).trans
    (Nat.add_le_add_right (card_union_le _ _) _)) _)) _)) _))
  have c3 := (Nat.cast_le (α := ℝ)).2 c1
  push_cast at c3
  simp only [sum_const, card_univ, nsmul_eq_mul, Fintype.card_prod, Nat.cast_mul] at d1 d2 d3 d5 d6
  have : (Fintype.card Ω : ℝ) ≤ (2 * Fintype.card J * z + (2 * Fintype.card J * Fintype.card V +
      Fintype.card K) * x + ∑ τ, f τ) * N := by
    refine c3.trans ((add_le_add (add_le_add (add_le_add (add_le_add (add_le_add d1 d2) d3) d4) d5) d6).trans
      (le_of_eq ?_))
    ring
  have N0 : 0 < N := by rw [← hN]; exact_mod_cast Fintype.card_pos
  rw [hN] at this; nlinarith

theorem rounding {J K T : Type*} [Fintype J] [Fintype K] [Fintype T] (sel : J → V → Λ → Prop)
    (M : J → V → V → ℝ) (P Q : J → Finset V) (hPQ : ∀ a, Disjoint (P a) (Q a))
    (hM : ∀ a u v, M a u v ^ 2 ≤ 1) (selK : K → V → Λ → Prop) (w : K → V → ℝ) (w0 : ∀ k v, 0 ≤ w k v)
    (w1 : ∀ k v, w k v ≤ 1) (φ : T → V → Λ → ℝ) (c : T → V → ℝ) (s t : T → ℝ) (hs : ∀ τ, 0 < s τ)
    (ht : ∀ τ, 0 ≤ t τ) (hc : ∀ τ, ∑ v, c τ v ^ 2 ≤ s τ) {p : ℕ} (hp : p ≠ 0)
    (num : 2 * Fintype.card J * Fintype.card V / 4 ^ p +
      (2 * Fintype.card J * Fintype.card V + Fintype.card K) * (2 * Real.exp (-(4 * p))) +
      ∑ τ, 2 * Real.exp (-(t τ ^ 2 / (2 * s τ))) < 1) (R : ℕ) :
    ∀ (σ : V → Bt R → Λ) (ν C : J → ℝ), (∀ a, 0 < ν a) → (∀ a, 0 < C a) →
    (∀ a, Nm (M a) (P a) (Q a) (fun v => ms (σ v) (sel a v)) (fun v => ms (σ v) (sel a v)) (ν a)) →
    (∀ a u, √(∑ v, ms (σ v) (sel a v) * if v ∈ Q a then M a u v ^ 2 else 0) ≤ C a) →
    (∀ a v, √(∑ u, ms (σ u) (sel a u) * if u ∈ P a then M a u v ^ 2 else 0) ≤ C a) →
    (∀ τ v b b', |φ τ v (σ v b) - φ τ v (σ v b')| ≤ 2 * c τ v) →
    ∃ ℓ : V → Λ, (∀ v, ∃ b, ℓ v = σ v b) ∧
      (∀ a, Nm (M a) (P a) (Q a) (fun v => if sel a v (ℓ v) then 1 else 0)
        (fun v => if sel a v (ℓ v) then 1 else 0) (ν a + R * (4 * √(2 * p) * (C a + R * √(8 * p))))) ∧
      (∀ k, |√(∑ v, (if selK k v (ℓ v) then 1 else 0) * w k v) - √(∑ v, ms (σ v) (selK k v) * w k v)| ≤
        R * √(8 * p)) ∧
      ∀ τ, |∑ v, φ τ v (ℓ v) - ∑ v, av (σ v) (φ τ v)| ≤ R * t τ := by
  induction R with
  | zero =>
    intro σ ν C hν hC h1 _ _ _
    refine ⟨fun v => σ v (), fun v => ⟨(), rfl⟩, fun a => ?_, fun k => ?_, fun τ => ?_⟩
    · have := h1 a
      simp only [ms, av_zero] at this
      simpa using this
    · simp [ms, av_zero]
    · simp [av_zero]
  | succ R ih =>
    intro σ ν C hν hC h1 h2 h3 h4
    have pp : (0:ℝ) ≤ p := Nat.cast_nonneg _
    have k0 : 0 ≤ √(8 * (p:ℝ)) := Real.sqrt_nonneg _
    have k1 : 0 ≤ √(2 * (p:ℝ)) := Real.sqrt_nonneg _
    let m : Bool → (V → Λ → ℝ) → V → ℝ := fun i f v => av (fun b => σ v (i, b)) (f v)
    let σ' : (V → Bool) → V → Bt R → Λ := fun e v b => σ v (e v, b)
    -- the weights and their changes
    let ind : (V → Λ → Prop) → V → Λ → ℝ := fun q v l => if q v l then 1 else 0
    let μ : (V → Λ → Prop) → V → ℝ := fun q v => ms (σ v) (q v)
    let y : (V → Λ → Prop) → V → ℝ := fun q v => (m true (ind q) v - m false (ind q) v) / 2
    have my : ∀ (f : V → Λ → ℝ) (e : V → Bool) v,
        av (σ' e v) (f v) = av (σ v) (f v) + sg (e v) * ((m true f v - m false f v) / 2) := by
      intro f e v
      rw [av_succ]
      cases h : e v <;> simp only [σ', m, h, sg, if_true, Bool.false_eq_true, if_false] <;> ring
    have μy : ∀ q e v, ms (σ' e v) (q v) = μ q v + sg (e v) * y q v := fun q e v => my (ind q) e v
    have hy : ∀ q v, |y q v| ≤ μ q v := by
      intro q v
      have a1 : 0 ≤ m true (ind q) v := ms_nonneg (fun b => σ v (true, b)) (q v)
      have a2 : 0 ≤ m false (ind q) v := ms_nonneg (fun b => σ v (false, b)) (q v)
      have a3 : μ q v = (m true (ind q) v + m false (ind q) v) / 2 := av_succ _ _
      rw [a3, abs_le]; simp only [y]; constructor <;> linarith
    have μ0 : ∀ q v, 0 ≤ μ q v := fun q v => ms_nonneg _ _
    have μ1 : ∀ q v, μ q v ≤ 1 := fun q v => ms_le _ _
    -- exceptional sets
    let N := (2:ℝ) ^ Fintype.card V
    have N0 : 0 < N := by positivity
    let rw1 : J → V → V → ℝ := fun a u v => if v ∈ Q a then M a u v ^ 2 else 0
    let rw2 : J → V → V → ℝ := fun a v u => if u ∈ P a then M a u v ^ 2 else 0
    have r1 : ∀ a u v, 0 ≤ rw1 a u v ∧ rw1 a u v ≤ 1 := fun a u v => by
      simp only [rw1]; split_ifs
      · exact ⟨sq_nonneg _, hM a u v⟩
      · norm_num
    have r2 : ∀ a u v, 0 ≤ rw2 a u v ∧ rw2 a u v ≤ 1 := fun a u v => by
      simp only [rw2]; split_ifs
      · exact ⟨sq_nonneg _, hM a v u⟩
      · norm_num
    let E1 : J → V → Finset (V → Bool) := fun a u => {e | ¬ |√(∑ v, (μ (sel a) v + sg (e v) * y (sel a) v) *
      rw1 a u v) - √(∑ v, μ (sel a) v * rw1 a u v)| ≤ √(8 * p)}
    let E2 : J → V → Finset (V → Bool) := fun a u => {e | ¬ |√(∑ v, (μ (sel a) v + sg (e v) * y (sel a) v) *
      rw2 a u v) - √(∑ v, μ (sel a) v * rw2 a u v)| ≤ √(8 * p)}
    let E3 : K → Finset (V → Bool) := fun k => {e | ¬ |√(∑ v, (μ (selK k) v + sg (e v) * y (selK k) v) *
      w k v) - √(∑ v, μ (selK k) v * w k v)| ≤ √(8 * p)}
    let E4 : T → Finset (V → Bool) := fun τ => {e | t τ <
      |∑ v, sg (e v) * ((m true (φ τ) v - m false (φ τ) v) / 2)|}
    let C' : J → ℝ := fun a => C a + √(8 * p)
    have hC' : ∀ a, 0 < C' a := fun a => by have := hC a; positivity
    have CC' : ∀ a, C a ≤ C' a := fun a => by simp only [C']; linarith
    let ν1 : J → ℝ := fun a => ν a + 2 * √(2 * p) * C' a
    have hν1 : ∀ a, 0 < ν1 a := fun a => by have := hν a; have := hC' a; positivity
    let ω : J → (V → Bool) → V → ℝ := fun a e v =>
      if v ∈ P a then μ (sel a) v + sg (e v) * y (sel a) v else 0
    have ω0 : ∀ a e v, 0 ≤ ω a e v := fun a e v => by
      simp only [ω]; split_ifs
      · rw [← μy]; exact ms_nonneg _ _
      · exact le_rfl
    let E5 : J → Finset (V → Bool) := fun a => {e | (∀ u ∈ P a, ∑ v ∈ Q a, μ (sel a) v * M a u v ^ 2 ≤ C' a ^ 2) ∧
      Nm (M a) (P a) (Q a) (μ (sel a)) (μ (sel a)) (ν a) ∧
      ¬ Nm (M a) (P a) (Q a) (fun v => μ (sel a) v + sg (e v) * y (sel a) v) (μ (sel a))
        (ν a + 2 * √(2 * p) * C' a)}
    let E6 : J → Finset (V → Bool) := fun a => {e | (∀ u ∈ Q a, ∑ v ∈ P a, ω a e v * M a v u ^ 2 ≤ C' a ^ 2) ∧
      Nm (fun u v => M a v u) (Q a) (P a) (μ (sel a)) (ω a e) (ν1 a) ∧
      ¬ Nm (fun u v => M a v u) (Q a) (P a) (fun v => μ (sel a) v + sg (e v) * y (sel a) v) (ω a e)
        (ν1 a + 2 * √(2 * p) * C' a)}
    have b1 : ∀ a u, (#(E1 a u) : ℝ) ≤ 2 * Real.exp (-(4 * p)) * N := fun a u =>
      bad_sum _ _ _ (μ1 _) (hy _) (fun v => (r1 a u v).1) (fun v => (r1 a u v).2) p
    have b2 : ∀ a u, (#(E2 a u) : ℝ) ≤ 2 * Real.exp (-(4 * p)) * N := fun a u =>
      bad_sum _ _ _ (μ1 _) (hy _) (fun v => (r2 a u v).1) (fun v => (r2 a u v).2) p
    have b3 : ∀ k, (#(E3 k) : ℝ) ≤ 2 * Real.exp (-(4 * p)) * N := fun k =>
      bad_sum _ _ _ (μ1 _) (hy _) (w0 k) (w1 k) p
    have b4 : ∀ τ, (#(E4 τ) : ℝ) ≤ 2 * Real.exp (-(t τ ^ 2 / (2 * s τ))) * N := fun τ =>
      bad_numbers _ (ht τ) (hs τ) ((sum_le_sum fun v _ => by
        have h5 := av_sub (fun b => σ v (true, b)) (fun b => σ v (false, b)) (φ τ v)
          (fun b b' => h4 τ v (true, b) (false, b'))
        have h6 : |(m true (φ τ) v - m false (φ τ) v) / 2| ≤ c τ v := by
          rw [abs_div, abs_two]; simp only [m]; linarith
        rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) h6 2).trans (hc τ))
    have b5 : ∀ a, (#(E5 a) : ℝ) ≤ Fintype.card V / 4 ^ p * N := fun a =>
      bad_rows (fun _ => μ (sel a)) (fun _ => μ0 _) (fun _ _ _ => rfl) (μ0 _) (μ1 _) (hy _) (hν a) (hC' a) hp
    have b6 : ∀ a, (#(E6 a) : ℝ) ≤ Fintype.card V / 4 ^ p * N := fun a =>
      bad_rows (M := fun u v => M a v u) (ω a) (ω0 a) (fun e e' h => by
        funext v
        simp only [ω]
        by_cases hv : v ∈ P a
        · simp only [hv, if_true, h v (disjoint_left.1 (hPQ a) hv)]
        · simp [hv]) (μ0 _) (μ1 _) (hy _) (hν1 a) (hC' a) hp
    obtain ⟨e, he⟩ : ∃ e, (∀ a u, e ∉ E1 a u) ∧ (∀ a u, e ∉ E2 a u) ∧ (∀ k, e ∉ E3 k) ∧ (∀ τ, e ∉ E4 τ) ∧
        (∀ a, e ∉ E5 a) ∧ ∀ a, e ∉ E6 a := by
      refine avoid E1 E2 E3 E4 E5 E6 (by simp [N]) b1 b2 b3 b4 b5 b6 ?_
      refine lt_of_le_of_lt (le_of_eq ?_) num
      ring
    obtain ⟨e1, e2, e3, e4, e5, e6⟩ := he
    have g1 : ∀ a u, √(∑ v, ms (σ' e v) (sel a v) * rw1 a u v) ≤ C' a := by
      intro a u
      have h5 := not_not.1 fun h => e1 a u (mem_filter.2 ⟨mem_univ _, h⟩)
      have h6 := h2 a u
      simp only [μy]
      have h7 := (abs_le.1 h5).2
      change √(∑ v, μ (sel a) v * rw1 a u v) ≤ C a at h6
      simp only [C']; linarith
    have g2 : ∀ a u, √(∑ v, ms (σ' e v) (sel a v) * rw2 a u v) ≤ C' a := by
      intro a u
      have h5 := not_not.1 fun h => e2 a u (mem_filter.2 ⟨mem_univ _, h⟩)
      have h6 := h3 a u
      simp only [μy]
      have h7 := (abs_le.1 h5).2
      change √(∑ v, μ (sel a) v * rw2 a u v) ≤ C a at h6
      simp only [C']; linarith
    have g5 : ∀ a, Nm (M a) (P a) (Q a) (fun v => ms (σ' e v) (sel a v)) (fun v => ms (σ' e v) (sel a v))
        (ν a + 4 * √(2 * p) * C' a) := by
      intro a
      have h5 : Nm (M a) (P a) (Q a) (fun v => μ (sel a) v + sg (e v) * y (sel a) v) (μ (sel a)) (ν1 a) := by
        by_contra hh
        refine e5 a (mem_filter.2 ⟨mem_univ _, fun u _ => ?_, h1 a, hh⟩)
        have h6 := (Real.sqrt_le_left (hC a).le).1 (h2 a u)
        refine le_trans (le_of_eq ?_) (h6.trans (pow_le_pow_left₀ (hC a).le (CC' a) 2))
        simp only [mul_ite, mul_zero, sum_ite_mem, univ_inter]; rfl
      have pos : ∀ v, 0 ≤ μ (sel a) v + sg (e v) * y (sel a) v := fun v => by
        rw [← μy]; exact ms_nonneg _ _
      have h6 := (h5.tr pos (μ0 _) (hν1 a).le).congr (ω' := ω a e) (fun v _ => rfl)
        (fun v hv => by simp only [ω, hv, if_true])
      have h7 : Nm (fun u v => M a v u) (Q a) (P a) (fun v => μ (sel a) v + sg (e v) * y (sel a) v) (ω a e)
          (ν1 a + 2 * √(2 * p) * C' a) := by
        by_contra hh
        refine e6 a (mem_filter.2 ⟨mem_univ _, fun u _ => ?_, h6, hh⟩)
        have h8 := (Real.sqrt_le_left (hC' a).le).1 (g2 a u)
        refine le_trans (le_of_eq ?_) h8
        simp only [rw2, mul_ite, mul_zero, sum_ite_mem, univ_inter]
        exact Finset.sum_congr rfl fun v hv => by simp only [ω, hv, if_true, μy]
      have h8 := h7.tr pos (ω0 a e) (by have := hν1 a; have := hC' a; positivity)
      have h9 := h8.congr (μ' := fun v => ms (σ' e v) (sel a v)) (ω' := fun v => ms (σ' e v) (sel a v))
        (fun v hv => by simp only [ω, hv, if_true, μy]) (fun v _ => by simp only [μy])
      have e9 : ν1 a + 2 * √(2 * p) * C' a = ν a + 4 * √(2 * p) * C' a := by simp only [ν1]; ring
      rw [e9] at h9; exact h9
    obtain ⟨ℓ, i1, i2, i3, i4⟩ := ih (σ' e) (fun a => ν a + 4 * √(2 * p) * C' a) C'
      (fun a => by have := hν a; have := hC' a; positivity) hC' g5 g1 g2 (fun τ v b b' => h4 τ v _ _)
    refine ⟨ℓ, fun v => ?_, fun a => ?_, fun k => ?_, fun τ => ?_⟩
    · obtain ⟨b, hb⟩ := i1 v; exact ⟨(e v, b), hb⟩
    · have R0 : (0:ℝ) ≤ R := Nat.cast_nonneg _
      refine (i2 a).mono (fun v => by split_ifs <;> norm_num) ?_ ?_
      · have := hν a; have := hC' a; positivity
      · have h10 : 0 ≤ R * (4 * √(2 * (p:ℝ)) * √(8 * (p:ℝ))) := by positivity
        simp only [C']; push_cast; nlinarith
    · have h5 := not_not.1 fun h => e3 k (mem_filter.2 ⟨mem_univ _, h⟩)
      have h6 := i3 k
      simp only [μy] at h6
      have := (abs_sub_le _ _ _).trans (add_le_add h6 h5)
      refine this.trans (le_of_eq ?_); push_cast; ring
    · have h5 := not_lt.1 fun h => e4 τ (mem_filter.2 ⟨mem_univ _, h⟩)
      have h6 := i4 τ
      have h7 : ∑ v, av (σ' e v) (φ τ v) - ∑ v, av (σ v) (φ τ v) =
          ∑ v, sg (e v) * ((m true (φ τ) v - m false (φ τ) v) / 2) := by
        rw [← sum_sub_distrib]; exact Finset.sum_congr rfl fun v _ => by rw [my]; ring
      rw [← h7] at h5
      have := (abs_sub_le _ _ _).trans (add_le_add h6 h5)
      refine this.trans (le_of_eq ?_); push_cast; ring

end VT

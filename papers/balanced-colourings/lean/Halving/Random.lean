import Halving.General
import Halving.Count

/-!
# Averages over colourings, and the explicit bound
-/

open Finset Real

namespace Halving.General

set_option linter.unusedSectionVars false

variable {V ι : Type*} [Fintype V] [DecidableEq V] [Fintype ι] [DecidableEq ι]
variable {E : ι → Finset V} {k μ P : ℕ} {g : ℕ → ℝ} {ρ : ℝ}

/-- mean of `g` at the number of heads in `k` fair coin tosses -/
noncomputable def mean (k : ℕ) (g : ℕ → ℝ) : ℝ :=
  (∑ j ∈ range (k + 1), (k.choose j : ℝ) * g j) / 2 ^ k

lemma sum_r (hk : ∀ i, #(E i) = k) (i : ι) :
    ∑ S : Finset V, g (r E S i) = 2 ^ Fintype.card V * mean k g := by
  have h := sum_split (R := ℝ) (disjoint_compl_right (a := E i)) (C := univ)
    (by simp) (fun S => g #S) (fun _ => 1)
  rw [powerset_univ] at h
  have e : ∀ S : Finset V, r E S i = #(S ∩ E i) := fun S => by rw [r, inter_comm]
  simp_rw [e]
  simp only [mul_one] at h
  rw [h, sum_powerset_apply_card, hk i, sum_const, card_powerset, card_compl, hk i, mean]
  have hkV : k ≤ Fintype.card V := hk i ▸ card_le_univ _
  have : (2 : ℝ) ^ Fintype.card V = 2 ^ (Fintype.card V - k) * 2 ^ k := by
    rw [← pow_add, Nat.sub_add_cancel hkV]
  rw [this]
  simp only [nsmul_eq_mul, mul_one]
  push_cast
  field_simp

lemma sum_Phi (hk : ∀ i, #(E i) = k) :
    ∑ S : Finset V, Phi E k g S =
      2 ^ Fintype.card V * (2 * Fintype.card ι * mean k g) := by
  unfold Phi
  rw [sum_comm]
  have : ∀ i : ι, ∑ S : Finset V, (g (r E S i) + g (k - r E S i)) =
      2 * (2 ^ Fintype.card V * mean k g) := fun i => by
    have h : ∑ S : Finset V, g (k - r E S i) = ∑ S : Finset V, g (r E S i) :=
      Fintype.sum_bijective compl compl_bijective _ _ fun S => by rw [r_compl hk]
    rw [sum_add_distrib, h, sum_r hk]; ring
  rw [sum_congr rfl fun i _ => this i, sum_const, card_univ, nsmul_eq_mul]; ring

/-- Any colouring of small weight can be replaced by one that is nearly balanced in every set. -/
theorem exists_of_light (W : Weight P g ρ) (hk : ∀ i, #(E i) = k)
    (hμ : ∀ i j, i ≠ j → #(E i ∩ E j) ≤ μ) (S₀ : Finset V)
    (hs : μ * Phi E k g S₀ < (P + 1) * (1 - g (k - (P + 1)))) :
    ∃ S : Finset V, ∀ i, #(E i ∩ S) ≤ P ∧ #(E i \ S) ≤ P := by
  obtain ⟨S, -, hS⟩ := exists_min_image (univ : Finset (Finset V)) (Phi E k g) ⟨∅, mem_univ _⟩
  have h2 : μ * Phi E k g S < (P + 1) * (1 - g (k - (P + 1))) :=
    (mul_le_mul_of_nonneg_left (hS S₀ (mem_univ _)) (by positivity)).trans_lt hs
  refine ⟨S, fun i => ⟨red_le_of_min W hk hμ S (fun T => hS T (mem_univ _)) h2 i, ?_⟩⟩
  have := red_le_of_min W hk hμ Sᶜ (fun T => by rw [Phi_compl hk]; exact hS T (mem_univ _))
    (by rwa [Phi_compl hk]) i
  have e : E i ∩ Sᶜ = E i \ S := by ext; simp
  rwa [r, e] at this

/-- **General theorem, free version.** `m` sets of size `k`, any two meeting in at most `μ` points.
A weight whose mean is small enough gives a colouring with at most `P` points of each colour in
every set. -/
theorem exists_colouring (W : Weight P g ρ) (hk : ∀ i, #(E i) = k)
    (hμ : ∀ i j, i ≠ j → #(E i ∩ E j) ≤ μ)
    (hs : μ * (2 * Fintype.card ι * mean k g) < (P + 1) * (1 - g (k - (P + 1)))) :
    ∃ S : Finset V, ∀ i, #(E i ∩ S) ≤ P ∧ #(E i \ S) ≤ P := by
  obtain ⟨S, -, hS⟩ := exists_min_image (univ : Finset (Finset V)) (Phi E k g) ⟨∅, mem_univ _⟩
  have h1 : Phi E k g S ≤ 2 * Fintype.card ι * mean k g := by
    have h := card_nsmul_le_sum univ (Phi E k g) _ hS
    rw [sum_Phi hk, card_univ, Fintype.card_finset, nsmul_eq_mul] at h
    push_cast at h
    exact le_of_mul_le_mul_left h (by positivity)
  exact exists_of_light W hk hμ S ((mul_le_mul_of_nonneg_left h1 (by positivity)).trans_lt hs)

/-! ### Equal halves: opposite colours in each of `h` pairs -/

/-- colour one point of each pair red -/
def pairSet {h : ℕ} (e : V ≃ Fin h × Bool) (ε : Fin h → Bool) : Finset V :=
  univ.filter fun v => ε (e v).1 = (e v).2

lemma card_pairSet {h : ℕ} (e : V ≃ Fin h × Bool) (ε : Fin h → Bool) : #(pairSet e ε) = h := by
  have : #(pairSet e ε) = #(univ : Finset (Fin h)) := by
    refine card_bij' (fun v _ => (e v).1) (fun t _ => e.symm (t, ε t)) ?_ ?_ ?_ ?_
    · simp
    · simp [pairSet]
    · intro v hv
      simp only [pairSet, mem_filter, mem_univ, true_and] at hv
      simp [hv]
    · simp
  simpa using this

lemma sum_pair {h : ℕ} (e : V ≃ Fin h × Bool) {b : ℝ} (hb : 1 ≤ b) (X : Finset V) :
    ∑ ε : Fin h → Bool, b ^ #(X ∩ pairSet e ε) ≤ 2 ^ h * ((1 + b) / 2) ^ #X := by
  set c : Fin h → Bool → ℕ := fun t s => if e.symm (t, s) ∈ X then 1 else 0 with hc
  have h1 : ∀ ε : Fin h → Bool, #(X ∩ pairSet e ε) = ∑ t, c t (ε t) := by
    intro ε
    rw [hc, ← card_filter]
    refine card_bij' (fun v _ => (e v).1) (fun t _ => e.symm (t, ε t)) ?_ ?_ ?_ ?_
    · intro v hv
      simp only [pairSet, mem_inter, mem_filter, mem_univ, true_and] at hv ⊢
      rw [hv.2]; simpa using hv.1
    · intro t ht; simpa [pairSet] using ht
    · intro v hv
      simp only [pairSet, mem_inter, mem_filter, mem_univ, true_and] at hv
      simp [hv.2]
    · simp
  have h2 : #X = ∑ t, (c t true + c t false) := by
    have : #X = ∑ p : Fin h × Bool, c p.1 p.2 := by
      rw [hc, ← card_filter]
      exact card_bij' (fun v _ => e v) (fun p _ => e.symm p) (by simp) (by simp) (by simp) (by simp)
    rw [this, Fintype.sum_prod_type]
    refine sum_congr rfl fun t _ => by rw [Fintype.sum_bool]
  have h3 : ∑ ε : Fin h → Bool, b ^ #(X ∩ pairSet e ε) = ∏ t, ∑ s : Bool, b ^ c t s := by
    rw [prod_univ_sum, Fintype.piFinset_univ]
    exact sum_congr rfl fun ε _ => by rw [h1, prod_pow_eq_pow_sum]
  have h4 : (2 : ℝ) ^ h * ((1 + b) / 2) ^ #X =
      ∏ t : Fin h, (2 * ((1 + b) / 2) ^ (c t true + c t false)) := by
    rw [prod_mul_distrib, prod_pow_eq_pow_sum, ← h2, prod_const, card_univ, Fintype.card_fin]
  rw [h3, h4]
  refine prod_le_prod₀ (fun t _ => sum_nonneg fun s _ => pow_nonneg (by linarith) _) fun t _ => ?_
  rw [Fintype.sum_bool]
  simp only [hc]
  split_ifs <;> norm_num <;> nlinarith [sq_nonneg (b - 1)]

lemma exists_half_light {h : ℕ} (hV : Fintype.card V = 2 * h) (hk : ∀ i, #(E i) = k) {b : ℝ}
    (hb : 1 ≤ b) : ∃ S : Finset V, #S = h ∧
      Phi E k (fun i => b ^ i / b ^ P) S ≤ 2 * Fintype.card ι * (((1 + b) / 2) ^ k / b ^ P) := by
  have e : V ≃ Fin h × Bool := Fintype.equivOfCardEq (by simp [hV, mul_comm])
  have hb0 : 0 < b ^ P := by positivity
  have h1 : ∑ ε : Fin h → Bool, Phi E k (fun i => b ^ i / b ^ P) (pairSet e ε) ≤
      ∑ _ε : Fin h → Bool, 2 * Fintype.card ι * (((1 + b) / 2) ^ k / b ^ P) := by
    have a : ∀ i, ∑ ε : Fin h → Bool, b ^ r E (pairSet e ε) i ≤ 2 ^ h * ((1 + b) / 2) ^ k :=
      fun i => by have := sum_pair e hb (E i); rwa [hk i] at this
    have a' : ∀ i, ∑ ε : Fin h → Bool, b ^ (k - r E (pairSet e ε) i) ≤
        2 ^ h * ((1 + b) / 2) ^ k := fun i => by
      refine le_trans (le_of_eq ?_) (a i)
      refine Fintype.sum_bijective (fun ε t => !ε t) ?_ _ _ fun ε => ?_
      · exact Function.Involutive.bijective fun ε => by simp
      · rw [← r_compl hk]
        congr 2
        ext v; simp only [pairSet, mem_compl, mem_filter, mem_univ, true_and]
        cases ε (e v).1 <;> cases (e v).2 <;> simp
    unfold Phi
    rw [sum_comm, sum_const, card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin,
      nsmul_eq_mul]
    calc _ ≤ ∑ _i : ι, 2 * (2 ^ h * ((1 + b) / 2) ^ k) / b ^ P := by
          refine sum_le_sum fun i _ => ?_
          rw [sum_add_distrib, ← sum_div, ← sum_div, ← add_div]
          gcongr
          linarith [a i, a' i]
      _ = _ := by
          rw [sum_const, card_univ, nsmul_eq_mul]; push_cast; ring
  obtain ⟨ε, -, hε⟩ := exists_le_of_sum_le univ_nonempty h1
  exact ⟨pairSet e ε, card_pairSet e ε, hε⟩

lemma weight_exp {b : ℝ} (hb : 1 < b) : Weight P (fun i => b ^ i / b ^ P) (b - 1) where
  pos := by linarith
  nonneg i := by positivity
  mono := fun i j h => by
    have := pow_le_pow_right₀ hb.le h
    show b ^ i / b ^ P ≤ b ^ j / b ^ P
    gcongr
  slow i := le_of_eq (by ring)
  fast i h := by
    have h1 : 1 ≤ b ^ i / b ^ P := (one_le_div (by positivity)).2 (pow_le_pow_right₀ hb.le h)
    have : b ^ (i + 1) / b ^ P - b ^ i / b ^ P = (b - 1) * (b ^ i / b ^ P) := by ring
    rw [this]; nlinarith

/-- **General theorem, equal halves.** -/
theorem exists_half {h : ℕ} (hV : Fintype.card V = 2 * h) (hk : ∀ i, #(E i) = k)
    (hμ : ∀ i j, i ≠ j → #(E i ∩ E j) ≤ μ) {b : ℝ} (hb : 1 < b)
    (hs : μ * (2 * Fintype.card ι * (((1 + b) / 2) ^ k / b ^ P)) <
      (P + 1) * (1 - b ^ (k - (P + 1)) / b ^ P))
    (hs' : k * (2 * Fintype.card ι * (((1 + b) / 2) ^ k / b ^ P)) <
      ((h : ℝ) - k + P + 1) * (1 - b ^ (k - (P + 1)) / b ^ P)) :
    ∃ S : Finset V, #S = h ∧ ∀ i, #(E i ∩ S) ≤ P ∧ #(E i \ S) ≤ P := by
  obtain ⟨S₀, h0, hl⟩ := exists_half_light (P := P) (E := E) hV hk hb.le
  obtain ⟨S, hS, hmin⟩ := exists_min_image ((univ : Finset (Finset V)).filter (#· = h))
    (Phi E k fun i => b ^ i / b ^ P) ⟨S₀, by simp [h0]⟩
  simp only [mem_filter, mem_univ, true_and] at hS hmin
  have h1 := (hmin S₀ h0).trans hl
  have hc : #Sᶜ = h := by rw [card_compl]; omega
  have i1 := (mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg (α := ℝ) μ)).trans_lt hs
  have i2 := (mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg (α := ℝ) k)).trans_lt hs'
  refine ⟨S, hS, fun i => ⟨red_le_of_min_half (weight_exp hb) hk hμ S hc
    (fun T hT => hmin T (hT.trans hS)) i1 i2 i, ?_⟩⟩
  have := red_le_of_min_half (weight_exp hb) hk hμ Sᶜ (h := h) (by rw [compl_compl]; exact hS)
    (fun T hT => by rw [Phi_compl hk]; exact hmin T (hT.trans hc))
    (by rwa [Phi_compl hk]) (by rwa [Phi_compl hk]) i
  have e : E i ∩ Sᶜ = E i \ S := by ext; simp
  rwa [r, e] at this

/-! ### The explicit bound -/

/-- **Explicit bound.** `m` sets of `k` points among `2h` points, any two sets meeting in at most
`μ` points. If `M ≥ mμ`, `M(2h - k) ≥ mk²` and `10M ≥ 3k`, the points split into two equal halves
such that in every set the two colour counts differ by less than `√(2k log(5M/k)) + 2`. -/
theorem explicit {h : ℕ} (hV : Fintype.card V = 2 * h) (hk : ∀ i, #(E i) = k) (hk0 : 0 < k)
    (hμ : ∀ i j, i ≠ j → #(E i ∩ E j) ≤ μ) {M : ℝ} (h1 : Fintype.card ι * μ ≤ M)
    (h2 : (Fintype.card ι : ℝ) * k ^ 2 ≤ M * (2 * h - k)) (h3 : 3 * (k : ℝ) ≤ 10 * M) :
    ∃ S : Finset V, #S = h ∧ ∀ i,
      |(#(E i ∩ S) : ℝ) - #(E i \ S)| < √(2 * k * log (5 * M / k)) + 2 := by
  have hkr : (0 : ℝ) < k := by exact_mod_cast hk0
  have hM : 0 < M := by linarith
  set F := 5 * M / k with hF
  have hF1 : 3 / 2 ≤ F := by rw [hF, le_div_iff₀ hkr]; linarith
  have hF0 : 0 < F := by linarith
  have hlog : 0 < log F := log_pos (by linarith)
  set t := √(2 * k * log F) with ht
  have ht0 : 0 < t := sqrt_pos.2 (by positivity)
  have ht2 : t ^ 2 = 2 * k * log F := sq_sqrt (by positivity)
  set P := ⌈((k : ℝ) + t) / 2⌉₊ with hP
  have hP1 : ((k : ℝ) + t) / 2 ≤ P := Nat.le_ceil _
  have hP2 : (P : ℝ) < ((k : ℝ) + t) / 2 + 1 := Nat.ceil_lt_add_one (by positivity)
  suffices H : ∃ S : Finset V, #S = h ∧ ∀ i, #(E i ∩ S) ≤ P ∧ #(E i \ S) ≤ P by
    obtain ⟨S, hS, H⟩ := H
    refine ⟨S, hS, fun i => ?_⟩
    have e := card_inter_add_card_sdiff (E i) S
    rw [hk i] at e
    have e' : (#(E i ∩ S) : ℝ) + #(E i \ S) = k := by exact_mod_cast e
    have a : (#(E i ∩ S) : ℝ) ≤ P := by exact_mod_cast (H i).1
    have b : (#(E i \ S) : ℝ) ≤ P := by exact_mod_cast (H i).2
    rw [abs_lt]; constructor <;> linarith
  set l := t / k with hl
  have hl0 : 0 < l := by positivity
  have hlt : l * t = 2 * log F := by rw [hl, div_mul_eq_mul_div, ← sq, ht2]; field_simp
  have hlk : l * k = t := by rw [hl]; field_simp
  set b := exp (2 * l) with hb
  have hb1 : 1 < b := one_lt_exp_iff.2 (by positivity)
  have hX : ((1 + b) / 2) ^ k ≤ exp t * F := by
    have e : (1 + b) / 2 = exp l * cosh l := by
      rw [hb, cosh_eq, exp_neg, two_mul, exp_add]; field_simp; ring
    have e2 : exp t * F = (exp l * exp (l ^ 2 / 2)) ^ k := by
      rw [← exp_add, ← exp_natCast_mul]
      nth_rewrite 1 [← exp_log hF0]
      rw [← exp_add]; congr 1
      have : (k : ℝ) * l ^ 2 = 2 * log F := by rw [← hlt, ← hlk]; ring
      linarith [hlk]
    rw [e, e2]
    have := cosh_le_exp_half_sq l
    have := (cosh_pos l).le
    gcongr
  have hbP : exp t * F ^ 2 ≤ b ^ P := by
    rw [hb, ← exp_natCast_mul]
    nth_rewrite 1 [← exp_log hF0]
    rw [← exp_natCast_mul, ← exp_add, exp_le_exp]
    push_cast
    nlinarith [mul_le_mul_of_nonneg_left hP1 hl0.le]
  have hq : ((1 + b) / 2) ^ k / b ^ P ≤ 1 / F := by
    rw [div_le_div_iff₀ (by positivity) hF0]
    nlinarith [exp_pos t]
  by_cases hkP : P + 1 ≤ k
  · have hd : b ^ (k - (P + 1)) / b ^ P ≤ 1 / 5 := by
      have a1 : b ^ (k - (P + 1)) * F ^ 4 ≤ b ^ P := by
        rw [hb, ← exp_natCast_mul, ← exp_natCast_mul]
        nth_rewrite 1 [← exp_log hF0]
        rw [← exp_natCast_mul, ← exp_add, exp_le_exp]
        push_cast [Nat.cast_sub hkP]
        nlinarith [mul_le_mul_of_nonneg_left hP1 hl0.le]
      have a2 : (5 : ℝ) ≤ F ^ 4 := le_trans (by norm_num) (pow_le_pow_left₀ (by norm_num) hF1 4)
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]
      have : 0 < b ^ (k - (P + 1)) := by positivity
      nlinarith
    have hMF : M / F = k / 5 := by rw [hF]; field_simp
    refine exists_half hV hk hμ hb1 ?_ ?_
    · calc (μ : ℝ) * (2 * Fintype.card ι * (((1 + b) / 2) ^ k / b ^ P))
          ≤ μ * (2 * Fintype.card ι * (1 / F)) := by gcongr
        _ = 2 * ((Fintype.card ι * μ) / F) := by ring
        _ ≤ 2 * (M / F) := by gcongr
        _ = (k / 2) * (4 / 5) := by rw [hMF]; ring
        _ < (P + 1) * (4 / 5) := by gcongr; linarith
        _ ≤ _ := by gcongr; linarith
    · have hN : 0 ≤ 2 * (h : ℝ) - k := by
        by_contra hn
        have : (0 : ℝ) ≤ Fintype.card ι * k ^ 2 := by positivity
        nlinarith [mul_pos hM (neg_pos.2 (not_le.1 hn))]
      calc (k : ℝ) * (2 * Fintype.card ι * (((1 + b) / 2) ^ k / b ^ P))
          ≤ k * (2 * Fintype.card ι * (1 / F)) := by gcongr
        _ = 2 * (Fintype.card ι * k ^ 2) / (k * F) := by field_simp
        _ ≤ 2 * (M * (2 * h - k)) / (k * F) := by gcongr
        _ = 2 * (M / F) / k * (2 * h - k) := by field_simp
        _ = (h - k / 2) * (4 / 5) := by rw [hMF]; field_simp; ring
        _ < ((h : ℝ) - k + P + 1) * (4 / 5) := by gcongr ?_ * _; linarith
        _ ≤ _ := by
          refine mul_le_mul_of_nonneg_left (by linarith) (by linarith)
  · obtain ⟨S, -, hS⟩ := exists_subset_card_eq (s := (univ : Finset V)) (n := h)
      (by rw [card_univ]; omega)
    exact ⟨S, hS, fun i => ⟨(card_le_card inter_subset_left).trans (by rw [hk i]; omega),
      (card_le_card sdiff_subset).trans (by rw [hk i]; omega)⟩⟩

/-- **Regular graphs.** A `k`-regular graph on `2h` vertices in which two vertices have at most `μ`
common neighbours. -/
theorem graph {h : ℕ} (G : SimpleGraph V) [DecidableRel G.Adj] (hV : Fintype.card V = 2 * h)
    (hG : G.IsRegularOfDegree k) (hk0 : 0 < k)
    (hμ : ∀ v w, v ≠ w → #(G.neighborFinset v ∩ G.neighborFinset w) ≤ μ) {M : ℝ}
    (h1 : 2 * h * μ ≤ M) (h2 : 2 * h * (k : ℝ) ^ 2 ≤ M * (2 * h - k))
    (h3 : 3 * (k : ℝ) ≤ 10 * M) :
    ∃ S : Finset V, #S = h ∧ ∀ v,
      |(#(G.neighborFinset v ∩ S) : ℝ) - #(G.neighborFinset v \ S)| <
        √(2 * k * log (5 * M / k)) + 2 :=
  explicit (E := fun v => G.neighborFinset v) hV (fun v => hG v) hk0 hμ
    (by rw [hV]; push_cast; exact h1) (by rw [hV]; push_cast; exact h2) h3

/-- **Without the halving condition** only `M = mμ` is needed. Add spare points and halve. -/
theorem explicit_free (hk : ∀ i, #(E i) = k) (hk0 : 0 < k)
    (hμ : ∀ i j, i ≠ j → #(E i ∩ E j) ≤ μ)
    (h3 : 3 * (k : ℝ) ≤ 10 * (Fintype.card ι * μ)) :
    ∃ S : Finset V, ∀ i, |(#(E i ∩ S) : ℝ) - #(E i \ S)| <
      √(2 * k * log (5 * (Fintype.card ι * μ) / k)) + 2 := by
  have hkr : (0 : ℝ) < k := by exact_mod_cast hk0
  set m := Fintype.card ι
  have hM : (0 : ℝ) < m * μ := by linarith
  have hM1 : (1 : ℝ) ≤ m * μ := by
    have : 0 < m * μ := by exact_mod_cast hM
    exact_mod_cast this
  set c := m * k ^ 2 + k
  let V' := V ⊕ Fin (Fintype.card V + 2 * c)
  let E' : ι → Finset V' := fun i => (E i).map Function.Embedding.inl
  have hV : Fintype.card V' = 2 * (Fintype.card V + c) := by
    simp only [V', Fintype.card_sum, Fintype.card_fin]; ring
  obtain ⟨S, -, hS⟩ := explicit (E := E') (k := k) (μ := μ) (M := m * μ) hV
    (fun i => by simp [E', hk]) hk0
    (fun i j hij => by simp only [E', ← map_inter, card_map]; exact hμ i j hij) le_rfl
    (by
      have a : (m : ℝ) * k ^ 2 ≤ 2 * ((Fintype.card V + c : ℕ) : ℝ) - k := by
        simp only [c]; push_cast
        have : (0 : ℝ) ≤ m * k ^ 2 := by positivity
        have : (0 : ℝ) ≤ Fintype.card V := by positivity
        linarith
      have b : (0 : ℝ) ≤ m * k ^ 2 := by positivity
      nlinarith) h3
  refine ⟨univ.filter fun v => Sum.inl v ∈ S, fun i => ?_⟩
  have e1 : E' i ∩ S =
      (E i ∩ univ.filter fun v => Sum.inl v ∈ S).map Function.Embedding.inl := by
    ext x; simp only [E', mem_inter, mem_map, mem_filter, mem_univ, true_and]
    constructor
    · rintro ⟨⟨v, hv, rfl⟩, h⟩; exact ⟨v, ⟨hv, h⟩, rfl⟩
    · rintro ⟨v, ⟨hv, h⟩, rfl⟩; exact ⟨⟨v, hv, rfl⟩, h⟩
  have e2 : E' i \ S =
      (E i \ univ.filter fun v => Sum.inl v ∈ S).map Function.Embedding.inl := by
    ext x; simp only [E', mem_sdiff, mem_map, mem_filter, mem_univ, true_and]
    constructor
    · rintro ⟨⟨v, hv, rfl⟩, h⟩; exact ⟨v, ⟨hv, h⟩, rfl⟩
    · rintro ⟨v, ⟨hv, h⟩, rfl⟩; exact ⟨⟨v, hv, rfl⟩, h⟩
  have := hS i
  rwa [e1, e2, card_map, card_map] at this

open Configuration in
/-- **Projective planes.** Every plane of order `q` has a two-colouring of its points in which the
colour counts on each line differ by less than `√(2(q+1) log(5(q²+q+1)/(q+1))) + 2`. -/
theorem plane {Pt L : Type*} [Membership Pt L] [Fintype Pt] [DecidableEq Pt] [Fintype L]
    [DecidableEq L] [ProjectivePlane Pt L] [∀ (p : Pt) (l : L), Decidable (p ∈ l)] :
    ∃ S : Finset Pt, ∀ l : L,
      |(#((univ.filter fun p => p ∈ l) ∩ S) : ℝ) - #((univ.filter fun p => p ∈ l) \ S)| <
        √(2 * (ProjectivePlane.order Pt L + 1) * log (5 * (ProjectivePlane.order Pt L ^ 2 +
          ProjectivePlane.order Pt L + 1) / (ProjectivePlane.order Pt L + 1))) + 2 := by
  have hL : Fintype.card L = ProjectivePlane.order Pt L ^ 2 + ProjectivePlane.order Pt L + 1 := by
    exact ProjectivePlane.card_lines Pt L
  have h := explicit_free (V := Pt) (ι := L) (E := fun l => univ.filter fun p => p ∈ l)
    (k := ProjectivePlane.order Pt L + 1) (μ := 1)
    (fun l => by
      rw [← ProjectivePlane.pointCount_eq Pt l, pointCount, Nat.card_eq_fintype_card,
        Fintype.card_subtype]) (Nat.succ_pos _)
    (fun l m hlm => by
      rw [card_le_one]
      intro a ha b hb
      simp only [mem_inter, mem_filter, mem_univ, true_and] at ha hb
      exact (Nondegenerate.eq_or_eq ha.1 hb.1 ha.2 hb.2).resolve_right hlm)
    (by rw [hL]; push_cast; nlinarith [Nat.cast_nonneg (α := ℝ) (ProjectivePlane.order Pt L)])
  rw [hL] at h
  push_cast at h
  simpa only [mul_one] using h

end Halving.General

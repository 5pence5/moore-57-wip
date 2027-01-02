import MetricDimension.NibStep

/-!
# The probabilities stay close to powers of `y`
-/

open Finset

set_option linter.unusedSectionVars false

namespace Nib

variable {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]

/-- Weighted edges of size at most `k`, total weight one at each vertex, small weight at each pair. -/
structure Hyp (vs : E → Finset V) (w : E → ℝ) (k : ℕ) (κ : ℝ) : Prop where
  ne : ∀ e, (vs e).Nonempty
  card : ∀ e, #(vs e) ≤ k
  w0 : ∀ e, 0 ≤ w e
  deg : ∀ v, ∑ e with v ∈ vs e, w e = 1
  pair : ∀ u v, u ≠ v → ∑ e with u ∈ vs e ∧ v ∈ vs e, w e ≤ κ

variable {vs : E → Finset V} {w : E → ℝ} {k : ℕ} {κ : ℝ}

lemma sum_inter (H : Hyp vs w k κ) (A : Finset V) :
    ∑ e with ¬ Disjoint (vs e) A, w e * #(vs e ∩ A) = #A := by
  have h1 : ∑ e with ¬ Disjoint (vs e) A, w e * #(vs e ∩ A) = ∑ e, w e * #(vs e ∩ A) := by
    rw [sum_filter]
    refine sum_congr rfl fun e _ => ?_
    split_ifs with h
    · rw [disjoint_iff_inter_eq_empty] at h
      simp [h]
    · rfl
  have h2 : ∀ e, w e * #(vs e ∩ A) = ∑ v ∈ A, if v ∈ vs e then w e else 0 := by
    intro e
    rw [← sum_filter, sum_const, nsmul_eq_mul, mul_comm, inter_comm, filter_mem_eq_inter]
  rw [h1, sum_congr rfl fun e _ => h2 e, sum_comm]
  have h3 : ∀ v ∈ A, ∑ e, (if v ∈ vs e then w e else 0) = 1 := fun v _ => by
    rw [← sum_filter]; exact H.deg v
  rw [sum_congr rfl h3]; simp

lemma sum_extra (H : Hyp vs w k κ) (A : Finset V) (hκ : 0 ≤ κ) :
    ∑ e with ¬ Disjoint (vs e) A, w e * ((#(vs e ∩ A) : ℝ) - 1) ≤ (#A : ℝ) ^ 2 * κ := by
  have h1 : ∀ e ∈ univ.filter (fun e => ¬ Disjoint (vs e) A), w e * ((#(vs e ∩ A) : ℝ) - 1)
      ≤ ∑ x ∈ A.offDiag, if x.1 ∈ vs e ∧ x.2 ∈ vs e then w e else 0 := by
    intro e he
    have h2 : (A.offDiag.filter fun x => x.1 ∈ vs e ∧ x.2 ∈ vs e) = (vs e ∩ A).offDiag := by
      ext x; simp only [mem_filter, mem_offDiag, mem_inter]; tauto
    rw [← sum_filter, h2, sum_const, nsmul_eq_mul, mul_comm, offDiag_card]
    have h3 : 1 ≤ #(vs e ∩ A) := by
      rw [Nat.one_le_iff_ne_zero, Ne, card_eq_zero, ← disjoint_iff_inter_eq_empty]
      simpa using he
    refine mul_le_mul_of_nonneg_right ?_ (H.w0 e)
    rw [Nat.cast_sub (Nat.le_mul_self _)]
    push_cast
    have : (1 : ℝ) ≤ #(vs e ∩ A) := by exact_mod_cast h3
    nlinarith
  refine (sum_le_sum h1).trans ?_
  refine (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun e _ _ =>
    sum_nonneg fun x _ => by split_ifs <;> [exact H.w0 e; rfl]).trans ?_
  rw [sum_comm]
  calc _ ≤ ∑ x ∈ A.offDiag, κ := by
        refine sum_le_sum fun x hx => ?_
        rw [← sum_filter]
        exact H.pair _ _ (mem_offDiag.1 hx).2.2
    _ ≤ _ := by
        rw [sum_const, nsmul_eq_mul]
        refine mul_le_mul_of_nonneg_right ?_ hκ
        have : #A.offDiag ≤ #A * #A := by rw [offDiag_card]; exact Nat.sub_le _ _
        rw [sq]; exact_mod_cast this

/-- All probabilities are close to powers of `y`. -/
def Near (D : Dist vs) (y θ C : ℝ) : Prop :=
  ∀ A, |D.a A - y ^ #A| ≤ θ * C ^ #A * y ^ #A

/-- The estimate for a single edge. `Z` is at least `1 / y ^ k`. -/
lemma edge_est (D : Dist vs) {y θ C Z : ℝ} (hy : 0 < y) (hθ : 0 ≤ θ) (hC : 1 ≤ C)
    (hZ1 : 1 ≤ Z) (hN : Near D y θ C) (A S : Finset V) (hS : #S ≤ k) (hSn : S.Nonempty)
    (hZ : (y ^ (#S - 1))⁻¹ ≤ Z) (hA : ¬ Disjoint S A) :
    |(y ^ (#S - 1))⁻¹ * D.a (A ∪ S) - y ^ #A| ≤
      y ^ #A * (θ * C ^ #A * C ^ k) + ((#(S ∩ A) : ℝ) - 1) * (y ^ #A * (Z * (1 + θ * C ^ #A))) := by
  have hc : 1 ≤ #(S ∩ A) := by
    rw [Nat.one_le_iff_ne_zero, Ne, card_eq_zero, ← disjoint_iff_inter_eq_empty]; exact hA
  have hS1 : 1 ≤ #S := hSn.card_pos
  have hu := card_union_add_card_inter A S
  rw [inter_comm] at hu
  have hyA : 0 < y ^ #A := by positivity
  have hC0 : 0 < C := by linarith
  rcases hc.eq_or_lt with h1 | h2
  · rw [← h1]
    have h3 : #(A ∪ S) = #A + (#S - 1) := by omega
    have h4 := hN (A ∪ S)
    rw [h3] at h4
    have h5 : 0 < y ^ (#S - 1) := by positivity
    have h6 : (y ^ (#S - 1))⁻¹ * D.a (A ∪ S) - y ^ #A
        = (y ^ (#S - 1))⁻¹ * (D.a (A ∪ S) - y ^ (#A + (#S - 1))) := by
      rw [pow_add]; field_simp
    rw [h6, abs_mul, abs_of_pos (inv_pos.2 h5)]
    have h7 : (y ^ (#S - 1))⁻¹ * |D.a (A ∪ S) - y ^ (#A + (#S - 1))|
        ≤ (y ^ (#S - 1))⁻¹ * (θ * C ^ (#A + (#S - 1)) * y ^ (#A + (#S - 1))) :=
      mul_le_mul_of_nonneg_left h4 (by positivity)
    refine h7.trans ?_
    have h8 : (y ^ (#S - 1))⁻¹ * (θ * C ^ (#A + (#S - 1)) * y ^ (#A + (#S - 1)))
        = y ^ #A * (θ * C ^ #A * C ^ (#S - 1)) := by
      rw [pow_add, pow_add]; field_simp
    rw [h8]
    have h9 : C ^ (#S - 1) ≤ C ^ k := pow_le_pow_right₀ hC (by omega)
    have : y ^ #A * (θ * C ^ #A * C ^ (#S - 1)) ≤ y ^ #A * (θ * C ^ #A * C ^ k) := by gcongr
    simpa using this
  · have h3 : (1 : ℝ) ≤ (#(S ∩ A) : ℝ) - 1 := by
      have : (2 : ℝ) ≤ #(S ∩ A) := by exact_mod_cast h2
      linarith
    have h4 : D.a (A ∪ S) ≤ y ^ #A * (1 + θ * C ^ #A) := by
      have := (abs_le.1 (hN A)).2
      have := a_anti D (subset_union_left (s₁ := A) (s₂ := S))
      linarith
    have h5 : (y ^ (#S - 1))⁻¹ * D.a (A ∪ S) ≤ y ^ #A * (Z * (1 + θ * C ^ #A)) := by
      calc _ ≤ Z * (y ^ #A * (1 + θ * C ^ #A)) :=
            mul_le_mul hZ h4 (a_nonneg D _) (by linarith)
        _ = _ := by ring
    have h6 : 0 ≤ (y ^ (#S - 1))⁻¹ * D.a (A ∪ S) := mul_nonneg (by positivity) (a_nonneg D _)
    have h7 : y ^ #A ≤ y ^ #A * (Z * (1 + θ * C ^ #A)) := by
      refine le_mul_of_one_le_right hyA.le ?_
      have : 0 ≤ θ * C ^ #A := by positivity
      nlinarith
    have h8 : |(y ^ (#S - 1))⁻¹ * D.a (A ∪ S) - y ^ #A| ≤ y ^ #A * (Z * (1 + θ * C ^ #A)) := by
      rw [abs_le]; constructor <;> linarith
    have h9 : 0 ≤ y ^ #A * (θ * C ^ #A * C ^ k) := by positivity
    have h10 : 0 ≤ y ^ #A * (Z * (1 + θ * C ^ #A)) := hyA.le.trans h7
    nlinarith

/-- The probabilities in one step. -/
noncomputable def prob (vs : E → Finset V) (w : E → ℝ) (η y : ℝ) (e : E) : ℝ :=
  η * w e * (y ^ (#(vs e) - 1))⁻¹

lemma sum_est (H : Hyp vs w k κ) (hκ : 0 ≤ κ) (D : Dist vs) {y θ C Z : ℝ} (hy : 0 < y)
    (hy1 : y ≤ 1) (hθ : 0 ≤ θ) (hC : 1 ≤ C) (hZ1 : 1 ≤ Z) (hZ : (y ^ k)⁻¹ ≤ Z)
    (hN : Near D y θ C) (A : Finset V) :
    |∑ e with ¬ Disjoint (vs e) A, w e * ((y ^ (#(vs e) - 1))⁻¹ * D.a (A ∪ vs e))
        - #A * y ^ #A| ≤
      y ^ #A * (#A * (θ * C ^ #A * C ^ k) + (#A : ℝ) ^ 2 * κ * (Z + 1)
        + #A * (Z * (θ * C ^ #A))) := by
  set F := univ.filter (fun e => ¬ Disjoint (vs e) A) with hF
  set m : ℝ := ((#A : ℕ) : ℝ) with hm
  have hyA : 0 < y ^ #A := by positivity
  have hone : ∀ e ∈ F, (1 : ℝ) ≤ #(vs e ∩ A) := by
    intro e he
    have : 1 ≤ #(vs e ∩ A) := by
      rw [Nat.one_le_iff_ne_zero, Ne, card_eq_zero, ← disjoint_iff_inter_eq_empty]
      simpa [hF] using he
    exact_mod_cast this
  have hI := sum_inter H A
  have hX := sum_extra H A hκ
  set X := ∑ e ∈ F, w e * ((#(vs e ∩ A) : ℝ) - 1) with hXd
  have hX0 : 0 ≤ X := sum_nonneg fun e he => mul_nonneg (H.w0 e) (by linarith [hone e he])
  have hW : ∑ e ∈ F, w e = m - X := by
    have : X = m - ∑ e ∈ F, w e := by
      rw [hXd, hm, ← hI, ← sum_sub_distrib]
      exact sum_congr rfl fun e _ => by ring
    linarith
  have hW0 : 0 ≤ ∑ e ∈ F, w e := sum_nonneg fun e _ => H.w0 e
  have h1 : ∑ e ∈ F, w e * ((y ^ (#(vs e) - 1))⁻¹ * D.a (A ∪ vs e)) - m * y ^ #A
      = ∑ e ∈ F, w e * ((y ^ (#(vs e) - 1))⁻¹ * D.a (A ∪ vs e) - y ^ #A) - X * y ^ #A := by
    simp only [mul_sub, sum_sub_distrib, ← sum_mul, hW]; ring
  rw [h1]
  set P := y ^ #A * (θ * C ^ #A * C ^ k)
  set Q := y ^ #A * (Z * (1 + θ * C ^ #A))
  have hP : 0 ≤ P := by positivity
  have h2 : |∑ e ∈ F, w e * ((y ^ (#(vs e) - 1))⁻¹ * D.a (A ∪ vs e) - y ^ #A)| ≤ m * P + X * Q := by
    refine (abs_sum_le_sum_abs _ _).trans ?_
    have h3 : ∀ e ∈ F, |w e * ((y ^ (#(vs e) - 1))⁻¹ * D.a (A ∪ vs e) - y ^ #A)|
        ≤ w e * P + w e * ((#(vs e ∩ A) : ℝ) - 1) * Q := by
      intro e he
      rw [abs_mul, abs_of_nonneg (H.w0 e), mul_assoc, ← mul_add]
      refine mul_le_mul_of_nonneg_left ?_ (H.w0 e)
      refine edge_est D hy hθ hC hZ1 hN A (vs e) (H.card e) (H.ne e) (le_trans ?_ hZ)
        (by simpa [hF] using he)
      have := H.card e
      exact inv_anti₀ (by positivity) (pow_le_pow_of_le_one hy.le hy1 (by omega))
    refine (sum_le_sum h3).trans ?_
    rw [sum_add_distrib, ← sum_mul, ← sum_mul, hW]
    nlinarith
  have h4 : |∑ e ∈ F, w e * ((y ^ (#(vs e) - 1))⁻¹ * D.a (A ∪ vs e) - y ^ #A) - X * y ^ #A|
      ≤ m * P + X * Q + X * y ^ #A := by
    refine (abs_sub _ _).trans ?_
    rw [abs_of_nonneg (mul_nonneg hX0 hyA.le)]
    linarith
  refine h4.trans ?_
  have hXm : X ≤ m := by linarith
  have h5 : X * (y ^ #A * (Z * (θ * C ^ #A))) ≤ m * (y ^ #A * (Z * (θ * C ^ #A))) :=
    mul_le_mul_of_nonneg_right hXm (by positivity)
  have h6 : X * (y ^ #A * (Z + 1)) ≤ (m ^ 2 * κ) * (y ^ #A * (Z + 1)) :=
    mul_le_mul_of_nonneg_right hX (by positivity)
  simp only [P, Q]
  nlinarith

set_option maxHeartbeats 1600000 in
/-- One step keeps the probabilities near powers of `y (1 - η)`, if `C` grows by `1 + b η`. -/
lemma near_step (H : Hyp vs w k κ) (hκ : 0 ≤ κ) (D : Dist vs) {y θ C C₁ Z η : ℝ} (hy : 0 < y)
    (hy1 : y ≤ 1) (hθ : 0 < θ) (hC : 2 ≤ C) (hC1 : C ≤ C₁) (hZ1 : 1 ≤ Z) (hZ : (y ^ k)⁻¹ ≤ Z)
    (hη : 0 < η) (hηθ : η ≤ θ) (hκθ : κ * (Z + 1) ≤ θ) (hηb : (C₁ ^ k + Z + 4) * η ≤ 1)
    (hp : ∀ e, 0 ≤ prob vs w η y e) (hs : ∑ e, prob vs w η y e ≤ 1) (hN : Near D y θ C) :
    Near (D.next (prob vs w η y) hp hs) (y * (1 - η)) θ (C * (1 + (C₁ ^ k + Z + 4) * η)) := by
  intro A
  rw [next_a]
  have hS := sum_est H hκ D hy hy1 hθ.le (by linarith) hZ1 hZ hN A
  have hsum : ∑ e with ¬ Disjoint (vs e) A, prob vs w η y e * D.a (A ∪ vs e)
      = η * ∑ e with ¬ Disjoint (vs e) A, w e * ((y ^ (#(vs e) - 1))⁻¹ * D.a (A ∪ vs e)) := by
    rw [mul_sum]; exact sum_congr rfl fun e _ => by unfold prob; ring
  rw [hsum]
  set S := ∑ e with ¬ Disjoint (vs e) A, w e * ((y ^ (#(vs e) - 1))⁻¹ * D.a (A ∪ vs e))
  have hA := hN A
  set m := #A with hm
  set b := C₁ ^ k + Z + 4 with hb
  have hC0 : 0 < C := by linarith
  have hCk : C ^ k ≤ C₁ ^ k := pow_le_pow_left₀ hC0.le hC1 k
  have hCk0 : 0 < C ^ k := by positivity
  have hb4 : 4 ≤ b := by linarith
  have hη1 : η ≤ 1 / 4 := by nlinarith
  have hyA : 0 < y ^ m := by positivity
  have hmC : (m : ℝ) ≤ C ^ m := by
    have h1 : (m : ℝ) ≤ 2 ^ m := by exact_mod_cast (Nat.lt_two_pow_self).le
    exact h1.trans (pow_le_pow_left₀ (by norm_num) hC m)
  have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg _
  set c := θ * C ^ m with hc
  have hc0 : 0 < c := by positivity
  -- the power of `1 - η`
  have hlow : 1 - m * η ≤ (1 - η) ^ m := by
    have := one_add_mul_le_pow (a := -η) (by linarith) m
    rw [← sub_eq_add_neg] at this; linarith
  have hup : (1 - η) ^ m ≤ 1 - m * η + m ^ 2 * η ^ 2 := by
    clear * - hη hη1
    induction m with
    | zero => simp
    | succ n ih =>
      rw [pow_succ]
      have h1 : (0 : ℝ) ≤ n := Nat.cast_nonneg _
      have h2 : (1 - η) ^ n * (1 - η) ≤ (1 - n * η + n ^ 2 * η ^ 2) * (1 - η) :=
        mul_le_mul_of_nonneg_right ih (by linarith)
      refine h2.trans ?_
      push_cast
      have h3 : 0 ≤ (n : ℝ) ^ 2 * η ^ 3 := by positivity
      nlinarith [mul_nonneg h1 (sq_nonneg η), sq_nonneg η]
  -- the growth of the right side
  have hgrow : 1 + m * ((b - 2) * η) ≤ ((1 + b * η) * (1 - η)) ^ m := by
    have h1 : 1 + (b - 2) * η ≤ (1 + b * η) * (1 - η) := by nlinarith
    have h2 := one_add_mul_le_pow (a := (b - 2) * η) (by nlinarith) m
    refine h2.trans (pow_le_pow_left₀ (by nlinarith) h1 m)
  have hR : θ * (C * (1 + b * η)) ^ m * (y * (1 - η)) ^ m
      = y ^ m * (c * ((1 + b * η) * (1 - η)) ^ m) := by
    rw [hc, mul_pow, mul_pow, mul_pow]; ring
  have hL : D.a A - η * S - (y * (1 - η)) ^ m
      = (D.a A - y ^ m) - η * (S - m * y ^ m) + y ^ m * (1 - m * η - (1 - η) ^ m) := by
    rw [mul_pow]; ring
  rw [hR, hL]
  have h1 : |y ^ m * (1 - m * η - (1 - η) ^ m)| ≤ y ^ m * (m ^ 2 * η ^ 2) := by
    rw [abs_mul, abs_of_pos hyA]
    refine mul_le_mul_of_nonneg_left ?_ hyA.le
    rw [abs_le]; constructor <;> nlinarith [sq_nonneg (m * η)]
  have h2 : |η * (S - m * y ^ m)| ≤ η * (y ^ m * (m * (c * C ^ k) + (m : ℝ) ^ 2 * κ * (Z + 1)
        + m * (Z * c))) := by
    rw [abs_mul, abs_of_pos hη]
    exact mul_le_mul_of_nonneg_left hS hη.le
  have h3 : |D.a A - y ^ m| ≤ y ^ m * c := by rw [hc]; linarith
  have h4 : |(D.a A - y ^ m) - η * (S - m * y ^ m) + y ^ m * (1 - m * η - (1 - η) ^ m)|
      ≤ y ^ m * c + η * (y ^ m * (m * (c * C ^ k) + (m : ℝ) ^ 2 * κ * (Z + 1)
        + m * (Z * c))) + y ^ m * (m ^ 2 * η ^ 2) := by
    refine (abs_add_le _ _).trans (add_le_add ((abs_sub _ _).trans (add_le_add h3 h2)) h1)
  refine h4.trans ?_
  have h5 : y ^ m * c + η * (y ^ m * (m * (c * C ^ k) + (m : ℝ) ^ 2 * κ * (Z + 1)
        + m * (Z * c))) + y ^ m * (m ^ 2 * η ^ 2)
      = y ^ m * (c + η * (m * (c * C ^ k) + m * (m * (κ * (Z + 1))) + m * (Z * c) + m * (m * η))) := by
    ring
  rw [h5]
  refine mul_le_mul_of_nonneg_left ?_ hyA.le
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hgrow hc0.le)
  have h6 : (m : ℝ) * (κ * (Z + 1)) ≤ c := by
    rw [hc, mul_comm θ]; exact mul_le_mul hmC hκθ (by positivity) (by positivity)
  have h7 : (m : ℝ) * η ≤ c := by
    rw [hc, mul_comm θ]; exact mul_le_mul hmC hηθ hη.le (by positivity)
  have h8 : (m : ℝ) * (c * C ^ k) ≤ m * (c * C₁ ^ k) := by gcongr
  have h9 : m * (c * C ^ k) + m * (m * (κ * (Z + 1))) + m * (Z * c) + m * (m * η)
      ≤ m * (c * (b - 2)) := by
    have := mul_le_mul_of_nonneg_left h6 hm0
    have := mul_le_mul_of_nonneg_left h7 hm0
    rw [hb]; nlinarith
  nlinarith [mul_le_mul_of_nonneg_left h9 hη.le]

end Nib

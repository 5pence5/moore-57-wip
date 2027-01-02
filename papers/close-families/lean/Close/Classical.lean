import Close.Regular

/-!
# Few heavy vertices are impossible in a regular quadrangle when `T ≤ (2-ε)q³`
-/

namespace Close

open Finset

variable {V : Type*} [Fintype V] [DecidableEq V]
variable {A B : SimpleGraph V} [DecidableRel A.Adj] [DecidableRel B.Adj] {s : V → Bool} {q : ℕ}

/-- `w` gains `U w`, `t` loses exactly one point, and that point is collinear with `U w` -/
def gd (A B : SimpleGraph V) [DecidableRel A.Adj] [DecidableRel B.Adj] (q : ℕ) (U : V → V) (w t : V) : ℤ :=
  ind (f A B w ≠ 0 ∧ f A B t = 1 ∧ d2 A q w t = 1 ∧ hit A B q (U w) t)

/-- common good lines -/
def co (A B : SimpleGraph V) [DecidableRel A.Adj] [DecidableRel B.Adj] (q : ℕ) (U : V → V) (w v : V) : ℤ :=
  ∑ t, gd A B q U w t * gd A B q U v t

open Classical in
/-- lines `t`, `m` that each lose one point, the two points being collinear -/
noncomputable def kk (A B : SimpleGraph V) [DecidableRel A.Adj] [DecidableRel B.Adj] (X : V → V) (t m : V) : ℤ :=
  ind (t ≠ m ∧ f A B t = 1 ∧ f A B m = 1 ∧ Col A (X t) (X m))

variable {U X : V → V}

theorem gd_nonneg (w t : V) : 0 ≤ gd A B q U w t := ind_nonneg _
theorem gd_zo (w t : V) : gd A B q U w t = 0 ∨ gd A B q U w t = 1 := by unfold gd ind; split_ifs <;> simp
theorem of_gd {w t : V} (h : gd A B q U w t ≠ 0) :
    f A B w ≠ 0 ∧ f A B t = 1 ∧ d2 A q w t = 1 ∧ hit A B q (U w) t := by by_contra e; exact h (by simp only [gd, ind, e, ite_false])
theorem gd_le (hA : Quad A s q) (w t : V) : gd A B q U w t ≤ d2 A q w t := by
  rcases gd_zo (A := A) (B := B) (q := q) (U := U) w t with h | h
  · rw [h]; exact hA.d2_nonneg _ _
  · rw [h, (of_gd (by rw [h]; norm_num)).2.2.1]
theorem gd_le' (hA : Quad A s q) (w t : V) : gd A B q U w t ≤ ind (f A B t = 1) * d2 A q w t := by
  rcases gd_zo (A := A) (B := B) (q := q) (U := U) w t with h | h
  · rw [h]; exact mul_nonneg (ind_nonneg _) (hA.d2_nonneg _ _)
  · obtain ⟨-, h1, h2, -⟩ := of_gd (by rw [h]; norm_num : gd A B q U w t ≠ 0)
    rw [h, h1, h2]; simp [ind]
theorem co_nonneg (w v : V) : 0 ≤ co A B q U w v := sum_nonneg fun t _ => mul_nonneg (gd_nonneg _ _) (gd_nonneg _ _)

theorem kk_nonneg (t m : V) : 0 ≤ kk A B X t m := by unfold kk ind; split_ifs <;> simp
theorem kk_le_one (t m : V) : kk A B X t m ≤ 1 := by unfold kk ind; split_ifs <;> simp

namespace Quad

theorem d2_col (hA : Quad A s q) (x : V) : ∑ y, d2 A q y x = q * (q + 1) := by
  rw [← hA.d2_row x]; exact sum_congr rfl fun y _ => d2_symm _ _

/-- most pairs are good -/
theorem good_many (hA : Quad A s q) (hU : ∀ w, f A B w ≠ 0 → l B A (U w) w = 1) :
    q * (q + 1) * ∑ t, ind (f A B t = 1) ≤
      ∑ t, ∑ w, gd A B q U w t + q * (q + 1) * ∑ w, ind (f A B w = 0) + miss A B q := by
  have h1 : ∑ w, ind (f A B w ≠ 0) * ∑ t, d2 A q w t * (1 - ind (hit A B q (U w) t)) ≤ miss A B q := by
    rw [miss, sum_comm]
    have nn : ∀ p w, 0 ≤ ∑ y, d2 A q w y * (1 - ind (hit A B q p y)) := fun p w =>
      sum_nonneg fun y _ => mul_nonneg (hA.d2_nonneg _ _) (by linarith [ind_le (hit A B q p y)])
    refine sum_le_sum fun w _ => ?_
    by_cases e : f A B w = 0
    · simp only [ind, e, ne_eq, not_true, ite_false, zero_mul]
      exact sum_nonneg fun p _ => mul_nonneg (l_nonneg _ _) (nn p w)
    · have := single_le_sum (f := fun p => l B A p w * ∑ y, d2 A q w y * (1 - ind (hit A B q p y)))
        (fun p _ => mul_nonneg (l_nonneg _ _) (nn p w)) (mem_univ (U w))
      simp only [hU w e, one_mul] at this
      rw [show ind (f A B w ≠ 0) = 1 by simp [ind, e], one_mul]; exact this
  have h2 : q * (q + 1) * ∑ t, ind (f A B t = 1) = ∑ t, ∑ w, ind (f A B t = 1) * d2 A q w t := by
    rw [mul_sum]; exact sum_congr rfl fun t _ => by rw [← mul_sum, hA.d2_col]; ring
  have h3 : q * (q + 1) * ∑ w, ind (f A B w = 0) = ∑ t, ∑ w, ind (f A B w = 0) * d2 A q w t := by
    rw [mul_sum, sum_comm]; exact sum_congr rfl fun t _ => by rw [← mul_sum, hA.d2_row]; ring
  have h4 : ∑ w, ind (f A B w ≠ 0) * ∑ t, d2 A q w t * (1 - ind (hit A B q (U w) t)) =
      ∑ t, ∑ w, ind (f A B w ≠ 0) * (d2 A q w t * (1 - ind (hit A B q (U w) t))) := by
    simp only [mul_sum]; exact sum_comm
  rw [h4] at h1
  rw [h2, h3]
  refine le_trans ?_ (add_le_add_right h1 _)
  simp only [← sum_add_distrib]
  refine sum_le_sum fun t _ => sum_le_sum fun w _ => ?_
  rcases hA.d2_zo w t with h | h
  · rw [h]; simp only [mul_zero, zero_mul, add_zero]; exact gd_nonneg _ _
  · rw [h, gd]; simp only [h, ind]
    by_cases e1 : f A B t = 1 <;> by_cases e2 : f A B w = 0 <;> by_cases e3 : hit A B q (U w) t <;> simp [e1, e2, e3]

theorem co_sum : ∑ w, ∑ v, co A B q U w v = ∑ t, (∑ w, gd A B q U w t) ^ 2 := by
  simp only [co]
  rw [sum_congr rfl fun w _ => sum_comm, sum_comm]
  exact sum_congr rfl fun t _ => by simp only [← mul_sum, ← sum_mul, sq]

theorem co_le (hA : Quad A s q) {w v : V} (h : w ≠ v) : co A B q U w v ≤ q + 1 :=
  (sum_le_sum fun t _ => mul_le_mul (gd_le hA w t) (gd_le hA v t) (gd_nonneg _ _) (hA.d2_nonneg _ _)).trans (hA.both h)

theorem not_col_zero (hA : Quad A s q) {w v : V} (h : w ≠ v) (e : d2 A q w v = 0) : ¬ Col A w v := by
  rintro ⟨t, a, b⟩; rw [hA.d2_of h a b] at e; omega

/-- pairs of lines that must be left out -/
theorem left_out (hA : Quad A s q) (hU : ∀ w, f A B w ≠ 0 → l B A (U w) w = 1) (hB : Quad B s q)
    (P : V → V → ℤ) (P1 : ∀ w v, P w v ≤ 1)
    (hP : ∀ w v, P w v ≠ 0 → w = v ∨ Col A w v ∨ U w = U v) :
    ∑ w, ∑ v, P w v * co A B q U w v ≤
      (q * (q + 1) + q * (q + 1) * (q + 1)) * ∑ t, ind (f A B t = 1) + (q + 1) * ∑ x, f A B x ^ 2 := by
  have lp : ∀ w v, 0 ≤ ∑ p, l B A p w * l B A p v := fun w v => sum_nonneg fun p _ => mul_nonneg (l_nonneg _ _) (l_nonneg _ _)
  have pt : ∀ w v, P w v * co A B q U w v ≤ ind (w = v) * co A B q U w v + d2 A q w v * co A B q U w v
      + (q + 1) * ∑ p, l B A p w * l B A p v := fun w v => by
    have c0 := co_nonneg (A := A) (B := B) (q := q) (U := U) w v
    have a3 : 0 ≤ ((q : ℤ) + 1) * ∑ p, l B A p w * l B A p v := mul_nonneg (by positivity) (lp w v)
    have a2 := mul_nonneg (hA.d2_nonneg w v) c0
    have a0 := mul_le_mul_of_nonneg_right (P1 w v) c0
    by_cases e : w = v
    · simp only [ind, e, ite_true]; simp only [e] at a0 a2 a3; linarith
    simp only [ind, e, ite_false, zero_mul, zero_add]
    by_cases e1 : P w v = 0
    · rw [e1]; linarith
    rcases hA.d2_zo w v with h | h
    · by_cases e2 : co A B q U w v = 0
      · rw [e2] at a2 ⊢; linarith
      have e3 : U w = U v := by
        rcases hP w v e1 with h' | h' | h'
        · exact absurd h' e
        · exact absurd h' (hA.not_col_zero e h)
        · exact h'
      obtain ⟨t, -, ht⟩ := exists_ne_zero_of_sum_ne_zero e2
      have g1 := hU w (of_gd (left_ne_zero_of_mul ht)).1
      have g2 := hU v (of_gd (right_ne_zero_of_mul ht)).1
      have g3 := single_le_sum (f := fun p => l B A p w * l B A p v) (fun p _ => mul_nonneg (l_nonneg _ _) (l_nonneg _ _)) (mem_univ (U w))
      simp only [g1] at g3; rw [e3, g2] at g3
      have := hA.co_le (B := B) (U := U) e
      nlinarith
    · rw [h]; linarith
  refine (sum_le_sum fun w _ => sum_le_sum fun v _ => pt w v).trans ?_
  simp only [sum_add_distrib]
  have s1 : ∑ w, ∑ v, ind (w = v) * co A B q U w v ≤ q * (q + 1) * ∑ t, ind (f A B t = 1) := by
    have : ∀ w, ∑ v, ind (w = v) * co A B q U w v ≤ ∑ t, ind (f A B t = 1) * d2 A q w t := fun w => by
      simp only [ind, ite_mul, one_mul, zero_mul, sum_ite_eq, mem_univ, ite_true]
      refine sum_le_sum fun t _ => ?_
      have := gd_le' (B := B) (U := U) hA w t
      simp only [ind, ite_mul, one_mul, zero_mul] at this
      rcases gd_zo (A := A) (B := B) (q := q) (U := U) w t with h | h <;> rw [h] at this ⊢ <;> simpa using this
    refine (sum_le_sum fun w _ => this w).trans (le_of_eq ?_)
    rw [sum_comm, mul_sum]; exact sum_congr rfl fun t _ => by rw [← mul_sum, hA.d2_col]; ring
  have s2 : ∑ w, ∑ v, d2 A q w v * co A B q U w v ≤ q * (q + 1) * (q + 1) * ∑ t, ind (f A B t = 1) := by
    calc _ ≤ ∑ w, ∑ v, ∑ t, ind (f A B t = 1) * (d2 A q w t * (d2 A q w v * d2 A q t v)) := by
          refine sum_le_sum fun w _ => sum_le_sum fun v _ => ?_
          rw [co, mul_sum]; refine sum_le_sum fun t _ => ?_
          have := mul_le_mul (gd_le' (B := B) (U := U) hA w t) (gd_le (B := B) (U := U) hA v t) (gd_nonneg _ _)
            (mul_nonneg (ind_nonneg _) (hA.d2_nonneg _ _))
          have := mul_le_mul_of_nonneg_left this (hA.d2_nonneg w v)
          rw [d2_symm t v]; linarith
      _ = ∑ t, ∑ w, ∑ v, ind (f A B t = 1) * (d2 A q w t * (d2 A q w v * d2 A q t v)) := by
          rw [sum_congr rfl fun w _ => sum_comm, sum_comm]
      _ ≤ ∑ t, ∑ w, ind (f A B t = 1) * (d2 A q w t * (q + 1)) := by
          refine sum_le_sum fun t _ => sum_le_sum fun w _ => ?_
          simp only [← mul_sum]
          refine mul_le_mul_of_nonneg_left ?_ (ind_nonneg _)
          by_cases h : d2 A q w t = 0
          · rw [h]; simp
          · exact mul_le_mul_of_nonneg_left (hA.both (hA.of_d2 h).1) (hA.d2_nonneg _ _)
      _ = _ := by
          rw [mul_sum]; refine sum_congr rfl fun t _ => ?_
          rw [← mul_sum, ← sum_mul, hA.d2_col]; ring
  have s3 : ∑ w, ∑ v, ((q : ℤ) + 1) * ∑ p, l B A p w * l B A p v = (q + 1) * ∑ x, f A B x ^ 2 := by
    simp only [← mul_sum]; congr 1
    rw [sum_congr rfl fun w _ => sum_comm, sum_comm]
    exact sum_congr rfl fun p _ => by simp only [← mul_sum, ← sum_mul]; rw [hA.row_l hB]; ring
  rw [s3]; linarith

/-- two different lines with good partners and a third one have collinear lost points -/
theorem co_sq (hA : Quad A s q) (hr : Regular A) (hX : ∀ t x, f A B t = 1 → l A B x t = 1 → x = X t)
    {w v : V} (h1 : w ≠ v) (h2 : ¬ Col A w v) (h3 : U w ≠ U v) :
    co A B q U w v ^ 2 ≤ co A B q U w v + 2 +
      ∑ t, ∑ m, gd A B q U w t * gd A B q U v t * (gd A B q U w m * gd A B q U v m) * kk A B X t m := by
  classical
  set P : V → ℤ := fun t => gd A B q U w t * gd A B q U v t
  have P01 : ∀ t, P t = 0 ∨ P t = 1 := fun t => by
    rcases gd_zo (A := A) (B := B) (q := q) (U := U) w t with h | h <;>
      rcases gd_zo (A := A) (B := B) (q := q) (U := U) v t with h' | h' <;> simp [P, h, h']
  have k0 : ∀ t m, 0 ≤ kk A B X t m := fun t m => kk_nonneg t m
  have P0 : ∀ t, 0 ≤ P t := fun t => by rcases P01 t with h | h <;> simp [h]
  have c0 := co_nonneg (A := A) (B := B) (q := q) (U := U) w v
  have C0 : 0 ≤ ∑ t, ∑ m, P t * P m * kk A B X t m :=
    sum_nonneg fun t _ => sum_nonneg fun m _ => mul_nonneg (mul_nonneg (P0 _) (P0 _)) (k0 _ _)
  change _ ≤ _ + ∑ t, ∑ m, P t * P m * kk A B X t m
  have cP : co A B q U w v = ∑ t, P t := rfl
  by_cases hc : co A B q U w v ≤ 2
  · have : co A B q U w v = 0 ∨ co A B q U w v = 1 ∨ co A B q U w v = 2 := by omega
    rcases this with h | h | h <;> rw [h] at * <;> linarith
  push Not at hc
  have info : ∀ t, P t ≠ 0 → f A B t = 1 ∧ Col A t w ∧ Col A t v ∧ A.Adj (X t) t ∧ Col A (X t) (U w) ∧ Col A (X t) (U v) := fun t ht => by
    obtain ⟨-, a1, a2, x, a3, a4⟩ := of_gd (left_ne_zero_of_mul ht)
    obtain ⟨-, -, b2, y, b3, b4⟩ := of_gd (right_ne_zero_of_mul ht)
    have ex := hX t x a1 a3
    have ey := hX t y a1 b3
    subst ex
    rw [ey] at b4
    refine ⟨a1, Col.symm (hA.of_d2 (by rw [a2]; norm_num)).2, Col.symm (hA.of_d2 (by rw [b2]; norm_num)).2,
      (of_l (by rw [a3]; norm_num)).1, (hA.of_d2 (by rw [a4]; norm_num)).2, (hA.of_d2 (by rw [b4]; norm_num)).2⟩
  have third : ∀ t m, ∃ k, P k ≠ 0 ∧ t ≠ k ∧ m ≠ k := fun t m => by
    by_contra hno
    push Not at hno
    have : ∑ k, P k ≤ ∑ k, (ind (t = k) + ind (m = k)) := sum_le_sum fun k _ => by
      by_cases hk : P k = 0
      · rw [hk]; exact add_nonneg (ind_nonneg _) (ind_nonneg _)
      · have a := hno k hk
        have b : P k ≤ 1 := by rcases P01 k with h | h <;> simp [h]
        by_cases e : t = k
        · simp only [ind, e, ite_true]; split_ifs <;> linarith
        · simp only [ind, e, a e, ite_true, ite_false]; linarith
    rw [sum_add_distrib] at this
    simp only [ind, sum_ite_eq, mem_univ, ite_true] at this
    rw [cP] at hc; linarith
  have all : ∀ t m, P t * P m ≤ P t * P m * (ind (t = m) + kk A B X t m) := fun t m => by
    by_cases e0 : P t = 0
    · simp [e0]
    by_cases e1 : P m = 0
    · simp [e1]
    by_cases e : t = m
    · refine le_mul_of_one_le_right (mul_nonneg (P0 _) (P0 _)) ?_
      have := k0 t m
      simp only [ind, e, ite_true] at this ⊢; linarith
    obtain ⟨k, k1, k2, k3⟩ := third t m
    obtain ⟨a1, a2, a3, a4, a5, a6⟩ := info t e0
    obtain ⟨b1, b2, b3, b4, b5, b6⟩ := info m e1
    obtain ⟨d1, d2, d3, d4, d5, d6⟩ := info k k1
    have := hA.triple hr h2 e k2 k3 a2 a3 b2 b3 d2 d3 a4 b4 d4 h3 a5 a6 b5 b6 d5 d6
    have hk : kk A B X t m = 1 := by simp [kk, ind, e, a1, b1, this]
    rw [hk]; simp [ind, e]
  have sq' : co A B q U w v ^ 2 = ∑ t, ∑ m, P t * P m := by rw [cP, sq, sum_mul_sum]
  have h4 : ∑ t, ∑ m, P t * P m * ind (t = m) = co A B q U w v := by
    rw [cP]; refine sum_congr rfl fun t _ => ?_
    simp only [ind, mul_ite, mul_one, mul_zero, sum_ite_eq, mem_univ, ite_true]
    rcases P01 t with h | h <;> simp [h]
  rw [sq']
  refine (sum_le_sum fun t _ => sum_le_sum fun m _ => all t m).trans ?_
  simp only [mul_add, sum_add_distrib]; rw [h4]; linarith

/-- the total number of collinear pairs, seen from pairs of lines -/
theorem kk_sum (hA : Quad A s q) :
    ∑ w, ∑ v, ∑ t, ∑ m, gd A B q U w t * gd A B q U v t * (gd A B q U w m * gd A B q U v m) * kk A B X t m ≤
      (q + 1) ^ 2 * ∑ t, ∑ m, kk A B X t m := by
  have k0 : ∀ t m, 0 ≤ kk A B X t m := fun t m => kk_nonneg t m
  calc _ = ∑ t, ∑ m, (∑ w, gd A B q U w t * gd A B q U w m) ^ 2 * kk A B X t m := by
        rw [sum_congr rfl fun w _ => sum_comm, sum_comm]
        refine sum_congr rfl fun t _ => ?_
        rw [sum_congr rfl fun w _ => sum_comm, sum_comm]
        refine sum_congr rfl fun m _ => ?_
        rw [sq, sum_mul_sum, sum_mul]
        refine sum_congr rfl fun w _ => ?_
        rw [sum_mul]; exact sum_congr rfl fun v _ => by ring
    _ ≤ _ := by
        rw [mul_sum]; refine sum_le_sum fun t _ => ?_
        rw [mul_sum]; refine sum_le_sum fun m _ => ?_
        by_cases e : kk A B X t m = 0
        · simp [e]
        · have htm : t ≠ m := by
            intro h; apply e; simp [kk, ind, h]
          refine mul_le_mul_of_nonneg_right ?_ (k0 _ _)
          refine pow_le_pow_left₀ (sum_nonneg fun w _ => mul_nonneg (gd_nonneg _ _) (gd_nonneg _ _)) ?_ 2
          refine le_trans (sum_le_sum fun w _ => ?_) (hA.both htm)
          rw [d2_symm t w, d2_symm m w]
          exact mul_le_mul (gd_le hA w t) (gd_le hA w m) (gd_nonneg _ _) (hA.d2_nonneg _ _)

theorem kk_le (hA : Quad A s q) (hX : ∀ t, f A B t = 1 → l A B (X t) t = 1) :
    ∑ t, ∑ m, kk A B X t m ≤ ∑ x, f A B x ^ 2 + ∑ x, f A B x * n2 A q (f A B) x := by
  have nn : ∀ t m x y, 0 ≤ l A B x t * l A B y m * (ind (x = y) + d2 A q x y) := fun t m x y =>
    mul_nonneg (mul_nonneg (l_nonneg _ _) (l_nonneg _ _)) (add_nonneg (ind_nonneg _) (hA.d2_nonneg _ _))
  have pt : ∀ t m, kk A B X t m ≤ ∑ x, ∑ y, l A B x t * l A B y m * (ind (x = y) + d2 A q x y) := fun t m => by
    by_cases e : kk A B X t m = 0
    · rw [e]; exact sum_nonneg fun x _ => sum_nonneg fun y _ => nn t m x y
    have h : t ≠ m ∧ f A B t = 1 ∧ f A B m = 1 ∧ Col A (X t) (X m) := by
      by_contra h; exact e (by simp only [kk, ind, h, ite_false])
    obtain ⟨-, h1, h2, c, h3, h4⟩ := h
    refine le_trans ?_ (le_sum2 (nn t m) (X t) (X m))
    rw [hX t h1, hX m h2]
    have : 1 ≤ ind (X t = X m) + d2 A q (X t) (X m) := by
      by_cases e' : X t = X m
      · have := hA.d2_nonneg (X t) (X m); simp only [ind, e', ite_true] at this ⊢; linarith
      · rw [hA.d2_of e' h3 h4]; simp [ind, e']
    have h5 : kk A B X t m ≤ 1 := kk_le_one t m
    linarith
  have fs : ∀ x, ∑ t, l A B x t = f A B x := fun x => rfl
  calc _ ≤ ∑ t, ∑ m, ∑ x, ∑ y, l A B x t * l A B y m * (ind (x = y) + d2 A q x y) :=
        sum_le_sum fun t _ => sum_le_sum fun m _ => pt t m
    _ = ∑ x, ∑ y, ∑ t, ∑ m, l A B x t * l A B y m * (ind (x = y) + d2 A q x y) := by
        rw [sum_congr rfl fun t _ => sum_comm, sum_comm]
        refine sum_congr rfl fun x _ => ?_
        rw [sum_congr rfl fun t _ => sum_comm, sum_comm]
    _ = ∑ x, ∑ y, f A B x * f A B y * (ind (x = y) + d2 A q x y) := by
        refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => ?_
        rw [← fs x, ← fs y, sum_mul_sum, sum_mul]; exact sum_congr rfl fun t _ => by rw [sum_mul]
    _ = _ := by
        rw [← sum_add_distrib]; refine sum_congr rfl fun x _ => ?_
        simp only [mul_add, sum_add_distrib]
        congr 1
        · simp [ind, sq]
        · rw [n2, mul_sum]; exact sum_congr rfl fun y _ => by ring

end Quad
end Close

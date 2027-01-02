import Close.Count

/-!
# The total count: `q² Σ f ≤ S + ` small terms
-/

namespace Close

open Finset

variable {V : Type*} [Fintype V] [DecidableEq V]
variable {A B : SimpleGraph V} [DecidableRel A.Adj] [DecidableRel B.Adj] {s : V → Bool} {q : ℕ}

namespace Quad

theorem col_l (hA : Quad A s q) (hB : Quad B s q) (p : V) : ∑ x, l B A x p = f A B p := by
  rw [← f_swap hA hB, f]; exact sum_congr rfl fun x _ => l_symm _ _

theorem row_l (hA : Quad A s q) (hB : Quad B s q) (p : V) : ∑ x, l B A p x = f A B p := f_swap hA hB p

theorem t1 (hA : Quad A s q) (hB : Quad B s q) :
    ∑ x, ∑ w, ∑ y', ∑ p, x1 A B x w y' p = ∑ x, f A B x * nb B (f A B) x := by
  calc _ = ∑ y', ∑ p, ∑ w, ∑ x, x1 A B x w y' p := by
        rw [sum_congr rfl fun x _ => sum_comm, sum_comm]
        refine sum_congr rfl fun y' _ => ?_
        rw [sum_congr rfl fun x _ => sum_comm, sum_comm]
        exact sum_congr rfl fun p _ => sum_comm
    _ = _ := by
        refine sum_congr rfl fun y' _ => ?_
        rw [nb, mul_sum]
        refine sum_congr rfl fun p _ => ?_
        simp only [x1, ← sum_mul, ← mul_sum]
        rw [hA.col_l hB, hA.row_l hB]; ring

theorem t2 (hA : Quad A s q) (hB : Quad B s q) :
    ∑ x, ∑ w, ∑ y', ∑ p, x2 A B x w y' p = (q + 1) * ∑ x, f A B x ^ 2 := by
  calc _ = ∑ p, ∑ y', ∑ w, ∑ x, x2 A B x w y' p := by
        rw [sum_congr rfl fun x _ => (sum_congr rfl fun w _ => sum_comm).trans sum_comm, sum_comm]
        refine sum_congr rfl fun p _ => ?_
        rw [sum_congr rfl fun x _ => sum_comm, sum_comm]
        exact sum_congr rfl fun y' _ => sum_comm
    _ = _ := by
        rw [mul_sum]
        refine sum_congr rfl fun p _ => ?_
        have : ∀ y', ∑ w, ∑ x, x2 A B x w y' p = (q + 1) * f A B p * l B A y' p := fun y' => by
          simp only [x2, ← sum_mul, ← mul_sum]
          rw [hA.row_l hB, sum_congr rfl fun x _ => a_symm x y', hB.row]; ring
        rw [sum_congr rfl fun y' _ => this y', ← mul_sum, hA.col_l hB]; ring

theorem t3 (hA : Quad A s q) (hB : Quad B s q) :
    ∑ x, ∑ w, ∑ y', ∑ y, x3 A B q x w y' y ≤ (q + 1) * ∑ x, f A B x ^ 2 := by
  rw [mul_sum]
  refine sum_le_sum fun x _ => ?_
  have : ((q : ℤ) + 1) * f A B x ^ 2 = ∑ y', ∑ y, l B A x y' * l A B x y * (q + 1) := by
    simp only [← sum_mul, ← mul_sum]
    rw [hA.row_l hB, show ∑ i, l A B x i = f A B x from rfl]; ring
  rw [this, sum_comm]
  refine sum_le_sum fun y' _ => ?_
  rw [sum_comm]
  refine sum_le_sum fun y _ => ?_
  simp only [x3]; rw [← mul_sum]
  by_cases h : l B A x y' * l A B x y = 0
  · simp [h]
  · refine mul_le_mul_of_nonneg_left (hA.both fun e => ?_) (mul_nonneg (l_nonneg _ _) (l_nonneg _ _))
    exact (of_l (right_ne_zero_of_mul h)).2 (e ▸ (of_l (left_ne_zero_of_mul h)).1)

/-- a point not on `y` has one line that meets `y` -/
theorem proj_le (hA : Quad A s q) (p y : V) : ∑ w, (1 - a A p y) * (a A p w * d2 A q w y) ≤ 1 := by
  rcases a_zo (G := A) p y with h | h
  · rw [h]; simp only [sub_zero, one_mul]
    have := hA.cube p y
    rw [h] at this
    calc _ ≤ ∑ w, a A p w * cm A w y := sum_le_sum fun w _ => mul_le_mul_of_nonneg_left
            (by rw [d2]; nlinarith [ind_nonneg (w = y)]) (a_nonneg _ _)
      _ ≤ 1 := by rw [this]; linarith [ind_le (s p ≠ s y)]
  · rw [h]; simp

theorem t4 (hA : Quad A s q) (hB : Quad B s q) :
    ∑ x, ∑ w, ∑ y', ∑ p, ∑ y, x4 A B q x w y' p y ≤ ∑ x, f A B x * nb B (f A B) x := by
  refine sum_le_sum fun x _ => ?_
  calc _ = ∑ y', ∑ p, ∑ y, ∑ w, x4 A B q x w y' p y := by
        rw [sum_comm]; refine sum_congr rfl fun y' _ => ?_
        rw [sum_comm]; exact sum_congr rfl fun p _ => sum_comm
    _ ≤ ∑ y', ∑ p, ∑ y, l A B x y * (a B x y' * l B A y' p) := by
        refine sum_le_sum fun y' _ => sum_le_sum fun p _ => sum_le_sum fun y _ => ?_
        simp only [x4]; rw [← mul_sum]
        exact mul_le_of_le_one_right (mul_nonneg (l_nonneg _ _) (mul_nonneg (a_nonneg _ _) (l_nonneg _ _))) (hA.proj_le p y)
    _ = _ := by
        rw [nb, mul_sum]; refine sum_congr rfl fun y' _ => ?_
        simp only [← sum_mul, ← mul_sum]
        rw [hA.row_l hB, show ∑ i, l A B x i = f A B x from rfl]

theorem t5 (hA : Quad A s q) (hB : Quad B s q) :
    ∑ x, ∑ w, ∑ y', ∑ p, ∑ y, x5 A B x w y' p y ≤ (q + 1) * ∑ x, f A B x ^ 2 := by
  calc _ = ∑ y', ∑ x, ∑ p, ∑ y, ∑ w, x5 A B x w y' p y := by
        rw [sum_congr rfl fun x _ => sum_comm, sum_comm]
        refine sum_congr rfl fun y' _ => sum_congr rfl fun x _ => ?_
        rw [sum_comm]; exact sum_congr rfl fun p _ => sum_comm
    _ ≤ ∑ y', ∑ x, ∑ p, l B A y' x * l B A y' p * (q + 1) := by
        refine sum_le_sum fun y' _ => sum_le_sum fun x _ => sum_le_sum fun p _ => ?_
        simp only [x5, ← mul_sum, hA.row]
        simp only [← sum_mul, ← mul_sum]
        have h : (1 - ind (x = p)) * ∑ y, a A x y * a A y p ≤ 1 := by
          by_cases e : x = p
          · simp [ind, e]
          · rcases hA.cm_zo e with h | h <;> rw [cm] at h <;> simp [ind, e, h]
        have h2 := mul_le_mul_of_nonneg_left h (mul_nonneg (mul_nonneg (l_nonneg (A := B) (B := A) y' x) (l_nonneg (A := B) (B := A) y' p)) (by positivity : (0 : ℤ) ≤ q + 1))
        linarith
    _ = _ := by
        rw [mul_sum]; refine sum_congr rfl fun y' _ => ?_
        simp only [← sum_mul, ← mul_sum]; rw [hA.row_l hB]; ring

theorem t6 (hA : Quad A s q) (hB : Quad B s q) :
    ∑ x, ∑ w, ∑ y', ∑ p, ∑ y, x6 A B x w y' p y ≤ (q + 1) * ∑ x, f A B x := by
  calc _ = ∑ y', ∑ p, ∑ x, ∑ y, ∑ w, x6 A B x w y' p y := by
        rw [sum_congr rfl fun x _ => sum_comm, sum_comm]
        refine sum_congr rfl fun y' _ => ?_
        rw [sum_congr rfl fun x _ => sum_comm, sum_comm]
        exact sum_congr rfl fun p _ => sum_congr rfl fun x _ => sum_comm
    _ ≤ ∑ y', ∑ p, l B A y' p * (q + 1) := by
        refine sum_le_sum fun y' _ => sum_le_sum fun p _ => ?_
        rcases l_zo (A := B) (B := A) y' p with h | h
        · simp [x6, h]
        · have h3 := hA.cube y' p
          rw [a_not (of_l (by rw [h]; norm_num : l B A y' p ≠ 0)).2] at h3
          have h4 : ∑ x, ∑ y, a A y' x * a A x y * a A y p ≤ 1 := by
            calc _ = ∑ x, a A y' x * cm A x p := sum_congr rfl fun x _ => by
                  rw [cm, mul_sum]; exact sum_congr rfl fun y _ => by ring
              _ ≤ 1 := by rw [h3]; linarith [ind_le (s y' ≠ s p)]
          simp only [x6, ← mul_sum, hA.row, h, one_mul, ← sum_mul]
          nlinarith
    _ = _ := by
        rw [mul_sum]; refine sum_congr rfl fun y' _ => ?_
        rw [← sum_mul, hA.row_l hB]; ring

/-- **The count.** -/
theorem total (hA : Quad A s q) (hB : Quad B s q) :
    q ^ 2 * ∑ x, f A B x ≤ S A B q + (q + 2) * ∑ x, f A B x + 2 * ∑ x, f A B x * nb B (f A B) x
      + 3 * (q + 1) * ∑ x, f A B x ^ 2 := by
  have h := sum_le_sum fun x (_ : x ∈ (univ : Finset V)) => sum_le_sum fun w (_ : w ∈ (univ : Finset V)) => hA.point hB x w
  simp only [sum_add_distrib] at h
  rw [hA.t1 hB, hA.t2 hB, sum_congr rfl fun x _ => hA.tg_sum (B := B) x, ← sum_mul,
    sum_congr rfl fun x _ => hA.row_l hB x] at h
  have h3 := hA.t3 hB
  have h4 := hA.t4 hB
  have h5 := hA.t5 hB
  have h6 := hA.t6 hB
  rw [S]; linarith

/-- vertices that lose nothing do not contribute to `S` -/
theorem S_le (hA : Quad A s q) (hB : Quad B s q) :
    S A B q ≤ ∑ x, ind (f A B x ≠ 0) * n2 A q (f A B) x := by
  refine sum_le_sum fun x _ => ?_
  have e : n2 A q (f A B) x = ∑ w, gn A B q x w := by
    simp only [gn]; rw [sum_comm, n2]
    exact sum_congr rfl fun p _ => by rw [← mul_sum, hA.row_l hB]
  rw [e, mul_sum]
  refine sum_le_sum fun w _ => mul_le_mul_of_nonneg_right ?_ (hA.gn_nonneg x w)
  by_cases h : f A B x = 0
  · have : ∀ y, l A B x y = 0 := fun y =>
      (sum_eq_zero_iff_of_nonneg fun y _ => l_nonneg (A := A) (B := B) x y).1 h y (mem_univ y)
    rw [show tg A B q x w = 0 by simp [tg, this]]; exact ind_nonneg _
  · simpa [ind, h] using hA.tg_le (B := B) x w

end Quad

/-- `y` loses a point at distance two from `p` -/
def hit (A B : SimpleGraph V) [DecidableRel A.Adj] [DecidableRel B.Adj] (q : ℕ) (p y : V) : Prop :=
  ∃ x, l A B x y = 1 ∧ d2 A q x p = 1

instance (p y : V) : Decidable (hit A B q p y) := by unfold hit; infer_instance

/-- pairs of a gained incidence `p w` and a line `y` meeting `w` that does not lose the point nearest to `p` -/
def miss (A B : SimpleGraph V) [DecidableRel A.Adj] [DecidableRel B.Adj] (q : ℕ) : ℤ :=
  ∑ p, ∑ w, l B A p w * ∑ y, d2 A q w y * (1 - ind (hit A B q p y))

namespace Quad

theorem d2_row (hA : Quad A s q) (x : V) : ∑ y, d2 A q x y = q * (q + 1) := by
  have h := n2_eq (G := A) (q := q) (fun _ => 1) x
  have e : ∀ c : ℤ, nb A (fun _ => c) = fun _ => (q + 1) * c := fun c => by
    funext v; rw [nb, ← sum_mul, hA.row]
  simp only [e, n2, mul_one] at h; rw [h]; ring

theorem miss_le (hA : Quad A s q) (hB : Quad B s q) :
    miss A B q + S A B q ≤ (q + 1) ^ 2 * ∑ x, f A B x := by
  have hS : S A B q ≤ ∑ p, ∑ w, l B A p w * ∑ y, d2 A q w y * ∑ x, l A B x y * d2 A q x p := by
    calc S A B q ≤ ∑ x, ∑ w, (∑ y, l A B x y * d2 A q y w) * gn A B q x w := by
          refine sum_le_sum fun x _ => sum_le_sum fun w _ => mul_le_mul_of_nonneg_right ?_ (hA.gn_nonneg x w)
          exact mul_le_of_le_one_left (sum_nonneg fun y _ => mul_nonneg (l_nonneg _ _) (hA.d2_nonneg _ _))
            (by linarith [a_nonneg (G := A) x w])
      _ = ∑ x, ∑ w, ∑ p, ∑ y, l B A p w * (d2 A q w y * (l A B x y * d2 A q x p)) := by
          refine sum_congr rfl fun x _ => sum_congr rfl fun w _ => ?_
          rw [gn, mul_comm, sum_mul]; refine sum_congr rfl fun p _ => ?_
          rw [mul_sum]; exact sum_congr rfl fun y _ => by rw [d2_symm y w]; ring
      _ = ∑ p, ∑ w, ∑ y, ∑ x, l B A p w * (d2 A q w y * (l A B x y * d2 A q x p)) := by
          rw [sum_congr rfl fun x _ => sum_comm, sum_comm]
          refine sum_congr rfl fun p _ => ?_
          rw [sum_comm]; exact sum_congr rfl fun w _ => sum_comm
      _ = _ := by simp only [mul_sum]
  have pt : ∀ p y, ∑ x, l A B x y * d2 A q x p ≤ ind (hit A B q p y) + a A p y * (q + 1) := fun p y => by
    by_cases hh : hit A B q p y
    · rcases a_zo (G := A) p y with h | h
      · have h1 := hA.cube p y
        rw [h] at h1
        rw [h]; simp only [ind, hh, ite_true, zero_mul, add_zero]
        calc _ ≤ ∑ x, cm A p x * a A x y := sum_le_sum fun x _ => by
                rw [mul_comm, d2_symm]
                refine mul_le_mul ?_ (l_le _ _) (l_nonneg _ _) (cm_nonneg _ _)
                rw [d2]; nlinarith [ind_nonneg (p = x)]
          _ = ∑ w, a A p w * cm A w y := by
                simp only [cm, sum_mul, mul_sum]; rw [sum_comm]
                exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring
          _ ≤ 1 := by rw [h1]; linarith [ind_le (s p ≠ s y)]
      · rw [h, one_mul]
        calc _ ≤ ∑ x, a A y x * 1 := sum_le_sum fun x _ =>
                mul_le_mul ((l_le _ _).trans_eq (a_symm _ _)) (hA.d2_le _ _) (hA.d2_nonneg _ _) (a_nonneg _ _)
          _ ≤ _ := by simp only [mul_one, hA.row]; linarith [ind_nonneg (hit A B q p y)]
    · have : ∑ x, l A B x y * d2 A q x p = 0 := sum_eq_zero fun x _ => by
        rcases l_zo (A := A) (B := B) x y with h | h
        · simp [h]
        · rcases hA.d2_zo x p with h' | h'
          · simp [h']
          · exact absurd ⟨x, h, h'⟩ hh
      rw [this]; exact add_nonneg (ind_nonneg _) (mul_nonneg (a_nonneg _ _) (by positivity))
  have one : ∀ p w, l B A p w * ∑ y, d2 A q w y * a A p y ≤ l B A p w * 1 := fun p w => by
    rcases l_zo (A := B) (B := A) p w with h | h
    · simp [h]
    · have h1 := hA.proj_le p w
      rw [a_not (of_l (by rw [h]; norm_num : l B A p w ≠ 0)).2] at h1
      rw [h, one_mul, one_mul]
      refine le_trans (le_of_eq ?_) h1
      exact sum_congr rfl fun y _ => by rw [d2_symm]; ring
  have key : ∀ p w, l B A p w * ∑ y, d2 A q w y * (1 - ind (hit A B q p y))
      + l B A p w * ∑ y, d2 A q w y * ∑ x, l A B x y * d2 A q x p ≤ l B A p w * (q + 1) ^ 2 := fun p w => by
    have h1 : ∑ y, d2 A q w y * (1 - ind (hit A B q p y)) + ∑ y, d2 A q w y * ∑ x, l A B x y * d2 A q x p
        ≤ q * (q + 1) + (q + 1) * ∑ y, d2 A q w y * a A p y := by
      rw [← hA.d2_row w, mul_sum, ← sum_add_distrib, ← sum_add_distrib]
      refine sum_le_sum fun y _ => ?_
      have := mul_le_mul_of_nonneg_left (pt p y) (hA.d2_nonneg w y)
      linarith
    have h2 := mul_le_mul_of_nonneg_left h1 (l_nonneg (A := B) (B := A) p w)
    have h3 := mul_le_mul_of_nonneg_left (one p w) (by positivity : (0 : ℤ) ≤ q + 1)
    linarith
  have h := sum_le_sum fun p (_ : p ∈ (univ : Finset V)) => sum_le_sum fun w (_ : w ∈ (univ : Finset V)) => key p w
  simp only [sum_add_distrib, ← sum_mul] at h
  rw [sum_congr rfl fun p _ => hA.row_l hB p] at h
  rw [miss]; linarith

end Quad
end Close

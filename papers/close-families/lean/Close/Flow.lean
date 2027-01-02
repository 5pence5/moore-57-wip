import Close.Basic

/-!
# Lost neighbours force losses two steps away
-/

namespace Close

open Finset

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- the edge `x y` of `A` is not in `B` -/
def l (A B : SimpleGraph V) [DecidableRel A.Adj] [DecidableRel B.Adj] (x y : V) : ℤ := a A x y * (1 - a B x y)

/-- the number of neighbours that `x` loses in passing from `A` to `B` -/
def f (A B : SimpleGraph V) [DecidableRel A.Adj] [DecidableRel B.Adj] (x : V) : ℤ := ∑ y, l A B x y

/-- two different vertices at distance two -/
def d2 (G : SimpleGraph V) [DecidableRel G.Adj] (q : ℕ) (x y : V) : ℤ := cm G x y - ind (x = y) * (q + 1)

/-- the sum of `h` over the vertices at distance two -/
def n2 (G : SimpleGraph V) [DecidableRel G.Adj] (q : ℕ) (h : V → ℤ) (x : V) : ℤ := ∑ y, d2 G q x y * h y

variable {A B G : SimpleGraph V} [DecidableRel A.Adj] [DecidableRel B.Adj] [DecidableRel G.Adj]
  {s : V → Bool} {q : ℕ}

theorem l_zo (x y : V) : l A B x y = 0 ∨ l A B x y = 1 := by
  unfold l; rcases a_zo (G := A) x y with h | h <;> rcases a_zo (G := B) x y with h' | h' <;> simp [h, h']
theorem l_nonneg (x y : V) : 0 ≤ l A B x y := by rcases l_zo (A := A) (B := B) x y with h | h <;> simp [h]
theorem l_symm (x y : V) : l A B x y = l A B y x := by simp only [l, a_symm]
theorem l_of {x y : V} (h1 : A.Adj x y) (h2 : ¬ B.Adj x y) : l A B x y = 1 := by simp [l, a, h1, h2]
theorem of_l {x y : V} (h : l A B x y ≠ 0) : A.Adj x y ∧ ¬ B.Adj x y := by
  unfold l a at h; constructor <;> by_contra h' <;> simp [h'] at h
theorem l_le (x y : V) : l A B x y ≤ a A x y := by
  unfold l; rcases a_zo (G := A) x y with h | h <;> rcases a_zo (G := B) x y with h' | h' <;> simp [h, h']
theorem f_nonneg (x : V) : 0 ≤ f A B x := sum_nonneg fun y _ => l_nonneg _ _

theorem n2_eq (h : V → ℤ) (x : V) : n2 G q h x = nb G (nb G h) x - (q + 1) * h x := by
  rw [nb_nb, n2]
  have : ((q : ℤ) + 1) * h x = ∑ y, ind (x = y) * (q + 1) * h y := by simp [ind, ite_mul]
  rw [this, ← sum_sub_distrib]; exact sum_congr rfl fun y _ => by rw [d2]; ring

theorem d2_symm (x y : V) : d2 G q x y = d2 G q y x := by
  rw [d2, d2, cm_symm]; by_cases e : x = y
  · subst e; rfl
  · simp [ind, e, Ne.symm e]

namespace Quad

theorem f_swap (hA : Quad A s q) (hB : Quad B s q) (x : V) : f B A x = f A B x := by
  have h1 : f A B x = q + 1 - ∑ y, a A x y * a B x y := by
    rw [← hA.row x, ← sum_sub_distrib]; exact sum_congr rfl fun y _ => by rw [l]; ring
  have h2 : f B A x = q + 1 - ∑ y, a A x y * a B x y := by
    rw [← hB.row x, ← sum_sub_distrib]; exact sum_congr rfl fun y _ => by rw [l]; ring
  rw [h1, h2]

theorem f_le (hA : Quad A s q) (x : V) : f A B x ≤ q + 1 := by
  rw [← hA.row x]; exact sum_le_sum fun y _ => l_le _ _

theorem d2_zo (h : Quad G s q) (x y : V) : d2 G q x y = 0 ∨ d2 G q x y = 1 := by
  by_cases e : x = y
  · subst e; simp [d2, ind, h.cm_self]
  · simpa [d2, ind, e] using h.cm_zo e

theorem d2_nonneg (h : Quad G s q) (x y : V) : 0 ≤ d2 G q x y := by rcases h.d2_zo x y with e | e <;> simp [e]
theorem d2_le (h : Quad G s q) (x y : V) : d2 G q x y ≤ 1 := by rcases h.d2_zo x y with e | e <;> simp [e]

theorem n2_nonneg (hG : Quad G s q) {h : V → ℤ} (hh : ∀ x, 0 ≤ h x) (x : V) : 0 ≤ n2 G q h x :=
  sum_nonneg fun y _ => mul_nonneg (hG.d2_nonneg _ _) (hh _)

theorem d2_of (h : Quad G s q) {x y t : V} (hxy : x ≠ y) (h1 : G.Adj x t) (h2 : G.Adj t y) : d2 G q x y = 1 := by
  simp [d2, ind, hxy, h.cm_of hxy h1 h2]

theorem of_d2 (h : Quad G s q) {x y : V} (e : d2 G q x y ≠ 0) : x ≠ y ∧ ∃ t, G.Adj x t ∧ G.Adj t y := by
  have hxy : x ≠ y := fun e' => e (by subst e'; simp [d2, ind, h.cm_self])
  exact ⟨hxy, cm_pos (by simpa [d2, ind, hxy] using e)⟩

theorem same (h : Quad G s q) {x y t : V} (h1 : G.Adj x t) (h2 : G.Adj t y) : s x = s y := by
  rw [h.side h2, h.side h1]; simp

/-- `x ~ y`; the vertices at distance two from `y` that are not neighbours of `x` -/
theorem fan (h : Quad G s q) {x y : V} (hxy : G.Adj x y) : ∑ w, (1 - a G x w) * d2 G q y w = q ^ 2 := by
  have h1 : ∑ w, cm G y w = (q + 1) * (q + 1) := by
    have := nb_nb (G := G) (fun _ => 1) y
    have e : ∀ c : ℤ, nb G (fun _ => c) = fun _ => (q + 1) * c := fun c => by
      funext v; rw [nb, ← sum_mul, h.row]
    simp only [e, mul_one] at this; exact this.symm
  have h2 : ∑ w, a G x w * cm G y w = 2 * q + 1 := by
    have := h.cube x y
    rw [a_of hxy] at this
    rw [show ∑ w, a G x w * cm G y w = ∑ w, a G x w * cm G w y from
      sum_congr rfl fun w _ => by rw [cm_symm], this]
    simp [ind, h.bip x y hxy]
  have h3 : ∑ w, ind (y = w) * ((q : ℤ) + 1) = q + 1 := by simp [ind]
  have h4 : ∑ w, a G x w * (ind (y = w) * ((q : ℤ) + 1)) = q + 1 := by simp [ind, a_of hxy]
  have : ∑ w, (1 - a G x w) * d2 G q y w = ∑ w, cm G y w - ∑ w, a G x w * cm G y w
      - ∑ w, ind (y = w) * ((q : ℤ) + 1) + ∑ w, a G x w * (ind (y = w) * ((q : ℤ) + 1)) := by
    simp only [← sum_sub_distrib, ← sum_add_distrib]
    exact sum_congr rfl fun w _ => by rw [d2]; ring
  rw [this, h1, h2, h3, h4]; ring

/-- two different vertices have at most `q+1` vertices at distance two from both -/
theorem both (h : Quad G s q) {y y' : V} (hy : y ≠ y') : ∑ w, d2 G q y w * d2 G q y' w ≤ q + 1 := by
  have h1 : ∑ w, cm G y w * cm G y' w = 2 * q * cm G y y' + ∑ u, a G y u * ind (s u ≠ s y') := by
    have : ∑ w, cm G y w * cm G y' w = ∑ u, a G y u * ∑ w, a G u w * cm G w y' := by
      have e : ∀ w, cm G y w * cm G y' w = ∑ u, a G y u * (a G u w * cm G w y') := fun w => by
        rw [cm_symm y' w, cm, sum_mul]; exact sum_congr rfl fun u _ => by ring
      simp only [e, mul_sum]; rw [sum_comm]
    rw [this]
    simp only [h.cube, mul_add, sum_add_distrib]
    congr 1
    rw [cm, mul_sum]; exact sum_congr rfl fun u _ => by ring
  have h2 : ∑ u, a G y u * ind (s u ≠ s y') ≤ q + 1 := by
    rw [← h.row y]
    exact sum_le_sum fun u _ => mul_le_of_le_one_right (a_nonneg _ _) (by simp only [ind]; split_ifs <;> simp)
  have h3 : ∑ w, d2 G q y w * d2 G q y' w = ∑ w, cm G y w * cm G y' w - ∑ w, ind (y = w) * ((q + 1) * cm G y' w)
      - ∑ w, ind (y' = w) * ((q + 1) * cm G y w) := by
    simp only [← sum_sub_distrib]
    refine sum_congr rfl fun w _ => ?_
    have : ind (y = w) * ind (y' = w) = 0 := by
      by_cases e : y = w
      · subst e; simp [ind, Ne.symm hy]
      · simp [ind, e]
    rw [d2, d2]; linear_combination ((q : ℤ) + 1) ^ 2 * this
  have h4 : ∀ (z : V) (g : V → ℤ), ∑ w, ind (z = w) * g w = g z := fun z g => by simp [ind, ite_mul]
  rw [h3, h1, h4 y (fun w => (q + 1) * cm G y' w), h4 y' (fun w => (q + 1) * cm G y w), cm_symm y' y]
  nlinarith [cm_nonneg (G := G) y y']

theorem flow' (hA : Quad A s q) (hB : Quad B s q) (x : V) :
    f A B x * q ^ 2 ≤ f A B x + (q + 1) * f A B x ^ 2 + (q * nb B (f A B) x + n2 B q (f A B) x) := by
  have fs := f_swap hA hB
  -- the pointwise count
  have pt : ∀ w, (1 - a A x w) * ∑ y, l A B x y * d2 A q y w ≤
      l B A x w + ∑ y', a B x y' * ∑ p, l B A y' p * (a B p w - ind (y' = w)) + ∑ p, d2 B q x p * l B A p w
        + ∑ y', ∑ y, l B A x y' * l A B x y * (d2 A q y w * d2 A q y' w) := fun w => by
    have n1 := l_nonneg (A := B) (B := A) x w
    have t2 : ∀ y' p, 0 ≤ l B A y' p * (a B p w - ind (y' = w)) := fun y' p => by
      by_cases e : y' = w
      · subst e
        rcases l_zo (A := B) (B := A) y' p with h | h
        · simp [h]
        · rw [h, a_symm, a_of (of_l (by rw [h]; norm_num : l B A y' p ≠ 0)).1]; simp [ind]
      · simpa [ind, e] using mul_nonneg (l_nonneg _ _) (a_nonneg _ _)
    have t2' : ∀ y', 0 ≤ a B x y' * ∑ p, l B A y' p * (a B p w - ind (y' = w)) := fun y' =>
      mul_nonneg (a_nonneg _ _) (sum_nonneg fun p _ => t2 y' p)
    have t3 : ∀ p, 0 ≤ d2 B q x p * l B A p w := fun p => mul_nonneg (hB.d2_nonneg _ _) (l_nonneg _ _)
    have t4 : ∀ y' y, 0 ≤ l B A x y' * l A B x y * (d2 A q y w * d2 A q y' w) := fun y' y =>
      mul_nonneg (mul_nonneg (l_nonneg _ _) (l_nonneg _ _)) (mul_nonneg (hA.d2_nonneg _ _) (hA.d2_nonneg _ _))
    have n2 := sum_nonneg fun y' (_ : y' ∈ (univ : Finset V)) => t2' y'
    have n3 := sum_nonneg fun p (_ : p ∈ (univ : Finset V)) => t3 p
    have n4 := sum_nonneg fun y' (_ : y' ∈ (univ : Finset V)) => sum_nonneg fun y (_ : y ∈ (univ : Finset V)) => t4 y' y
    by_cases hz : (1 - a A x w) * ∑ y, l A B x y * d2 A q y w = 0
    · rw [hz]; positivity
    have hxw : ¬ A.Adj x w := fun h => hz (by rw [a_of h]; ring)
    obtain ⟨y, _, hy⟩ := exists_ne_zero_of_sum_ne_zero (right_ne_zero_of_mul hz)
    obtain ⟨y1, y2⟩ := of_l (left_ne_zero_of_mul hy)
    obtain ⟨hyw, p0, p1, p2⟩ := hA.of_d2 (right_ne_zero_of_mul hy)
    have hs : s x ≠ s w := by rw [hA.side p2, hA.side p1, hA.side y1]; cases s x <;> simp
    have le1 : (1 - a A x w) * ∑ y, l A B x y * d2 A q y w ≤ 1 := by
      rw [a_not hxw, sub_zero, one_mul]
      have := hA.cube x w
      rw [a_not hxw] at this
      calc _ ≤ ∑ y, a A x y * cm A y w := sum_le_sum fun y _ => by
            refine mul_le_mul (l_le _ _) ?_ (hA.d2_nonneg _ _) (a_nonneg _ _)
            rw [d2]; have : 0 ≤ ind (y = w) := by simp only [ind]; split_ifs <;> simp
            nlinarith
        _ ≤ 1 := by rw [this]; simp [ind, hs]
    by_cases b0 : B.Adj x w
    · rw [l_of b0 hxw] at *; linarith
    obtain ⟨y', p, b1, b2, b3⟩ := hB.path x w hs b0
    have hyw' : y' ≠ w := fun e => b0 (e ▸ b1)
    by_cases c2 : A.Adj y' p
    · by_cases c3 : A.Adj p w
      · have c1 : ¬ A.Adj x y' := fun c1 => by
          have := (hA.uniq x w y' p y p0 hxw c1 c2 c3 y1 p1 p2).1
          exact y2 (this ▸ b1)
        have h1 := single_le_sum (f := fun y' => ∑ y, l B A x y' * l A B x y * (d2 A q y w * d2 A q y' w))
          (fun y' _ => sum_nonneg fun y _ => t4 y' y) (mem_univ y')
        have h2 := single_le_sum (f := fun y => l B A x y' * l A B x y * (d2 A q y w * d2 A q y' w))
          (fun y _ => t4 y' y) (mem_univ y)
        simp only [l_of b1 c1, l_of y1 y2, hA.d2_of hyw p1 p2, hA.d2_of hyw' c2 c3] at h1 h2
        linarith
      · have hxp : x ≠ p := fun e => b0 (e ▸ b3)
        have h1 := single_le_sum (f := fun p => d2 B q x p * l B A p w) (fun p _ => t3 p) (mem_univ p)
        simp only [hB.d2_of hxp b1 b2, l_of b3 c3] at h1
        linarith
    · have h1 := single_le_sum (f := fun y' => a B x y' * ∑ p, l B A y' p * (a B p w - ind (y' = w)))
        (fun y' _ => t2' y') (mem_univ y')
      have h2 := single_le_sum (f := fun p => l B A y' p * (a B p w - ind (y' = w)))
        (fun p _ => t2 y' p) (mem_univ p)
      simp only [a_of b1, l_of b2 c2, a_of b3, ind, hyw', ite_false] at h1 h2
      linarith
  have tot := sum_le_sum fun w (_ : w ∈ (univ : Finset V)) => pt w
  simp only [sum_add_distrib] at tot
  have e0 : ∑ w, (1 - a A x w) * ∑ y, l A B x y * d2 A q y w = f A B x * q ^ 2 := by
    simp only [mul_sum]; rw [sum_comm, f, sum_mul]
    refine sum_congr rfl fun y _ => ?_
    rcases l_zo (A := A) (B := B) x y with h | h
    · simp [h]
    · simp only [h, one_mul]; exact hA.fan (of_l (by rw [h]; norm_num)).1
  have e1 : ∑ w, l B A x w = f A B x := fs x
  have e2 : ∑ w, ∑ y', a B x y' * ∑ p, l B A y' p * (a B p w - ind (y' = w)) = q * nb B (f A B) x := by
    rw [sum_comm, nb, mul_sum]
    refine sum_congr rfl fun y' _ => ?_
    rw [← mul_sum, sum_comm, ← fs, f, mul_sum, mul_sum, mul_sum]
    refine sum_congr rfl fun p _ => ?_
    rw [← mul_sum, sum_sub_distrib, hB.row]; simp [ind]; ring
  have e3 : ∑ w, ∑ p, d2 B q x p * l B A p w = n2 B q (f A B) x := by
    rw [sum_comm, n2]; exact sum_congr rfl fun p _ => by rw [← mul_sum, ← fs, f]
  have e4 : ∑ w, ∑ y', ∑ y, l B A x y' * l A B x y * (d2 A q y w * d2 A q y' w) ≤ (q + 1) * f A B x ^ 2 := by
    have : ((q : ℤ) + 1) * f A B x ^ 2 = ∑ y', ∑ y, l B A x y' * l A B x y * (q + 1) := by
      simp only [← sum_mul, ← mul_sum]
      rw [show ∑ i, l B A x i = f A B x from fs x, show ∑ i, l A B x i = f A B x from rfl]; ring
    rw [this, sum_comm]
    refine sum_le_sum fun y' _ => ?_
    rw [sum_comm]
    refine sum_le_sum fun y _ => ?_
    rw [← mul_sum]
    by_cases h : l B A x y' * l A B x y = 0
    · simp [h]
    · refine mul_le_mul_of_nonneg_left (hA.both fun e => ?_) (mul_nonneg (l_nonneg _ _) (l_nonneg _ _))
      exact (of_l (right_ne_zero_of_mul h)).2 (e ▸ (of_l (left_ne_zero_of_mul h)).1)
  rw [e0, e1, e2, e3] at tot
  linarith

/-- **Flow.** If `x` loses neighbours, then many neighbours are lost within two steps of it. -/
theorem flow (hA : Quad A s q) (hB : Quad B s q) (x : V) :
    f A B x * (q ^ 2 - 1 - (q + 1) * f A B x) ≤ q * nb A (f A B) x + n2 A q (f A B) x := by
  have h := flow' hB hA x
  have e : f B A = f A B := funext fun x => f_swap hA hB x
  rw [e] at h; linarith

end Quad
end Close

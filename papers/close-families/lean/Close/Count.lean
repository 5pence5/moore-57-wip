import Close.Flow

/-!
# Lost and gained incidences at distance two from each other

`S` counts pairs of a lost incidence `x y` and a gained incidence `p w` with `x`, `p` at distance two
and `y`, `w` at distance two. Almost every lost incidence sees `q²` gained ones in this way.
-/

namespace Close

open Finset

variable {V : Type*} [Fintype V] [DecidableEq V]
variable {A B : SimpleGraph V} [DecidableRel A.Adj] [DecidableRel B.Adj] {s : V → Bool} {q : ℕ}

/-- `1` if the path of `A` from `x` to `w` starts with a lost edge -/
def tg (A B : SimpleGraph V) [DecidableRel A.Adj] [DecidableRel B.Adj] (q : ℕ) (x w : V) : ℤ :=
  (1 - a A x w) * ∑ y, l A B x y * d2 A q y w

/-- gained edges at `w` whose other end is at distance two from `x` -/
def gn (A B : SimpleGraph V) [DecidableRel A.Adj] [DecidableRel B.Adj] (q : ℕ) (x w : V) : ℤ :=
  ∑ p, d2 A q x p * l B A p w

/-- the count of pairs -/
def S (A B : SimpleGraph V) [DecidableRel A.Adj] [DecidableRel B.Adj] (q : ℕ) : ℤ := ∑ x, ∑ w, tg A B q x w * gn A B q x w

namespace Quad

theorem tg_nonneg (hA : Quad A s q) (x w : V) : 0 ≤ tg A B q x w :=
  mul_nonneg (by linarith [a_le (G := A) x w]) (sum_nonneg fun y _ => mul_nonneg (l_nonneg _ _) (hA.d2_nonneg _ _))

theorem gn_nonneg (hA : Quad A s q) (x w : V) : 0 ≤ gn A B q x w :=
  sum_nonneg fun y _ => mul_nonneg (hA.d2_nonneg _ _) (l_nonneg _ _)

theorem tg_spec (hA : Quad A s q) {x w : V} (h : tg A B q x w ≠ 0) :
    ¬ A.Adj x w ∧ s x ≠ s w ∧ ∃ y p, A.Adj x y ∧ ¬ B.Adj x y ∧ y ≠ w ∧ A.Adj y p ∧ A.Adj p w := by
  have hxw : ¬ A.Adj x w := fun e => h (by rw [tg, a_of e]; ring)
  obtain ⟨y, _, hy⟩ := exists_ne_zero_of_sum_ne_zero (right_ne_zero_of_mul h)
  obtain ⟨y1, y2⟩ := of_l (left_ne_zero_of_mul hy)
  obtain ⟨hyw, p0, p1, p2⟩ := hA.of_d2 (right_ne_zero_of_mul hy)
  exact ⟨hxw, by rw [hA.side p2, hA.side p1, hA.side y1]; cases s x <;> simp, y, p0, y1, y2, hyw, p1, p2⟩

theorem tg_le (hA : Quad A s q) (x w : V) : tg A B q x w ≤ 1 := by
  by_cases h : tg A B q x w = 0
  · rw [h]; norm_num
  obtain ⟨hxw, hs, -⟩ := hA.tg_spec h
  rw [tg, a_not hxw, sub_zero, one_mul]
  have := hA.cube x w
  rw [a_not hxw] at this
  calc _ ≤ ∑ y, a A x y * cm A y w := sum_le_sum fun y _ => by
        refine mul_le_mul (l_le _ _) ?_ (hA.d2_nonneg _ _) (a_nonneg _ _)
        rw [d2]; have : 0 ≤ ind (y = w) := by simp only [ind]; split_ifs <;> simp
        nlinarith
    _ ≤ 1 := by rw [this]; simp [ind, hs]

theorem tg_sum (hA : Quad A s q) (x : V) : ∑ w, tg A B q x w = f A B x * q ^ 2 := by
  simp only [tg, mul_sum]; rw [sum_comm, f, sum_mul]
  refine sum_congr rfl fun y _ => ?_
  rcases l_zo (A := A) (B := B) x y with h | h
  · simp [h]
  · simp only [h, one_mul]; exact hA.fan (of_l (by rw [h]; norm_num)).1

end Quad

theorem le_sum2 {F : V → V → ℤ} (h : ∀ i j, 0 ≤ F i j) (i j : V) : F i j ≤ ∑ i, ∑ j, F i j :=
  (single_le_sum (f := fun j => F i j) (fun j _ => h i j) (mem_univ j)).trans
    (single_le_sum (f := fun i => ∑ j, F i j) (fun i _ => sum_nonneg fun j _ => h i j) (mem_univ i))

theorem le_sum3 {F : V → V → V → ℤ} (h : ∀ i j k, 0 ≤ F i j k) (i j k : V) : F i j k ≤ ∑ i, ∑ j, ∑ k, F i j k :=
  (le_sum2 (h i) j k).trans
    (single_le_sum (f := fun i => ∑ j, ∑ k, F i j k) (fun i _ => sum_nonneg fun j _ => sum_nonneg fun k _ => h i j k) (mem_univ i))

section
variable (A B : SimpleGraph V) [DecidableRel A.Adj] [DecidableRel B.Adj] (q : ℕ)
/-- first and last edge gained -/
def x1 (x w y' p : V) : ℤ := l B A x y' * a B y' p * l B A p w
/-- second and last edge gained -/
def x2 (x w y' p : V) : ℤ := a B x y' * l B A y' p * l B A p w
/-- first edge gained, the rest old -/
def x3 (x w y' y : V) : ℤ := l B A x y' * l A B x y * (d2 A q y w * d2 A q y' w)
/-- second edge gained, last old, `p` not on `y` -/
def x4 (x w y' p y : V) : ℤ := l A B x y * (a B x y' * l B A y' p) * ((1 - a A p y) * (a A p w * d2 A q w y))
/-- first and second edge gained, last old, `p` on `y` -/
def x5 (x w y' p y : V) : ℤ := l B A y' x * l B A y' p * (1 - ind (x = p)) * (a A x y * a A y p) * a A p w
/-- first edge old, second gained, last old, `p` on `y` -/
def x6 (x w y' p y : V) : ℤ := l B A y' p * (a A y' x * a A x y * a A y p) * a A p w
end

theorem ind_le (P : Prop) [Decidable P] : ind P ≤ 1 := by simp only [ind]; split_ifs <;> simp
theorem ind_nonneg (P : Prop) [Decidable P] : 0 ≤ ind P := by simp only [ind]; split_ifs <;> simp

namespace Quad

/-- the pointwise count -/
theorem point (hA : Quad A s q) (hB : Quad B s q) (x w : V) :
    tg A B q x w ≤ tg A B q x w * gn A B q x w + l B A x w + ∑ y', ∑ p, x1 A B x w y' p + ∑ y', ∑ p, x2 A B x w y' p
      + ∑ y', ∑ y, x3 A B q x w y' y + ∑ y', ∑ p, ∑ y, x4 A B q x w y' p y + ∑ y', ∑ p, ∑ y, x5 A B x w y' p y
      + ∑ y', ∑ p, ∑ y, x6 A B x w y' p y := by
  have la : ∀ u v, 0 ≤ l A B u v := l_nonneg
  have lb : ∀ u v, 0 ≤ l B A u v := l_nonneg
  have aa : ∀ u v, 0 ≤ a A u v := a_nonneg
  have ab : ∀ u v, 0 ≤ a B u v := a_nonneg
  have dd := hA.d2_nonneg
  have aa' : ∀ u v, 0 ≤ 1 - a A u v := fun u v => by linarith [a_le (G := A) u v]
  have ii : ∀ u v : V, 0 ≤ 1 - ind (u = v) := fun u v => by linarith [ind_le (u = v)]
  have p1 : ∀ y' p, 0 ≤ x1 A B x w y' p := fun y' p => mul_nonneg (mul_nonneg (lb _ _) (ab _ _)) (lb _ _)
  have p2 : ∀ y' p, 0 ≤ x2 A B x w y' p := fun y' p => mul_nonneg (mul_nonneg (ab _ _) (lb _ _)) (lb _ _)
  have p3 : ∀ y' y, 0 ≤ x3 A B q x w y' y := fun y' p => mul_nonneg (mul_nonneg (lb _ _) (la _ _)) (mul_nonneg (dd _ _) (dd _ _))
  have p4 : ∀ y' p y, 0 ≤ x4 A B q x w y' p y := fun y' p y =>
    mul_nonneg (mul_nonneg (la _ _) (mul_nonneg (ab _ _) (lb _ _))) (mul_nonneg (aa' _ _) (mul_nonneg (aa _ _) (dd _ _)))
  have p5 : ∀ y' p y, 0 ≤ x5 A B x w y' p y := fun y' p y =>
    mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (lb _ _) (lb _ _)) (ii _ _)) (mul_nonneg (aa _ _) (aa _ _))) (aa _ _)
  have p6 : ∀ y' p y, 0 ≤ x6 A B x w y' p y := fun y' p y =>
    mul_nonneg (mul_nonneg (lb _ _) (mul_nonneg (mul_nonneg (aa _ _) (aa _ _)) (aa _ _))) (aa _ _)
  have s1 := sum_nonneg fun i (_ : i ∈ (univ : Finset V)) => sum_nonneg fun j (_ : j ∈ (univ : Finset V)) => p1 i j
  have s2 := sum_nonneg fun i (_ : i ∈ (univ : Finset V)) => sum_nonneg fun j (_ : j ∈ (univ : Finset V)) => p2 i j
  have s3 := sum_nonneg fun i (_ : i ∈ (univ : Finset V)) => sum_nonneg fun j (_ : j ∈ (univ : Finset V)) => p3 i j
  have s4 := sum_nonneg fun i (_ : i ∈ (univ : Finset V)) => sum_nonneg fun j (_ : j ∈ (univ : Finset V)) =>
    sum_nonneg fun k (_ : k ∈ (univ : Finset V)) => p4 i j k
  have s5 := sum_nonneg fun i (_ : i ∈ (univ : Finset V)) => sum_nonneg fun j (_ : j ∈ (univ : Finset V)) =>
    sum_nonneg fun k (_ : k ∈ (univ : Finset V)) => p5 i j k
  have s6 := sum_nonneg fun i (_ : i ∈ (univ : Finset V)) => sum_nonneg fun j (_ : j ∈ (univ : Finset V)) =>
    sum_nonneg fun k (_ : k ∈ (univ : Finset V)) => p6 i j k
  have s7 := mul_nonneg (hA.tg_nonneg (B := B) x w) (hA.gn_nonneg (B := B) x w)
  have s8 := lb x w
  by_cases hz : tg A B q x w = 0
  · rw [hz] at s7 ⊢; linarith
  have t1 := hA.tg_le (B := B) x w
  obtain ⟨hxw, hs, y, p0, y1, y2, hyw, e1, e2⟩ := hA.tg_spec hz
  by_cases b0 : B.Adj x w
  · have := l_of b0 hxw; linarith
  obtain ⟨y', p, b1, b2, b3⟩ := hB.path x w hs b0
  have hxp : x ≠ p := fun e => b0 (e ▸ b3)
  have hyw' : y' ≠ w := fun e => b0 (e ▸ b1)
  by_cases c3 : A.Adj p w
  · by_cases c2 : A.Adj y' p
    · have c1 : ¬ A.Adj x y' := fun c1 => y2 ((hA.uniq x w y' p y p0 hxw c1 c2 c3 y1 e1 e2).1 ▸ b1)
      have := le_sum2 p3 y' y
      simp only [x3, l_of b1 c1, l_of y1 y2, hA.d2_of hyw e1 e2, hA.d2_of hyw' c2 c3] at this s3 ⊢
      linarith
    · by_cases c4 : A.Adj p y
      · by_cases c1 : A.Adj x y'
        · have := le_sum3 p6 y' p y
          simp only [x6, l_of b2 c2, a_of c1.symm, a_of y1, a_of c4.symm, a_of c3] at this s6 ⊢
          linarith
        · have := le_sum3 p5 y' p y
          simp only [x5, l_of b2 c2, l_of b1.symm (fun h => c1 h.symm), a_of y1, a_of c4.symm, a_of c3, ind, hxp, ite_false] at this s5 ⊢
          linarith
      · have := le_sum3 p4 y' p y
        simp only [x4, l_of b2 c2, l_of y1 y2, a_of b1, a_not c4, a_of c3, hA.d2_of hyw.symm e2.symm e1.symm] at this s4 ⊢
        linarith
  · by_cases c1 : A.Adj x y'
    · by_cases c2 : A.Adj y' p
      · have h1 : 1 ≤ gn A B q x w := by
          have := single_le_sum (f := fun p => d2 A q x p * l B A p w) (fun p _ => mul_nonneg (dd _ _) (lb _ _)) (mem_univ p)
          simp only [hA.d2_of hxp c1 c2, l_of b3 c3] at this
          exact this
        have h2 : tg A B q x w ≤ tg A B q x w * gn A B q x w := le_mul_of_one_le_right (hA.tg_nonneg x w) h1
        linarith
      · have := le_sum2 p2 y' p
        simp only [x2, l_of b2 c2, a_of b1, l_of b3 c3] at this s2 ⊢
        linarith
    · have := le_sum2 p1 y' p
      simp only [x1, l_of b1 c1, a_of b2, l_of b3 c3] at this s1 ⊢
      linarith

end Quad
end Close

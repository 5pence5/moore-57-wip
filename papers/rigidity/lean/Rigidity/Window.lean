import Rigidity.Heavy

/-!
# Almost every vertex loses exactly one neighbour

In this case about half of the vertices `v` have their gained neighbour adjacent to their lost
neighbour (`half`). Two such vertices are almost never adjacent (`clash`, `few`), and the eigenvalue
`-8` forbids that (`lower`).
-/

namespace Rigidity

open Finset

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- `v y` is lost -/
def l (A B : SimpleGraph V) [DecidableRel A.Adj] [DecidableRel B.Adj] (v y : V) : ℤ := a A v y * (1 - a B v y)

variable {A B : SimpleGraph V} [DecidableRel A.Adj] [DecidableRel B.Adj] {k : ℕ}

theorem l_zo (v y : V) : l A B v y = 0 ∨ l A B v y = 1 := by
  unfold l; rcases a_zo (G := A) v y with h | h <;> rcases a_zo (G := B) v y with h' | h' <;> simp [h, h']

theorem l_nonneg (v y : V) : 0 ≤ l A B v y := by rcases l_zo (A := A) (B := B) v y with h | h <;> simp [h]

theorem l_symm (v y : V) : l A B v y = l A B y v := by simp only [l, a_symm]

theorem l_of {v y : V} (h1 : A.Adj v y) (h2 : ¬ B.Adj v y) : l A B v y = 1 := by simp [l, a, h1, h2]

theorem of_l {v y : V} (h : 0 < l A B v y) : A.Adj v y ∧ ¬ B.Adj v y := by
  unfold l a at h; constructor <;> by_contra h' <;> simp [h'] at h

/-- pairs of a lost and a gained neighbour of `v` that are adjacent in `A` -/
def p (A B : SimpleGraph V) [DecidableRel A.Adj] [DecidableRel B.Adj] (v : V) : ℤ :=
  ∑ w, l B A v w * ∑ y, l A B v y * a A y w

theorem p_le (hA : Moore A k) (hB : Moore B k) (v : V) : p A B v ≤ f A B v := by
  rw [← f_swap hA hB, p, f]
  refine sum_le_sum fun w _ => ?_
  by_cases e : v = w
  · subst e; simp [l]
  · refine mul_le_of_le_one_right (l_nonneg (A := B) (B := A) v w) ?_
    calc ∑ y, l A B v y * a A y w ≤ ∑ y, a A v y * a A y w := sum_le_sum fun y _ =>
          mul_le_mul_of_nonneg_right (mul_le_of_le_one_right (a_nonneg _ _) (by linarith [a_nonneg (G := B) v y])) (a_nonneg _ _)
      _ ≤ 1 := by rw [hA.sq, if_neg e]; linarith [a_nonneg (G := A) v w]

/-- At least half of the losses are of this kind. -/
theorem half (hA : Moore A k) (hB : Moore B k) : ∑ v, f A B v ≤ 2 * ∑ v, p A B v := by
  have hf : ∑ v, f A B v = ∑ v : V, (k : ℤ) - ∑ v, ∑ w, a A v w * a B v w := by
    rw [← sum_sub_distrib]; exact sum_congr rfl fun v _ => by rw [f_eq hA, c]
  have t1 : ∀ (X Y : SimpleGraph V) [DecidableRel X.Adj] [DecidableRel Y.Adj], Moore X k → Moore Y k →
      ∑ v, ∑ w, a Y v w * ∑ y, a X v y * a X y w = ∑ v : V, (k : ℤ) - ∑ v, ∑ w, a Y v w * a X v w := by
    intro X Y _ _ hX hY
    rw [← sum_sub_distrib]
    refine sum_congr rfl fun v _ => ?_
    rw [← hY.row v, ← sum_sub_distrib]
    refine sum_congr rfl fun w _ => ?_
    rw [hX.sq]; by_cases e : v = w
    · subst e; simp
    · simp [e]; ring
  have ab : ∑ v, ∑ w, ∑ y, a B v w * (a A v y * a A y w) = ∑ v, f A B v := by
    rw [hf, ← show ∑ v, ∑ w, a B v w * a A v w = ∑ v, ∑ w, a A v w * a B v w from
      sum_congr rfl fun v _ => sum_congr rfl fun w _ => mul_comm _ _, ← t1 A B hA hB]
    simp only [mul_sum]
  have bb : ∑ v, ∑ w, ∑ y, a B v w * (a B v y * a A y w) = ∑ v, f A B v := by
    rw [hf, ← t1 B A hB hA]
    simp only [mul_sum]
    rw [sum_congr rfl fun v _ => sum_comm, sum_comm, sum_congr rfl fun v _ => sum_comm]
    exact sum_congr rfl fun v _ => sum_congr rfl fun w _ => sum_congr rfl fun y _ => by
      rw [a_symm (G := B) y v]; ring
  have aa : ∀ v w y, a A v w * (a A v y * a A y w) = 0 := fun v w y => by
    by_cases h1 : A.Adj v y
    · by_cases h2 : A.Adj y w
      · rw [a_not (hA.tri v y w h1 h2), zero_mul]
      · rw [a_not h2]; ring
    · rw [a_not h1]; ring
  have ba : ∑ v, ∑ w, ∑ y, a A v w * (a B v y * a A y w) = ∑ v, f A B v := by
    rw [← ab]
    refine sum_congr rfl fun v _ => ?_
    rw [sum_comm]
    exact sum_congr rfl fun w _ => sum_congr rfl fun y _ => by rw [a_symm y w]; ring
  have pt : ∀ v w y, 0 ≤ a B v w * (a B v y * a A y w) - a B v w * (a A v y * a A y w)
      - a A v w * (a B v y * a A y w) + l B A v w * (l A B v y * a A y w) + l B A v y * (l A B v w * a A y w) := fun v w y => by
    have h := aa v w y
    simp only [l]
    rcases a_zo (G := A) v w with h1 | h1 <;> rcases a_zo (G := A) v y with h2 | h2 <;>
      rcases a_zo (G := A) y w with h3 | h3 <;> rcases a_zo (G := B) v w with h4 | h4 <;>
      rcases a_zo (G := B) v y with h5 | h5 <;> simp [h1, h2, h3, h4, h5] at h ⊢
  have q1 : ∑ v, ∑ w, ∑ y, l B A v w * (l A B v y * a A y w) = ∑ v, p A B v := by simp only [p, mul_sum]
  have q2 : ∑ v, ∑ w, ∑ y, l B A v y * (l A B v w * a A y w) = ∑ v, p A B v := by
    rw [← q1]
    refine sum_congr rfl fun v _ => ?_
    rw [sum_comm]
    exact sum_congr rfl fun w _ => sum_congr rfl fun y _ => by rw [a_symm y w]
  have := sum_nonneg fun v (_ : v ∈ (univ : Finset V)) => sum_nonneg fun w (_ : w ∈ (univ : Finset V)) =>
    sum_nonneg fun y (_ : y ∈ (univ : Finset V)) => pt v w y
  simp only [sum_add_distrib, sum_sub_distrib] at this
  rw [bb, ab, ba, q1, q2] at this
  linarith

/-- the vertices that lose one neighbour `y` and gain one neighbour `w`, with `y ~ w` in `A` -/
def Sl (A B : SimpleGraph V) [DecidableRel A.Adj] [DecidableRel B.Adj] : Finset V :=
  univ.filter fun v => f A B v = 1 ∧ 1 ≤ p A B v

theorem sl_card (hA : Moore A k) (hB : Moore B k) :
    ∑ v, p A B v ≤ (Sl A B).card + ∑ v, f A B v - (univ.filter fun v => f A B v = 1).card := by
  have h1 : ((Sl A B).card : ℤ) = ∑ v, ind (f A B v = 1 ∧ 1 ≤ p A B v) := by simp [Sl, ind]
  have h2 : ((univ.filter fun v => f A B v = 1).card : ℤ) = ∑ v, ind (f A B v = 1) := by simp [ind]
  rw [h1, h2, ← sum_add_distrib, ← sum_sub_distrib]
  refine sum_le_sum fun v _ => ?_
  have := p_le hA hB v
  by_cases e : f A B v = 1 <;> by_cases e' : 1 ≤ p A B v <;> simp [ind, e, e'] <;> omega

theorem sl_spec (hA : Moore A k) (hB : Moore B k) {v : V} (h : v ∈ Sl A B) :
    ∃ y w, A.Adj v y ∧ ¬ B.Adj v y ∧ B.Adj v w ∧ ¬ A.Adj v w ∧ A.Adj y w ∧
      ∀ w', B.Adj v w' → ¬ A.Adj v w' → w' = w := by
  obtain ⟨h1, h2⟩ := (mem_filter.1 h).2
  obtain ⟨w, _, hw⟩ := exists_lt_of_sum_lt (s := univ) (f := fun _ : V => (0 : ℤ)) (by simpa [p] using (by linarith : 0 < p A B v))
  have w1 : 0 < l B A v w := by
    rcases l_zo (A := B) (B := A) v w with h | h
    · simp [h] at hw
    · rw [h]; norm_num
  have w2 : l B A v w = 1 := by rcases l_zo (A := B) (B := A) v w with h | h <;> omega
  rw [w2, one_mul] at hw
  obtain ⟨y, _, hy⟩ := exists_lt_of_sum_lt (s := univ) (f := fun _ : V => (0 : ℤ)) (by simpa using hw)
  have y1 : 0 < l A B v y := by
    rcases l_zo (A := A) (B := B) v y with h | h
    · simp [h] at hy
    · rw [h]; norm_num
  have y2 : A.Adj y w := by by_contra h; simp [a_not h] at hy
  refine ⟨y, w, (of_l y1).1, (of_l y1).2, (of_l w1).1, (of_l w1).2, y2, fun w' h3 h4 => ?_⟩
  by_contra hne
  have h5 : ∑ t ∈ ({w', w} : Finset V), l B A v t ≤ ∑ t, l B A v t :=
    sum_le_sum_of_subset_of_nonneg (subset_univ _) fun t _ _ => l_nonneg _ _
  have h6 : ∑ t, l B A v t = f A B v := by rw [← f_swap hA hB]; rfl
  rw [sum_pair hne, h6, h1, w2, l_of h3 h4] at h5
  omega

/-- what must happen if `v ~ x` are both in `Sl` -/
def e (A B : SimpleGraph V) [DecidableRel A.Adj] [DecidableRel B.Adj] (v x : V) : ℤ :=
  ∑ y, l A B v y * (ind (x = y) + l B A y x + ∑ u, l B A y u * (a A x u + l B A x u))

theorem e_nonneg (v x : V) : 0 ≤ e A B v x :=
  sum_nonneg fun y _ => mul_nonneg (l_nonneg _ _) (add_nonneg (add_nonneg (by simp only [ind]; split_ifs <;> simp) (l_nonneg _ _))
    (sum_nonneg fun u _ => mul_nonneg (l_nonneg _ _) (add_nonneg (a_nonneg _ _) (l_nonneg _ _))))

theorem e_ge {v x y : V} (h : l A B v y = 1) :
    ind (x = y) + l B A y x + ∑ u, l B A y u * (a A x u + l B A x u) ≤ e A B v x := by
  have := single_le_sum (f := fun y => l A B v y * (ind (x = y) + l B A y x + ∑ u, l B A y u * (a A x u + l B A x u)))
    (fun y _ => mul_nonneg (l_nonneg _ _) (add_nonneg (add_nonneg (by simp only [ind]; split_ifs <;> simp) (l_nonneg _ _))
    (sum_nonneg fun u _ => mul_nonneg (l_nonneg _ _) (add_nonneg (a_nonneg _ _) (l_nonneg _ _))))) (mem_univ y)
  rw [h, one_mul] at this; exact this

/-- If nothing exceptional happens, the gained neighbour of `x` is adjacent to the lost one of `v`. -/
theorem carry (hA : Moore A k) (hB : Moore B k) {v x y w' : V} (hvx : A.Adj v x) (h1 : A.Adj v y)
    (h2 : ¬ B.Adj v y) (hu : ∀ t, B.Adj x t → ¬ A.Adj x t → t = w') (he : e A B v x ≤ 0) : A.Adj y w' := by
  have h3 := (e_ge (x := x) (l_of h1 h2)).trans he
  have n1 : 0 ≤ ind (x = y) := by simp only [ind]; split_ifs <;> simp
  have n2 := l_nonneg (A := B) (B := A) y x
  have n3 : ∀ u, 0 ≤ l B A y u * (a A x u + l B A x u) := fun u =>
    mul_nonneg (l_nonneg _ _) (add_nonneg (a_nonneg _ _) (l_nonneg _ _))
  have n4 := sum_nonneg fun u (_ : u ∈ (univ : Finset V)) => n3 u
  have hxy : x ≠ y := fun e => by simp only [ind, e, if_true] at h3; rw [e] at n2 n4; linarith
  have nA : ¬ A.Adj x y := hA.tri x v y hvx.symm h1
  have nB : ¬ B.Adj x y := fun h => by
    have := l_of (A := B) (B := A) h.symm (fun h' => nA h'.symm); linarith
  obtain ⟨u, hu1, hu2⟩ := hB.diam x y hxy nB
  have hu3 : A.Adj u y := by
    by_contra h
    have h4 := l_of (A := B) (B := A) hu2.symm (fun h' => h h'.symm)
    have h5 := single_le_sum (f := fun u => l B A y u * (a A x u + l B A x u)) (fun u _ => n3 u) (mem_univ u)
    have h6 : 1 ≤ a A x u + l B A x u := by
      by_cases h7 : A.Adj x u
      · rw [a_of h7]; linarith [l_nonneg (A := B) (B := A) x u]
      · rw [l_of hu1 h7]; linarith [a_nonneg (G := A) x u]
    simp only [h4, one_mul] at h5
    linarith
  have hu4 : ¬ A.Adj x u := fun h => by
    rcases hA.quad x y u v h hu3 hvx.symm h1 with h | h
    · exact hxy h
    · exact h2 (h ▸ hu2)
  rw [← hu u hu1 hu4]; exact hu3.symm

/-- Two adjacent vertices of `Sl` are exceptional for each other. -/
theorem clash (hA : Moore A k) (hB : Moore B k) {v x : V} (hv : v ∈ Sl A B) (hx : x ∈ Sl A B)
    (hvx : A.Adj v x) : 1 ≤ e A B v x + e A B x v := by
  by_contra hh
  have e1 := e_nonneg (A := A) (B := B) v x
  have e2 := e_nonneg (A := A) (B := B) x v
  obtain ⟨y, w, h1, h2, h3, h4, h5, h6⟩ := sl_spec hA hB hv
  obtain ⟨y', w', h1', h2', h3', h4', h5', h6'⟩ := sl_spec hA hB hx
  have c1 := carry hA hB hvx h1 h2 h6' (by omega)
  have c2 := carry hA hB hvx.symm h1' h2' h6 (by omega)
  have hyy : y ≠ y' := fun e => hA.tri v x y hvx (e ▸ h1') h1
  rcases hA.quad y y' w w' h5 c2.symm c1 h5'.symm with h | h
  · exact hyy h
  · subst h
    by_cases hb : B.Adj v x
    · exact hB.tri v x w hb h3' h3
    · have h7 := (e_ge (x := x) (l_of hvx hb)).trans (by omega : e A B v x ≤ 0)
      have n2 := l_nonneg (A := B) (B := A) x x
      have n4 := sum_nonneg fun u (_ : u ∈ (univ : Finset V)) =>
        mul_nonneg (l_nonneg (A := B) (B := A) x u) (add_nonneg (a_nonneg (G := A) x u) (l_nonneg (A := B) (B := A) x u))
      simp only [ind, if_true] at h7; linarith

theorem l_row (hA : Moore A k) (hB : Moore B k) (v : V) : ∑ w, l B A v w = f A B v := by
  rw [← f_swap hA hB]; rfl

/-- The exceptional pairs are few. -/
theorem few (hA : Moore A k) (hB : Moore B k) :
    ∑ v, ∑ x, a A v x * e A B v x ≤ ∑ v, (f A B v ^ 3 + 2 * f A B v ^ 2 + f A B v) := by
  have h1 : ∀ v, ∑ x, a A v x * e A B v x ≤ ∑ y, l A B v y * (1 + 2 * f A B y + ∑ u, l B A y u * f A B u) := fun v => by
    have h0 : ∑ x, a A v x * e A B v x = ∑ y, ∑ x, a A v x * (l A B v y *
        (ind (x = y) + l B A y x + ∑ u, l B A y u * (a A x u + l B A x u))) := by
      rw [sum_comm]; exact sum_congr rfl fun x _ => by rw [e, mul_sum]
    rw [h0]
    refine sum_le_sum fun y _ => ?_
    rcases l_zo (A := A) (B := B) v y with h | h
    · simp [h]
    simp only [h, one_mul]
    have hy := of_l (by rw [h]; norm_num : 0 < l A B v y)
    have s1 : ∑ x, a A v x * ind (x = y) ≤ 1 := by simp [ind, a_le]
    have s2 : ∑ x, a A v x * l B A y x ≤ f A B y := by
      rw [← l_row hA hB]
      exact sum_le_sum fun x _ => mul_le_of_le_one_left (l_nonneg _ _) (a_le _ _)
    have s3 : ∀ u, ∑ x, a A v x * (l B A y u * (a A x u + l B A x u)) ≤ l B A y u * (1 + f A B u) := fun u => by
      have : ∑ x, a A v x * (l B A y u * (a A x u + l B A x u)) =
          l B A y u * (∑ x, a A v x * a A x u + ∑ x, a A v x * l B A x u) := by
        rw [← sum_add_distrib, mul_sum]; exact sum_congr rfl fun x _ => by ring
      rw [this]
      by_cases huv : v = u
      · have : l B A y u = 0 := by
          rw [← huv]; simp [l, a_of hy.1.symm]
        simp [this]
      · refine mul_le_mul_of_nonneg_left (add_le_add ?_ ?_) (l_nonneg _ _)
        · rw [hA.sq, if_neg huv]; linarith [a_nonneg (G := A) v u]
        · rw [← l_row hA hB]
          exact sum_le_sum fun x _ => by rw [l_symm x u]; exact mul_le_of_le_one_left (l_nonneg _ _) (a_le _ _)
    have s4 : ∑ x, a A v x * ∑ u, l B A y u * (a A x u + l B A x u) ≤ ∑ u, l B A y u * (1 + f A B u) := by
      simp only [mul_sum]; rw [sum_comm]; exact sum_le_sum fun u _ => by simpa only [mul_sum] using s3 u
    have s5 : ∑ u, l B A y u * (1 + f A B u) = f A B y + ∑ u, l B A y u * f A B u := by
      rw [← l_row hA hB, ← sum_add_distrib]; exact sum_congr rfl fun u _ => by ring
    have s6 : ∑ x, a A v x * (ind (x = y) + l B A y x + ∑ u, l B A y u * (a A x u + l B A x u)) =
        ∑ x, a A v x * ind (x = y) + ∑ x, a A v x * l B A y x
          + ∑ x, a A v x * ∑ u, l B A y u * (a A x u + l B A x u) := by
      rw [← sum_add_distrib, ← sum_add_distrib]; exact sum_congr rfl fun x _ => by ring
    rw [s5] at s4
    have : ∑ x, a A v x * (ind (x = y) + l B A y x + ∑ u, l B A y u * (a A x u + l B A x u)) ≤
        1 + 2 * f A B y + ∑ u, l B A y u * f A B u := by rw [s6]; linarith
    exact this
  refine (sum_le_sum fun v _ => h1 v).trans ?_
  rw [sum_comm]
  have h2 : ∀ y, ∑ v, l A B v y * (1 + 2 * f A B y + ∑ u, l B A y u * f A B u) =
      f A B y * (1 + 2 * f A B y) + ∑ u, l B A y u * (f A B y * f A B u) := fun y => by
    have : ∑ v, l A B v y = f A B y := by
      rw [f]; exact sum_congr rfl fun v _ => by rw [l_symm]; rfl
    rw [← sum_mul, this, mul_add, mul_sum]
    congr 1; exact sum_congr rfl fun u _ => by ring
  simp only [h2]
  have h3 : ∑ y, ∑ u, l B A y u * (f A B y * f A B u) ≤ ∑ y, f A B y ^ 3 := by
    have h4 : ∑ y, ∑ u, l B A y u * f A B y ^ 2 = ∑ y, f A B y ^ 3 := sum_congr rfl fun y _ => by
      rw [← sum_mul, l_row hA hB]; ring
    have h5 : ∑ y, ∑ u, l B A y u * f A B u ^ 2 = ∑ y, f A B y ^ 3 := by
      rw [sum_comm, ← h4]
      exact sum_congr rfl fun y _ => sum_congr rfl fun u _ => by rw [l_symm]
    have h6 : ∑ y, ∑ u, 2 * (l B A y u * (f A B y * f A B u)) ≤
        ∑ y, ∑ u, (l B A y u * f A B y ^ 2 + l B A y u * f A B u ^ 2) :=
      sum_le_sum fun y _ => sum_le_sum fun u _ => by
        nlinarith [mul_nonneg (l_nonneg (A := B) (B := A) y u) (sq_nonneg (f A B y - f A B u))]
    simp only [sum_add_distrib, ← mul_sum] at h6
    rw [h4, h5] at h6; linarith
  rw [sum_add_distrib]
  have h7 : ∑ v, (f A B v ^ 3 + 2 * f A B v ^ 2 + f A B v) = ∑ v, f A B v ^ 3 + ∑ v, f A B v * (1 + 2 * f A B v) := by
    rw [← sum_add_distrib]; exact sum_congr rfl fun v _ => by ring
  rw [h7]; linarith

end Rigidity

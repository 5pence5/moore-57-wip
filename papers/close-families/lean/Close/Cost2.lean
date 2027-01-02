import Close.Pairs
import Close.Count2

/-!
# What replaces the lines of a point that loses them

`Y` is a set of neighbours of `x`, `H` marks vertices that lose many neighbours.
-/

namespace Close

open Finset

variable {V : Type*} [Fintype V] [DecidableEq V]
variable {A B : SimpleGraph V} [DecidableRel A.Adj] [DecidableRel B.Adj] {s : V → Bool} {q : ℕ}

/-- a kept neighbour of `y` that is not `x` and is not marked -/
def en (A B : SimpleGraph V) [DecidableRel A.Adj] [DecidableRel B.Adj] (H : V → ℤ) (x y p : V) : ℤ :=
  a B y p * a A y p * (1 - ind (x = p)) * (1 - H p)

/-- gained neighbours of `t` that are unmarked and at distance two from `x` -/
def gt (A B : SimpleGraph V) [DecidableRel A.Adj] [DecidableRel B.Adj] (q : ℕ) (H : V → ℤ) (x t : V) : ℤ :=
  ∑ p, d2 A q x p * (1 - H p) * l B A p t

variable {H : V → ℤ}

theorem en_zo (H01 : ∀ v, H v = 0 ∨ H v = 1) (x y p : V) : en A B H x y p = 0 ∨ en A B H x y p = 1 := by
  unfold en ind
  rcases a_zo (G := A) y p with h | h <;> rcases a_zo (G := B) y p with h' | h' <;> rcases H01 p with h'' | h'' <;>
    by_cases e : x = p <;> simp [h, h', h'', e]

theorem en_nonneg (H01 : ∀ v, H v = 0 ∨ H v = 1) (x y p : V) : 0 ≤ en A B H x y p := by
  rcases en_zo (A := A) (B := B) H01 x y p with h | h <;> simp [h]

theorem of_en {x y p : V} (h : en A B H x y p ≠ 0) : B.Adj y p ∧ A.Adj y p ∧ x ≠ p := by
  unfold en at h
  have h1 := left_ne_zero_of_mul (left_ne_zero_of_mul h)
  refine ⟨of_a (left_ne_zero_of_mul h1), of_a (right_ne_zero_of_mul h1), fun e => ?_⟩
  exact right_ne_zero_of_mul (left_ne_zero_of_mul h) (by simp [ind, e])

/-- the marked neighbours of `y` other than `x` -/
def hv (A : SimpleGraph V) [DecidableRel A.Adj] (H : V → ℤ) (x y : V) : ℤ := ∑ p, a A y p * (1 - ind (x = p)) * H p

namespace Quad

theorem low (hA : Quad A s q) (hB : Quad B s q) (H01 : ∀ v, H v = 0 ∨ H v = 1) {x y y' : V} (hy : A.Adj x y) (hy' : A.Adj x y')
    (h : un B y y' = 1) :
    q - 1 - (f A B y + hv A H x y) - (f A B y' + hv A H x y') ≤
      ∑ p, ∑ t, ∑ u, en A B H x y p * (a B p t * a B t u) * en A B H x y' u := by
  have hs : s y = s y' := hA.same hy.symm hy'
  have h' : un B y' y = 1 := by rw [un_symm]; exact h
  set e1 : V → V → ℤ := en A B H x
  have le1 : ∀ y p, 0 ≤ a B y p - e1 y p := fun y p => by
    rcases en_zo (A := A) (B := B) H01 x y p with h | h
    · simp only [e1, h]; linarith [a_nonneg (G := B) y p]
    · simp only [e1, h]; rw [a_of (of_en (by rw [h]; norm_num : en A B H x y p ≠ 0)).1]; norm_num
  have b1 : ∀ y, ∑ p, (a B y p - e1 y p) ≤ f A B y + 1 + hv A H x y := fun y => by
    have : ∑ p, (l B A y p + ind (x = p) + a A y p * (1 - ind (x = p)) * H p) = f A B y + 1 + hv A H x y := by
      rw [sum_add_distrib, sum_add_distrib, show ∑ p, l B A y p = f B A y from rfl, f_swap hA hB]; simp [ind, hv]
    rw [← this]; refine sum_le_sum fun p _ => ?_
    simp only [e1]; unfold en l ind
    rcases a_zo (G := A) y p with h | h <;> rcases a_zo (G := B) y p with h' | h' <;> rcases H01 p with h'' | h'' <;>
      by_cases e : x = p <;> simp [h, h', h'', e]
  have s1 := hB.three_sum h hs (g := a B y) fun p e => a_not e
  have s2 := hB.three_sum h hs (g := fun p => a B y p - e1 y p) fun p e => by simp [e1, en, a_not e]
  have s3 := hB.three_sum h' hs.symm (g := fun p => a B y' p - e1 y' p) fun p e => by simp [e1, en, a_not e]
  rw [flip3] at s3
  have pt : ∀ p t u, a B y p * (a B p t * a B t u) * a B y' u - (a B y p - e1 y p) * (a B p t * a B t u) * a B y' u
      - (a B y' u - e1 y' u) * (a B u t * a B t p) * a B y p ≤ e1 y p * (a B p t * a B t u) * e1 y' u := fun p t u => by
    have r : 0 ≤ a B p t * a B t u := mul_nonneg (a_nonneg _ _) (a_nonneg _ _)
    rw [a_symm u t, a_symm t p]
    have : 0 ≤ (a B p t * a B t u) * ((a B y p - e1 y p) * (a B y' u - e1 y' u)) :=
      mul_nonneg r (mul_nonneg (le1 _ _) (le1 _ _))
    nlinarith
  have tot := sum_le_sum fun p (_ : p ∈ (univ : Finset V)) => sum_le_sum fun t (_ : t ∈ (univ : Finset V)) =>
    sum_le_sum fun u (_ : u ∈ (univ : Finset V)) => pt p t u
  simp only [sum_sub_distrib] at tot s2 s3
  have k1 := b1 y
  have k2 := b1 y'
  simp only [sum_sub_distrib] at k1 k2
  rw [s1, s2, s3, hB.row] at tot
  rw [hB.row] at k1 k2 tot
  linarith

theorem en_sum (hA : Quad A s q) (H01 : ∀ v, H v = 0 ∨ H v = 1) {x : V} {Y : Finset V} (hY : ∀ y ∈ Y, A.Adj x y) (p : V) :
    ∑ y ∈ Y, en A B H x y p ≤ d2 A q x p * (1 - H p) := by
  simp only [en]; rw [← sum_mul]
  exact mul_le_mul_of_nonneg_right (hA.ends_le hY p) (by rcases H01 p with h | h <;> simp [h])

theorem per_line (hA : Quad A s q) (hB : Quad B s q) (H01 : ∀ v, H v = 0 ∨ H v = 1) {x : V} {Y : Finset V}
    (hY : ∀ y ∈ Y, A.Adj x y) (t : V) :
    ∑ y ∈ Y, ∑ y' ∈ Y, ∑ p, ∑ u, un B y y' * (en A B H x y p * (a B p t * a B t u) * en A B H x y' u) ≤
      (f A B t + 1) * gt A B q H x t := by
  have H1 : ∀ v, 0 ≤ 1 - H v := fun v => by rcases H01 v with h | h <;> simp [h]
  have en0 := en_nonneg (A := A) (B := B) H01
  have g0 : 0 ≤ gt A B q H x t := sum_nonneg fun p _ => mul_nonneg (mul_nonneg (hA.d2_nonneg _ _) (H1 _)) (l_nonneg _ _)
  have gf : gt A B q H x t ≤ f A B t := by
    rw [← hA.col_l hB]; refine sum_le_sum fun p _ => mul_le_of_le_one_left (l_nonneg _ _) ?_
    have := hA.d2_le x p; have := hA.d2_nonneg x p
    rcases H01 p with h | h <;> simp [h] <;> linarith
  have join : ∀ y y' p, en A B H x y p ≠ 0 → B.Adj y' p → un B y y' ≠ 0 → False := fun y y' p h1 h2 h3 => by
    have h4 : un B y y' = 1 := (hB.un_zo y y').resolve_left h3
    have hyy : y ≠ y' := fun e => by simp [un, ind, e] at h4
    have hc : cm B y y' = 0 := by simpa [un, ind, hyy] using h4
    rw [hB.cm_of hyy (of_en h1).1 h2.symm] at hc; omega
  -- summing over the two lines
  have pull : ∀ c : V → V → ℤ, (∀ p u, 0 ≤ c p u) →
      ∑ y ∈ Y, ∑ y' ∈ Y, ∑ p, ∑ u, c p u * (en A B H x y p * en A B H x y' u) ≤
        ∑ p, ∑ u, c p u * ((d2 A q x p * (1 - H p)) * (d2 A q x u * (1 - H u))) := fun c hc => by
    have : ∑ y ∈ Y, ∑ y' ∈ Y, ∑ p, ∑ u, c p u * (en A B H x y p * en A B H x y' u) =
        ∑ p, ∑ u, c p u * ((∑ y ∈ Y, en A B H x y p) * ∑ y' ∈ Y, en A B H x y' u) := by
      rw [sum_congr rfl fun y _ => sum_comm, sum_comm]
      refine sum_congr rfl fun p _ => ?_
      rw [sum_congr rfl fun y _ => sum_comm, sum_comm]
      refine sum_congr rfl fun u _ => ?_
      rw [sum_mul_sum, mul_sum]; exact sum_congr rfl fun y _ => by rw [mul_sum]
    rw [this]
    refine sum_le_sum fun p _ => sum_le_sum fun u _ => mul_le_mul_of_nonneg_left ?_ (hc p u)
    exact mul_le_mul (hA.en_sum H01 hY p) (hA.en_sum H01 hY u) (sum_nonneg fun y _ => en0 _ _ _)
      (mul_nonneg (hA.d2_nonneg _ _) (H1 _))
  by_cases hx : A.Adj x t
  · have e1 : ∀ y ∈ Y, ∀ y' ∈ Y, ∀ p u, un B y y' * (en A B H x y p * (a B p t * a B t u) * en A B H x y' u) ≤
        (l B A p t * l B A u t) * (en A B H x y p * en A B H x y' u) := fun y hy y' hy' p u => by
      by_cases h : un B y y' * (en A B H x y p * (a B p t * a B t u) * en A B H x y' u) = 0
      · rw [h]; exact mul_nonneg (mul_nonneg (l_nonneg _ _) (l_nonneg _ _)) (mul_nonneg (en0 _ _ _) (en0 _ _ _))
      have h1 := left_ne_zero_of_mul h
      have h2 := right_ne_zero_of_mul h
      have h3 := right_ne_zero_of_mul h2
      have h4 := left_ne_zero_of_mul (left_ne_zero_of_mul h2)
      have h5 := right_ne_zero_of_mul (left_ne_zero_of_mul h2)
      have b1 := of_a (left_ne_zero_of_mul h5)
      have b2 := of_a (right_ne_zero_of_mul h5)
      have n1 : ¬ A.Adj p t := fun e => by
        rcases hA.quad x p y t (hY y hy) (of_en h4).2.1 hx e.symm with h' | h'
        · exact (of_en h4).2.2 h'
        · subst h'; exact join y' y u h3 b2 (by rw [un_symm]; exact h1)
      have n2 : ¬ A.Adj u t := fun e => by
        rcases hA.quad x u y' t (hY y' hy') (of_en h3).2.1 hx e.symm with h' | h'
        · exact (of_en h3).2.2 h'
        · subst h'; exact join y y' p h4 b1.symm h1
      rw [l_of b1 n1, l_of b2.symm n2, a_of b1, a_of b2, (hB.un_zo y y').resolve_left h1]; linarith
    refine (sum_le_sum fun y hy => sum_le_sum fun y' hy' => sum_le_sum fun p _ => sum_le_sum fun u _ => e1 y hy y' hy' p u).trans ?_
    refine (pull (fun p u => l B A p t * l B A u t) fun p u => mul_nonneg (l_nonneg _ _) (l_nonneg _ _)).trans ?_
    have : ∑ p, ∑ u, l B A p t * l B A u t * (d2 A q x p * (1 - H p) * (d2 A q x u * (1 - H u))) = gt A B q H x t * gt A B q H x t := by
      rw [gt, sum_mul_sum]; exact sum_congr rfl fun p _ => sum_congr rfl fun u _ => by ring
    rw [this]; exact mul_le_mul_of_nonneg_right (by linarith) g0
  · have e1 : ∀ y y' p u, un B y y' * (en A B H x y p * (a B p t * a B t u) * en A B H x y' u) ≤
        ((1 - ind (p = u)) * (a B p t * a B u t)) * (en A B H x y p * en A B H x y' u) := fun y y' p u => by
      have r : 0 ≤ en A B H x y p * (a B p t * a B t u) * en A B H x y' u :=
        mul_nonneg (mul_nonneg (en0 _ _ _) (mul_nonneg (a_nonneg _ _) (a_nonneg _ _))) (en0 _ _ _)
      by_cases e : p = u
      · subst e
        by_cases h : un B y y' * (en A B H x y p * (a B p t * a B t p) * en A B H x y' p) = 0
        · rw [h]; simp [ind]
        · have h2 := right_ne_zero_of_mul h
          exact (join y y' p (left_ne_zero_of_mul (left_ne_zero_of_mul h2)) (of_en (right_ne_zero_of_mul h2)).1 (left_ne_zero_of_mul h)).elim
      · have : un B y y' ≤ 1 := by rcases hB.un_zo y y' with h | h <;> simp [h]
        refine (mul_le_of_le_one_left r this).trans (le_of_eq ?_)
        rw [a_symm t u]; simp only [ind, e, ite_false]; ring
    refine (sum_le_sum fun y _ => sum_le_sum fun y' _ => sum_le_sum fun p _ => sum_le_sum fun u _ => e1 y y' p u).trans ?_
    refine (pull (fun p u => (1 - ind (p = u)) * (a B p t * a B u t)) fun p u =>
      mul_nonneg (by linarith [ind_le (p = u)]) (mul_nonneg (a_nonneg _ _) (a_nonneg _ _))).trans ?_
    set j : V → ℤ := fun p => d2 A q x p * (1 - H p) * a B p t
    have j01 : ∀ p, j p = 0 ∨ j p = 1 := fun p => by
      simp only [j]; rcases hA.d2_zo x p with h | h <;> rcases H01 p with h' | h' <;>
        rcases a_zo (G := B) p t with h'' | h'' <;> simp [h, h', h'']
    have e2 : ∑ p, ∑ u, (1 - ind (p = u)) * (a B p t * a B u t) * (d2 A q x p * (1 - H p) * (d2 A q x u * (1 - H u)))
        = (∑ p, j p) ^ 2 - ∑ p, j p := by
      have : ∑ p, j p = ∑ p, ∑ u, ind (p = u) * (j p * j u) := by
        refine sum_congr rfl fun p _ => ?_
        simp only [ind, ite_mul, one_mul, zero_mul, sum_ite_eq, mem_univ, ite_true]
        rcases j01 p with h | h <;> simp [h]
      nth_rewrite 2 [this]
      rw [sq, sum_mul_sum, ← sum_sub_distrib]
      refine sum_congr rfl fun p _ => ?_
      rw [← sum_sub_distrib]; exact sum_congr rfl fun u _ => by simp only [j]; ring
    rw [e2]
    have j0 : 0 ≤ ∑ p, j p := sum_nonneg fun p _ => by rcases j01 p with h | h <;> simp [h]
    have j1 : ∑ p, j p ≤ 1 + gt A B q H x t := by
      have h1 := hA.cube x t
      rw [a_not hx] at h1
      have h2 : ∑ p, d2 A q x p * a A p t ≤ 1 := by
        calc _ ≤ ∑ p, cm A x p * a A p t := sum_le_sum fun p _ => mul_le_mul_of_nonneg_right
                (by rw [d2]; nlinarith [ind_nonneg (x = p)]) (a_nonneg _ _)
          _ = ∑ w, a A x w * cm A w t := by
                simp only [cm, sum_mul, mul_sum]; rw [sum_comm]
                exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring
          _ ≤ 1 := by rw [h1]; linarith [ind_le (s x ≠ s t)]
      refine le_trans ?_ (add_le_add_left h2 _)
      rw [gt, ← sum_add_distrib]
      refine sum_le_sum fun p _ => ?_
      simp only [j]; unfold l
      rcases hA.d2_zo x p with h | h <;> rcases H01 p with h' | h' <;>
        rcases a_zo (G := B) p t with h'' | h'' <;> rcases a_zo (G := A) p t with h3 | h3 <;> simp [h, h', h'', h3]
    have f0 := f_nonneg (A := A) (B := B) t
    by_cases e : ∑ p, j p = 0
    · rw [e]; nlinarith [mul_nonneg (by linarith : 0 ≤ f A B t + 1) g0]
    · have : 1 ≤ ∑ p, j p := by omega
      nlinarith

theorem hv_sum (hA : Quad A s q) {H : V → ℤ} (H0 : ∀ v, 0 ≤ H v) {x : V} {Y : Finset V} (hY : ∀ y ∈ Y, A.Adj x y) :
    ∑ y ∈ Y, hv A H x y ≤ n2 A q H x := by
  simp only [hv]; rw [sum_comm, n2]; refine sum_le_sum fun p _ => ?_
  rw [← sum_mul]; refine mul_le_mul_of_nonneg_right ?_ (H0 p)
  by_cases e : x = p
  · simp [ind, e]; exact hA.d2_nonneg p p
  · simp only [ind, e, ite_false, sub_zero, mul_one, d2, zero_mul]
    rw [cm]
    calc _ = ∑ y ∈ Y, a A x y * a A y p := sum_congr rfl fun y hy => by rw [a_of (hY y hy), one_mul]
      _ ≤ _ := sum_le_sum_of_subset_of_nonneg (subset_univ _) fun y _ _ => mul_nonneg (a_nonneg _ _) (a_nonneg _ _)

/-- **Cost of the unjoined pairs, sharp form.** -/
theorem cost3 (hA : Quad A s q) (hB : Quad B s q) (H01 : ∀ v, H v = 0 ∨ H v = 1) {x : V} {Y : Finset V}
    (hY : ∀ y ∈ Y, A.Adj x y) :
    U B Y * (q - 1) ≤ 2 * (q + 1) * (∑ y ∈ Y, f A B y + ∑ y ∈ Y, hv A H x y) + ∑ t, (f A B t + 1) * gt A B q H x t := by
  have cY : (Y.card : ℤ) ≤ q + 1 := by
    have : Y ⊆ A.neighborFinset x := fun y hy => by simpa using hY y hy
    have := card_le_card this
    rw [SimpleGraph.card_neighborFinset_eq_degree, hA.deg] at this; exact_mod_cast this
  have H0 : ∀ v, 0 ≤ H v := fun v => by rcases H01 v with h | h <;> simp [h]
  have i0 : ∀ p, 0 ≤ 1 - ind (x = p) := fun p => by linarith [ind_le (x = p)]
  have hv0 : ∀ y, 0 ≤ hv A H x y := fun y => sum_nonneg fun p _ => mul_nonneg (mul_nonneg (a_nonneg _ _) (i0 p)) (H0 p)
  set E := ∑ y ∈ Y, (f A B y + hv A H x y)
  have hE : E ≤ ∑ y ∈ Y, f A B y + ∑ y ∈ Y, hv A H x y := by simp only [E, sum_add_distrib]; linarith
  have E0 : 0 ≤ E := sum_nonneg fun y _ => add_nonneg (f_nonneg _) (hv0 _)
  have up := sum_le_sum fun t (_ : t ∈ (univ : Finset V)) => hA.per_line hB H01 hY t
  have lo : U B Y * (q - 1) - 2 * Y.card * E ≤ ∑ t, ∑ y ∈ Y, ∑ y' ∈ Y, ∑ p, ∑ u,
      un B y y' * (en A B H x y p * (a B p t * a B t u) * en A B H x y' u) := by
    have e2 : ∑ y ∈ Y, ∑ y' ∈ Y, (un B y y' * (q - 1) - (f A B y + hv A H x y) - (f A B y' + hv A H x y')) =
        U B Y * (q - 1) - 2 * Y.card * E := by
      simp only [sum_sub_distrib, ← sum_mul, sum_const, nsmul_eq_mul, ← mul_sum]
      rw [← U]; simp only [E]; ring
    rw [← e2, sum_comm (s := univ)]
    refine sum_le_sum fun y hy => ?_
    rw [sum_comm (s := univ)]
    refine sum_le_sum fun y' hy' => ?_
    have r1 : 0 ≤ f A B y + hv A H x y := add_nonneg (f_nonneg _) (hv0 _)
    have r2 : 0 ≤ f A B y' + hv A H x y' := add_nonneg (f_nonneg _) (hv0 _)
    rcases hB.un_zo y y' with h | h
    · simp only [h, zero_mul, sum_const_zero]; linarith
    · simp only [h, one_mul]
      have := low hA hB H01 (hY y hy) (hY y' hy') h
      rw [sum_comm] at this; linarith
  have : 2 * (Y.card : ℤ) * E ≤ 2 * (q + 1) * (∑ y ∈ Y, f A B y + ∑ y ∈ Y, hv A H x y) :=
    mul_le_mul (by linarith) hE E0 (by positivity)
  linarith

theorem cost2 (hA : Quad A s q) (hB : Quad B s q) (H01 : ∀ v, H v = 0 ∨ H v = 1) {x : V} {Y : Finset V}
    (hY : ∀ y ∈ Y, A.Adj x y) :
    U B Y * (q - 1) ≤ 2 * (q + 1) * (∑ y ∈ Y, f A B y + n2 A q H x) + ∑ t, (f A B t + 1) * gt A B q H x t := by
  have h1 := hA.cost3 hB H01 hY
  have h2 := hA.hv_sum (H := H) (fun v => by rcases H01 v with h | h <;> simp [h]) hY
  have h3 := mul_le_mul_of_nonneg_left h2 (by positivity : (0 : ℤ) ≤ 2 * (q + 1))
  linarith

end Quad
end Close

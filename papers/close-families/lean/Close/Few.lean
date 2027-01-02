import Close.Rigid

/-!
# Graphs and designs in which two vertices have few common neighbours

`Few G s c k lam mu` covers strongly regular graphs (`s` constant, `c = false`) and the incidence graphs of
symmetric designs (`s` tells points from blocks, `c = true`, `lam = mu`).
-/

namespace Close

open Finset

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- `k`-regular; the number of common neighbours of two vertices depends only on their kinds and on
whether they are adjacent -/
structure Few (G : SimpleGraph V) [DecidableRel G.Adj] (s : V → Bool) (c : Bool) (k lam mu : ℤ) : Prop where
  kind : ∀ u v, G.Adj u v → s v = (s u ^^ c)
  row : ∀ u, ∑ v, a G u v = k
  cmn : ∀ u v, cm G u v = (k - mu) * ind (u = v) + (lam - mu) * a G u v + mu * ind (s u = s v)
  irr : ∀ u v, u ≠ v → s u = s v ∨ cm G u v = 0

variable {A B G : SimpleGraph V} [DecidableRel A.Adj] [DecidableRel B.Adj] [DecidableRel G.Adj]
  {s : V → Bool} {c : Bool} {k lam mu m : ℤ}

/-- the sum of `h` over the vertices of the kind of `x` -/
def own (s : V → Bool) (h : V → ℤ) (x : V) : ℤ := ∑ w, ind (s x = s w) * h w

namespace Few

theorem cm_self (h : Few G s c k lam mu) (x : V) : cm G x x = k := by
  rw [← h.row x, cm]
  exact sum_congr rfl fun t _ => by rw [a_symm t x]; rcases a_zo (G := G) x t with e | e <;> simp [e]

theorem cm_le (h : Few G s c k lam mu) (h1 : lam ≤ m) (h2 : mu ≤ m) (h0 : 0 ≤ m) {x y : V} (e : x ≠ y) : cm G x y ≤ m := by
  rcases h.irr x y e with h3 | h3
  · rw [h.cmn]; rcases a_zo (G := G) x y with h4 | h4 <;> simp [h3, h4, ind, e] <;> linarith
  · rw [h3]; exact h0

theorem f_eq (hA : Few A s c k lam mu) (x : V) : f A B x = k - ∑ y, a A x y * a B x y := by
  rw [← hA.row x, f, ← sum_sub_distrib]; exact sum_congr rfl fun y _ => by rw [l]; ring

theorem f_swap (hA : Few A s c k lam mu) (hB : Few B s c k lam mu) (x : V) : f B A x = f A B x := by
  rw [hA.f_eq, hB.f_eq]; congr 1; exact sum_congr rfl fun y _ => mul_comm _ _

theorem f_le (hA : Few A s c k lam mu) (x : V) : f A B x ≤ k := by
  rw [← hA.row x]; exact sum_le_sum fun y _ => l_le _ _

theorem nbnb (h : Few G s c k lam mu) (g : V → ℤ) (x : V) :
    nb G (nb G g) x = (k - mu) * g x + (lam - mu) * nb G g x + mu * own s g x := by
  rw [nb_nb, nb, own, mul_sum, mul_sum]
  have : (k - mu) * g x = ∑ y, (k - mu) * ind (x = y) * g y := by simp [ind, mul_ite, ite_mul]
  rw [this, ← sum_add_distrib, ← sum_add_distrib]
  exact sum_congr rfl fun y _ => by rw [h.cmn]; ring

/-- common neighbours change only where the adjacency changes -/
theorem cm_change (hA : Few A s c k lam mu) (hB : Few B s c k lam mu) (l0 : 0 ≤ lam) (m0 : 0 ≤ mu)
    (h1 : lam ≤ m) (h2 : mu ≤ m) (x w : V) : cm A x w ≤ cm B x w + m * (l A B x w + l B A x w) := by
  rw [hA.cmn, hB.cmn, l, l]
  rcases a_zo (G := A) x w with e | e <;> rcases a_zo (G := B) x w with e' | e' <;> rw [e, e'] <;> linarith

/-- `x` loses neighbours, so its neighbours lose neighbours -/
theorem flow' (hA : Few A s c k lam mu) (hB : Few B s c k lam mu) (l0 : 0 ≤ lam) (m0 : 0 ≤ mu)
    (h1 : lam ≤ m) (h2 : mu ≤ m) (x : V) :
    f A B x * (k - 1 - 2 * m - m * f A B x) ≤ nb B (f A B) x := by
  have hm : 0 ≤ m := l0.trans h1
  set p : V → ℤ := fun w => ∑ y, l A B x y * a A y w
  set g : V → ℤ := fun w => ∑ y, l B A x y * a A y w
  have p0 : ∀ w, 0 ≤ p w := fun w => sum_nonneg fun y _ => mul_nonneg (l_nonneg _ _) (a_nonneg _ _)
  have g0 : ∀ w, 0 ≤ g w := fun w => sum_nonneg fun y _ => mul_nonneg (l_nonneg _ _) (a_nonneg _ _)
  have pt : ∀ w, p w * (1 - g w) ≤ ind (x = w) * f A B x + ∑ y, a B x y * l B A y w + m * (l A B x w + l B A x w) := fun w => by
    have r0 : 0 ≤ ∑ y, a B x y * l B A y w := sum_nonneg fun y _ => mul_nonneg (a_nonneg _ _) (l_nonneg _ _)
    have r1 : 0 ≤ m * (l A B x w + l B A x w) := mul_nonneg hm (add_nonneg (l_nonneg _ _) (l_nonneg _ _))
    have r2 : 0 ≤ ind (x = w) * f A B x := mul_nonneg (by simp only [ind]; split_ifs <;> simp) (f_nonneg _)
    rcases (g0 w).eq_or_lt with e | e
    · have h3 := cm_change hA hB l0 m0 h1 h2 x w
      have h4 : p w + cm B x w ≤ cm A x w + ∑ y, a B x y * l B A y w + g w := by
        simp only [p, g, cm, ← sum_add_distrib]
        refine sum_le_sum fun y _ => ?_
        unfold l
        rcases a_zo (G := A) x y with e1 | e1 <;> rcases a_zo (G := B) x y with e2 | e2 <;>
          rcases a_zo (G := A) y w with e3 | e3 <;> rcases a_zo (G := B) y w with e4 | e4 <;> simp [e1, e2, e3, e4]
      rw [← e] at h4 ⊢; linarith
    · have : p w * (1 - g w) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (p0 w) (by linarith [Int.add_one_le_iff.2 e])
      linarith
  have tot := sum_le_sum fun w (_ : w ∈ (univ : Finset V)) => pt w
  have s1 : ∑ w, p w = f A B x * k := by
    simp only [p]; rw [sum_comm, f, sum_mul]; exact sum_congr rfl fun y _ => by rw [← mul_sum, hA.row]
  have s2 : ∑ w, p w * g w ≤ m * f A B x ^ 2 := by
    have e1 : ∑ w, p w * g w = ∑ y, ∑ y', l A B x y * l B A x y' * cm A y y' := by
      simp only [p, g, sum_mul_sum]
      simp only [cm, mul_sum]
      rw [sum_comm]; refine sum_congr rfl fun y _ => ?_
      rw [sum_comm]; exact sum_congr rfl fun y' _ => sum_congr rfl fun w _ => by rw [a_symm y' w]; ring
    have e2 : m * f A B x ^ 2 = ∑ y, ∑ y', l A B x y * l B A x y' * m := by
      rw [sq]; nth_rewrite 2 [← f_swap hA hB]; rw [f, f, sum_mul_sum, mul_sum]
      exact sum_congr rfl fun y _ => by rw [mul_sum]; exact sum_congr rfl fun y' _ => by ring
    rw [e1, e2]
    refine sum_le_sum fun y _ => sum_le_sum fun y' _ => ?_
    by_cases e : y = y'
    · subst e
      have : l A B x y * l B A x y = 0 := by
        unfold l; rcases a_zo (G := A) x y with e1 | e1 <;> simp [e1]
      rw [this]; simp
    · exact mul_le_mul_of_nonneg_left (hA.cm_le h1 h2 hm e) (mul_nonneg (l_nonneg _ _) (l_nonneg _ _))
  have s3 : ∑ w, ∑ y, a B x y * l B A y w = nb B (f A B) x := by
    rw [sum_comm, nb]; exact sum_congr rfl fun y _ => by rw [← mul_sum, ← f_swap hA hB]; rfl
  have s4 : ∑ w, (l A B x w + l B A x w) = 2 * f A B x := by
    rw [sum_add_distrib, show ∑ w, l B A x w = f B A x from rfl, f_swap hA hB, f]; ring
  rw [sum_add_distrib, sum_add_distrib, ← mul_sum, s3, s4] at tot
  have s5 : ∑ w, ind (x = w) * f A B x = f A B x := by simp [ind]
  have s6 : ∑ w, p w * (1 - g w) = ∑ w, p w - ∑ w, p w * g w := by
    rw [← sum_sub_distrib]; exact sum_congr rfl fun w _ => by ring
  rw [s5, s6, s1] at tot
  linarith

theorem flow (hA : Few A s c k lam mu) (hB : Few B s c k lam mu) (l0 : 0 ≤ lam) (m0 : 0 ≤ mu)
    (h1 : lam ≤ m) (h2 : mu ≤ m) (x : V) :
    f A B x * (k - 1 - 2 * m - m * f A B x) ≤ nb A (f A B) x := by
  have h := flow' hB hA l0 m0 h1 h2 x
  rw [show f B A = f A B from funext fun x => f_swap hA hB x] at h; exact h

theorem cr_self (hA : Few A s c k lam mu) (x : V) : cr A B x x = k - f A B x := by
  rw [hA.f_eq, cr]; ring

theorem cr_add (hA : Few A s c k lam mu) (hB : Few B s c k lam mu) (h1 : lam ≤ m) (h2 : mu ≤ m) (hm : 0 ≤ m)
    {x z : V} (h : x ≠ z) : cr A B x z + cr A B z z ≤ k + m := by
  have h3 : cr A B x z + cr A B z z ≤ ∑ y, (a B z y + a A x y * a A y z) := by
    rw [cr, cr, ← sum_add_distrib]
    refine sum_le_sum fun y _ => ?_
    rw [a_symm y z]
    rcases a_zo (G := A) x y with e1 | e1 <;> rcases a_zo (G := A) z y with e2 | e2 <;>
      rcases a_zo (G := B) z y with e3 | e3 <;> simp [e1, e2, e3]
  rw [sum_add_distrib, hB.row] at h3
  have := hA.cm_le h1 h2 hm h
  rw [cm] at this; linarith

/-- a vertex other than `x` has few old neighbours among those of `x` -/
theorem cz_old (hA : Few A s c k lam mu) (h1 : lam ≤ m) (h2 : mu ≤ m) (hm : 0 ≤ m) {x z : V} {Y : Finset V}
    (hY : ∀ y ∈ Y, A.Adj x y) (hz : z ≠ x) : cz A z Y ≤ m := by
  refine le_trans ?_ (hA.cm_le h1 h2 hm hz)
  rw [cz, cm]
  calc ∑ y ∈ Y, a A z y = ∑ y ∈ Y, a A z y * a A y x := sum_congr rfl fun y hy => by rw [a_of (hY y hy).symm, mul_one]
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg (subset_univ _) fun y _ _ => mul_nonneg (a_nonneg _ _) (a_nonneg _ _)

theorem cz_new (z : V) (Y : Finset V) : cz B z Y ≤ cz A z Y + ∑ y ∈ Y, l B A z y := by
  rw [cz, cz, ← sum_add_distrib]
  exact sum_le_sum fun y _ => by
    unfold l; rcases a_zo (G := A) z y with h | h <;> rcases a_zo (G := B) z y with h' | h' <;> simp [h, h']

theorem sum_gain (hA : Few A s c k lam mu) (hB : Few B s c k lam mu) (Y : Finset V) :
    ∑ z, ∑ y ∈ Y, l B A z y = ∑ y ∈ Y, f A B y := by
  rw [sum_comm]; exact sum_congr rfl fun y _ => by
    rw [← f_swap hA hB, f]; exact sum_congr rfl fun z _ => l_symm _ _

theorem sum_change (hA : Few A s c k lam mu) (hB : Few B s c k lam mu) (C D Y : Finset V) (hC : C ⊆ Y) :
    ∑ y ∈ C, ∑ y' ∈ D, (l A B y y' + l B A y y') ≤ 2 * ∑ y ∈ Y, f A B y := by
  have n : ∀ y y', 0 ≤ l A B y y' + l B A y y' := fun y y' => add_nonneg (l_nonneg _ _) (l_nonneg _ _)
  calc _ ≤ ∑ y ∈ Y, ∑ y', (l A B y y' + l B A y y') :=
        (sum_le_sum fun y _ => sum_le_sum_of_subset_of_nonneg (subset_univ _) fun y' _ _ => n y y').trans
          (sum_le_sum_of_subset_of_nonneg hC fun y _ _ => sum_nonneg fun y' _ => n y y')
    _ = _ := by
        rw [mul_sum]; refine sum_congr rfl fun y _ => ?_
        rw [sum_add_distrib, show ∑ w, l B A y w = f B A y from rfl, f_swap hA hB, f]; ring

/-- two counts of the common neighbours inside `Y` -/
theorem first (hA : Few A s c k lam mu) (hB : Few B s c k lam mu) (l0 : 0 ≤ lam) (m0 : 0 ≤ mu)
    (h1 : lam ≤ m) (h2 : mu ≤ m) {x : V} {Y : Finset V} (hY : ∀ y ∈ Y, A.Adj x y) {M : ℤ} (hM0 : 0 ≤ M)
    (hM : ∀ z, z ≠ x → cz B z Y ≤ M) :
    (Y.card : ℤ) ^ 2 ≤ cz B x Y ^ 2 + (M + 3 * m) * ∑ y ∈ Y, f A B y := by
  have hm : 0 ≤ m := l0.trans h1
  have c0 : ∑ t, cz A t Y * cz A t Y ≤ ∑ t, cz B t Y * cz B t Y + m * (2 * ∑ y ∈ Y, f A B y) := by
    rw [← cz_mul, ← cz_mul]
    have := mul_le_mul_of_nonneg_left (sum_change hA hB Y Y Y subset_rfl) hm
    refine le_trans ?_ (add_le_add le_rfl this)
    simp only [mul_sum, ← sum_add_distrib]
    exact sum_le_sum fun y _ => sum_le_sum fun y' _ => by
      exact cm_change hA hB l0 m0 h1 h2 y y'
  have c1 : ∑ t, cz B t Y * cz B t Y + Y.card ^ 2 ≤ ∑ t, (cz A t Y * cz A t Y + ind (x = t) * cz B t Y ^ 2
      + (M + m) * ∑ y ∈ Y, l B A t y) := by
    have : (Y.card : ℤ) ^ 2 = ∑ t, ind (x = t) * cz A t Y ^ 2 := by
      have : cz A x Y = Y.card := by rw [cz, sum_congr rfl fun y hy => a_of (hY y hy)]; simp
      simp [ind, ite_mul, this]
    rw [this, ← sum_add_distrib]
    refine sum_le_sum fun t _ => ?_
    have b0 := cz_nonneg (B := B) t Y
    have a0 := cz_nonneg (B := A) t Y
    have g0 : 0 ≤ ∑ y ∈ Y, l B A t y := sum_nonneg fun y _ => l_nonneg _ _
    have g1 := mul_nonneg (add_nonneg hM0 hm) g0
    by_cases e : x = t
    · simp only [ind, e, ite_true]; nlinarith
    · simp only [ind, e, ite_false, zero_mul, add_zero]
      have n1 := cz_new (A := A) (B := B) t Y
      have n2 := hA.cz_old h1 h2 hm hY (Ne.symm e)
      have n3 := hM t (Ne.symm e)
      by_cases e2 : cz B t Y ≤ cz A t Y
      · nlinarith
      · have : (cz B t Y - cz A t Y) * (cz B t Y + cz A t Y) ≤ (∑ y ∈ Y, l B A t y) * (M + m) :=
          mul_le_mul (by linarith) (by linarith) (by linarith) g0
        linarith
  rw [sum_add_distrib, sum_add_distrib, ← mul_sum, sum_gain hA hB] at c1
  have : ∑ t, ind (x = t) * cz B t Y ^ 2 = cz B x Y ^ 2 := by simp [ind, ite_mul]
  linarith

/-- no other vertex can take over a middling share of `Y` -/
theorem second (hA : Few A s c k lam mu) (hB : Few B s c k lam mu) (l0 : 0 ≤ lam) (m0 : 0 ≤ mu)
    (h1 : lam ≤ m) (h2 : mu ≤ m) {x z : V} {Y : Finset V} (hY : ∀ y ∈ Y, A.Adj x y) (hz : z ≠ x) :
    cz B z Y * (Y.card - cz B z Y) ≤ m * k + 3 * m * ∑ y ∈ Y, f A B y := by
  classical
  have hm : 0 ≤ m := l0.trans h1
  set C := Y.filter (B.Adj z)
  set D := Y.filter (fun y => ¬ B.Adj z y)
  have hCY : C ⊆ Y := filter_subset _ _
  have hDY : D ⊆ Y := filter_subset _ _
  have cC : (C.card : ℤ) = cz B z Y := by rw [cz]; simp [C, a]
  have cD : (D.card : ℤ) = Y.card - cz B z Y := by
    rw [← cC, eq_sub_iff_add_eq, add_comm]; exact_mod_cast card_filter_add_card_filter_not (s := Y) (B.Adj z)
  have sp : ∀ g : V → ℤ, ∑ y ∈ Y, g y = ∑ y ∈ C, g y + ∑ y ∈ D, g y := fun g => (sum_filter_add_sum_filter_not _ _ _).symm
  have c0 : ∑ t, cz A t C * cz A t D ≤ ∑ t, cz B t C * cz B t D + m * (2 * ∑ y ∈ Y, f A B y) := by
    rw [← cz_mul, ← cz_mul]
    have := mul_le_mul_of_nonneg_left (sum_change hA hB C D Y hCY) hm
    refine le_trans ?_ (add_le_add le_rfl this)
    simp only [mul_sum, ← sum_add_distrib]
    exact sum_le_sum fun y _ => sum_le_sum fun y' _ => by
      exact cm_change hA hB l0 m0 h1 h2 y y'
  have c1 : ∑ t, cz B t C * cz B t D + C.card * D.card ≤ ∑ t, (cz A t C * cz A t D + ind (x = t) * (m * k)
      + m * ∑ y ∈ Y, l B A t y) := by
    have e1 : ∀ E : Finset V, E ⊆ Y → cz A x E = E.card := fun E hE => by
      rw [cz, sum_congr rfl fun y hy => a_of (hY y (hE hy))]; simp
    have : (C.card : ℤ) * D.card = ∑ t, ind (x = t) * (cz A t C * cz A t D) := by simp [ind, ite_mul, e1 C hCY, e1 D hDY]
    rw [this, ← sum_add_distrib]
    refine sum_le_sum fun t _ => ?_
    have b1 := cz_nonneg (B := B) t C
    have b2 := cz_nonneg (B := B) t D
    have a1 := cz_nonneg (B := A) t C
    have a2 := cz_nonneg (B := A) t D
    have g1 : 0 ≤ ∑ y ∈ C, l B A t y := sum_nonneg fun y _ => l_nonneg _ _
    have g2 : 0 ≤ ∑ y ∈ D, l B A t y := sum_nonneg fun y _ => l_nonneg _ _
    rw [sp]
    have tz : t ≠ z → cz B t C ≤ m := fun e => hB.cz_old h1 h2 hm (fun y hy => (mem_filter.1 hy).2) e
    have tz' : t = z → cz B t D = 0 := fun e => sum_eq_zero fun y hy => a_not (by rw [e]; exact (mem_filter.1 hy).2)
    have g3 := mul_nonneg hm (add_nonneg g1 g2)
    have tot : cz B t D ≤ k := by
      rw [← hB.row t]; exact sum_le_sum_of_subset_of_nonneg (subset_univ _) fun y _ _ => a_nonneg _ _
    have k0 : 0 ≤ k := b2.trans tot
    by_cases e : x = t
    · simp only [ind, e, ite_true]
      have : cz B t C * cz B t D ≤ m * k := by
        have := mul_le_mul (tz (fun e' => hz (e'.symm.trans e.symm))) tot b2 hm
        exact this
      linarith
    · simp only [ind, e, ite_false, zero_mul, add_zero]
      have n1 := cz_new (A := A) (B := B) t C
      have n2 := cz_new (A := A) (B := B) t D
      have n3 : cz A t D ≤ m := hA.cz_old h1 h2 hm (fun y hy => hY y (hDY hy)) (Ne.symm e)
      by_cases e2 : t = z
      · rw [tz' e2, mul_zero]; exact add_nonneg (mul_nonneg a1 a2) g3
      · have n4 := tz e2
        have q1 : cz B t C * cz B t D ≤ cz B t C * (cz A t D + ∑ y ∈ D, l B A t y) := mul_le_mul_of_nonneg_left n2 b1
        have q2 : cz B t C * ∑ y ∈ D, l B A t y ≤ m * ∑ y ∈ D, l B A t y := mul_le_mul_of_nonneg_right n4 g2
        have q3 : cz B t C * cz A t D ≤ (cz A t C + ∑ y ∈ C, l B A t y) * cz A t D := mul_le_mul_of_nonneg_right n1 a2
        have q4 : (∑ y ∈ C, l B A t y) * cz A t D ≤ (∑ y ∈ C, l B A t y) * m := mul_le_mul_of_nonneg_left n3 g1
        linarith
  rw [sum_add_distrib, sum_add_distrib, ← mul_sum, sum_gain hA hB] at c1
  have : ∑ t, ind (x = t) * (m * k) = m * k := by simp [ind]
  rw [cC, cD] at c1
  linarith

end Few
end Close

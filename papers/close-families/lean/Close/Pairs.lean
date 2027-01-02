import Close.Sums

/-!
# Neighbours of `x` in `A` that no longer have a common neighbour in `B`
-/

namespace Close

open Finset

variable {V : Type*} [Fintype V] [DecidableEq V]
variable {A B : SimpleGraph V} [DecidableRel A.Adj] [DecidableRel B.Adj] {s : V → Bool} {q : ℕ}

/-- neighbours of `z` in `Y` -/
def cz (G : SimpleGraph V) [DecidableRel G.Adj] (z : V) (Y : Finset V) : ℤ := ∑ y ∈ Y, a G z y

/-- `1` if `y₁ ≠ y₂` have no common neighbour in `B` -/
def un (B : SimpleGraph V) [DecidableRel B.Adj] (y₁ y₂ : V) : ℤ := (1 - ind (y₁ = y₂)) * (1 - cm B y₁ y₂)

/-- ordered pairs in `Y` without a common neighbour in `B` -/
def U (B : SimpleGraph V) [DecidableRel B.Adj] (Y : Finset V) : ℤ := ∑ y₁ ∈ Y, ∑ y₂ ∈ Y, un B y₁ y₂

theorem cz_nonneg (z : V) (Y : Finset V) : 0 ≤ cz B z Y := sum_nonneg fun y _ => a_nonneg _ _

theorem un_symm (y z : V) : un B y z = un B z y := by
  rw [un, un, cm_symm]; congr 2; simp only [ind, eq_comm]

theorem cz_mul (Y Z : Finset V) : ∑ y ∈ Y, ∑ z ∈ Z, cm B y z = ∑ t, cz B t Y * cz B t Z := by
  simp only [cm, cz, sum_mul_sum]
  rw [sum_congr rfl fun y _ => sum_comm, sum_comm]
  exact sum_congr rfl fun t _ => sum_congr rfl fun y _ => sum_congr rfl fun z _ => by rw [a_symm y t]

namespace Quad

theorem un_zo (hB : Quad B s q) (y z : V) : un B y z = 0 ∨ un B y z = 1 := by
  by_cases e : y = z
  · simp [un, ind, e]
  · rcases hB.cm_zo e with h | h <;> simp [un, ind, e, h]

theorem un_nonneg (hB : Quad B s q) (y z : V) : 0 ≤ un B y z := by rcases hB.un_zo y z with h | h <;> simp [h]

theorem sum_cz (hB : Quad B s q) (Y : Finset V) : ∑ t, cz B t Y = (q + 1) * Y.card := by
  simp only [cz]; rw [sum_comm, mul_comm, ← nsmul_eq_mul, ← sum_const]
  exact sum_congr rfl fun y _ => by rw [← hB.row y]; exact sum_congr rfl fun t _ => a_symm _ _

theorem U_eq (hB : Quad B s q) (Y : Finset V) : U B Y = (Y.card : ℤ) ^ 2 - Y.card - ∑ t, cz B t Y * (cz B t Y - 1) := by
  have h : ∀ y z, un B y z = 1 - cm B y z + ind (y = z) * q := fun y z => by
    by_cases e : y = z
    · subst e; simp [un, ind, hB.cm_self]
    · simp [un, ind, e]
  have h1 : ∑ t, cz B t Y * (cz B t Y - 1) = ∑ t, cz B t Y * cz B t Y - ∑ t, cz B t Y := by
    rw [← sum_sub_distrib]; exact sum_congr rfl fun t _ => by ring
  have h2 : ∑ y ∈ Y, ∑ z ∈ Y, ind (y = z) * (q : ℤ) = q * Y.card := by simp [ind, mul_comm]
  rw [h1, hB.sum_cz, ← cz_mul, U]
  simp only [h, sum_add_distrib, sum_sub_distrib, h2]; simp; ring

/-- a vertex other than `x` has at most one old neighbour in `Y` -/
theorem cz_le (hA : Quad A s q) {x z : V} {Y : Finset V} (hY : ∀ y ∈ Y, A.Adj x y) (hz : z ≠ x) :
    cz B z Y ≤ 1 + ∑ y ∈ Y, l B A z y := by
  have h1 : cz A z Y ≤ 1 := by
    have : cz A z Y ≤ cm A z x := by
      rw [cz, cm]
      calc ∑ y ∈ Y, a A z y = ∑ y ∈ Y, a A z y * a A y x := sum_congr rfl fun y hy => by rw [a_of (hY y hy).symm, mul_one]
        _ ≤ _ := sum_le_sum_of_subset_of_nonneg (subset_univ _) fun y _ _ => mul_nonneg (a_nonneg _ _) (a_nonneg _ _)
    rcases hA.cm_zo hz with h | h <;> omega
  have h2 : cz B z Y ≤ cz A z Y + ∑ y ∈ Y, l B A z y := by
    rw [cz, cz, ← sum_add_distrib]
    exact sum_le_sum fun y _ => by
      unfold l; rcases a_zo (G := A) z y with h | h <;> rcases a_zo (G := B) z y with h' | h' <;> simp [h, h']
  linarith

theorem sum_gain (hA : Quad A s q) (hB : Quad B s q) (Y : Finset V) :
    ∑ z, ∑ y ∈ Y, l B A z y = ∑ y ∈ Y, f A B y := by
  rw [sum_comm]; exact sum_congr rfl fun y _ => by
    rw [← f_swap hA hB, f]; exact sum_congr rfl fun z _ => l_symm _ _

theorem U_first (hA : Quad A s q) (hB : Quad B s q) {x : V} {Y : Finset V} (hY : ∀ y ∈ Y, A.Adj x y) {M : ℤ}
    (hM : ∀ z, z ≠ x → cz B z Y ≤ M) (hM0 : 0 ≤ M) :
    (Y.card : ℤ) ^ 2 - Y.card - cz B x Y ^ 2 - M * ∑ y ∈ Y, f A B y ≤ U B Y := by
  have h : ∑ t, cz B t Y * (cz B t Y - 1) ≤ ∑ t, (ind (x = t) * cz B t Y ^ 2 + M * ∑ y ∈ Y, l B A t y) :=
    sum_le_sum fun t _ => by
      have h0 := cz_nonneg (B := B) t Y
      have h1 : 0 ≤ ∑ y ∈ Y, l B A t y := sum_nonneg fun y _ => l_nonneg _ _
      have h2 := mul_nonneg hM0 h1
      by_cases e : x = t
      · simp only [ind, e, ite_true]; nlinarith
      · have h3 := hA.cz_le (B := B) hY (Ne.symm e)
        have h4 := hM t (Ne.symm e)
        simp only [ind, e, ite_false, zero_mul, zero_add]
        rcases h0.eq_or_lt with h5 | h5
        · rw [← h5]; simpa using h2
        · calc _ ≤ cz B t Y * ∑ y ∈ Y, l B A t y := mul_le_mul_of_nonneg_left (by linarith) h0
            _ ≤ _ := mul_le_mul_of_nonneg_right h4 h1
  rw [sum_add_distrib, ← mul_sum, sum_gain hA hB] at h
  rw [hB.U_eq]
  have : ∑ t, ind (x = t) * cz B t Y ^ 2 = cz B x Y ^ 2 := by simp [ind, ite_mul]
  linarith

theorem U_second (hA : Quad A s q) (hB : Quad B s q) {x z : V} {Y : Finset V} (hY : ∀ y ∈ Y, A.Adj x y) (hz : z ≠ x) :
    2 * (cz B z Y * (Y.card - cz B z Y) - ∑ y ∈ Y, f A B y - (q + 1)) ≤ U B Y := by
  classical
  set C := Y.filter (B.Adj z)
  set D := Y.filter (fun y => ¬ B.Adj z y)
  have cC : (C.card : ℤ) = cz B z Y := by rw [cz]; simp [C, a]
  have cD : (D.card : ℤ) = Y.card - cz B z Y := by
    rw [← cC, eq_sub_iff_add_eq, add_comm]; exact_mod_cast card_filter_add_card_filter_not (s := Y) (B.Adj z)
  have sp : ∀ t, cz B t Y = cz B t C + cz B t D := fun t => (sum_filter_add_sum_filter_not _ _ _).symm
  have cd : ∀ y ∈ C, ∀ y' ∈ D, un B y y' = 1 - cm B y y' := fun y hy y' hy' => by
    have : y ≠ y' := fun e => (mem_filter.1 hy').2 (e ▸ (mem_filter.1 hy).2)
    simp [un, ind, this]
  have h1 : ∑ y ∈ C, ∑ y' ∈ D, un B y y' = C.card * D.card - ∑ t, cz B t C * cz B t D := by
    rw [← cz_mul, sum_congr rfl fun y hy => sum_congr rfl fun y' hy' => cd y hy y' hy']
    simp only [sum_sub_distrib]; simp
  have h2 : ∑ t, cz B t C * cz B t D ≤ ∑ y ∈ Y, f A B y + (q + 1) := by
    have : ∑ t, cz B t C * cz B t D ≤ ∑ t, (∑ y ∈ Y, l B A t y + ind (x = t) * ((q : ℤ) + 1)) := sum_le_sum fun t _ => by
      have g0 : 0 ≤ ∑ y ∈ Y, l B A t y := sum_nonneg fun y _ => l_nonneg _ _
      have c0 := cz_nonneg (B := B) t C
      have d0 := cz_nonneg (B := B) t D
      by_cases e : t = z
      · have : cz B t D = 0 := sum_eq_zero fun y hy => a_not (by rw [e]; exact (mem_filter.1 hy).2)
        rw [this, mul_zero]; exact add_nonneg g0 (mul_nonneg (by simp only [ind]; split_ifs <;> simp) (by positivity))
      · have c1 : cz B t C ≤ 1 := by
          have : cz B t C ≤ cm B t z := by
            rw [cz, cm]
            calc ∑ y ∈ C, a B t y = ∑ y ∈ C, a B t y * a B y z :=
                  sum_congr rfl fun y hy => by rw [a_of (mem_filter.1 hy).2.symm, mul_one]
              _ ≤ _ := sum_le_sum_of_subset_of_nonneg (subset_univ _) fun y _ _ => mul_nonneg (a_nonneg _ _) (a_nonneg _ _)
          rcases hB.cm_zo e with h | h <;> omega
        have c2 : cz B t C = 0 ∨ cz B t C = 1 := by omega
        by_cases e' : x = t
        · have : cz B t D ≤ q + 1 := by
            rw [← hB.row t]; exact sum_le_sum_of_subset_of_nonneg (subset_univ _) fun y _ _ => a_nonneg _ _
          simp only [ind, e', ite_true]; rcases c2 with h | h <;> rw [h] <;> linarith
        · have := hA.cz_le (B := B) hY (Ne.symm e')
          rw [sp] at this
          simp only [ind, e', ite_false]; rcases c2 with h | h <;> rw [h] at this ⊢ <;> linarith
    rw [sum_add_distrib, sum_gain hA hB] at this
    simpa [ind] using this
  have h3 : ∑ y ∈ C, ∑ y' ∈ D, un B y y' + ∑ y ∈ D, ∑ y' ∈ C, un B y y' ≤ U B Y := by
    have e : ∀ g : V → ℤ, ∑ y ∈ Y, g y = ∑ y ∈ C, g y + ∑ y ∈ D, g y := fun g => (sum_filter_add_sum_filter_not _ _ _).symm
    rw [U, e, sum_congr rfl fun y _ => e _, sum_congr rfl fun y (_ : y ∈ D) => e _, sum_add_distrib, sum_add_distrib]
    have n : ∀ S T : Finset V, 0 ≤ ∑ y ∈ S, ∑ y' ∈ T, un B y y' := fun S T =>
      sum_nonneg fun y _ => sum_nonneg fun y' _ => hB.un_nonneg _ _
    linarith [n C C, n D D]
  have h4 : ∑ y ∈ D, ∑ y' ∈ C, un B y y' = ∑ y ∈ C, ∑ y' ∈ D, un B y y' := by
    rw [sum_comm]; exact sum_congr rfl fun y _ => sum_congr rfl fun y' _ => un_symm _ _
  rw [h4, h1, cC, cD] at h3
  linarith

/-- paths `y p ℓ u` of `B` with `p` an old neighbour of `y`, `u` an old neighbour of `y'` -/
def wt (A B : SimpleGraph V) [DecidableRel A.Adj] [DecidableRel B.Adj] (x y y' p t u : V) : ℤ :=
  (a B y p * a A y p * (1 - ind (x = p))) * (a B p t * a B t u) * (a B y' u * a A y' u * (1 - ind (x = u)))

theorem ends (x y p : V) : 0 ≤ a B y p * a A y p * (1 - ind (x = p)) ∧
    a B y p - l B A y p - ind (x = p) ≤ a B y p * a A y p * (1 - ind (x = p)) ∧
    a B y p * a A y p * (1 - ind (x = p)) ≤ a B y p := by
  unfold l ind
  rcases a_zo (G := A) y p with h | h <;> rcases a_zo (G := B) y p with h' | h' <;> by_cases e : x = p <;> simp [h, h', e]

theorem wt_symm (x y y' p t u : V) : wt A B x y y' p t u = wt A B x y' y u t p := by
  simp only [wt]; rw [a_symm p t, a_symm t u]; ring

theorem three (hB : Quad B s q) {y y' p : V} (h : un B y y' = 1) (hs : s y = s y') (hp : B.Adj y p) :
    ∑ t, ∑ u, a B p t * a B t u * a B y' u = 1 := by
  have hyy : y ≠ y' := fun e => by simp [un, ind, e] at h
  have hc : cm B y y' = 0 := by simpa [un, ind, hyy] using h
  have hn : ¬ B.Adj p y' := fun e => by rw [hB.cm_of hyy hp e] at hc; omega
  have hc' := hB.cube p y'
  rw [a_not hn] at hc'
  rw [show ∑ t, ∑ u, a B p t * a B t u * a B y' u = ∑ t, a B p t * cm B t y' from
    sum_congr rfl fun t _ => by rw [cm, mul_sum]; exact sum_congr rfl fun u _ => by rw [a_symm y' u]; ring, hc']
  have : s p ≠ s y' := by rw [hB.side hp, hs]; cases s y' <;> simp
  simp [ind, this]

/-- the paths starting at the vertices weighted by `g` -/
theorem three_sum (hB : Quad B s q) {y y' : V} (h : un B y y' = 1) (hs : s y = s y') {g : V → ℤ}
    (hg : ∀ p, ¬ B.Adj y p → g p = 0) : ∑ p, ∑ t, ∑ u, g p * (a B p t * a B t u) * a B y' u = ∑ p, g p := by
  refine sum_congr rfl fun p _ => ?_
  by_cases e : B.Adj y p
  · have k := congrArg (g p * ·) (hB.three h hs e)
    simp only [mul_sum, mul_one] at k
    refine Eq.trans ?_ k
    exact sum_congr rfl fun t _ => sum_congr rfl fun u _ => by ring
  · simp [hg p e]

theorem flip3 (F : V → V → V → ℤ) : ∑ p, ∑ t, ∑ u, F p t u = ∑ p, ∑ t, ∑ u, F u t p := by
  rw [sum_comm, sum_congr rfl fun t _ => sum_comm, sum_comm]

/-- a path of `B` between two neighbours of `x` uses a gained edge -/
theorem gains (hA : Quad A s q) (hB : Quad B s q) {x y y' : V} (hy : A.Adj x y) (hy' : A.Adj x y')
    (h : un B y y' = 1) (p t u : V) :
    wt A B x y y' p t u ≤ wt A B x y y' p t u * (l B A p t + l B A t u) := by
  have hyy : y ≠ y' := fun e => by simp [un, ind, e] at h
  have hc : cm B y y' = 0 := by simpa [un, ind, hyy] using h
  have w0 : 0 ≤ wt A B x y y' p t u := mul_nonneg (mul_nonneg (ends x y p).1 (mul_nonneg (a_nonneg _ _) (a_nonneg _ _))) (ends x y' u).1
  have g1 := l_nonneg (A := B) (B := A) p t
  have g2 := l_nonneg (A := B) (B := A) t u
  by_cases hz : wt A B x y y' p t u = 0
  · rw [hz]; simp
  refine le_mul_of_one_le_right w0 ?_
  have z1 := left_ne_zero_of_mul (left_ne_zero_of_mul hz)
  have z2 := right_ne_zero_of_mul (left_ne_zero_of_mul hz)
  have z3 := right_ne_zero_of_mul hz
  have byp := of_a (left_ne_zero_of_mul (left_ne_zero_of_mul z1))
  have ayp := of_a (right_ne_zero_of_mul (left_ne_zero_of_mul z1))
  have hxp : x ≠ p := fun e => right_ne_zero_of_mul z1 (by simp [ind, e])
  have byu := of_a (left_ne_zero_of_mul (left_ne_zero_of_mul z3))
  have ayu := of_a (right_ne_zero_of_mul (left_ne_zero_of_mul z3))
  have hxu : x ≠ u := fun e => right_ne_zero_of_mul z3 (by simp [ind, e])
  have bpt := of_a (left_ne_zero_of_mul z2)
  have btu := of_a (right_ne_zero_of_mul z2)
  by_contra hlt
  have apt : A.Adj p t := by by_contra e; rw [l_of bpt e] at hlt; omega
  have atu : A.Adj t u := by by_contra e; rw [l_of btu e] at hlt; omega
  by_cases htx : A.Adj t x
  · have e1 : t = y := (hA.quad p x t y apt htx ayp.symm hy.symm).resolve_left (Ne.symm hxp)
    subst e1
    rw [hB.cm_of hyy btu byu.symm] at hc; omega
  · exact hyy (hA.uniq t x p y u y' htx apt.symm ayp.symm hy.symm atu ayu.symm hy'.symm).2

theorem wt_nonneg (x y y' p t u : V) : 0 ≤ wt A B x y y' p t u :=
  mul_nonneg (mul_nonneg (ends x y p).1 (mul_nonneg (a_nonneg _ _) (a_nonneg _ _))) (ends x y' u).1

/-- an unjoined pair is responsible for many gained edges -/
theorem pair_cost (hA : Quad A s q) (hB : Quad B s q) {x y y' : V} (hy : A.Adj x y) (hy' : A.Adj x y')
    (h : un B y y' = 1) :
    q - 1 - f A B y - f A B y' ≤ ∑ p, ∑ t, ∑ u, wt A B x y y' p t u * (l B A p t + l B A t u) := by
  have hs : s y = s y' := hA.same hy.symm hy'
  have h' : un B y' y = 1 := by rw [un_symm]; exact h
  set e1 : V → V → ℤ := fun y p => a B y p * a A y p * (1 - ind (x = p))
  have b1 : ∀ y, ∑ p, (a B y p - e1 y p) ≤ f A B y + 1 := fun y => by
    have : ∑ p, (l B A y p + ind (x = p)) = f A B y + 1 := by
      rw [sum_add_distrib, show ∑ p, l B A y p = f B A y from rfl, f_swap hA hB]; simp [ind]
    rw [← this]; exact sum_le_sum fun p _ => by have := (ends (A := A) (B := B) x y p).2.1; simp only [e1]; linarith
  have s1 := hB.three_sum h hs (g := a B y) fun p e => a_not e
  have s2 := hB.three_sum h hs (g := fun p => a B y p - e1 y p) fun p e => by simp [e1, a_not e]
  have s3 := hB.three_sum h' hs.symm (g := fun p => a B y' p - e1 y' p) fun p e => by simp [e1, a_not e]
  rw [flip3] at s3
  have pt : ∀ p t u, a B y p * (a B p t * a B t u) * a B y' u - (a B y p - e1 y p) * (a B p t * a B t u) * a B y' u
      - (a B y' u - e1 y' u) * (a B u t * a B t p) * a B y p ≤ wt A B x y y' p t u := fun p t u => by
    have c1 := ends (A := A) (B := B) x y p
    have c2 := ends (A := A) (B := B) x y' u
    have r : 0 ≤ a B p t * a B t u := mul_nonneg (a_nonneg _ _) (a_nonneg _ _)
    rw [a_symm u t, a_symm t p]
    have : 0 ≤ (a B p t * a B t u) * ((a B y p - e1 y p) * (a B y' u - e1 y' u)) :=
      mul_nonneg r (mul_nonneg (by simp only [e1]; linarith) (by simp only [e1]; linarith))
    rw [show wt A B x y y' p t u = e1 y p * (a B p t * a B t u) * e1 y' u from rfl]
    nlinarith
  have tot := sum_le_sum fun p (_ : p ∈ (univ : Finset V)) => sum_le_sum fun t (_ : t ∈ (univ : Finset V)) =>
    sum_le_sum fun u (_ : u ∈ (univ : Finset V)) => pt p t u
  simp only [sum_sub_distrib] at tot s2 s3
  have g := sum_le_sum fun p (_ : p ∈ (univ : Finset V)) => sum_le_sum fun t (_ : t ∈ (univ : Finset V)) =>
    sum_le_sum fun u (_ : u ∈ (univ : Finset V)) => gains hA hB hy hy' h p t u
  have k1 := b1 y
  have k2 := b1 y'
  simp only [sum_sub_distrib] at k1 k2
  rw [s1, s2, s3, hB.row] at tot
  rw [hB.row] at k1 k2 tot
  linarith

/-- at most one vertex of `Y` leads to `p` -/
theorem ends_le (hA : Quad A s q) {x : V} {Y : Finset V} (hY : ∀ y ∈ Y, A.Adj x y) (p : V) :
    ∑ y ∈ Y, a B y p * a A y p * (1 - ind (x = p)) ≤ d2 A q x p := by
  by_cases e : x = p
  · simpa [ind, e] using hA.d2_nonneg p p
  · simp only [ind, e, ite_false, sub_zero, mul_one, d2, zero_mul]
    rw [cm]
    calc _ ≤ ∑ y ∈ Y, a A x y * a A y p := sum_le_sum fun y hy => by
          rw [a_of (hY y hy), one_mul]; exact mul_le_of_le_one_left (a_nonneg _ _) (a_le _ _)
      _ ≤ _ := sum_le_sum_of_subset_of_nonneg (subset_univ _) fun y _ _ => mul_nonneg (a_nonneg _ _) (a_nonneg _ _)

/-- **Cost of the unjoined pairs.** `H` marks the vertices that are counted without their losses. -/
theorem cost (hA : Quad A s q) (hB : Quad B s q) {x : V} {Y : Finset V} (hY : ∀ y ∈ Y, A.Adj x y)
    {H : V → ℤ} (H0 : ∀ v, 0 ≤ H v) (H1 : ∀ v, H v ≤ 1) {m : ℤ} (hm : ∀ y ∈ Y, 2 * f A B y ≤ m) :
    U B Y * (q - 1 - m) ≤ 2 * (q + 1) * (n2 A q H x + n2 A q (fun v => (1 - H v) * f A B v) x) := by
  have sY : ∀ y ∈ Y, ∀ y' ∈ Y, s y = s y' := fun y hy y' hy' => hA.same (hY y hy).symm (hY y' hy')
  have cY : (Y.card : ℤ) ≤ q + 1 := by
    have : Y ⊆ A.neighborFinset x := fun y hy => by simpa using hY y hy
    have := card_le_card this
    rw [SimpleGraph.card_neighborFinset_eq_degree, hA.deg] at this; exact_mod_cast this
  set e1 : V → V → ℤ := fun y p => a B y p * a A y p * (1 - ind (x = p))
  have e0 : ∀ y p, 0 ≤ e1 y p := fun y p => (ends x y p).1
  set Z := ∑ y ∈ Y, ∑ y' ∈ Y, un B y y' * ∑ p, ∑ t, ∑ u, wt A B x y y' p t u * l B A p t
  have lower : U B Y * (q - 1 - m) ≤ 2 * Z := by
    have z' : ∑ y ∈ Y, ∑ y' ∈ Y, un B y y' * ∑ p, ∑ t, ∑ u, wt A B x y y' p t u * l B A t u = Z := by
      rw [sum_comm]
      refine sum_congr rfl fun y _ => sum_congr rfl fun y' _ => ?_
      rw [un_symm, flip3]; congr 1
      exact sum_congr rfl fun p _ => sum_congr rfl fun t _ => sum_congr rfl fun u _ => by rw [wt_symm, l_symm]
    have : 2 * Z = ∑ y ∈ Y, ∑ y' ∈ Y, un B y y' * ∑ p, ∑ t, ∑ u, wt A B x y y' p t u * (l B A p t + l B A t u) := by
      rw [two_mul]; nth_rewrite 2 [← z']
      simp only [Z, mul_add, sum_add_distrib]
    rw [this, U, sum_mul]
    refine sum_le_sum fun y hy => ?_
    rw [sum_mul]
    refine sum_le_sum fun y' hy' => ?_
    rcases hB.un_zo y y' with h | h
    · simp [h]
    · rw [h, one_mul, one_mul]
      linarith [pair_cost hA hB (hY y hy) (hY y' hy') h, hm y hy, hm y' hy']
  have upper : Z ≤ (q + 1) * (n2 A q H x + n2 A q (fun v => (1 - H v) * f A B v) x) := by
    have split : Z = ∑ y ∈ Y, ∑ y' ∈ Y, un B y y' * ∑ p, ∑ t, ∑ u, H p * (wt A B x y y' p t u * l B A p t)
        + ∑ y ∈ Y, ∑ y' ∈ Y, un B y y' * ∑ p, ∑ t, ∑ u, (1 - H p) * (wt A B x y y' p t u * l B A p t) := by
      simp only [Z, ← sum_add_distrib, ← mul_add]
      refine sum_congr rfl fun y _ => sum_congr rfl fun y' _ => ?_
      congr 1
      exact sum_congr rfl fun p _ => sum_congr rfl fun t _ => sum_congr rfl fun u _ => by ring
    have heavy : ∑ y ∈ Y, ∑ y' ∈ Y, un B y y' * ∑ p, ∑ t, ∑ u, H p * (wt A B x y y' p t u * l B A p t)
        ≤ (q + 1) * n2 A q H x := by
      have a1 : ∀ y ∈ Y, ∀ y' ∈ Y, un B y y' * ∑ p, ∑ t, ∑ u, H p * (wt A B x y y' p t u * l B A p t)
          ≤ ∑ p, H p * e1 y p := fun y hy y' hy' => by
        rcases hB.un_zo y y' with h | h
        · rw [h, zero_mul]; exact sum_nonneg fun p _ => mul_nonneg (H0 p) (e0 y p)
        · rw [h, one_mul, ← hB.three_sum h (sY y hy y' hy') (g := fun p => H p * e1 y p) fun p e => by simp [e1, a_not e]]
          refine sum_le_sum fun p _ => sum_le_sum fun t _ => sum_le_sum fun u _ => ?_
          have c2 := (ends (A := A) (B := B) x y' u).2.2
          have r : 0 ≤ a B p t * a B t u := mul_nonneg (a_nonneg _ _) (a_nonneg _ _)
          have l1 : l B A p t ≤ 1 := by rcases l_zo (A := B) (B := A) p t with h | h <;> simp [h]
          calc _ ≤ H p * (wt A B x y y' p t u * 1) :=
                mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left l1 (wt_nonneg _ _ _ _ _ _)) (H0 p)
            _ = H p * e1 y p * (a B p t * a B t u) * (a B y' u * a A y' u * (1 - ind (x = u))) := by rw [wt]; ring
            _ ≤ _ := mul_le_mul_of_nonneg_left c2 (mul_nonneg (mul_nonneg (H0 p) (e0 y p)) r)
      calc _ ≤ ∑ y ∈ Y, ∑ y' ∈ Y, ∑ p, H p * e1 y p := sum_le_sum fun y hy => sum_le_sum fun y' hy' => a1 y hy y' hy'
        _ = Y.card * ∑ p, H p * ∑ y ∈ Y, e1 y p := by
            simp only [sum_const, nsmul_eq_mul, ← mul_sum]; congr 1
            rw [sum_comm]; simp only [mul_sum]
        _ ≤ Y.card * n2 A q H x := by
            refine mul_le_mul_of_nonneg_left (sum_le_sum fun p _ => ?_) (by positivity)
            rw [mul_comm]; exact mul_le_mul_of_nonneg_right (hA.ends_le hY p) (H0 p)
        _ ≤ _ := mul_le_mul_of_nonneg_right cY (hA.n2_nonneg H0 x)
    have light : ∑ y ∈ Y, ∑ y' ∈ Y, un B y y' * ∑ p, ∑ t, ∑ u, (1 - H p) * (wt A B x y y' p t u * l B A p t)
        ≤ (q + 1) * n2 A q (fun v => (1 - H v) * f A B v) x := by
      have h1 : ∀ p, 0 ≤ 1 - H p := fun p => by linarith [H1 p]
      calc _ ≤ ∑ y ∈ Y, ∑ y' ∈ Y, ∑ p, ∑ t, ∑ u, (1 - H p) * e1 y p * (l B A p t * (a B t u * e1 y' u)) :=
            sum_le_sum fun y _ => sum_le_sum fun y' _ => by
              have n0 : ∀ p t u, 0 ≤ (1 - H p) * (wt A B x y y' p t u * l B A p t) := fun p t u =>
                mul_nonneg (h1 p) (mul_nonneg (wt_nonneg _ _ _ _ _ _) (l_nonneg _ _))
              refine (mul_le_of_le_one_left (sum_nonneg fun p _ => sum_nonneg fun t _ => sum_nonneg fun u _ => n0 p t u)
                (by rcases hB.un_zo y y' with h | h <;> simp [h])).trans ?_
              refine sum_le_sum fun p _ => sum_le_sum fun t _ => sum_le_sum fun u _ => ?_
              have : (1 - H p) * (wt A B x y y' p t u * l B A p t)
                  = a B p t * ((1 - H p) * e1 y p * (l B A p t * (a B t u * e1 y' u))) := by simp only [wt, e1]; ring
              rw [this]
              exact mul_le_of_le_one_left (mul_nonneg (mul_nonneg (h1 p) (e0 _ _)) (mul_nonneg (l_nonneg _ _)
                (mul_nonneg (a_nonneg _ _) (e0 _ _)))) (a_le _ _)
        _ = ∑ p, (1 - H p) * (∑ y ∈ Y, e1 y p) * ∑ t, l B A p t * ∑ u, a B t u * ∑ y' ∈ Y, e1 y' u := by
            have C : ∀ p, ∑ y' ∈ Y, ∑ t, ∑ u, l B A p t * (a B t u * e1 y' u)
                = ∑ t, l B A p t * ∑ u, a B t u * ∑ y' ∈ Y, e1 y' u := fun p => by
              rw [sum_comm]; refine sum_congr rfl fun t _ => ?_
              rw [sum_comm, mul_sum]; refine sum_congr rfl fun u _ => ?_
              rw [mul_sum, mul_sum]
            rw [sum_congr rfl fun y (_ : y ∈ Y) => (sum_comm (s := Y) (t := (univ : Finset V))), sum_comm]
            refine sum_congr rfl fun p _ => ?_
            rw [← C p, mul_assoc, sum_mul (s := Y), mul_sum (s := Y)]
            refine sum_congr rfl fun y _ => ?_
            simp only [mul_sum, mul_assoc]
        _ ≤ ∑ p, (1 - H p) * d2 A q x p * ∑ t, l B A p t * (q + 1) := by
            have i1 : ∀ t, ∑ u, a B t u * ∑ y' ∈ Y, e1 y' u ≤ q + 1 := fun t => by
              rw [← hB.row t]
              exact sum_le_sum fun u _ => mul_le_of_le_one_right (a_nonneg _ _) ((hA.ends_le hY u).trans (hA.d2_le _ _))
            refine sum_le_sum fun p _ => mul_le_mul (mul_le_mul_of_nonneg_left (hA.ends_le hY p) (h1 p))
              (sum_le_sum fun t _ => mul_le_mul_of_nonneg_left (i1 t) (l_nonneg _ _)) ?_ (mul_nonneg (h1 p) (hA.d2_nonneg _ _))
            exact sum_nonneg fun t _ => mul_nonneg (l_nonneg _ _) (sum_nonneg fun u _ =>
              mul_nonneg (a_nonneg _ _) (sum_nonneg fun y _ => e0 _ _))
        _ = _ := by
            rw [n2, mul_sum]; refine sum_congr rfl fun p _ => ?_
            rw [← sum_mul, show ∑ i, l B A p i = f B A p from rfl, f_swap hA hB]; ring
    rw [split]; linarith
  linarith

end Quad
end Close

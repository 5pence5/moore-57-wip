import Close.Cost2
import Close.NumFar

/-!
# If no exchange of two vertices brings `B` closer to `A`, then `B` is far from `A`
-/

namespace Close

open Finset

variable {V : Type*} [Fintype V] [DecidableEq V]
variable {A B : SimpleGraph V} [DecidableRel A.Adj] [DecidableRel B.Adj] {s : V → Bool} {q : ℕ}

/-- neighbours of `x` in `A` that are neighbours of `z` in `B` -/
def cr (A B : SimpleGraph V) [DecidableRel A.Adj] [DecidableRel B.Adj] (x z : V) : ℤ := ∑ y, a A x y * a B z y

theorem cr_nonneg (x z : V) : 0 ≤ cr A B x z := sum_nonneg fun y _ => mul_nonneg (a_nonneg _ _) (a_nonneg _ _)

namespace Quad

theorem cr_self (hA : Quad A s q) (x : V) : cr A B x x = q + 1 - f A B x := by
  rw [← hA.row x, f, ← sum_sub_distrib]; exact sum_congr rfl fun y _ => by rw [l]; ring

theorem cr_add (hA : Quad A s q) (hB : Quad B s q) {x z : V} (h : x ≠ z) : cr A B x z + cr A B z z ≤ q + 2 := by
  have h1 : cr A B x z + cr A B z z ≤ ∑ y, (a B z y + a A x y * a A y z) := by
    rw [cr, cr, ← sum_add_distrib]
    refine sum_le_sum fun y _ => ?_
    rw [a_symm y z]
    rcases a_zo (G := A) x y with e1 | e1 <;> rcases a_zo (G := A) z y with e2 | e2 <;>
      rcases a_zo (G := B) z y with e3 | e3 <;> simp [e1, e2, e3]
  rw [sum_add_distrib, hB.row] at h1
  have h2 : cm A x z ≤ 1 := by rcases hA.cm_zo h with e | e <;> simp [e]
  rw [cm] at h2; linarith

theorem far (hA : Quad A s q) (hB : Quad B s q) (hq : 300 ≤ q) {T : ℤ} (hT : ∀ x, opp s (f A B) x = T)
    (hS : ∑ x, f A B x = 2 * T) (pos : 0 < T)
    (stable : ∀ x z, x ≠ z → s x = s z → cr A B x z + cr A B z x ≤ cr A B x x + cr A B z z) :
    (q : ℤ) ^ 3 ≤ 100 * T := by
  by_contra hlt
  rw [not_le] at hlt
  have hq' : (300 : ℤ) ≤ q := by exact_mod_cast hq
  have hqr : (300 : ℝ) ≤ q := by exact_mod_cast hq
  have hlr : 100 * (T : ℝ) < q ^ 3 := by exact_mod_cast hlt
  have q0 : (0 : ℤ) < q := by linarith
  set F := f A B
  have F0 : ∀ x, 0 ≤ F x := fun x => f_nonneg x
  have P0 : ∀ x, 0 ≤ Ph A q F x := fun x => add_nonneg (mul_nonneg q0.le (nb_nonneg F0 _)) (hA.n2_nonneg F0 _)
  have fl : ∀ x, 5 * F x < 2 * q → 299 * q ^ 2 * F x ≤ 500 * Ph A q F x := fun x h => by
    have h1 := flow hA hB x
    have h2 : 299 * (q : ℤ) ^ 2 ≤ 500 * (q ^ 2 - 1 - (q + 1) * F x) := by nlinarith
    have h3 := mul_le_mul_of_nonneg_right h2 (F0 x)
    simp only [Ph]; linarith
  by_cases hh : ∃ x, 2 * q ≤ 5 * F x
  swap
  · have r1 := fun x => hA.ring1 F x
    have r2 := fun x => hA.ring2 F hT x
    simp only [hT] at r1
    push Not at hh
    obtain ⟨x, hx⟩ : ∃ x, 1 ≤ F x := by
      by_contra h
      push Not at h
      have : ∑ x, F x = 0 := sum_eq_zero fun x _ => by have := h x; have := F0 x; omega
      omega
    have h1 : 299 * q ^ 2 * nb A F x ≤ 500 * nb A (Ph A q F) x := by
      simp only [nb, mul_sum]
      exact sum_le_sum fun y _ => by nlinarith [mul_le_mul_of_nonneg_left (fl y (hh y)) (a_nonneg (G := A) x y)]
    have h2 : 299 * q ^ 2 * n2 A q F x ≤ 500 * n2 A q (Ph A q F) x := by
      simp only [n2, mul_sum]
      exact sum_le_sum fun y _ => by nlinarith [mul_le_mul_of_nonneg_left (fl y (hh y)) (hA.d2_nonneg x y)]
    have h0 := fl x (hh x)
    rw [r1] at h1; rw [r2] at h2
    simp only [Ph] at h0
    exact far_light (T := T) (F1 := nb A F x) (F2 := n2 A q F x) (r := F x) hqr (by exact_mod_cast hx) (by exact_mod_cast nb_nonneg F0 x)
      (by exact_mod_cast hA.n2_nonneg F0 x) hlr (by exact_mod_cast h0) (by exact_mod_cast h1) (by exact_mod_cast h2)
  · -- `H` marks the vertices that lose many neighbours
    set H : V → ℤ := fun x => ind (2 * (q : ℤ) ≤ 5 * F x)
    have H01 : ∀ x, H x = 0 ∨ H x = 1 := fun x => by simp only [H, ind]; split_ifs <;> simp
    have H0 : ∀ x, 0 ≤ H x := fun x => by rcases H01 x with h | h <;> simp [h]
    have H1 : ∀ x, 0 ≤ 1 - H x := fun x => by rcases H01 x with h | h <;> simp [h]
    have Hh : ∀ x, H x = 1 → 2 * q ≤ 5 * F x := fun x h => by by_contra e; simp [H, ind, e] at h
    have Hl : ∀ x, H x = 0 → 5 * F x < 2 * q := fun x h => by by_contra e; simp [H, ind, not_lt.1 e] at h
    set n := ∑ x, H x
    have n1 : n * q ≤ 5 * T := by
      have : 2 * (n * q) ≤ ∑ x, 5 * F x := by
        rw [sum_mul, mul_sum]; exact sum_le_sum fun x _ => by
          rcases H01 x with h | h
          · rw [h]; linarith [F0 x]
          · rw [h]; linarith [Hh x h]
      rw [← mul_sum, hS] at this; linarith
    obtain ⟨x, hx, h5⟩ : ∃ x, H x = 1 ∧
        (q + 1) * (nb A H x ^ 2 + 2 * (n2 A q H x + (q + 1))) ≤ 6 * q * (q + 1) + 3 * n := by
      by_contra hno
      push Not at hno
      have sp := hA.spectral (by omega) H
      rw [show ∑ x, H x ^ 2 = n from sum_congr rfl fun x _ => by rcases H01 x with h | h <;> simp [h],
        show ∑ x, |H x| = n from sum_congr rfl fun x _ => abs_of_nonneg (H0 x)] at sp
      have e1 : ∑ x, H x * (n2 A q H x + (q + 1)) = ∑ x, nb A H x ^ 2 := by
        rw [sum_congr rfl fun x _ => (sq (nb A H x)), ← nb_sym]
        refine sum_congr rfl fun x _ => ?_
        rw [n2_eq]; rcases H01 x with h | h <;> rw [h] <;> ring
      have e2 : ∑ x, H x * nb A H x ^ 2 ≤ ∑ x, nb A H x ^ 2 :=
        sum_le_sum fun x _ => mul_le_of_le_one_left (sq_nonneg _) (by linarith [H1 x])
      have e3 : ∑ x, H x * (6 * q * (q + 1) + 3 * n) <
          ∑ x, H x * ((q + 1) * (nb A H x ^ 2 + 2 * (n2 A q H x + (q + 1)))) := by
        obtain ⟨x₀, hx₀⟩ := hh
        have hx₁ : H x₀ = 1 := ite_eq_left hx₀
        refine sum_lt_sum (fun x _ => ?_) ⟨x₀, mem_univ _, ?_⟩
        · rcases H01 x with h | h
          · simp [h]
          · rw [h, one_mul, one_mul]; exact (hno x h).le
        · rw [hx₁, one_mul, one_mul]; exact hno x₀ hx₁
      rw [← sum_mul] at e3
      have e4 : ∑ x, H x * ((q + 1) * (nb A H x ^ 2 + 2 * (n2 A q H x + (q + 1)))) =
          (q + 1) * (∑ x, H x * nb A H x ^ 2 + 2 * ∑ x, H x * (n2 A q H x + (q + 1))) := by
        rw [mul_sum (a := (2 : ℤ)), ← sum_add_distrib, mul_sum]; exact sum_congr rfl fun x _ => by ring
      rw [e4, e1] at e3
      have e5 := mul_le_mul_of_nonneg_left e2 (show (0 : ℤ) ≤ q + 1 by positivity)
      change n * _ < _ at e3
      nlinarith
    have a0 := nb_nonneg (G := A) H0 x
    have b0 := hA.n2_nonneg H0 x
    obtain ⟨g1, g2⟩ := far_deg (T := T) (n := n) (a := nb A H x) (b := n2 A q H x) hqr (by exact_mod_cast a0) (by exact_mod_cast b0) hlr
      (by exact_mod_cast n1) (by exact_mod_cast h5)
    -- light neighbours of `x`, and what is on them
    set ω : V → ℤ := fun y => a A x y * (1 - H y)
    have ω0 : ∀ y, 0 ≤ ω y := fun y => mul_nonneg (a_nonneg _ _) (H1 y)
    have ωa : ∀ y, ω y ≤ a A x y := fun y => mul_le_of_le_one_right (a_nonneg _ _) (by linarith [H0 y])
    have sω : ∑ y, ω y = q + 1 - nb A H x := by
      rw [nb, ← hA.row x, ← sum_sub_distrib]; exact sum_congr rfl fun y _ => by simp only [ω]; ring
    set S := (q : ℤ) + 1 - nb A H x
    have nx : nb A ω x = S := by
      rw [← sω]; exact sum_congr rfl fun y _ => by
        simp only [ω]; rcases a_zo (G := A) x y with h | h <;> simp [h]
    set P : V → ℤ := fun p => nb A ω p - S * ind (x = p)
    have Px : P x = 0 := by simp [P, ind, nx]
    have Pd : ∀ p, P p ≤ d2 A q x p := fun p => by
      by_cases e : x = p
      · rw [← e, Px]; exact hA.d2_nonneg x x
      · simp only [P, d2, ind, e, ite_false, mul_zero, zero_mul, sub_zero, nb, cm]
        exact sum_le_sum fun y _ => by
          rw [a_symm p y, mul_comm]; exact mul_le_mul_of_nonneg_right (ωa y) (a_nonneg _ _)
    have Pp : ∀ p, 0 ≤ P p := fun p => by
      by_cases e : x = p
      · rw [← e, Px]
      · simpa [P, ind, e] using nb_nonneg ω0 p
    have P01 : ∀ p, P p = 0 ∨ P p = 1 := fun p => by
      have := Pp p; have := (Pd p).trans (hA.d2_le x p); omega
    have sumP : ∀ φ : V → ℤ, ∑ p, P p * φ p = ∑ y, ω y * nb A φ y - S * φ x := fun φ => by
      rw [nb_sym, show S * φ x = ∑ p, S * ind (x = p) * φ p by simp [ind], ← sum_sub_distrib]
      exact sum_congr rfl fun p _ => by simp only [P]; ring
    have nbl : ∀ (g h : V → ℤ) (c : ℤ) v, nb A (fun w => g w - c * h w) v = nb A g v - c * nb A h v := fun g h c v => by
      simp only [nb, mul_sum, ← sum_sub_distrib]; exact sum_congr rfl fun _ _ => by ring
    have nn : ∀ (h : V → ℤ) v, nb A (nb A h) v = n2 A q h v + (q + 1) * h v := fun h v => by rw [n2_eq]; ring
    set W := ∑ y, ω y * F y
    set VS := ∑ p, P p * F p
    set V1 := ∑ p, P p * ((1 - H p) * F p)
    set G := ∑ y, ω y * n2 A q F y
    have i1 : ∑ y, ω y * nb A F y = VS + S * F x := by have := sumP F; linarith
    have i2 : ∑ p, P p * nb A F p = G + (q + 1) * W - S * nb A F x := by
      rw [sumP]; simp only [nn, mul_add, sum_add_distrib, G, W, mul_sum]
      congr 2; exact sum_congr rfl fun _ _ => by ring
    have i3 : ∑ p, P p * n2 A q F p = 2 * q * (VS + S * F x) + S * T - S * (n2 A q F x + (q + 1) * F x) - (q + 1) * VS := by
      have e1 : ∑ p, P p * nb A (nb A F) p = ∑ p, P p * n2 A q F p + (q + 1) * VS := by
        simp only [nn, mul_add, sum_add_distrib, VS, mul_sum]; congr 1; exact sum_congr rfl fun _ _ => by ring
      have e2 := sumP (nb A (nb A F))
      have e3 : ∑ y, ω y * nb A (nb A (nb A F)) y = 2 * q * ∑ y, ω y * nb A F y + S * T := by
        simp only [hA.nb3, hT, mul_add, sum_add_distrib, ← sum_mul, sω, mul_sum]; congr 1; exact sum_congr rfl fun _ _ => by ring
      rw [e3, i1, nn] at e2; linarith
    have gG : G ≤ T + (S - 1) * nb A F x - W := by
      have e1 : G = ∑ w, n2 A q ω w * F w := by
        simp only [G, n2, mul_sum, sum_mul]; rw [sum_comm]
        exact sum_congr rfl fun w _ => sum_congr rfl fun y _ => by rw [d2_symm]; ring
      have e2 : T + (S - 1) * nb A F x - W = ∑ w, (ind (s x ≠ s w) + (S - 1) * a A x w - ω w) * F w := by
        rw [← hT x]; simp only [opp, nb, W, mul_sum, ← sum_add_distrib, ← sum_sub_distrib]
        exact sum_congr rfl fun _ _ => by ring
      rw [e1, e2]
      refine sum_le_sum fun w _ => mul_le_mul_of_nonneg_right ?_ (F0 w)
      by_cases e : A.Adj x w
      · have hs : s x ≠ s w := hA.bip _ _ e
        rw [a_of e, show ind (s x ≠ s w) = 1 from ite_eq_left hs]
        have : n2 A q ω w ≤ ∑ y, (ω y - ind (w = y) * ω y) := sum_le_sum fun y _ => by
          by_cases e' : w = y
          · subst e'
            have : d2 A q w w = 0 := by simp [d2, ind, hA.cm_self]
            rw [this]; simp [ind]
          · simp only [ind, e', ite_false, zero_mul, sub_zero]
            exact mul_le_of_le_one_left (ω0 y) (hA.d2_le w y)
        rw [sum_sub_distrib, sω] at this
        have h3 : ∑ y, ind (w = y) * ω y = ω w := by simp [ind]
        linarith
      · have h1 := hA.cube x w
        have h2 : ω w = 0 := by simp [ω, a_not e]
        rw [a_not e] at h1
        rw [h2, a_not e]
        have : n2 A q ω w ≤ ∑ y, a A x y * cm A y w := sum_le_sum fun y _ => by
          rw [mul_comm, cm_symm]
          refine mul_le_mul (ωa y) ?_ (hA.d2_nonneg _ _) (a_nonneg _ _)
          rw [d2]; nlinarith [ind_nonneg (w = y)]
        linarith
    have W0 : 0 ≤ W := sum_nonneg fun y _ => mul_nonneg (ω0 y) (F0 y)
    have VS0 : 0 ≤ VS := sum_nonneg fun y _ => mul_nonneg (Pp y) (F0 y)
    have V0 : 0 ≤ V1 := sum_nonneg fun y _ => mul_nonneg (Pp y) (mul_nonneg (H1 y) (F0 y))
    have FH : ∀ v, F v ≤ (1 - H v) * F v + H v * (q + 1) := fun v => by
      rcases H01 v with h | h <;> rw [h]
      · linarith
      · linarith [f_le (B := B) hA v]
    have k1 : nb A F x ≤ W + nb A H x * (q + 1) := by
      simp only [nb, W, ω, sum_mul, ← sum_add_distrib]
      exact sum_le_sum fun y _ => by nlinarith [mul_le_mul_of_nonneg_left (FH y) (a_nonneg (G := A) x y)]
    have k2 : VS ≤ V1 + n2 A q H x * (q + 1) := by
      simp only [n2, VS, V1, sum_mul, ← sum_add_distrib]
      refine sum_le_sum fun p _ => ?_
      have h1 := mul_le_mul_of_nonneg_left (FH p) (Pp p)
      have h2 := mul_le_mul_of_nonneg_right (Pd p) (mul_nonneg (H0 p) (by positivity : (0 : ℤ) ≤ q + 1))
      linarith
    have k3 : VS ≤ n2 A q F x := sum_le_sum fun p _ => mul_le_mul_of_nonneg_right (Pd p) (F0 p)
    have LP : ∀ v, 299 * q ^ 2 * ((1 - H v) * F v) ≤ 500 * (q * nb A F v + n2 A q F v) := fun v => by
      rcases H01 v with h | h <;> rw [h]
      · have := fl v (Hl v h); simp only [Ph] at this; linarith
      · have := P0 v; simp only [Ph] at this; linarith
    have h1 : 299 * q ^ 2 * V1 ≤ 500 * (q * (T + q * W - nb A F x) + S * (q - 1) * F x + (q - 1) * VS + S * (T - n2 A q F x)) := by
      have e1 : 299 * q ^ 2 * V1 ≤ 500 * (q * ∑ p, P p * nb A F p + ∑ p, P p * n2 A q F p) := by
        simp only [V1, mul_sum, ← sum_add_distrib]
        exact sum_le_sum fun p _ => by linarith [mul_le_mul_of_nonneg_left (LP p) (Pp p)]
      have e2 := mul_le_mul_of_nonneg_left gG q0.le
      rw [i2, i3] at e1; linarith
    have h2 : 299 * q ^ 2 * W ≤ 500 * (q * (VS + S * F x) + T + (S - 1) * nb A F x - W) := by
      have e1 : 299 * q ^ 2 * W ≤ 500 * (q * ∑ y, ω y * nb A F y + G) := by
        simp only [W, G, mul_sum, ← sum_add_distrib]
        exact sum_le_sum fun y _ => by
          have := mul_le_mul_of_nonneg_left (LP y) (a_nonneg (G := A) x y)
          simp only [ω]; rcases H01 y with h | h <;> rw [h] at this ⊢ <;> linarith
      rw [i1] at e1; linarith
    -- the neighbours that lose few
    set Y : Finset V := univ.filter fun y => A.Adj x y ∧ H y = 0
    have hY : ∀ y ∈ Y, A.Adj x y := fun y hy => (mem_filter.1 hy).2.1
    have sY : ∀ g : V → ℤ, ∑ y ∈ Y, g y = ∑ y, ω y * g y := fun g => by
      rw [sum_filter]; refine sum_congr rfl fun y _ => ?_
      by_cases e : A.Adj x y <;> rcases H01 y with h | h <;> simp [ω, e, h, a]
    have cY : (Y.card : ℤ) = S := by
      have := sY fun _ => 1
      rw [sum_const, nsmul_eq_mul, mul_one] at this
      rw [this, ← sω]; exact sum_congr rfl fun y _ => by ring
    have wY : ∑ y ∈ Y, f A B y = W := sY _
    have czr : ∀ z, cz B z Y ≤ cr A B x z := fun z => by
      rw [cz, cr]
      calc _ = ∑ y ∈ Y, a A x y * a B z y := sum_congr rfl fun y hy => by rw [a_of (hY y hy), one_mul]
        _ ≤ _ := sum_le_sum_of_subset_of_nonneg (subset_univ _) fun y _ _ => mul_nonneg (a_nonneg _ _) (a_nonneg _ _)
    have hne : (univ.erase x).Nonempty := by
      obtain ⟨y, hy⟩ := (A.degree_pos_iff_exists_adj x).1 (by rw [hA.deg]; omega)
      exact ⟨y, by simpa using hy.ne'⟩
    obtain ⟨z, hz, hmax⟩ := exists_max_image (univ.erase x) (fun z => cz B z Y) hne
    have hzx : z ≠ x := (mem_erase.1 hz).1
    have M0 := cz_nonneg (B := B) z Y
    have hr := Hh x hx
    have hM : 2 * cz B z Y ≤ 2 * (q + 1) + 1 - F x := by
      by_cases e : s x = s z
      · have k1 := stable x z (Ne.symm hzx) e
        have k2 := cr_add hA hB (Ne.symm hzx)
        have k3 := cr_self (B := B) hA x
        have k4 := cr_nonneg (A := A) (B := B) z x
        have k5 := czr z
        have k6 : F x = f A B x := rfl
        linarith
      · have : cz B z Y = 0 := sum_eq_zero fun y hy => a_not fun e' => e (by
          rw [hA.side (hY y hy).symm, hB.side e'.symm])
        rw [this]; linarith [f_le (B := B) hA x]
    have u1 := U_first hA hB hY (fun z' h => hmax z' (mem_erase.2 ⟨h, mem_univ _⟩)) M0
    have u2 := U_second hA hB hY hzx
    rw [cY, wY] at u1 u2
    -- `K` marks the heavy vertices and those not on a light neighbour of `x`
    set K : V → ℤ := fun p => 1 - P p * (1 - H p)
    have K01 : ∀ p, K p = 0 ∨ K p = 1 := fun p => by
      simp only [K]; rcases P01 p with h | h <;> rcases H01 p with h' | h' <;> simp [h, h']
    have u3 := hA.cost3 hB K01 hY
    have hk : ∑ y ∈ Y, hv A K x y ≤ n2 A q H x := by
      refine le_trans (sum_le_sum fun y hy => ?_) (hA.hv_sum H0 hY)
      refine sum_le_sum fun p _ => ?_
      by_cases e1 : A.Adj y p
      · by_cases e2 : x = p
        · simp [ind, e2]
        · have : P p = 1 := by
            refine (P01 p).resolve_left fun h => ?_
            have h3 : ω y ≤ nb A ω p := nb_ge ω0 e1.symm
            have h4 : ω y = 1 := by simp [ω, a_of (hY y hy), (mem_filter.1 hy).2.2]
            simp only [P, ind, e2, ite_false, mul_zero, sub_zero] at h
            omega
          simp [K, this]
      · simp [a_not e1]
    have hg : ∑ t, (f A B t + 1) * gt A B q K x t ≤ (q + 2) * V1 := by
      have e0 : ∀ p, d2 A q x p * (1 - K p) = P p * (1 - H p) := fun p => by
        have := Pd p; have := hA.d2_le x p
        simp only [K]; rcases P01 p with h | h
        · simp [h]
        · rw [show d2 A q x p = 1 by omega, h]; ring
      have e1 : ∑ t, gt A B q K x t = V1 := by
        simp only [gt]; rw [sum_comm]
        refine sum_congr rfl fun p _ => ?_
        rw [← mul_sum, e0, hA.row_l hB]; ring
      rw [← e1, mul_sum]
      refine sum_le_sum fun t _ => mul_le_mul_of_nonneg_right (by linarith [f_le (B := B) hA t]) ?_
      exact sum_nonneg fun p _ => by rw [e0]; exact mul_nonneg (mul_nonneg (Pp p) (H1 p)) (l_nonneg _ _)
    have u4 : U B Y * (q - 1) ≤ 2 * (q + 1) * (W + n2 A q H x) + (q + 2) * V1 := by
      rw [wY] at u3
      have := mul_le_mul_of_nonneg_left hk (by positivity : (0 : ℤ) ≤ 2 * (q + 1))
      linarith
    have k4 := (czr x).trans_eq (cr_self (B := B) hA x)
    exact far_final (T := T) (W := W) (V := V1) (a := nb A H x) (b := n2 A q H x) (r := F x) (M := cz B z Y) (U := U B Y) (F1 := nb A F x)
      (F2 := n2 A q F x) (VS := VS) (S := S) (cx := cz B x Y) hqr (by exact_mod_cast pos.le) hlr (by exact_mod_cast W0) (by exact_mod_cast V0)
      (by exact_mod_cast a0) (by exact_mod_cast b0) g1 g2 (by exact_mod_cast hr) (by exact_mod_cast f_le (B := B) hA x) (by exact_mod_cast M0)
      (by exact_mod_cast hM) (by simp only [S]; push_cast; ring) (by exact_mod_cast nb_nonneg F0 x) (by exact_mod_cast VS0) (by exact_mod_cast k1)
      (by exact_mod_cast k2) (by exact_mod_cast k3) (by exact_mod_cast h1) (by exact_mod_cast h2) (by exact_mod_cast cz_nonneg x Y)
      (by exact_mod_cast k4) (by exact_mod_cast u1) (by exact_mod_cast u2) (by exact_mod_cast u4)

end Quad
end Close

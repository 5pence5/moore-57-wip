import Close.Pairs
import Close.Numbers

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

theorem far (hA : Quad A s q) (hB : Quad B s q) (hq : 100000 ≤ q) {T : ℤ} (hT : ∀ x, opp s (f A B) x = T)
    (hS : ∑ x, f A B x = 2 * T) (pos : 0 < T)
    (stable : ∀ x z, x ≠ z → s x = s z → cr A B x z + cr A B z x ≤ cr A B x x + cr A B z z) :
    (q : ℤ) ^ 3 ≤ 150 * T := by
  by_contra hlt
  rw [not_le] at hlt
  have hq' : (100000 : ℤ) ≤ q := by exact_mod_cast hq
  have q0 : (0 : ℤ) < q := by linarith
  set F := f A B
  have F0 : ∀ x, 0 ≤ F x := fun x => f_nonneg x
  have P0 : ∀ x, 0 ≤ Ph A q F x := fun x => add_nonneg (mul_nonneg q0.le (nb_nonneg F0 _)) (hA.n2_nonneg F0 _)
  have fl : ∀ x, 5 * F x < q → 79 * q ^ 2 * F x ≤ 100 * Ph A q F x := fun x h => by
    have h1 := flow hA hB x
    have h2 : 79 * (q : ℤ) ^ 2 ≤ 100 * (q ^ 2 - 1 - (q + 1) * F x) := by nlinarith
    have h3 := mul_le_mul_of_nonneg_right h2 (F0 x)
    simp only [Ph]; linarith
  have r1 := fun x => hA.ring1 F x
  have r2 := fun x => hA.ring2 F hT x
  simp only [hT] at r1
  by_cases hh : ∃ x, q ≤ 5 * F x
  swap
  · push Not at hh
    obtain ⟨x, hx⟩ : ∃ x, 1 ≤ F x := by
      by_contra h
      push Not at h
      have : ∑ x, F x = 0 := sum_eq_zero fun x _ => by have := h x; have := F0 x; omega
      omega
    have h1 : 79 * q ^ 2 * nb A F x ≤ 100 * nb A (Ph A q F) x := by
      simp only [nb, mul_sum]
      exact sum_le_sum fun y _ => by nlinarith [mul_le_mul_of_nonneg_left (fl y (hh y)) (a_nonneg (G := A) x y)]
    have h2 : 79 * q ^ 2 * n2 A q F x ≤ 100 * n2 A q (Ph A q F) x := by
      simp only [n2, mul_sum]
      exact sum_le_sum fun y _ => by nlinarith [mul_le_mul_of_nonneg_left (fl y (hh y)) (hA.d2_nonneg x y)]
    have h0 := fl x (hh x)
    rw [r1] at h1; rw [r2] at h2
    exact num_light hq' hx (nb_nonneg F0 x) (hA.n2_nonneg F0 x) hlt h0 h1 h2
  · -- `H` marks the vertices that lose many neighbours
    set H : V → ℤ := fun x => ind ((q : ℤ) ≤ 5 * F x)
    have H01 : ∀ x, H x = 0 ∨ H x = 1 := fun x => by simp only [H, ind]; split_ifs <;> simp
    have H0 : ∀ x, 0 ≤ H x := fun x => by rcases H01 x with h | h <;> simp [h]
    have H1 : ∀ x, H x ≤ 1 := fun x => by rcases H01 x with h | h <;> simp [h]
    have Hh : ∀ x, H x = 1 → q ≤ 5 * F x := fun x h => by by_contra e; simp [H, ind, e] at h
    have Hl : ∀ x, H x = 0 → 5 * F x < q := fun x h => by by_contra e; simp [H, ind, not_lt.1 e] at h
    set n := ∑ x, H x
    have n1 : n * q ≤ 10 * T := by
      have : n * q ≤ ∑ x, 5 * F x := by
        rw [sum_mul]; exact sum_le_sum fun x _ => by
          rcases H01 x with h | h
          · rw [h]; linarith [F0 x]
          · rw [h]; linarith [Hh x h]
      rw [← mul_sum, hS] at this; linarith
    obtain ⟨x, hx, h5⟩ : ∃ x, H x = 1 ∧
        (q + 1) * (nb A H x ^ 2 + n2 A q H x + (q + 1)) ≤ 4 * q * (q + 1) + 2 * n := by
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
        sum_le_sum fun x _ => mul_le_of_le_one_left (sq_nonneg _) (H1 x)
      have e3 : ∑ x, H x * (4 * q * (q + 1) + 2 * n) <
          ∑ x, H x * ((q + 1) * (nb A H x ^ 2 + n2 A q H x + (q + 1))) := by
        obtain ⟨x₀, hx₀⟩ := hh
        have hx₁ : H x₀ = 1 := ite_eq_left hx₀
        refine sum_lt_sum (fun x _ => ?_) ⟨x₀, mem_univ _, ?_⟩
        · rcases H01 x with h | h
          · simp [h]
          · rw [h, one_mul, one_mul]; exact (hno x h).le
        · rw [hx₁, one_mul, one_mul]; exact hno x₀ hx₁
      rw [← sum_mul] at e3
      have e4 : ∑ x, H x * ((q + 1) * (nb A H x ^ 2 + n2 A q H x + (q + 1))) =
          (q + 1) * (∑ x, H x * nb A H x ^ 2 + ∑ x, H x * (n2 A q H x + (q + 1))) := by
        rw [← sum_add_distrib, mul_sum]; exact sum_congr rfl fun x _ => by ring
      rw [e4, e1] at e3
      have e5 := mul_le_mul_of_nonneg_left e2 (show (0 : ℤ) ≤ q + 1 by positivity)
      change n * _ < _ at e3
      nlinarith
    have a0 := nb_nonneg (G := A) H0 x
    have b0 := hA.n2_nonneg H0 x
    obtain ⟨g1, g2⟩ := num_deg hq' a0 b0 hlt n1 h5
    have g3 : 100 * n2 A q H x ≤ 314 * q := by nlinarith [sq_nonneg (nb A H x)]
    set L : V → ℤ := fun v => (1 - H v) * F v
    have L0 : ∀ v, 0 ≤ L v := fun v => mul_nonneg (by linarith [H1 v]) (F0 v)
    have FL : ∀ v, F v ≤ L v + H v * (q + 1) := fun v => by
      simp only [L]; rcases H01 v with h | h <;> rw [h]
      · linarith
      · linarith [f_le (B := B) hA v]
    have LP : ∀ v, 79 * q ^ 2 * L v ≤ 100 * Ph A q F v := fun v => by
      simp only [L]; rcases H01 v with h | h <;> rw [h]
      · linarith [fl v (Hl v h)]
      · linarith [P0 v]
    have f1 : nb A F x ≤ nb A L x + nb A H x * (q + 1) := by
      simp only [nb, sum_mul, ← sum_add_distrib]
      exact sum_le_sum fun y _ => by nlinarith [mul_le_mul_of_nonneg_left (FL y) (a_nonneg (G := A) x y)]
    have f2 : n2 A q F x ≤ n2 A q L x + n2 A q H x * (q + 1) := by
      simp only [n2, sum_mul, ← sum_add_distrib]
      exact sum_le_sum fun y _ => by nlinarith [mul_le_mul_of_nonneg_left (FL y) (hA.d2_nonneg x y)]
    have f1' : nb A F x ≤ (q + 1) ^ 2 := by
      calc _ ≤ ∑ y, a A x y * (q + 1) := sum_le_sum fun y _ =>
            mul_le_mul_of_nonneg_left (f_le (B := B) hA y) (a_nonneg _ _)
        _ = _ := by rw [← sum_mul, hA.row]; ring
    have h1 : 79 * q ^ 2 * nb A L x ≤ 100 * nb A (Ph A q F) x := by
      simp only [nb, mul_sum]
      exact sum_le_sum fun y _ => by nlinarith [mul_le_mul_of_nonneg_left (LP y) (a_nonneg (G := A) x y)]
    have h2 : 79 * q ^ 2 * n2 A q L x ≤ 100 * n2 A q (Ph A q F) x := by
      simp only [n2, mul_sum]
      exact sum_le_sum fun y _ => by nlinarith [mul_le_mul_of_nonneg_left (LP y) (hA.d2_nonneg x y)]
    rw [r1] at h1; rw [r2] at h2
    obtain ⟨g4, g5⟩ := num_sums hq' a0 b0 hlt g2 g3 (f_le (B := B) hA x) (nb_nonneg F0 x) (hA.n2_nonneg F0 x)
      f1 f2 f1' h1 h2
    -- the neighbours that lose few
    set Y : Finset V := univ.filter fun y => A.Adj x y ∧ H y = 0
    have hY : ∀ y ∈ Y, A.Adj x y := fun y hy => (mem_filter.1 hy).2.1
    have sY : ∀ g : V → ℤ, ∑ y ∈ Y, g y = ∑ y, a A x y * ((1 - H y) * g y) := fun g => by
      rw [sum_filter]; refine sum_congr rfl fun y _ => ?_
      by_cases e : A.Adj x y <;> rcases H01 y with h | h <;> simp [e, h, a]
    have cY : (Y.card : ℤ) = q + 1 - nb A H x := by
      have := sY fun _ => 1
      rw [sum_const, nsmul_eq_mul, mul_one] at this
      rw [this, nb, ← hA.row x, ← sum_sub_distrib]; exact sum_congr rfl fun y _ => by ring
    have wY : ∑ y ∈ Y, f A B y = nb A L x := sY _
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
    have u3 := cost hA hB hY H0 H1 (m := 2 * ((q - 1) / 5)) fun y hy => by
      have := Hl y (mem_filter.1 hy).2.2
      have : F y = f A B y := rfl
      omega
    rw [cY, wY] at u1 u2
    have U0 : 0 ≤ U B Y := sum_nonneg fun y _ => sum_nonneg fun y' _ => hB.un_nonneg _ _
    have u4 : U B Y * (5 * q - 5 - 2 * q) ≤ 10 * (q + 1) * (n2 A q H x + n2 A q L x) := by
      have : 5 * (2 * (((q : ℤ) - 1) / 5)) ≤ 2 * q := by omega
      have := mul_le_mul_of_nonneg_left this U0
      change _ ≤ 2 * ((q : ℤ) + 1) * (n2 A q H x + n2 A q L x) at u3
      linarith
    have k3 := (czr x).trans_eq (cr_self (B := B) hA x)
    exact num_final hq' a0 M0 (nb_nonneg L0 x) (cz_nonneg x Y) g2 g3 g4 g5 hr k3 hM u1 u2 u4

end Quad
end Close

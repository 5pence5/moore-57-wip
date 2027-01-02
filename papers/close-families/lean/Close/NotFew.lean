import Close.Classical
import Close.NumReg

/-!
# In a regular quadrangle, `T ≤ (2-ε)q³` forces `Σ f²` to be large
-/

namespace Close

open Finset

set_option maxHeartbeats 1600000 in
/-- **In a regular quadrangle every small `T` comes from heavy vertices.** -/
theorem regular_not_few {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) : ∃ κ > 0, ∃ Q : ℝ, ∀ {V : Type*} [Fintype V] [DecidableEq V]
    {A B : SimpleGraph V} [DecidableRel A.Adj] [DecidableRel B.Adj] {s : V → Bool} {q : ℕ} {T : ℤ},
    Quad A s q → Quad B s q → Regular A → Q ≤ q → 1 ≤ q → ∑ x, f A B x = 2 * T → (q : ℝ) ^ 3 ≤ 150 * T →
    (T : ℝ) ≤ (2 - ε) * q ^ 3 → κ * q ^ 4 < ((∑ x, f A B x ^ 2 : ℤ) : ℝ) := by
  classical
  obtain ⟨κ, hκ, Q, h⟩ := few (η := ε / 8) (by positivity)
  refine ⟨min κ 1, lt_min hκ one_pos, max Q (300000 / ε ^ 2), fun {V} _ _ {A B} _ _ {s q T} hA hB hr hQ h1 hT hT1 hT2 => ?_⟩
  by_contra hF
  rw [not_lt] at hF
  have q0 : 0 < q := h1
  have qr : (0 : ℝ) < q := by exact_mod_cast q0
  have q4 : (0 : ℝ) < (q : ℝ) ^ 4 := by positivity
  have hF1 := hF.trans (mul_le_mul_of_nonneg_right (min_le_left κ 1) q4.le)
  have hF2 := hF.trans (mul_le_mul_of_nonneg_right (min_le_right κ 1) q4.le)
  obtain ⟨hz, hM⟩ := h hA hB ((le_max_left _ _).trans hQ) h1 hT hT1 (by nlinarith [pow_pos qr 3]) hF1
  have T0 : (0 : ℝ) ≤ T := by nlinarith [pow_pos qr 3]
  have hV : Nonempty V := by
    by_contra e
    rw [not_nonempty_iff] at e
    have : T = 0 := by simpa using hT
    rw [this] at hT1; simp at hT1; linarith [pow_pos qr 3]
  have cV : (Fintype.card V : ℤ) = 2 * ((q + 1) * (q ^ 2 + 1)) := by
    have := sum_sd (s := s) (fun _ : V => (1 : ℤ))
    rw [hA.sz, hA.sz] at this; simp at this; linarith
  have ex1 : ∀ w, f A B w ≠ 0 → ∃ p, l B A p w = 1 := fun w hw => by
    rw [← hA.col_l hB] at hw
    obtain ⟨p, -, hp⟩ := exists_ne_zero_of_sum_ne_zero hw
    exact ⟨p, (l_zo p w).resolve_left hp⟩
  have ex2 : ∀ t, f A B t = 1 → ∃ x, l A B x t = 1 := fun t ht => by
    obtain ⟨p, -, hp⟩ := exists_ne_zero_of_sum_ne_zero (show ∑ x, l A B t x ≠ 0 from by rw [show ∑ x, l A B t x = f A B t from rfl, ht]; norm_num)
    exact ⟨p, by rw [l_symm]; exact (l_zo t p).resolve_left hp⟩
  have exU : ∀ w, ∃ p, f A B w ≠ 0 → l B A p w = 1 := fun w => by
    by_cases e : f A B w ≠ 0
    · obtain ⟨p, hp⟩ := ex1 w e; exact ⟨p, fun _ => hp⟩
    · exact ⟨w, fun h => absurd h e⟩
  have exX : ∀ t, ∃ x, f A B t = 1 → l A B x t = 1 := fun t => by
    by_cases e : f A B t = 1
    · obtain ⟨p, hp⟩ := ex2 t e; exact ⟨p, fun _ => hp⟩
    · exact ⟨t, fun h => absurd h e⟩
  choose U hU using exU
  choose X hX using exX
  have hX' : ∀ t x, f A B t = 1 → l A B x t = 1 → x = X t := fun t x ht hx => by
    by_contra e
    have h2 := hX t ht
    have : l A B t x + l A B t (X t) ≤ f A B t := by
      rw [f]; exact add_le_sum (fun i _ => l_nonneg t i) (mem_univ _) (mem_univ _) e
    rw [l_symm t x, l_symm t (X t), hx, h2, ht] at this; norm_num at this
  set P : V → V → ℤ := fun w v => ind (w = v ∨ Col A w v ∨ U w = U v)
  have P01 : ∀ w v, P w v = 0 ∨ P w v = 1 := fun w v => by simp only [P, ind]; split_ifs <;> simp
  set D := co A B q U
  have D0 : ∀ w v, 0 ≤ D w v := fun w v => co_nonneg w v
  set CC : V → V → ℤ := fun w v => ∑ t, ∑ m, gd A B q U w t * gd A B q U v t * (gd A B q U w m * gd A B q U v m) * kk A B X t m
  have CC0 : ∀ w v, 0 ≤ CC w v := fun w v => sum_nonneg fun t _ => sum_nonneg fun m _ =>
    mul_nonneg (mul_nonneg (mul_nonneg (gd_nonneg _ _) (gd_nonneg _ _)) (mul_nonneg (gd_nonneg _ _) (gd_nonneg _ _))) (kk_nonneg _ _)
  have lo := hA.left_out hU hB P (fun w v => ind_le _) (fun w v h => by by_contra e; exact h (by simp only [P, ind, e, ite_false]))
  have gm := hA.good_many hU
  have ks := hA.kk_sum (B := B) (U := U) (X := X)
  have kl := hA.kk_le (B := B) hX
  have cs := Quad.co_sum (A := A) (B := B) (q := q) (U := U)
  set n1 := ∑ t, ind (f A B t = 1)
  set g := ∑ t, ∑ w, gd A B q U w t
  set SD := ∑ w, ∑ v, D w v
  set Ex := ∑ w, ∑ v, P w v * D w v
  have gt : ∀ t, ∑ w, gd A B q U w t ≤ ind (f A B t = 1) * (q * (q + 1)) := fun t => by
    rw [← hA.d2_col t, mul_sum]; exact sum_le_sum fun w _ => gd_le' hA w t
  have gt0 : ∀ t, 0 ≤ ∑ w, gd A B q U w t := fun t => sum_nonneg fun w _ => gd_nonneg _ _
  have i2 : ∀ t, ind (f A B t = 1) ^ 2 = ind (f A B t = 1) := fun t => by simp only [ind]; split_ifs <;> simp
  have hb : g ^ 2 ≤ n1 * SD := by
    have := sum_mul_sq_le_sq_mul_sq univ (fun t => ind (f A B t = 1)) fun t => ∑ w, gd A B q U w t
    simp only [i2] at this
    rw [show SD = _ from cs]
    refine le_trans (le_of_eq ?_) this
    congr 1; refine sum_congr rfl fun t _ => ?_
    by_cases e : f A B t = 1
    · simp [ind, e]
    · have h1 := gt t; have h2 := gt0 t
      simp only [ind, e, ite_false, zero_mul] at h1 ⊢; linarith
  have hc : SD ≤ n1 * (q * (q + 1)) ^ 2 := by
    rw [show SD = _ from cs, sum_mul]
    refine sum_le_sum fun t _ => ?_
    have := pow_le_pow_left₀ (gt0 t) (gt t) 2
    rwa [mul_pow, i2] at this
  have he : (SD - Ex) ^ 2 ≤ (Fintype.card V : ℤ) ^ 2 * (SD + 2 * (Fintype.card V : ℤ) ^ 2 + (q + 1) ^ 2 * ∑ t, ∑ m, kk A B X t m) := by
    have e1 : SD - Ex = ∑ r : V × V, 1 * ((1 - P r.1 r.2) * D r.1 r.2) := by
      rw [Fintype.sum_prod_type]; simp only [SD, Ex, ← sum_sub_distrib]
      exact sum_congr rfl fun w _ => sum_congr rfl fun v _ => by ring
    have c1 := sum_mul_sq_le_sq_mul_sq (univ : Finset (V × V)) (fun _ => (1 : ℤ)) fun r => (1 - P r.1 r.2) * D r.1 r.2
    have c2 : ∑ _r : V × V, (1 : ℤ) ^ 2 = (Fintype.card V : ℤ) ^ 2 := by simp [sq]
    have c3 : ∑ r : V × V, ((1 - P r.1 r.2) * D r.1 r.2) ^ 2 ≤ ∑ r : V × V, (D r.1 r.2 + 2 + CC r.1 r.2) := by
      refine sum_le_sum fun r _ => ?_
      obtain ⟨w, v⟩ := r
      have d0 := D0 w v; have cc := CC0 w v
      rcases P01 w v with h | h
      · simp only [h, sub_zero, one_mul]
        have hn : ¬ (w = v ∨ Col A w v ∨ U w = U v) := fun e => by simp only [P, ind, e, ite_true] at h; norm_num at h
        push Not at hn
        exact hA.co_sq hr hX' hn.1 hn.2.1 hn.2.2
      · simp only [h]; norm_num; positivity
    rw [e1]
    refine c1.trans ?_
    rw [c2]
    refine mul_le_mul_of_nonneg_left (c3.trans ?_) (sq_nonneg _)
    rw [sum_add_distrib, sum_add_distrib, Fintype.sum_prod_type, Fintype.sum_prod_type (f := fun r => CC r.1 r.2)]
    have : ∑ _r : V × V, (2 : ℤ) = 2 * (Fintype.card V : ℤ) ^ 2 := by simp [sq]; ring
    rw [this]; linarith
  have h0 : 2 * ((Fintype.card V : ℤ) - ∑ x, ind (f A B x = 0)) - n1 ≤ 2 * T := by
    have : ∑ x : V, (2 * (1 - ind (f A B x = 0)) - ind (f A B x = 1)) ≤ ∑ x, f A B x := sum_le_sum fun x _ => by
      have := f_nonneg (A := A) (B := B) x
      simp only [ind]; split_ifs <;> omega
    rw [hT, sum_sub_distrib, ← mul_sum, sum_sub_distrib] at this
    have e : ∑ _x : V, (1 : ℤ) = Fintype.card V := by simp
    rw [e] at this; linarith
  have hnN : n1 ≤ Fintype.card V := (sum_le_sum fun t _ => ind_le _).trans (by simp)
  have hn0 : 0 ≤ n1 := sum_nonneg fun t _ => ind_nonneg _
  have sT : ∀ b, sd s b (f A B) = T := fun b => by have := hA.sides (B := B) q0 b; omega
  have hg := (abs_le.1 (hA.mix2 q0 (f A B) (f A B))).2
  have eg : ∑ x, f A B x * sameS s (f A B) x = 2 * T * T := by
    rw [← hT, sum_mul]; exact sum_congr rfl fun x _ => by rw [sameS, sT]
  rw [eg] at hg
  have cR : ((Fintype.card V : ℤ) : ℝ) = 2 * ((q + 1) * (q ^ 2 + 1)) := by rw [cV]; push_cast; ring
  have q5 : (300000 : ℝ) ≤ q := by
    refine le_trans ?_ ((le_max_right _ _).trans hQ)
    rw [le_div_iff₀ (by positivity)]; nlinarith
  have q2 : (q : ℝ) ^ 2 * 300000 ≤ q ^ 3 := by nlinarith [pow_pos qr 2]
  refine num_reg (z := ((∑ x, ind (f A B x = 0) : ℤ) : ℝ)) (M := (miss A B q : ℝ)) (n1 := (n1 : ℝ)) (g := (g : ℝ))
    (SD := (SD : ℝ)) (Ex := (Ex : ℝ)) (N := ((Fintype.card V : ℤ) : ℝ)) (KK := ((∑ t, ∑ m, kk A B X t m : ℤ) : ℝ))
    (FN := ((∑ x, f A B x * n2 A q (f A B) x : ℤ) : ℝ)) (F2 := ((∑ x, f A B x ^ 2 : ℤ) : ℝ))
    hε hε1 ((le_max_right _ _).trans hQ) T0 hT2 (by exact_mod_cast (sum_nonneg fun x _ => sq_nonneg (f A B x) : (0 : ℤ) ≤ ∑ x, f A B x ^ 2))
    (by linarith) hz hM (by exact_mod_cast hn0) (by exact_mod_cast hnN) ?_ ?_ (by exact_mod_cast h0) (by exact_mod_cast gm)
    (by exact_mod_cast hb) (by exact_mod_cast hc) (by exact_mod_cast lo) (by exact_mod_cast he) (by exact_mod_cast kl) ?_
  · rw [cR]; nlinarith
  · rw [cR]; nlinarith
  · push_cast at hg ⊢; linarith

end Close

import ExtremalCovers.Angles

/-! The reduced polynomial in `t = x^2` and the arithmetic of its integer roots. -/

open Polynomial

namespace ExtremalCovers

/-- reduced tree polynomial in `t = x^2` -/
noncomputable def AA (q α β : ℤ) : ℕ → ℤ[X]
  | 0 => 1
  | 1 => X - C α
  | 2 => (X - C (2 * q)) * (X - C α) - C β
  | j + 3 => (X - C (2 * q)) * AA q α β (j + 2) - C (q ^ 2) * AA q α β (j + 1)

lemma AA_monic (q α β : ℤ) (j : ℕ) : (AA q α β j).Monic ∧ (AA q α β j).natDegree = j := by
  induction j using Nat.strong_induction_on with
  | _ j ih =>
    match j with
    | 0 => simp [AA]
    | 1 => exact ⟨monic_X_sub_C _, natDegree_X_sub_C _⟩
    | 2 =>
      have h : ((X - C (2 * q)) * (X - C α)).Monic := (monic_X_sub_C _).mul (monic_X_sub_C _)
      have d : ((X - C (2 * q)) * (X - C α)).natDegree = 2 := by
        rw [(monic_X_sub_C _).natDegree_mul (monic_X_sub_C _), natDegree_X_sub_C, natDegree_X_sub_C]
      have l : (C β).degree < ((X - C (2 * q)) * (X - C α)).degree := by
        rw [degree_eq_natDegree h.ne_zero, d]
        exact degree_C_le.trans_lt (by norm_num)
      refine ⟨h.sub_of_left l, ?_⟩
      rw [AA, natDegree_sub_C, d]
    | j + 3 =>
      obtain ⟨m2, d2⟩ := ih (j + 2) (by omega)
      obtain ⟨m1, d1⟩ := ih (j + 1) (by omega)
      have h := (monic_X_sub_C (2 * q)).mul m2
      have d : ((X - C (2 * q)) * AA q α β (j + 2)).natDegree = j + 3 := by
        rw [(monic_X_sub_C _).natDegree_mul m2, natDegree_X_sub_C, d2]; omega
      have l' : (C (q ^ 2) * AA q α β (j + 1)).natDegree < j + 3 :=
        (natDegree_C_mul_le _ _).trans_lt (by omega)
      have l : (C (q ^ 2) * AA q α β (j + 1)).degree < ((X - C (2 * q)) * AA q α β (j + 2)).degree := by
        apply degree_lt_degree; omega
      refine ⟨h.sub_of_left l, ?_⟩
      rw [AA, natDegree_sub_eq_left_of_natDegree_lt (by omega), d]

lemma AA_one (q α β : ℤ) (y : ℝ) : aeval y (AA q α β 1) = y - α := by
  rw [AA, map_sub, aeval_X, aeval_C]; rfl
lemma AA_two (q α β : ℤ) (y : ℝ) : aeval y (AA q α β 2) = (y - 2 * q) * (y - α) - β := by
  simp only [AA, map_sub, map_mul, aeval_X, aeval_C, algebraMap_int_eq, Int.coe_castRingHom]
  push_cast; ring
lemma AA_rec (q α β : ℤ) (y : ℝ) (j : ℕ) : aeval y (AA q α β (j + 3))
    = (y - 2 * q) * aeval y (AA q α β (j + 2)) - q ^ 2 * aeval y (AA q α β (j + 1)) := by
  rw [AA, map_sub, map_mul (aeval y) (X - C (2 * q)), map_mul (aeval y) (C (q ^ 2)), map_sub, aeval_X,
    aeval_C, aeval_C]
  simp only [algebraMap_int_eq, Int.coe_castRingHom]
  push_cast; ring

lemma ev_one' (q x : ℝ) : ev q x (0 + 1) = x := ev_one q x

lemma AA_even (q : ℤ) (x : ℝ) (j : ℕ) :
    ev q x (2 * (j + 1)) = aeval (x ^ 2) (AA q (q + 1) (q * (q + 1)) (j + 1)) := by
  have hev : ∀ i, ev q x (i + 2) = x * ev q x (i + 1) - bb q i * ev q x i := ev_succ q x
  induction j using Nat.strong_induction_on with
  | _ j ih =>
    match j with
    | 0 =>
      rw [zero_add, AA_one, show 2 * 1 = 0 + 2 from rfl]
      simp only [hev, ev_zero, ev_one', bb]; push_cast; ring
    | 1 =>
      rw [show 1 + 1 = 2 from rfl, AA_two, show 2 * 2 = 2 + 2 from rfl]
      simp only [hev, show ev q x 2 = x * ev q x 1 - bb q 0 * ev q x 0 from hev 0, ev_zero, ev_one, ev_one', bb]; push_cast; ring
    | j + 2 =>
      have a := ih (j + 1) (by omega)
      have b := ih j (by omega)
      rw [show 2 * (j + 1 + 1) = 2 * j + 2 + 2 by ring] at a
      rw [show 2 * (j + 1) = 2 * j + 2 by ring] at b
      rw [show 2 * (j + 2 + 1) = 2 * j + 4 + 2 by ring, show j + 2 + 1 = j + 3 by ring]
      rw [AA_rec, ← a, ← b]
      have c1 := hev (2 * j + 1 + 1)
      have c2 := hev (2 * j + 2 + 1)
      have c3 := hev (2 * j + 3 + 1)
      have c4 := hev (2 * j + 1)
      simp only [bb] at c1 c2 c3 c4
      rw [show 2 * j + 4 + 2 = 2 * j + 3 + 1 + 2 by ring, c3,
        show 2 * j + 3 + 1 + 1 = 2 * j + 2 + 1 + 2 by ring, c2,
        show 2 * j + 2 + 2 = 2 * j + 3 + 1 by ring]
      rw [show 2 * j + 1 + 1 + 2 = 2 * j + 3 + 1 by ring, show 2 * j + 1 + 1 + 1 = 2 * j + 2 + 1 by ring,
        show 2 * j + 1 + 1 = 2 * j + 2 by ring] at c1
      rw [show 2 * j + 2 + 1 + 1 = 2 * j + 3 + 1 by ring]
      linear_combination (q : ℝ) * c1

lemma AA_odd (q : ℤ) (x : ℝ) (j : ℕ) :
    ev q x (2 * (j + 1) + 1) = x * aeval (x ^ 2) (AA q (2 * q + 1) (q ^ 2) (j + 1)) := by
  have hev : ∀ i, ev q x (i + 2) = x * ev q x (i + 1) - bb q i * ev q x i := ev_succ q x
  induction j using Nat.strong_induction_on with
  | _ j ih =>
    match j with
    | 0 =>
      rw [zero_add, AA_one, show 2 * 1 + 1 = 1 + 2 from rfl]
      simp only [hev, show ev q x (1 + 1) = x * ev q x 1 - bb q 0 * ev q x 0 from hev 0, ev_zero, ev_one, ev_one', bb]; push_cast; ring
    | 1 =>
      rw [show 1 + 1 = 2 from rfl, AA_two, show 2 * 2 + 1 = 3 + 2 from rfl]
      simp only [hev, show ev q x (3 + 1) = x * ev q x (2 + 1) - bb q 2 * ev q x 2 from hev 2,
        show ev q x 3 = x * ev q x (1 + 1) - bb q 1 * ev q x 1 from hev 1,
        show ev q x (2 + 1) = x * ev q x (1 + 1) - bb q 1 * ev q x 1 from hev 1,
        show ev q x 2 = x * ev q x 1 - bb q 0 * ev q x 0 from hev 0,
        show ev q x (1 + 1) = x * ev q x 1 - bb q 0 * ev q x 0 from hev 0, ev_zero, ev_one, ev_one', bb]
      push_cast; ring
    | j + 2 =>
      have a := ih (j + 1) (by omega)
      have b := ih j (by omega)
      rw [show 2 * (j + 1 + 1) + 1 = 2 * j + 3 + 2 by ring] at a
      rw [show 2 * (j + 1) + 1 = 2 * j + 2 + 1 by ring] at b
      rw [show 2 * (j + 2 + 1) + 1 = 2 * j + 5 + 2 by ring, show j + 2 + 1 = j + 3 by ring]
      have e : x * (aeval (x ^ 2)) (AA q (2 * q + 1) (q ^ 2) (j + 3))
          = (x ^ 2 - 2 * q) * (x * (aeval (x ^ 2)) (AA q (2 * q + 1) (q ^ 2) (j + 2)))
            - q ^ 2 * (x * (aeval (x ^ 2)) (AA q (2 * q + 1) (q ^ 2) (j + 1))) := by
        rw [AA_rec]; ring
      rw [e, ← a, ← b]
      have c1 := hev (2 * j + 2 + 1)
      have c2 := hev (2 * j + 3 + 1)
      have c3 := hev (2 * j + 4 + 1)
      simp only [bb] at c1 c2 c3
      rw [show 2 * j + 5 + 2 = 2 * j + 4 + 1 + 2 by ring, c3,
        show 2 * j + 4 + 1 + 1 = 2 * j + 3 + 1 + 2 by ring, c2,
        show 2 * j + 3 + 2 = 2 * j + 4 + 1 by ring]
      rw [show 2 * j + 2 + 1 + 2 = 2 * j + 4 + 1 by ring, show 2 * j + 2 + 1 + 1 = 2 * j + 3 + 1 by ring] at c1
      rw [show 2 * j + 3 + 1 + 1 = 2 * j + 4 + 1 by ring]
      linear_combination (q : ℝ) * c1

/-- a prime power dividing `q` divides every root that the prime divides -/
lemma root_val {q α β' p t : ℤ} (hp : Prime p) (hα : p ∣ α - 1) {j : ℕ}
    (h0 : (AA q α (q * β') (j + 1)).eval t = 0) (hpt : p ∣ t) :
    ∀ v : ℕ, p ^ v ∣ q → p ^ v ∣ t := by
  intro v
  induction v with
  | zero => intro _; simp
  | succ v ih =>
    intro hq
    by_contra hn
    obtain ⟨s, hs⟩ := ih ((pow_dvd_pow p (Nat.le_succ v)).trans hq)
    obtain ⟨z, hz⟩ := hq
    have hps : ¬ p ∣ s := by
      rintro ⟨w, rfl⟩; exact hn ⟨w, by rw [hs]; ring⟩
    have h1 : ¬ p ∣ t - α := fun h => by
      have : p ∣ 1 := by
        have := dvd_sub (dvd_sub hpt h) hα; ring_nf at this; exact this
      exact hp.not_unit (isUnit_of_dvd_one this)
    have key : ∀ i, ∃ w, ¬ p ∣ w ∧ (AA q α (q * β') (i + 1)).eval t = p ^ (v * i) * w := by
      intro i
      induction i using Nat.strong_induction_on with
      | _ i IH =>
        match i with
        | 0 => exact ⟨t - α, h1, by simp [AA]⟩
        | 1 =>
          refine ⟨(s - 2 * p * z) * (t - α) - p * z * β', fun h => ?_, ?_⟩
          · have : p ∣ s * (t - α) := by
              have := dvd_add h (Dvd.intro (2 * z * (t - α) + z * β') rfl)
              ring_nf at this ⊢; exact this
            exact (hp.dvd_or_dvd this).elim hps h1
          · simp only [AA, eval_sub, eval_mul, eval_X, eval_C, mul_one]
            rw [hz]; nth_rw 1 [hs]; ring
        | i + 2 =>
          obtain ⟨w1, hw1, e1⟩ := IH (i + 1) (by omega)
          obtain ⟨w0, hw0, e0⟩ := IH i (by omega)
          refine ⟨(s - 2 * p * z) * w1 - p ^ 2 * z ^ 2 * w0, fun h => ?_, ?_⟩
          · have : p ∣ s * w1 := by
              have := dvd_add h (Dvd.intro (2 * z * w1 + p * z ^ 2 * w0) rfl)
              ring_nf at this ⊢; exact this
            exact (hp.dvd_or_dvd this).elim hps hw1
          · simp only [show i + 2 + 1 = i + 3 from rfl, AA, eval_sub, eval_mul, eval_X, eval_C]
            rw [show i + 2 = i + 1 + 1 from rfl, e1, e0, hz]; nth_rw 1 [hs]; ring
    obtain ⟨w, hw, e⟩ := key j
    rw [h0] at e
    have : p ^ (v * j) ≠ 0 := pow_ne_zero _ hp.ne_zero
    have : w = 0 := by
      rcases mul_eq_zero.1 e.symm with h | h
      · exact absurd h this
      · exact h
    exact hw (this ▸ dvd_zero p)

/-- modulo a prime divisor of `q` the polynomial is `X^(j-1) (X-1)` -/
lemma AA_mod {q α β' : ℤ} {p : ℕ} (hq : (p : ℤ) ∣ q) (hα : (p : ℤ) ∣ α - 1) (j : ℕ) :
    (AA q α (q * β') (j + 1)).map (Int.castRingHom (ZMod p)) = X ^ j * (X - 1) := by
  have hq' : (q : ZMod p) = 0 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).2 hq
  have hα' : (α : ZMod p) = 1 := by
    have := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).2 hα
    push_cast at this; exact sub_eq_zero.1 this
  have h2 : Int.castRingHom (ZMod p) (2 * q) = 0 := by simp [hq']
  have h3 : Int.castRingHom (ZMod p) (q ^ 2) = 0 := by simp [hq']
  have h4 : Int.castRingHom (ZMod p) (q * β') = 0 := by simp [hq']
  have h5 : Int.castRingHom (ZMod p) α = 1 := by simp [hα']
  induction j using Nat.strong_induction_on with
  | _ j ih =>
    match j with
    | 0 => rw [AA, Polynomial.map_sub, map_X, map_C, h5, C_1]; ring
    | 1 =>
      rw [AA, Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_sub, Polynomial.map_sub, map_X,
        map_C, map_C, map_C, h5, h4, h2, C_1, C_0]; ring
    | j + 2 =>
      rw [show j + 2 + 1 = j + 3 from rfl, AA, Polynomial.map_sub, Polynomial.map_mul,
        Polynomial.map_mul, Polynomial.map_sub, map_X, map_C, map_C, h2, h3,
        show j + 2 = j + 1 + 1 from rfl, ih (j + 1) (by omega), C_0]; ring

/-- at most one root is prime to `p` -/
lemma unit_root_unique {q α β' : ℤ} {p : ℕ} [Fact p.Prime] (hq : (p : ℤ) ∣ q)
    (hα : (p : ℤ) ∣ α - 1) {j : ℕ} {t t' : ℤ} (hne : t ≠ t')
    (h : (AA q α (q * β') (j + 1)).eval t = 0) (h' : (AA q α (q * β') (j + 1)).eval t' = 0) :
    (p : ℤ) ∣ t ∨ (p : ℤ) ∣ t' := by
  by_contra hcon
  push_neg at hcon
  have hz : ∀ {a : ℤ}, ¬ (p : ℤ) ∣ a → (a : ZMod p) ≠ 0 := fun ha h0 =>
    ha ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).1 h0)
  obtain ⟨Q, hQ⟩ := dvd_iff_isRoot.2 h
  have h2 : Q.eval t' = 0 := by
    rw [hQ, eval_mul] at h'
    simp only [eval_sub, eval_X, eval_C] at h'
    exact (mul_eq_zero.1 h').resolve_left (sub_ne_zero.2 hne.symm)
  obtain ⟨R, hR⟩ := dvd_iff_isRoot.2 h2
  have hm := AA_mod (β' := β') hq hα j
  rw [hQ, hR] at hm
  simp only [Polynomial.map_mul, Polynomial.map_sub, map_X, Polynomial.map_C, Int.coe_castRingHom] at hm
  have one : ∀ a : ℤ, ¬ (p : ℤ) ∣ a → (a : ZMod p) = t ∨ (a : ZMod p) = t' → (a : ZMod p) = 1 := by
    intro a ha hor
    have := congrArg (eval (a : ZMod p)) hm
    simp only [eval_mul, eval_sub, eval_X, eval_C, eval_pow, eval_one] at this
    have e0 : ((a : ZMod p) - t) * (((a : ZMod p) - t') * eval (a : ZMod p) (R.map (Int.castRingHom (ZMod p)))) = 0 := by
      rcases hor with h | h
      · rw [h]; ring
      · rw [h]; ring
    rw [e0] at this
    exact sub_eq_zero.1 ((mul_eq_zero.1 this.symm).resolve_left (pow_ne_zero _ (hz ha)))
  have a1 := one t hcon.1 (Or.inl rfl)
  have a2 := one t' hcon.2 (Or.inr rfl)
  rw [a1, a2] at hm
  have : (X - C 1) * R.map (Int.castRingHom (ZMod p)) = X ^ j := by
    apply mul_left_cancel₀ (X_sub_C_ne_zero (1 : ZMod p))
    rw [hm, C_1]; ring
  have := congrArg (eval 1) this
  simp at this

end ExtremalCovers

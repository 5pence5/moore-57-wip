/-
Every large degree.
-/
import Every.Arrays

open Finset

namespace Every

/-- Consecutive numbers `A * M₁` and `A * M₁ + 1 = B * M₂` with `M₁`, `M₂` free of primes below `K`. -/
theorem consec {A B K L : ℕ} (hA : 0 < A) (hB : 0 < B) (hAB : A.Coprime B) (h2 : 2 ∣ A * B)
    (hS : Sieve K L) : ∃ M₁ M₂, A * M₁ + 1 = B * M₂ ∧ A * M₁ + 1 ≤ A * B * L ∧
      (∀ q, q.Prime → q < K → ¬q ∣ M₁) ∧ (∀ q, q.Prime → q < K → ¬q ∣ M₂) := by
  -- a first solution
  obtain ⟨r, m, hr, hrB⟩ : ∃ r m, A * r + 1 = B * m ∧ r < B := by
    have : NeZero B := ⟨hB.ne'⟩
    let r := (-(A : ZMod B)⁻¹).val
    have h : ((A * r + 1 : ℕ) : ZMod B) = 0 := by
      have h3 : (A : ZMod B) * (A : ZMod B)⁻¹ = 1 := ZMod.coe_mul_inv_eq_one A hAB
      push_cast
      rw [ZMod.natCast_zmod_val]
      linear_combination -h3
    obtain ⟨m, hm⟩ := (ZMod.natCast_eq_zero_iff _ _).1 h
    exact ⟨r, m, hm, ZMod.val_lt _⟩
  classical
  let c : ∀ q : ℕ, ZMod q := fun q => if q ∣ B then -(m : ZMod q) * (A : ZMod q)⁻¹ else -(r : ZMod q) * (B : ZMod q)⁻¹
  let d : ∀ q : ℕ, ZMod q := fun q => if q ∣ A then -(r : ZMod q) * (B : ZMod q)⁻¹ else -(m : ZMod q) * (A : ZMod q)⁻¹
  have nb : ∀ {q}, q.Prime → q ∣ A → ¬q ∣ B := fun hq h h' =>
    hq.one_lt.ne' (Nat.eq_one_of_dvd_coprimes hAB h h')
  obtain ⟨s, -, hs, hcd⟩ := hS 0 c d (by
    rcases (Nat.prime_two.dvd_mul).1 h2 with h | h
    · simp only [c, d, h, nb Nat.prime_two h, ite_true, ite_false]
    · have h' : ¬2 ∣ A := fun h' => nb Nat.prime_two h' h
      simp only [c, d, h, h', ite_true, ite_false])
  have key : A * (r + B * s) + 1 = B * (m + A * s) := by rw [mul_add, mul_add, ← hr]; ring
  have sol : ∀ q : ℕ, q.Prime → ∀ X y : ℕ, ¬q ∣ X → q ∣ y + X * s → (s : ZMod q) = -(y : ZMod q) * (X : ZMod q)⁻¹ := by
    intro q hq X y hX h
    have : Fact q.Prime := ⟨hq⟩
    have hX' : (X : ZMod q) ≠ 0 := fun h => hX ((ZMod.natCast_eq_zero_iff _ _).1 h)
    have h := (ZMod.natCast_eq_zero_iff _ _).2 h
    push_cast at h
    field_simp
    linear_combination h
  refine ⟨r + B * s, m + A * s, key, ?_, ?_, ?_⟩
  · have h3 : r + B * s + 1 ≤ B * L := by
      calc _ ≤ B + B * s := by omega
        _ = B * (s + 1) := by ring
        _ ≤ B * L := Nat.mul_le_mul_left B (by omega)
    calc A * (r + B * s) + 1 ≤ A * (r + B * s) + A := by omega
      _ = A * (r + B * s + 1) := by ring
      _ ≤ A * (B * L) := Nat.mul_le_mul_left A h3
      _ = _ := by ring
  · intro q hq hqK h
    by_cases hqB : q ∣ B
    · have h1 : q ∣ A * (r + B * s) + 1 := key ▸ hqB.mul_right _
      exact hq.one_lt.ne' (Nat.dvd_one.1 ((Nat.dvd_add_right (h.mul_left A)).1 h1))
    · have := (hcd q hq hqK).1
      simp only [c, hqB, ite_false] at this
      exact this (sol q hq B r hqB h)
  · intro q hq hqK h
    by_cases hqA : q ∣ A
    · have h1 : q ∣ A * (r + B * s) + 1 := key ▸ h.mul_left _
      exact hq.one_lt.ne' (Nat.dvd_one.1 ((Nat.dvd_add_right (hqA.mul_right _)).1 h1))
    · have := (hcd q hq hqK).2
      simp only [d, hqA, ite_false] at this
      exact this (sol q hq A m hqA h)

/-- From consecutive sizes `u`, `u + 1` to all sizes `n ≥ (L + 1) * (u + 1) ^ 2`. -/
theorem reach {t u n L : ℕ} (ht : 0 < t) (hu : 0 < u) (h1 : HasWin t u) (h2 : HasWin t (u + 1))
    (r1 : Rough (t + 2) u) (r2 : Rough (t + 2) (u + 1)) (hS : Sieve (t + 2) L)
    (odd : ∀ q, q.Prime → q < t + 2 → q ≠ 2 → ¬q ∣ u) (hn : Odd (n + u))
    (hL : (L + 1) * (u + 1) ^ 2 ≤ n) : HasWin t n := by
  obtain ⟨M, hM1, hM2, hM⟩ := hS (n / (u + 1) + 1) (fun _ => 0) (fun p => (n : ZMod p) * (u : ZMod p)⁻¹) (by
    rcases Nat.even_or_odd u with h | h
    · rw [(ZMod.natCast_eq_zero_iff_even).2 h]; simp
    · have : Even n := by
        by_contra h'
        exact (Nat.not_even_iff_odd.2 hn) ((Nat.not_even_iff_odd.1 h').add_odd h)
      rw [(ZMod.natCast_eq_zero_iff_even).2 this]; simp)
  have h3 : n < (u + 1) * M := (Nat.lt_mul_div_succ n (Nat.succ_pos u)).trans_le (Nat.mul_le_mul_left _ hM1)
  have h4 : M * u ≤ n := by
    have h5 : (u + 1) * (n / (u + 1)) ≤ n := Nat.mul_div_le _ _
    have h6 : (L + 1) * (u + 1) ≤ n / (u + 1) := (Nat.le_div_iff_mul_le (Nat.succ_pos u)).2 (by
      calc _ = (L + 1) * (u + 1) ^ 2 := by rw [Nat.succ_eq_add_one]; ring
        _ ≤ n := hL)
    have h7 : M ≤ n / (u + 1) + L := by omega
    calc M * u ≤ (n / (u + 1) + L) * u := Nat.mul_le_mul_right u h7
      _ = n / (u + 1) * u + L * u := by ring
      _ ≤ n / (u + 1) * u + n / (u + 1) := by
          refine Nat.add_le_add_left (le_trans ?_ h6) _
          exact Nat.mul_le_mul (Nat.le_succ L) (Nat.le_succ u)
      _ = (u + 1) * (n / (u + 1)) := by ring
      _ ≤ n := h5
  obtain ⟨w, rfl⟩ := Nat.exists_eq_add_of_le h4
  have hwM : w ≤ M := by rw [add_mul, one_mul, mul_comm u M] at h3; omega
  have M0 : ∀ p, p.Prime → p < t + 2 → ¬p ∣ M := fun p hp hpk h =>
    (hM p hp hpk).1 ((ZMod.natCast_eq_zero_iff _ _).2 h)
  have w0 : ∀ p, p.Prime → p < t + 2 → ¬p ∣ w := by
    intro p hp hpk h
    have : Fact p.Prime := ⟨hp⟩
    by_cases hpu : p ∣ u
    · have hp2 : p = 2 := by
        by_contra h2; exact odd p hp hpk h2 hpu
      subst hp2
      have h3 : Even (M * u + w) := ((even_iff_two_dvd.2 hpu).mul_left M).add (even_iff_two_dvd.2 h)
      exact (Nat.not_even_iff_odd.2 hn) (h3.add (even_iff_two_dvd.2 hpu))
    · have hm2 : (u : ZMod p) ≠ 0 := fun h => hpu ((ZMod.natCast_eq_zero_iff _ _).1 h)
      refine (hM p hp hpk).2 ?_
      rw [Nat.cast_add, (ZMod.natCast_eq_zero_iff _ _).2 h, add_zero, Nat.cast_mul]
      field_simp
  have hw0 : w ≠ 0 := by
    rintro rfl
    exact w0 2 Nat.prime_two (by omega) (dvd_zero 2)
  have hM0 : 0 < M := by omega
  exact join ht hu h1 h2 hM0 hwM (hasOA_of_rough (by omega) M (rough_of_coprime hM0.ne' M0))
    (hasOA_of_rough (by omega) u r1) (hasOA_of_rough (by omega) _ r2)
    (hasOA_of_rough (by omega) w (rough_of_coprime hw0 w0))

/-- A multiple `Q * M` of a base size. -/
theorem base_mul {p a t M : ℕ} (hp : p.Prime) (ha : 2 ≤ a) (h4 : p ^ a ≠ 4) (ht0 : 0 < t)
    (ht : t + 2 ≤ p ^ a) (hM : 0 < M) (h : ∀ q, q.Prime → q < t + 2 → ¬q ∣ M) :
    HasWin t ((p ^ a) ^ 8 * M) := by
  rw [mul_comm]
  refine mul ht0 (by have := hp.pos; positivity) (base hp ha h4 (by omega)) hM
    (hasOA_of_rough (by omega) M (rough_of_coprime hM.ne' h)) ?_
  rw [← pow_mul]
  refine hasOA_primePow hp (by omega) ?_
  have : p ^ a ≤ p ^ (a * 8) := Nat.pow_le_pow_right hp.pos (by omega)
  omega

/-- **Every large degree.** If among any `L` consecutive integers one avoids two residues modulo each
prime below `t + 2`, then `t` full branches exist at every size `n ≥ (2 (t + 2)) ^ 48 (L + 1) ^ 3`. -/
theorem branches_of_sieve {t L n : ℕ} (ht : 3 ≤ t) (hS : Sieve (t + 2) L)
    (hn : (2 * (t + 2)) ^ 48 * (L + 1) ^ 3 ≤ n) : HasBranches t (n + 1) := by
  refine HasWin.branches (by omega) ?_
  let a := Nat.clog 2 (t + 2)
  have ha1 : t + 2 ≤ 2 ^ a := Nat.le_pow_clog one_lt_two _
  have ha2 : 2 ^ a ≤ 2 * (t + 2) := by
    have h : 2 ^ (a - 1) < t + 2 := Nat.pow_pred_clog_lt_self 2 (x := t + 2) (by omega)
    have h0 : 0 < a := Nat.clog_pos one_lt_two (by omega)
    calc 2 ^ a = 2 * 2 ^ (a - 1) := by rw [← pow_succ', Nat.sub_add_cancel h0]
      _ ≤ _ := by omega
  have ha3 : 2 ≤ a := by
    by_contra h
    have : 2 ^ a ≤ 2 ^ 1 := Nat.pow_le_pow_right two_pos (by omega)
    omega
  obtain ⟨p, hp, hp1, hp2⟩ := Nat.exists_prime_lt_and_le_two_mul (t + 2) (by omega)
  have hp3 : t + 2 ≤ p ^ 2 := by nlinarith
  have hp4 : p ≠ 2 := by omega
  let Q : ℕ := (2 ^ a) ^ 8
  let P : ℕ := (p ^ 2) ^ 8
  have cop : Q.Coprime P := by
    apply Nat.Coprime.pow; apply Nat.Coprime.pow
    exact (Nat.coprime_primes Nat.prime_two hp).2 hp4.symm
  have Q0 : 0 < Q := by positivity
  have P0 : 0 < P := by have := hp.pos; positivity
  have Q2 : 2 ∣ Q := dvd_pow (dvd_pow_self 2 (by omega)) (by norm_num)
  have QP : Q * P ≤ (2 * (t + 2)) ^ 24 := by
    calc Q * P ≤ (2 * (t + 2)) ^ 8 * ((2 * (t + 2)) ^ 2) ^ 8 :=
          Nat.mul_le_mul (Nat.pow_le_pow_left ha2 8) (Nat.pow_le_pow_left (Nat.pow_le_pow_left hp2 2) 8)
      _ = _ := by ring
  have bound : ∀ v, v ≤ Q * P * L → (L + 1) * v ^ 2 ≤ n := by
    intro v hv
    refine le_trans ?_ hn
    calc (L + 1) * v ^ 2 ≤ (L + 1) * ((2 * (t + 2)) ^ 24 * (L + 1)) ^ 2 := by
          refine Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (hv.trans ?_) 2)
          exact Nat.mul_le_mul QP (Nat.le_succ L)
      _ = _ := by ring
  have dQ : ∀ q, q.Prime → q ∣ Q → q = 2 := fun q hq h =>
    (Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).1 (hq.dvd_of_dvd_pow (hq.dvd_of_dvd_pow h))
  have dP : ∀ q, q.Prime → q ∣ P → q = p := fun q hq h =>
    (Nat.prime_dvd_prime_iff_eq hq hp).1 (hq.dvd_of_dvd_pow (hq.dvd_of_dvd_pow h))
  have pos : ∀ {M}, (∀ q, q.Prime → q < t + 2 → ¬q ∣ M) → 0 < M := fun {M} h => by
    rcases Nat.eq_zero_or_pos M with rfl | h'
    · exact absurd (dvd_zero 2) (h 2 Nat.prime_two (by omega))
    · exact h'
  have rQ : ∀ {M}, (∀ q, q.Prime → q < t + 2 → ¬q ∣ M) → Rough (t + 2) (Q * M) := fun {M} h => by
    refine rough_of_two_pow (a := a) (Nat.mul_pos Q0 (pos h)).ne' ha1
      ((dvd_pow_self (2 ^ a) (by norm_num)).mul_right M) fun q hq h1 h2 h3 => ?_
    rcases (hq.dvd_mul).1 h3 with h3 | h3
    · exact h2 (dQ q hq h3)
    · exact h q hq h1 h3
  have cP : ∀ {M}, (∀ q, q.Prime → q < t + 2 → ¬q ∣ M) → ∀ q, q.Prime → q < t + 2 → ¬q ∣ P * M :=
    fun {M} h q hq h1 h3 => by
      rcases (hq.dvd_mul).1 h3 with h3 | h3
      · have := dP q hq h3; omega
      · exact h q hq h1 h3
  have wQ : ∀ {M}, (∀ q, q.Prime → q < t + 2 → ¬q ∣ M) → HasWin t (Q * M) := fun h =>
    base_mul Nat.prime_two ha3 (by omega) (by omega) ha1 (pos h) h
  have wP : ∀ {M}, (∀ q, q.Prime → q < t + 2 → ¬q ∣ M) → HasWin t (P * M) := fun h =>
    base_mul hp le_rfl (by nlinarith) (by omega) hp3 (pos h) h
  rcases Nat.even_or_odd n with hev | hod
  · obtain ⟨M₁, M₂, e, hle, h1, h2⟩ := consec (K := t + 2) P0 Q0 cop.symm (Q2.mul_left P) hS
    have hu : 0 < P * M₁ := Nat.mul_pos P0 (pos h1)
    refine reach (by omega) hu (wP h1) (e ▸ wQ h2) (rough_of_coprime hu.ne' (cP h1)) (e ▸ rQ h2) hS
      (fun q hq h3 _ => cP h1 q hq h3) (hev.add_odd ?_) (bound _ (by rwa [mul_comm Q P]))
    exact Nat.not_even_iff_odd.1 fun h => cP h1 2 Nat.prime_two (by omega) (even_iff_two_dvd.1 h)
  · obtain ⟨M₁, M₂, e, hle, h1, h2⟩ := consec (K := t + 2) Q0 P0 cop (Q2.mul_right P) hS
    have hu : 0 < Q * M₁ := Nat.mul_pos Q0 (pos h1)
    refine reach (by omega) hu (wQ h1) (e ▸ wP h2) (rQ h1)
      (rough_of_coprime (Nat.succ_ne_zero _) (by rw [e]; exact cP h2)) hS
      (fun q hq h3 h4 h5 => ?_) (hod.add_even (even_iff_two_dvd.2 (Q2.mul_right _))) (bound _ hle)
    rcases (hq.dvd_mul).1 h5 with h5 | h5
    · exact h4 (dQ q hq h5)
    · exact h1 q hq h3 h5

/-- **A power of the degree at every large degree**, given a power bound in the sieve: if `L = K ^ b`
works for all `K ≥ K₀`, then `t` branches exist as soon as `k - 1 ≥ 2 ^ 51 (t + 2) ^ (3 b + 48)`. -/
theorem branches_of_power_sieve {b K₀ : ℕ} (hS : ∀ K ≥ K₀, Sieve K (K ^ b)) {t n : ℕ} (ht : 3 ≤ t)
    (ht₀ : K₀ ≤ t + 2) (hn : 2 ^ 51 * (t + 2) ^ (3 * b + 48) ≤ n) : HasBranches t (n + 1) := by
  refine branches_of_sieve ht (hS _ ht₀) (le_trans ?_ hn)
  have h1 : (t + 2) ^ b + 1 ≤ 2 * (t + 2) ^ b := by
    have : 0 < (t + 2) ^ b := by positivity
    omega
  calc _ ≤ (2 * (t + 2)) ^ 48 * (2 * (t + 2) ^ b) ^ 3 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h1 3)
    _ = _ := by rw [pow_add, pow_mul']; ring

/-- **Unconditional, explicit, every degree**: `t` branches exist for every `k > 2 ^ (54 t + 105)`. -/
theorem branches_of_log {t k : ℕ} (ht : 3 ≤ t) (hk : 2 ^ (54 * t + 105) < k) : HasBranches t k := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_lt hk
  have hP : primorial (t + 1) ≤ 4 ^ (t + 1) := primorial_le_four_pow _
  refine branches_of_sieve ht (sieve_primorial (t + 1)) (le_trans ?_ (Nat.le_add_right _ n))
  have h1 : t + 2 ≤ 2 ^ (t + 1) := Nat.lt_two_pow_self
  have h2 : primorial (t + 1) + 1 ≤ 2 ^ (2 * t + 3) := by
    have h3 : (4 : ℕ) ^ (t + 1) = 2 ^ (2 * t + 2) := by rw [show 4 = 2 ^ 2 by norm_num, ← pow_mul]; ring
    have h4 : 0 < 2 ^ (2 * t + 2) := by positivity
    rw [pow_succ]; omega
  calc _ ≤ (2 * 2 ^ (t + 1)) ^ 48 * (2 ^ (2 * t + 3)) ^ 3 :=
        Nat.mul_le_mul (Nat.pow_le_pow_left (by omega) 48) (Nat.pow_le_pow_left h2 3)
    _ = _ := by rw [← pow_succ', ← pow_mul, ← pow_mul, ← pow_add]; congr 1; ring

/-- **Prime powers.** For `q = p ^ a` with `a ≥ 2` and `q ≠ 4`, `q` branches exist at degree `q ^ 8 + 1`. -/
theorem branches_of_primePow {p a : ℕ} (hp : p.Prime) (ha : 2 ≤ a) (h4 : p ^ a ≠ 4) :
    HasBranches (p ^ a) ((p ^ a) ^ 8 + 1) :=
  (base hp ha h4 le_rfl).branches (pow_pos hp.pos a)

end Every

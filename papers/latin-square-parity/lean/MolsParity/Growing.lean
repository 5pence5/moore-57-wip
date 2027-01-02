import MolsParity.Conjecture
import MolsParity.WilsonMul

/-!
# All large orders, with the number of columns growing

No theorem on primes in progressions and no bound on orthogonal Latin squares is assumed.
Choose `m` with `m` and `m + 1` both free of small prime powers, then write `N = m * t + u`.
-/

namespace MolsParity

/-- Every prime power that exactly divides `n` is at least `K`. -/
def Rough (K n : ℕ) : Prop := ∀ p, p.Prime → p ∣ n → K ≤ p ^ n.factorization p

theorem Rough.left {K a b : ℕ} (hab : a.Coprime b) (h : Rough K (a * b)) : Rough K a := by
  rcases Nat.eq_zero_or_pos a with rfl | ha
  · simpa using h
  intro p hp hpa
  have := h p hp (hpa.mul_right b)
  rwa [Nat.factorization_eq_of_coprime_left hab
    (Nat.mem_primeFactorsList ha.ne' |>.2 ⟨hp, hpa⟩)] at this

/-- MacNeish's theorem. -/
theorem exists_OA_of_rough {k K : ℕ} (hk : k ≤ K + 1) : ∀ n, Rough K n → Nonempty (OA k n) := by
  intro n
  induction n using Nat.recOnPosPrimePosCoprime with
  | zero => exact fun _ => exists_OA_zero k
  | one => exact fun _ => exists_OA_one k
  | prime_pow p n hp hn =>
    intro h
    have h1 := h p hp (dvd_pow_self p hn.ne')
    rw [hp.factorization_pow, Finsupp.single_eq_same] at h1
    exact exists_OA_primePow (hp.isPrimePow.pow hn.ne') (by omega)
  | coprime a b ha hb hab iha ihb =>
    intro h
    obtain ⟨A⟩ := iha (h.left hab)
    obtain ⟨B⟩ := ihb (Rough.left hab.symm (by rwa [mul_comm]))
    exact A.prod B

/-- A number with no prime factor below `K` is rough. -/
theorem rough_of_coprime {K n : ℕ} (hn : n ≠ 0) (h : ∀ p, p.Prime → p < K → ¬ p ∣ n) :
    Rough K n := by
  intro p hp hpn
  have h1 : K ≤ p := not_lt.1 fun h2 => h p hp h2 hpn
  exact h1.trans (Nat.le_self_pow (hp.factorization_pos_of_dvd hn hpn).ne' p)

/-- The same if the prime `2` is allowed, provided that a power `2 ^ a ≥ K` divides `n`. -/
theorem rough_of_two_pow {K n a : ℕ} (hn : n ≠ 0) (ha : K ≤ 2 ^ a) (h2 : 2 ^ a ∣ n)
    (h : ∀ p, p.Prime → p < K → p ≠ 2 → ¬ p ∣ n) : Rough K n := by
  intro p hp hpn
  by_cases hp2 : p = 2
  · subst hp2
    exact ha.trans (Nat.pow_le_pow_right two_pos ((hp.pow_dvd_iff_le_factorization hn).1 h2))
  · have h1 : K ≤ p := not_lt.1 fun h2 => h p hp h2 hp2 hpn
    exact h1.trans (Nat.le_self_pow (hp.factorization_pos_of_dvd hn hpn).ne' p)

/-- Among any `L` consecutive integers, one avoids two given residues modulo each prime `p < K`
(a single residue when `p = 2`). -/
def Sieve (K L : ℕ) : Prop := ∀ (x : ℕ) (c d : ∀ p, ZMod p), c 2 = d 2 →
  ∃ s, x ≤ s ∧ s < x + L ∧ ∀ p, p.Prime → p < K → (s : ZMod p) ≠ c p ∧ (s : ZMod p) ≠ d p

/-- Every parity vector occurs at order `N` once a suitable block size `m` is known. -/
theorem parity_of_block {k L N m r : ℕ} (hk : 2 ≤ k) (hL : Sieve (k + 2) L) (hkL : k ≤ L)
    (hm : Rough (k + 2) m) (hm1 : Rough (k + 2) (m + 1)) (hr : r.Prime) (hrm : r ∣ m)
    (hrk : k + 2 ≤ r) (hmp : ∀ p, p.Prime → p < k + 2 → p ≠ 2 → ¬ p ∣ m)
    (hmN : Odd (N + m)) (hN : (m + 1) * (m * L) ≤ N) (v : Pairs k → ZMod 2) :
    ∃ A : OA k N, A.parityVector = v := by
  have hm0 : 0 < m := by
    rcases Nat.eq_zero_or_pos m with rfl | h
    · rcases Nat.eq_zero_or_pos N with rfl | h'
      · simp at hmN
      · exact absurd (hmp 3 Nat.prime_three (by omega) (by norm_num) (dvd_zero 3)) (by simp) 
    · exact h
  have hrm' : r ≤ m := Nat.le_of_dvd hm0 hrm
  -- choose `t`
  let T := N / m
  have hT : (m + 1) * L ≤ T := (Nat.le_div_iff_mul_le hm0).2 (by linarith)
  have hT' : m * L + L ≤ T := by linarith
  obtain ⟨t, ht1, ht2, ht⟩ := hL (T + 1 - L) (fun _ => 0) (fun p => (N : ZMod p) * (m : ZMod p)⁻¹) (by
    rcases Nat.even_or_odd m with h | h
    · rw [(ZMod.natCast_eq_zero_iff_even).2 h]; simp
    · have : Even N := by
        by_contra h'
        exact (Nat.not_even_iff_odd.2 hmN) ((Nat.not_even_iff_odd.1 h').add_odd h)
      rw [(ZMod.natCast_eq_zero_iff_even).2 this]; simp)
  have htT : t ≤ T := by omega
  have hmt : m * t ≤ N := (Nat.mul_le_mul_left m htT).trans (Nat.mul_div_le N m)
  obtain ⟨u, hu⟩ := Nat.exists_eq_add_of_le hmt
  have huL : u < m * L := by
    have h1 : N < m * (T + 1) := by
      have := Nat.lt_mul_div_succ N hm0
      exact this
    have h2 : m * (T + 1) ≤ m * (t + L) := Nat.mul_le_mul_left m (by omega)
    rw [Nat.mul_add m t L] at h2
    omega
  have htL : m * L < t := by omega
  have hut : u < t := huL.trans htL
  have ht0 : ∀ p, p.Prime → p < k + 2 → ¬ p ∣ t := fun p hp hpk h =>
    (ht p hp hpk).1 ((ZMod.natCast_eq_zero_iff _ _).2 h)
  have hu0 : ∀ p, p.Prime → p < k + 2 → ¬ p ∣ u := by
    intro p hp hpk h
    have : Fact p.Prime := ⟨hp⟩
    have hN' : (N : ZMod p) = m * t := by
      rw [hu, Nat.cast_add, (ZMod.natCast_eq_zero_iff _ _).2 h, add_zero, Nat.cast_mul]
    by_cases hpm : p ∣ m
    · have hp2 : p = 2 := by
        by_contra h2; exact hmp p hp hpk h2 hpm
      subst hp2
      have h3 : Even N := by
        rw [hu]; exact ((even_iff_two_dvd.2 hpm).mul_right t).add (even_iff_two_dvd.2 h)
      exact (Nat.not_even_iff_odd.2 hmN) (h3.add (even_iff_two_dvd.2 hpm))
    · have hm2 : (m : ZMod p) ≠ 0 := fun h => hpm ((ZMod.natCast_eq_zero_iff _ _).1 h)
      refine (ht p hp hpk).2 ?_
      rw [hN']; field_simp
  have hu00 : u ≠ 0 := by
    rintro rfl; exact hu0 2 Nat.prime_two (by omega) (dvd_zero 2)
  obtain ⟨B⟩ := exists_OA_of_rough (k := k + 1) (by omega) t (rough_of_coprime (by omega) ht0)
  obtain ⟨E⟩ := exists_OA_of_rough (k := k) (by omega) u (rough_of_coprime hu00 hu0)
  obtain ⟨D⟩ := exists_OA_of_rough (k := k) (by omega) (m + 1) hm1
  -- split off the power of `r`
  have hv : m.factorization r ≠ 0 := (hr.factorization_pos_of_dvd hm0.ne' hrm).ne'
  have hco : (r ^ m.factorization r).Coprime (m / r ^ m.factorization r) :=
    (Nat.coprime_ordCompl hr hm0.ne').pow_left _
  have hsplit : r ^ m.factorization r * (m / r ^ m.factorization r) = m :=
    Nat.ordProj_mul_ordCompl_eq_self m r
  have hm'0 : 0 < m / r ^ m.factorization r := Nat.ordCompl_pos r hm0.ne'
  generalize m / r ^ m.factorization r = m' at hco hsplit hm'0
  have hq := hr.isPrimePow.pow hv
  have hqodd : Odd (r ^ m.factorization r) := (hr.odd_of_ne_two (by omega)).pow
  have hqk : k + 2 ≤ r ^ m.factorization r := hrk.trans (Nat.le_self_pow hv r)
  generalize r ^ m.factorization r = q at *
  obtain ⟨M⟩ := exists_OA_of_rough (k := k) (K := k + 2) (by omega) m'
    (Rough.left hco.symm (by rwa [mul_comm, hsplit]))
  obtain ⟨F, _, _, rfl⟩ := exists_field hq
  classical
  have hcard : Fintype.card (Pairs k) ≤ t := by
    refine (card_pairs_le hk).trans ((Nat.mul_le_mul (?_ : k - 1 ≤ m) (?_ : k - 1 ≤ L)).trans htL.le)
      <;> omega
  rw [hu, ← hsplit]
  exact exists_parityVector_wilson_mul (ringChar_ne_two hqodd) hk hqk B hm'0 M
    (hsplit.symm ▸ D) E hut hcard v

/-- **The general bound.** If `Sieve (k + 2) L` holds and `k ≤ L`, then every vector is a parity
vector at every order `N ≥ 4 (k + 2)² (L + 1)³`. -/
theorem parity_of_sieve {k L N : ℕ} (hk : 2 ≤ k) (hL : Sieve (k + 2) L) (hkL : k ≤ L)
    (hN : 4 * (k + 2) ^ 2 * (L + 1) ^ 3 ≤ N) (v : Pairs k → ZMod 2) :
    ∃ A : OA k N, A.parityVector = v := by
  let a := Nat.clog 2 (k + 2)
  have ha1 : k + 2 ≤ 2 ^ a := Nat.le_pow_clog one_lt_two _
  have ha2 : 2 ^ a < 2 * (k + 2) := by
    have h1 : a ≠ 0 := (Nat.clog_pos one_lt_two (by omega)).ne'
    have h2 : 2 ^ (a - 1) < k + 2 :=
      Nat.pow_pred_clog_lt_self 2 (by omega : 1 < k + 2)
    have h3 : 2 ^ a = 2 * 2 ^ (a - 1) := by
      rw [← pow_succ', Nat.sub_add_cancel (Nat.pos_of_ne_zero h1)]
    omega
  have ha0 : a ≠ 0 := (Nat.clog_pos one_lt_two (by omega)).ne'
  have hodd : ∀ p, p.Prime → p ≠ 2 → ((2 ^ a : ℕ) : ZMod p) ≠ 0 := fun p hp h2 h =>
    h2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).1
      (hp.dvd_of_dvd_pow ((ZMod.natCast_eq_zero_iff _ _).1 h)))
  generalize hA : 2 ^ a = A at *
  have hAe : Even A := by rw [← hA]; exact (even_two).pow_of_ne_zero ha0
  have size : ∀ m s, m + 1 ≤ A * s + 1 → s ≤ L + 1 → (m + 1) * (m * L) ≤ N := by
    intro m s h1 h2
    have h3 : A * s ≤ (2 * (k + 2) - 1) * (L + 1) := Nat.mul_le_mul (by omega) h2
    have h4 : (2 * (k + 2) - 1) * (L + 1) + 1 ≤ 2 * (k + 2) * (L + 1) := by
      have : 2 * (k + 2) = (2 * (k + 2) - 1) + 1 := by omega
      rw [this, Nat.add_mul]; simp
    have h5 : m + 1 ≤ 2 * (k + 2) * (L + 1) := by omega
    calc (m + 1) * (m * L) ≤ (2 * (k + 2) * (L + 1)) * ((2 * (k + 2) * (L + 1)) * (L + 1)) :=
          Nat.mul_le_mul h5 (Nat.mul_le_mul (by omega) (by omega))
      _ = 4 * (k + 2) ^ 2 * (L + 1) ^ 3 := by ring
      _ ≤ N := hN
  rcases Nat.even_or_odd N with hNe | hNo
  · -- `m = A * s - 1`
    obtain ⟨s, hs1, hs2, hs⟩ := hL 2 (fun _ => 0) (fun p => if p = 2 then 0 else ((A : ZMod p))⁻¹)
      (by simp)
    obtain ⟨m, hm⟩ : ∃ m, A * s = m + 1 := Nat.exists_eq_succ_of_ne_zero (by
      have := Nat.mul_pos (by omega : 0 < A) (by omega : 0 < s); omega)
    have hme : Odd m := by
      have h1 : Even (m + 1) := hm ▸ hAe.mul_right s
      rcases Nat.even_or_odd m with h | h
      · exact absurd h1 (Nat.not_even_iff_odd.2 h.add_one)
      · exact h
    have hmp : ∀ p, p.Prime → p < k + 2 → ¬ p ∣ m := by
      intro p hp hpk h
      have : Fact p.Prime := ⟨hp⟩
      by_cases h2 : p = 2
      · subst h2; exact (Nat.not_even_iff_odd.2 hme) (even_iff_two_dvd.2 h)
      · have h3 := (hs p hp hpk).2
        simp only [h2, ite_false] at h3
        have h4 : (A : ZMod p) * s = 1 := by
          have := congrArg (Nat.cast : ℕ → ZMod p) hm
          rw [Nat.cast_mul, Nat.cast_add, (ZMod.natCast_eq_zero_iff _ _).2 h] at this
          simpa using this
        exact h3 (eq_inv_of_mul_eq_one_right h4)
    have hm1 : m ≠ 1 := by
      have : 4 * 2 ≤ A * s := Nat.mul_le_mul (by omega) hs1
      omega
    have hm0 : m ≠ 0 := by rintro rfl; simp at hme
    refine parity_of_block hk hL hkL (rough_of_coprime hm0 hmp) (rough_of_two_pow (a := a) (by omega)
      (by omega) (by rw [hA, ← hm]; exact dvd_mul_right _ _) ?_) (Nat.minFac_prime hm1)
      (Nat.minFac_dvd m) (not_lt.1 fun h => hmp _ (Nat.minFac_prime hm1) h (Nat.minFac_dvd m))
      (fun p hp hpk _ => hmp p hp hpk) (hNe.add_odd hme) (size m s (by omega) (by omega)) v
    intro p hp hpk h2 h
    rw [← hm, hp.dvd_mul] at h
    rcases h with h | h
    · exact hodd p hp h2 ((ZMod.natCast_eq_zero_iff _ _).2 h)
    · exact (hs p hp hpk).1 ((ZMod.natCast_eq_zero_iff _ _).2 h)
  · -- `m = A * s` with `s` odd
    obtain ⟨s, hs1, hs2, hs⟩ := hL 2 (fun _ => 0) (fun p => if p = 2 then 0 else -((A : ZMod p))⁻¹)
      (by simp)
    have hsp : ∀ p, p.Prime → p < k + 2 → ¬ p ∣ s := fun p hp hpk h =>
      (hs p hp hpk).1 ((ZMod.natCast_eq_zero_iff _ _).2 h)
    have hs1' : s ≠ 1 := by omega
    have hmp : ∀ p, p.Prime → p < k + 2 → p ≠ 2 → ¬ p ∣ A * s := by
      intro p hp hpk h2 h
      rw [hp.dvd_mul] at h
      rcases h with h | h
      · exact hodd p hp h2 ((ZMod.natCast_eq_zero_iff _ _).2 h)
      · exact hsp p hp hpk h
    have hm0 : A * s ≠ 0 := (Nat.mul_pos (by omega) (by omega)).ne'
    refine parity_of_block hk hL hkL (rough_of_two_pow (a := a) hm0 (by omega)
      (by rw [hA]; exact dvd_mul_right _ _) hmp) (rough_of_coprime (by omega) ?_)
      (Nat.minFac_prime hs1') ((Nat.minFac_dvd s).mul_left A)
      (not_lt.1 fun h => hsp _ (Nat.minFac_prime hs1') h (Nat.minFac_dvd s))
      hmp (hNo.add_even (hAe.mul_right s)) (size _ s le_rfl (by omega)) v
    intro p hp hpk h
    have : Fact p.Prime := ⟨hp⟩
    by_cases h2 : p = 2
    · subst h2
      exact (Nat.not_even_iff_odd.2 (hAe.mul_right s).add_one) (even_iff_two_dvd.2 h)
    · have h3 := (hs p hp hpk).2
      simp only [h2, ite_false] at h3
      have h4 : (A : ZMod p) * s = -1 := by
        have := (ZMod.natCast_eq_zero_iff _ _).2 h
        push_cast at this
        exact eq_neg_of_add_eq_zero_left this
      have h5 := hodd p hp h2
      apply h3
      field_simp
      linear_combination h4

/-- A power bound in `Sieve` gives a power bound for the order: an exponent `β` there becomes
`3 β + 2` here. -/
theorem parity_of_sieve_rpow {β : ℝ} (hβ : 1 ≤ β) {K₀ : ℕ}
    (hS : ∀ K ≥ K₀, ∃ L : ℕ, (L : ℝ) ≤ (K : ℝ) ^ β ∧ Sieve K L) {k N : ℕ} (hk : 2 ≤ k)
    (hk₀ : K₀ ≤ k + 2) (hN : 32 * ((k : ℝ) + 2) ^ (3 * β + 2) ≤ N) (v : Pairs k → ZMod 2) :
    ∃ A : OA k N, A.parityVector = v := by
  obtain ⟨L, hL, hSL⟩ := hS (k + 2) hk₀
  have hK1 : (1 : ℝ) ≤ (k : ℝ) + 2 := by have : (0 : ℝ) ≤ k := k.cast_nonneg; linarith
  have hkβ : (k : ℝ) + 2 ≤ ((k : ℝ) + 2) ^ β := by
    simpa using Real.rpow_le_rpow_of_exponent_le hK1 hβ
  push_cast at hL
  have hM : ((max L k : ℕ) : ℝ) ≤ ((k : ℝ) + 2) ^ β := by
    push_cast; exact max_le hL (by linarith)
  refine parity_of_sieve hk (L := max L k) (fun x c d h => ?_) (le_max_right _ _) ?_ v
  · obtain ⟨s, h1, h2, h3⟩ := hSL x c d h
    exact ⟨s, h1, h2.trans_le (Nat.add_le_add_left (le_max_left _ _) x), h3⟩
  · generalize max L k = M at hM
    have hX : ((k : ℝ) + 2) ^ (3 * β + 2) = (((k : ℝ) + 2) ^ β) ^ 3 * ((k : ℝ) + 2) ^ 2 := by
      rw [Real.rpow_add (by linarith), ← Real.rpow_natCast, ← Real.rpow_natCast (_ + 2) 2,
        ← Real.rpow_mul (by linarith)]
      norm_num [mul_comm]
    rw [hX] at hN
    have h1 : ((M : ℝ) + 1) ^ 3 ≤ (2 * ((k : ℝ) + 2) ^ β) ^ 3 :=
      pow_le_pow_left₀ (by positivity) (by linarith) 3
    have h2 : 4 * ((k : ℝ) + 2) ^ 2 * ((M : ℝ) + 1) ^ 3 ≤ N := by
      refine le_trans (mul_le_mul_of_nonneg_left h1 (by positivity)) (le_trans (le_of_eq ?_) hN)
      ring
    exact_mod_cast h2

/-- The Chinese remainder theorem gives `Sieve K L` with `L` the product of the primes below `K`. -/
theorem sieve_primorial (K : ℕ) : Sieve (K + 1) (primorial K) := by
  intro x c d h2
  have hex : ∀ p : ℕ, ∃ y : ℕ, p.Prime → (y : ZMod p) ≠ c p ∧ (y : ZMod p) ≠ d p := by
    intro p
    by_cases hp : p.Prime
    · have : Fact p.Prime := ⟨hp⟩
      have hcard : ({c p, d p} : Finset (ZMod p)).card < (Finset.univ : Finset (ZMod p)).card := by
        rw [Finset.card_univ, ZMod.card]
        by_cases hp2 : p = 2
        · subst hp2; rw [h2]; simp
        · exact Finset.card_le_two.trans_lt (lt_of_le_of_ne hp.two_le (Ne.symm hp2))
      obtain ⟨y, -, hy⟩ := Finset.exists_mem_notMem_of_card_lt_card hcard
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hy
      exact ⟨y.val, fun _ => by rw [ZMod.natCast_zmod_val]; exact hy⟩
    · exact ⟨0, fun h => absurd h hp⟩
  choose y hy using hex
  let S := (Finset.range (K + 1)).filter Nat.Prime
  obtain ⟨r, hr⟩ := Nat.chineseRemainderOfFinset y id S
    (fun p hp => (Finset.mem_filter.1 hp).2.ne_zero)
    (fun p hp q hq hpq => (Nat.coprime_primes (Finset.mem_filter.1 hp).2
      (Finset.mem_filter.1 hq).2).2 hpq)
  have hP : 0 < primorial K := primorial_pos K
  obtain ⟨P, hP'⟩ := Nat.exists_eq_succ_of_ne_zero hP.ne'
  refine ⟨x + (r + x * P) % primorial K, by omega, by have := Nat.mod_lt (r + x * P) hP; omega, ?_⟩
  intro p hp hpK
  have hpS : p ∈ S := Finset.mem_filter.2 ⟨Finset.mem_range.2 hpK, hp⟩
  have hdvd : p ∣ primorial K := Finset.dvd_prod_of_mem _ hpS
  have h1 : x + (r + x * P) % primorial K ≡ y p [MOD p] := by
    have h3 : x + (r + x * P) % primorial K ≡ x + (r + x * P) [MOD p] :=
      ((Nat.mod_modEq _ _).of_dvd hdvd).add_left x
    have h4 : x + (r + x * P) = r + x * primorial K := by rw [hP', Nat.succ_eq_add_one]; ring
    rw [h4] at h3
    have h5 : r + x * primorial K ≡ r + 0 [MOD p] :=
      ((Nat.modEq_zero_iff_dvd.2 (hdvd.mul_left x))).add_left r
    exact (h3.trans h5).trans (hr p hpS)
  rw [(ZMod.natCast_eq_natCast_iff _ _ _).2 h1]
  exact hy p hp

/-- **Every parity at every order `N ≥ 2 ^ (8 k + 9)`**, for `k ≥ 2`. -/
theorem parity_of_exp_le {k N : ℕ} (hk : 2 ≤ k) (hN : 2 ^ (8 * k + 9) ≤ N)
    (v : Pairs k → ZMod 2) : ∃ A : OA k N, A.parityVector = v := by
  have hP : primorial (k + 1) ≤ 4 ^ (k + 1) := primorial_le_four_pow _
  have hS : Sieve (k + 2) (4 ^ (k + 1)) := fun x c d h => by
    obtain ⟨s, h1, h2, h3⟩ := sieve_primorial (k + 1) x c d h
    exact ⟨s, h1, by omega, h3⟩
  have hk4 : k < 4 ^ (k + 1) := (Nat.lt_succ_self k).trans (Nat.lt_pow_self (by norm_num))
  refine parity_of_sieve hk hS hk4.le (le_trans ?_ hN) v
  clear hP hS hk4 hN v
  induction k, hk using Nat.le_induction with
  | base => norm_num
  | succ k hk ih =>
    have h1 : 4 * (k + 1 + 2) ^ 2 ≤ 4 * (4 * (k + 2) ^ 2) := by nlinarith
    have h2 : (4 ^ (k + 1 + 1) + 1) ^ 3 ≤ (4 * (4 ^ (k + 1) + 1)) ^ 3 :=
      Nat.pow_le_pow_left (by rw [pow_succ 4 (k + 1)]; omega) 3
    calc _ ≤ 4 * (4 * (k + 2) ^ 2) * (4 * (4 ^ (k + 1) + 1)) ^ 3 := Nat.mul_le_mul h1 h2
      _ = 256 * (4 * (k + 2) ^ 2 * (4 ^ (k + 1) + 1) ^ 3) := by ring
      _ ≤ 256 * 2 ^ (8 * k + 9) := Nat.mul_le_mul_left _ ih
      _ = 2 ^ (8 * (k + 1) + 9) := by rw [show 8 * (k + 1) + 9 = 8 * k + 9 + 8 by ring, pow_add]; ring

/-- Conjecture 4.9 of Francetić, Herke and Wanless with an explicit bound: every plausible
`τ`-parity is actual for `(k, N)` when `k ≥ 3` and `N ≥ 2 ^ (8 k + 9)`. -/
theorem plausible_actual_explicit {k N : ℕ} (hk : 3 ≤ k) (hN : 2 ^ (8 * k + 9) ≤ N)
    {τ : Fin k → Fin k → Fin k → ZMod 2} (hτ : Plausible k N τ) : Actual k N τ :=
  actual_of_parityVector hk (parity_of_exp_le (by omega) hN) hτ

end MolsParity

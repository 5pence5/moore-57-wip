import PermCode.Design
import PermCode.Fields

/-!
# `M(n, n-1) ≥ n^{1.1 - ε}` from one number-theoretic statement

`SiftedPrimes` is the only assumption. On paper it follows from the short-interval
Bombieri–Vinogradov theorem (Huxley–Iwaniec 1977 for intervals `x^θ`, `θ > 3/4`;
Perelli–Pintz–Salerno 1984 for `θ > 3/5`; level `x^{θ - 1/2 - ε}`) and the lower bound of the
linear sieve (Jurkat–Richert / Iwaniec): the sifting range `z ≤ √m` has `s = log D / log z > 2`
exactly when `m ≤ x^{1/4 - ε}`, where `x = n / m`.
-/

namespace PermCode

open Real

/-- **The named assumption.** For `m ≤ n^{1/5 - ε}` coprime to `n` with `m + n` odd, some prime
`t` has `m t ≤ n < (m + 1) t` and `n - m t` free of primes `≤ z`, whenever `z² ≤ m`. -/
def SiftedPrimes : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n m z : ℕ, N ≤ n → 2 ≤ m → (m : ℝ) ≤ (n : ℝ) ^ ((1 : ℝ) / 5 - ε) →
    z * z ≤ m → Nat.Coprime m n → Odd (m + n) →
    ∃ t : ℕ, t.Prime ∧ m * t ≤ n ∧ n < (m + 1) * t ∧
      ∀ p : ℕ, p.Prime → p ≤ z → ¬ p ∣ n - m * t

/-- Eleven primes above `R`, one in each interval `(2^k R, 2^(k+1) R]`; if `R^11 ≥ n > 0`,
one of them does not divide `n`. -/
lemma exists_prime_not_dvd {n R : ℕ} (hn : n ≠ 0) (hR : 1 ≤ R) (hRn : n ≤ R ^ 11) :
    ∃ p, p.Prime ∧ ¬ p ∣ n ∧ R < p ∧ p ≤ 2 ^ 11 * R := by
  classical
  have hex : ∀ k : ℕ, ∃ p, p.Prime ∧ 2 ^ k * R < p ∧ p ≤ 2 * (2 ^ k * R) := fun k =>
    Nat.exists_prime_lt_and_le_two_mul _ (by positivity)
  choose P hPp hPl hPu using hex
  by_contra hcon
  push_neg at hcon
  have hall : ∀ k < 11, P k ∣ n := by
    intro k hk
    by_contra hd
    have h1 : R < P k := lt_of_le_of_lt (by
      calc R = 1 * R := (one_mul R).symm
        _ ≤ 2 ^ k * R := Nat.mul_le_mul_right _ (Nat.one_le_two_pow)) (hPl k)
    have h2 : P k ≤ 2 ^ 11 * R := by
      calc P k ≤ 2 * (2 ^ k * R) := hPu k
        _ = 2 ^ (k + 1) * R := by ring
        _ ≤ 2 ^ 11 * R := Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by norm_num) (by omega))
    exact absurd (hcon (P k) (hPp k) hd h1) (by omega)
  have hinj : Set.InjOn P (Finset.range 11 : Set ℕ) := by
    intro a _ b _ hab
    by_contra hne
    rcases Nat.lt_or_gt_of_ne hne with h | h
    · have : P a < P b := by
        calc P a ≤ 2 * (2 ^ a * R) := hPu a
          _ = 2 ^ (a + 1) * R := by ring
          _ ≤ 2 ^ b * R := Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by norm_num) h)
          _ < P b := hPl b
      omega
    · have : P b < P a := by
        calc P b ≤ 2 * (2 ^ b * R) := hPu b
          _ = 2 ^ (b + 1) * R := by ring
          _ ≤ 2 ^ a * R := Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by norm_num) h)
          _ < P a := hPl a
      omega
  set s := (Finset.range 11).image P
  have hs : s.card = 11 := by rw [Finset.card_image_of_injOn hinj]; simp
  have hdvd : ∏ p ∈ s, p ∣ n := by
    apply Finset.prod_primes_dvd
    · intro a ha; obtain ⟨k, -, rfl⟩ := Finset.mem_image.mp ha; exact (hPp k).prime
    · intro a ha
      obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp ha
      exact hall k (Finset.mem_range.mp hk)
  have hle := Nat.le_of_dvd (Nat.pos_of_ne_zero hn) hdvd
  have hge : (R + 1) ^ 11 ≤ ∏ p ∈ s, p := by
    rw [← hs]
    apply Finset.pow_card_le_prod
    intro a ha
    obtain ⟨k, -, rfl⟩ := Finset.mem_image.mp ha
    have : R < P k := lt_of_le_of_lt (by
      calc R = 1 * R := (one_mul R).symm
        _ ≤ 2 ^ k * R := Nat.mul_le_mul_right _ (Nat.one_le_two_pow)) (hPl k)
    omega
  have : R ^ 11 < (R + 1) ^ 11 := Nat.pow_lt_pow_left (by omega) (by norm_num)
  omega

/-- A prime power `Q` in `[R, 2^11 R]` with `Q² + n` odd and `Q` coprime to `n`. -/
lemma exists_Q {n R : ℕ} (hn : n ≠ 0) (hR : 2 ≤ R) (hRn : n ≤ R ^ 11) :
    ∃ p a, p.Prime ∧ a ≠ 0 ∧ R ≤ p ^ a ∧ p ^ a ≤ 2 ^ 11 * R ∧ ¬ p ∣ n ∧
      Odd (p ^ a * p ^ a + n) := by
  rcases Nat.even_or_odd n with he | ho
  · obtain ⟨p, hp, hpn, h1, h2⟩ := exists_prime_not_dvd hn (by omega) hRn
    refine ⟨p, 1, hp, one_ne_zero, by simpa using h1.le, by simpa using h2, hpn, ?_⟩
    have hpo : Odd p := hp.odd_of_ne_two (by omega)
    simp only [pow_one]
    exact (hpo.mul hpo).add_even he
  · refine ⟨2, Nat.log 2 R + 1, Nat.prime_two, by omega, ?_, ?_, ?_, ?_⟩
    · exact (Nat.lt_pow_succ_log_self (by norm_num) R).le
    · rw [pow_succ]
      have := Nat.pow_log_le_self 2 (show R ≠ 0 by omega)
      calc 2 ^ Nat.log 2 R * 2 ≤ R * 2 := Nat.mul_le_mul_right _ this
        _ ≤ 2 ^ 11 * R := by omega
    · intro h; exact (Nat.not_even_iff_odd.mpr ho) (even_iff_two_dvd.mpr h)
    · have : Even (2 ^ (Nat.log 2 R + 1) * 2 ^ (Nat.log 2 R + 1)) := by
        rw [Nat.even_mul]; left; exact (Nat.even_pow.mpr ⟨even_two, by omega⟩)
      exact this.add_odd ho

/-- Eventually-true inequalities used below. -/
lemma eventually_large (δ : ℝ) (hδ : 0 < δ) (hδ' : δ ≤ 1 / 100) :
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
      2 ≤ (n : ℝ) ^ ((1 : ℝ) / 10 - δ / 2) ∧
      (n : ℝ) ^ ((1 : ℝ) / 10 - δ) + 1 ≤ (n : ℝ) ^ ((1 : ℝ) / 10 - δ / 2) ∧
      (2 : ℝ) ^ 24 ≤ (n : ℝ) ^ (δ / 2) ∧
      4 ≤ (n : ℝ) ^ ((3 : ℝ) / 5) ∧ 1 ≤ n := by
  have t1 := (tendsto_rpow_atTop (show (0:ℝ) < 1 / 10 - δ / 2 by linarith)).comp
    tendsto_natCast_atTop_atTop
  have t2 := (tendsto_rpow_atTop (show (0:ℝ) < δ / 2 by linarith)).comp
    tendsto_natCast_atTop_atTop
  have t3 := (tendsto_rpow_atTop (show (0:ℝ) < 3 / 5 by norm_num)).comp
    tendsto_natCast_atTop_atTop
  obtain ⟨N1, h1⟩ := Filter.eventually_atTop.mp (t1.eventually_ge_atTop 2)
  obtain ⟨N2, h2⟩ := Filter.eventually_atTop.mp (t2.eventually_ge_atTop (2 ^ 24))
  obtain ⟨N3, h3⟩ := Filter.eventually_atTop.mp (t3.eventually_ge_atTop 4)
  refine ⟨N1 + N2 + N3 + 1, fun n hn => ?_⟩
  have e1 := h1 n (by omega)
  have e2 := h2 n (by omega)
  have e3 := h3 n (by omega)
  simp only [Function.comp] at e1 e2 e3
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
  refine ⟨e1, ?_, e2, e3, by omega⟩
  -- n^(1/10-δ) * (n^(δ/2) - 1) ≥ 1
  have hsplit : (n : ℝ) ^ ((1 : ℝ) / 10 - δ / 2) =
      (n : ℝ) ^ ((1 : ℝ) / 10 - δ) * (n : ℝ) ^ (δ / 2) := by
    rw [← rpow_add (by linarith)]; ring_nf
  have hb : 1 ≤ (n : ℝ) ^ ((1 : ℝ) / 10 - δ) := one_le_rpow hn1 (by linarith)
  have hc : (2 : ℝ) ≤ (n : ℝ) ^ (δ / 2) := le_trans (by norm_num) e2
  rw [hsplit]
  nlinarith

/-- **Main theorem.** Assuming `SiftedPrimes`, for every `ε > 0` and all large `n` there is an
`r`-IPC of length `n` with `r ≥ n^{1/10 - ε}`. -/
theorem main (hS : SiftedPrimes) (ε : ℝ) (hε : 0 < ε) :
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n → ∃ r : ℕ, (n : ℝ) ^ ((1 : ℝ) / 10 - ε) ≤ r ∧ HasIPC n r := by
  set δ := min ε (1 / 100) with hδdef
  have hδ : 0 < δ := lt_min hε (by norm_num)
  have hδ1 : δ ≤ 1 / 100 := min_le_right _ _
  have hδε : δ ≤ ε := min_le_left _ _
  obtain ⟨N1, hN1⟩ := hS (δ / 2) (by linarith)
  obtain ⟨N2, hN2⟩ := eventually_large δ hδ hδ1
  refine ⟨N1 + N2, fun n hn => ?_⟩
  obtain ⟨L1, L2, L3, L4, L5⟩ := hN2 n (by omega)
  set x : ℝ := (n : ℝ) with hxdef
  have hx1 : (1 : ℝ) ≤ x := by rw [hxdef]; exact_mod_cast L5
  have hx0 : (0 : ℝ) ≤ x := by linarith
  set X := x ^ ((1 : ℝ) / 10 - δ / 2) with hX
  set R := ⌈X⌉₊ with hRdef
  have hRX : X ≤ R := Nat.le_ceil X
  have hRX' : (R : ℝ) < X + 1 := Nat.ceil_lt_add_one (by linarith)
  have hR2 : 2 ≤ R := by exact_mod_cast le_trans L1 hRX
  have hRn : n ≤ R ^ 11 := by
    have : x ≤ X ^ (11 : ℕ) := by
      rw [hX, ← rpow_natCast, ← rpow_mul hx0]
      calc x = x ^ (1 : ℝ) := (rpow_one x).symm
        _ ≤ x ^ (((1 : ℝ) / 10 - δ / 2) * ((11 : ℕ) : ℝ)) :=
          rpow_le_rpow_of_exponent_le hx1 (by push_cast; linarith)
    have h2 : X ^ 11 ≤ (R : ℝ) ^ 11 := pow_le_pow_left₀ (by linarith) hRX 11
    have h3 : ((n : ℕ) : ℝ) ≤ ((R ^ 11 : ℕ) : ℝ) := by
      push_cast; rw [← hxdef]; exact this.trans h2
    exact_mod_cast h3
  obtain ⟨p, a, hp, ha, hQ1, hQ2, hpn, hodd⟩ := exists_Q (by omega) hR2 hRn
  set Q := p ^ a with hQdef
  set m := Q * Q with hmdef
  have hQ2' : 2 ≤ Q := le_trans hR2 hQ1
  -- m ≤ n^(1/5 - δ/2)
  have hmle : (m : ℝ) ≤ x ^ ((1 : ℝ) / 5 - δ / 2) := by
    have hQr : (Q : ℝ) ≤ 2 ^ 12 * X := by
      have : (Q : ℝ) ≤ 2 ^ 11 * R := by exact_mod_cast hQ2
      have hX1 : (1 : ℝ) ≤ X := le_trans (by norm_num) L1
      nlinarith
    have hX2 : X * X = x ^ ((1 : ℝ) / 5 - δ) := by
      rw [hX, ← rpow_add (by linarith)]; ring_nf
    have hsp : x ^ ((1 : ℝ) / 5 - δ / 2) = x ^ ((1 : ℝ) / 5 - δ) * x ^ (δ / 2) := by
      rw [← rpow_add (by linarith)]; ring_nf
    have hQ0 : (0 : ℝ) ≤ Q := by positivity
    calc (m : ℝ) = (Q : ℝ) * Q := by push_cast [hmdef]; ring
      _ ≤ (2 ^ 12 * X) * (2 ^ 12 * X) := mul_le_mul hQr hQr hQ0 (by positivity)
      _ = 2 ^ 24 * x ^ ((1 : ℝ) / 5 - δ) := by rw [← hX2]; ring
      _ ≤ x ^ (δ / 2) * x ^ ((1 : ℝ) / 5 - δ) :=
          mul_le_mul_of_nonneg_right L3 (by positivity)
      _ = x ^ ((1 : ℝ) / 5 - δ / 2) := by rw [hsp]; ring
  have hm2 : 2 ≤ m := by nlinarith
  have hcop : Nat.Coprime m n := by
    have : Nat.Coprime p n := (Nat.Prime.coprime_iff_not_dvd hp).mpr hpn
    have h2 := Nat.Coprime.pow_left (2 * a) this
    rwa [pow_mul', sq] at h2
  obtain ⟨t, ht, hmt, hnt, hsift⟩ := hN1 n m Q (by omega) hm2 hmle le_rfl hcop hodd
  set u := n - m * t with hudef
  have hut : u ≤ t := by
    have : n < m * t + t := by linarith [show (m + 1) * t = m * t + t by ring]
    omega
  -- (m + 1)^2 ≤ n, hence t ≥ m + 1
  have hsq : (m + 1) * (m + 1) ≤ n := by
    have hm15 : (m : ℝ) ≤ x ^ ((1 : ℝ) / 5) :=
      hmle.trans (rpow_le_rpow_of_exponent_le hx1 (by linarith))
    have h35 : x ^ ((1 : ℝ) / 5) * x ^ ((1 : ℝ) / 5) * x ^ ((3 : ℝ) / 5) = x := by
      rw [← rpow_add (by linarith), ← rpow_add (by linarith)]; norm_num
    have hm1 : ((m : ℝ) + 1) ≤ 2 * m := by
      have : (2 : ℝ) ≤ m := by exact_mod_cast hm2
      linarith
    have hm0 : (0 : ℝ) ≤ m := by positivity
    have : ((m : ℝ) + 1) * ((m : ℝ) + 1) ≤ x := by
      calc ((m : ℝ) + 1) * ((m : ℝ) + 1) ≤ (2 * m) * (2 * m) :=
            mul_le_mul hm1 hm1 (by linarith) (by linarith)
        _ = 4 * (m * m) := by ring
        _ ≤ x ^ ((3 : ℝ) / 5) * (x ^ ((1 : ℝ) / 5) * x ^ ((1 : ℝ) / 5)) :=
            mul_le_mul L4 (mul_le_mul hm15 hm15 hm0 (by positivity)) (by positivity)
              (by positivity)
        _ = x := by linear_combination h35
    have h3 : (((m + 1) * (m + 1) : ℕ) : ℝ) ≤ (n : ℝ) := by
      push_cast; rw [← hxdef]; exact this
    exact_mod_cast h3
  have htm : m + 1 ≤ t := by
    by_contra h
    push_neg at h
    have : (m + 1) * t ≤ (m + 1) * m := Nat.mul_le_mul_left _ (by omega)
    have : (m + 1) * m < (m + 1) * (m + 1) := Nat.mul_lt_mul_of_pos_left (by omega) (by omega)
    omega
  have hu0 : u ≠ 0 := by
    intro h0
    exact hsift 2 Nat.prime_two hQ2' (by rw [h0]; exact dvd_zero 2)
  -- the four ingredient codes
  have hQQ : Q + 1 ≤ m := by rw [hmdef]; nlinarith
  have hr2 : Q - 1 + 2 ≤ Q * Q := by rw [← hmdef]; omega
  have i1 : HasIPC m (Q - 1) := (hasSIPC_square hp ha (Q - 1) hr2).toHasIPC
  have i2 : HasIPC (m + 1) (Q - 1) := hasIPC_plane hp ha
  have i3 : HasIPC t (Q - 1) := (hasSIPC_prime ht (Q - 1) (by omega)).toHasIPC
  have i4 : HasIPC u (Q - 1) := by
    refine (hasSIPC_rough (Q - 1) u hu0 ?_).toHasIPC
    intro q hq hqu
    by_contra hlt
    exact hsift q hq (by omega) hqu
  have hnmu : m * t + u = n := by omega
  refine ⟨Q - 1, ?_, ?_⟩
  · have hQ1' : (R : ℝ) ≤ Q := by exact_mod_cast hQ1
    have hcast : ((Q - 1 : ℕ) : ℝ) = (Q : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega)]; simp
    rw [hcast]
    calc x ^ ((1 : ℝ) / 10 - ε) ≤ x ^ ((1 : ℝ) / 10 - δ) :=
          rpow_le_rpow_of_exponent_le hx1 (by linarith)
      _ ≤ X - 1 := by linarith
      _ ≤ (Q : ℝ) - 1 := by linarith
  · rw [← hnmu]
    exact design_join ht htm hut i1 i2 i3 i4

/-- From a code: the words and the identity, `r n + 1` permutations, any two agreeing in at
most one position. -/
lemma count_of_IPC {n r : ℕ} (hn : 2 ≤ n) (C : IPC (Fin n) r) :
    ∃ S : Finset (Equiv.Perm (Fin n)), n * r ≤ S.card ∧
      ∀ σ ∈ S, ∀ τ ∈ S, σ ≠ τ → (Finset.univ.filter fun x => σ x = τ x).card ≤ 1 := by
  classical
  let w : Fin n × Fin r → Equiv.Perm (Fin n) := fun ij => C.π ij.1 ij.2
  have h01 : ∀ i : Fin n, ∃ y : Fin n, y ≠ i := by
    intro i
    by_cases h : i.val = 0
    · exact ⟨⟨1, by omega⟩, fun e => by rw [← e] at h; simp at h⟩
    · exact ⟨⟨0, by omega⟩, fun e => by rw [← e] at h; simp at h⟩
  have winj : Function.Injective w := by
    rintro ⟨i, j⟩ ⟨i', j'⟩ h
    by_contra hne
    obtain ⟨y, hy⟩ := h01 i
    have := C.agree i j i' j' i y hne (by simp only [w] at h; rw [h]) (by simp only [w] at h; rw [h])
    exact hy this.symm
  have hid : ∀ ij, w ij ≠ 1 := by
    rintro ⟨i, j⟩ h
    obtain ⟨y, hy⟩ := h01 i
    have : C.π i j y = y := by simp only [w] at h; rw [h]; rfl
    exact hy ((C.fix i j y).mp this)
  refine ⟨insert 1 (Finset.univ.image w), ?_, ?_⟩
  · rw [Finset.card_insert_of_notMem, Finset.card_image_of_injective _ winj]
    · simp [Finset.card_univ]
    · simp only [Finset.mem_image, Finset.mem_univ, true_and, not_exists]
      exact fun ij h => hid ij h
  · have fixcard : ∀ i j, (Finset.univ.filter fun x => (1 : Equiv.Perm (Fin n)) x = C.π i j x).card
        ≤ 1 := by
      intro i j
      apply Finset.card_le_one.mpr
      intro x hx y hy
      have hx' := (Finset.mem_filter.mp hx).2
      have hy' := (Finset.mem_filter.mp hy).2
      simp only [Equiv.Perm.coe_one, id] at hx' hy'
      rw [(C.fix i j x).mp hx'.symm, (C.fix i j y).mp hy'.symm]
    have fixcard' : ∀ i j, (Finset.univ.filter fun x => C.π i j x = (1 : Equiv.Perm (Fin n)) x).card
        ≤ 1 := by
      intro i j
      apply Finset.card_le_one.mpr
      intro x hx y hy
      have hx' := (Finset.mem_filter.mp hx).2
      have hy' := (Finset.mem_filter.mp hy).2
      simp only [Equiv.Perm.coe_one, id] at hx' hy'
      rw [(C.fix i j x).mp hx', (C.fix i j y).mp hy']
    intro σ hσ τ hτ hne
    simp only [Finset.mem_insert, Finset.mem_image, Finset.mem_univ, true_and] at hσ hτ
    rcases hσ with rfl | ⟨⟨i, j⟩, rfl⟩ <;> rcases hτ with rfl | ⟨⟨i', j'⟩, rfl⟩
    · exact absurd rfl hne
    · exact fixcard i' j'
    · exact fixcard' i j
    · apply Finset.card_le_one.mpr
      intro x hx y hy
      have hne' : (i, j) ≠ (i', j') := fun h => hne (by rw [h])
      exact C.agree i j i' j' x y hne' (Finset.mem_filter.mp hx).2 (Finset.mem_filter.mp hy).2

/-- **The counting form.** Assuming `SiftedPrimes`: for every `ε > 0` and all large `n` there are
at least `n^{1.1 - ε}` permutations of `n` symbols, any two agreeing in at most one position;
that is, `M(n, n - 1) ≥ n^{1.1 - ε}`. -/
theorem main_count (hS : SiftedPrimes) (ε : ℝ) (hε : 0 < ε) :
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n → ∃ S : Finset (Equiv.Perm (Fin n)),
      (n : ℝ) ^ ((11 : ℝ) / 10 - ε) ≤ S.card ∧
      ∀ σ ∈ S, ∀ τ ∈ S, σ ≠ τ → (Finset.univ.filter fun x => σ x = τ x).card ≤ 1 := by
  obtain ⟨N, hN⟩ := main hS ε hε
  refine ⟨N + 2, fun n hn => ?_⟩
  obtain ⟨r, hr, ⟨C⟩⟩ := hN n (by omega)
  obtain ⟨S, hS1, hS2⟩ := count_of_IPC (by omega) C
  refine ⟨S, ?_, hS2⟩
  have hn0 : (0 : ℝ) ≤ n := by positivity
  have hnpos : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  calc (n : ℝ) ^ ((11 : ℝ) / 10 - ε) = (n : ℝ) * (n : ℝ) ^ ((1 : ℝ) / 10 - ε) := by
        rw [show (11 : ℝ) / 10 - ε = 1 + (1 / 10 - ε) by ring,
          rpow_add hnpos, rpow_one]
    _ ≤ (n : ℝ) * r := mul_le_mul_of_nonneg_left hr hn0
    _ ≤ S.card := by exact_mod_cast hS1

end PermCode

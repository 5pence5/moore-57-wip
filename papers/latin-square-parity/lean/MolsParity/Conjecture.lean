import MolsParity.Products

/-!
# Theorem 1.1: Conjecture 4.9 of Francetić, Herke and Wanless
-/

open Equiv Equiv.Perm

namespace MolsParity

/-! ### Relations between the two kinds of parity -/

/-- The parity of exchanging the two entries of each pair is that of `n choose 2`. -/
theorem par_prodComm (n : ℕ) :
    par (Equiv.prodComm (Fin n) (Fin n) : Perm (Fin n × Fin n)) = (n.choose 2 : ZMod 2) := by
  have h2 : (Equiv.prodComm (Fin n) (Fin n) : Perm (Fin n × Fin n)) ^ 2 = 1 := by
    ext x <;> simp [sq]
  have hfix : Fintype.card (Function.fixedPoints
      (Equiv.prodComm (Fin n) (Fin n) : Perm (Fin n × Fin n))) = n := by
    refine (Fintype.card_congr (β := Fin n)
      { toFun := fun x => x.1.1
        invFun := fun i => ⟨(i, i), rfl⟩
        left_inv := ?_
        right_inv := fun _ => rfl }).trans (Fintype.card_fin n)
    rintro ⟨⟨i, j⟩, h⟩
    have h' : j = i := congrArg Prod.fst h
    subst h'; rfl
  have hsign := sign_of_pow_two_eq_one h2
  rw [hfix, Fintype.card_prod, Fintype.card_fin] at hsign
  have hc : (n * n - n) / 2 = n.choose 2 := by
    rw [Nat.choose_two_right, Nat.mul_sub, mul_one]
  rw [hc] at hsign
  unfold par
  rw [hsign]
  rcases Nat.even_or_odd (n.choose 2) with h | h
  · rw [h.neg_one_pow, (ZMod.natCast_eq_zero_iff_even).2 h]; rfl
  · rw [h.neg_one_pow, (ZMod.natCast_eq_one_iff_odd).2 h]; decide

namespace OA
variable {k n : ℕ} (A : OA k n)

/-- Lemma 2.4 of Francetić–Herke–Wanless. -/
theorem par_sigma_swap {i j : Fin k} (h : i ≠ j) :
    par (A.sigma h.symm) = par (A.sigma h) + (n.choose 2 : ZMod 2) := by
  rw [← par_prodComm, ← par_trans]
  congr 1
  exact Equiv.ext fun r => rfl

/-- Equation (2.4) of Francetić–Herke–Wanless. -/
theorem tau_eq {c i j : Fin k} (hci : c ≠ i) (hcj : c ≠ j) :
    A.tau hci hcj = par (A.sigma hci) + par (A.sigma hcj) := by
  have h : (A.sigma hci).symm.trans (A.sigma hcj) = prodCongrRight (A.rho hci hcj) := by
    refine Equiv.ext fun ⟨s, y⟩ => Prod.ext ?_ rfl
    have h1 := (A.sigma hci).apply_symm_apply (s, y)
    have h2 : A.entry ((A.sigma hci).symm (s, y)) c = s := congrArg Prod.fst h1
    exact h2
  rw [← par_symm (A.sigma hci), ← par_trans, h, par_prodCongrRight]
  rfl

end OA

/-- Every actual `τ`-parity is plausible. -/
theorem Actual.plausible {k n : ℕ} {τ : Fin k → Fin k → Fin k → ZMod 2} (h : Actual k n τ) :
    Plausible k n τ := by
  obtain ⟨A, hA⟩ := h
  have two : ∀ z : ZMod 2, z + z = 0 := by decide
  refine ⟨fun c i j hci hcj hij => ?_, fun c i j l hci hcj hcl hij hil hjl => ?_,
    fun c i j hci hcj hij => ?_⟩
  · rw [← hA c i j hci hcj hij, ← hA c j i hcj hci hij.symm, A.tau_eq, A.tau_eq, add_comm]
  · rw [← hA c i j hci hcj hij, ← hA c i l hci hcl hil, ← hA c l j hcl hcj hjl.symm,
      A.tau_eq, A.tau_eq, A.tau_eq]
    linear_combination -two (par (A.sigma hcl))
  · rw [← hA c i j hci hcj hij, ← hA i c j hci.symm hij hcj, ← hA j c i hcj.symm hij.symm hci,
      A.tau_eq, A.tau_eq, A.tau_eq, A.par_sigma_swap hci, A.par_sigma_swap hcj,
      A.par_sigma_swap hij]
    linear_combination two (par (A.sigma hci)) + two (par (A.sigma hcj)) +
      two (par (A.sigma hij)) + two (n.choose 2 : ZMod 2)

/-- If every vector is a parity vector for `(k, n)`, then every plausible `τ`-parity is actual
(the direction of Theorem 4.2 of Francetić–Herke–Wanless that is needed). -/
theorem actual_of_parityVector {k n : ℕ} (hk : 3 ≤ k)
    (h : ∀ v : Pairs k → ZMod 2, ∃ A : OA k n, A.parityVector = v)
    {τ : Fin k → Fin k → Fin k → ZMod 2} (hτ : Plausible k n τ) : Actual k n τ := by
  have two : ∀ z : ZMod 2, z + z = 0 := by decide
  let z : Fin k := ⟨0, by omega⟩
  let o : Fin k := ⟨1, by omega⟩
  have hzo : z ≠ o := by simp [z, o]
  let C : ZMod 2 := (n.choose 2 : ZMod 2)
  let f : Fin k → ZMod 2 := fun j => if j = o then 0 else τ z o j
  let s : Fin k → Fin k → ZMod 2 := fun i j =>
    if i = z then f j else if j = z then f i + C else f i + C + τ i z j
  have hf : ∀ i j, z ≠ i → z ≠ j → i ≠ j → τ z i j = f i + f j := by
    intro i j hi hj hij
    by_cases h1 : i = o
    · subst h1; simp [f, hij.symm]
    · by_cases h2 : j = o
      · subst h2; simp only [f, h1, ite_true, ite_false, add_zero]; exact hτ.symm z i o hi hj hij
      · simp only [f, h1, h2, ite_false]
        rw [hτ.trans z i j o hi hj hzo hij h1 h2, hτ.symm z i o hi hzo h1]
  have hswap : ∀ i j, i ≠ j → s j i = s i j + C := by
    intro i j hij
    by_cases h1 : i = z
    · subst h1; simp [s, hij.symm]
    · by_cases h2 : j = z
      · subst h2; simp only [s, h1, ite_true, ite_false]; linear_combination -two C
      · simp only [s, h1, h2, ite_false]
        have h3 := hτ.cyclic z i j (Ne.symm h1) (Ne.symm h2) hij
        rw [hf i j (Ne.symm h1) (Ne.symm h2) hij] at h3
        change f i + f j + τ i z j + τ j z i = C at h3
        linear_combination h3 - two (f i) - two (τ i z j)
  have hτs : ∀ c i j, c ≠ i → c ≠ j → i ≠ j → τ c i j = s c i + s c j := by
    intro c i j hci hcj hij
    by_cases h1 : c = z
    · subst h1; simp only [s, ite_true]; exact hf i j hci hcj hij
    · by_cases h2 : i = z
      · subst h2
        simp only [s, h1, hij.symm, ite_true, ite_false]
        linear_combination -two (f c + C)
      · by_cases h3 : j = z
        · subst h3
          simp only [s, h1, h2, ite_true, ite_false]
          rw [hτ.symm c i z hci hcj hij]
          linear_combination -two (f c + C)
        · simp only [s, h1, h2, h3, ite_false]
          rw [hτ.trans c i j z hci hcj h1 hij h2 h3, hτ.symm c i z hci h1 h2]
          linear_combination -two (f c + C)
  obtain ⟨A, hA⟩ := h fun p => s p.1.1 p.1.2
  have hs : ∀ i j (hij : i ≠ j), par (A.sigma hij) = s i j := by
    intro i j hij
    rcases lt_or_gt_of_ne hij with hlt | hgt
    · exact congrFun hA ⟨(i, j), hlt⟩
    · have h1 : par (A.sigma hij.symm) = s j i := congrFun hA ⟨(j, i), hgt⟩
      rw [A.par_sigma_swap hij.symm, h1, hswap j i hij.symm]
  exact ⟨A, fun c i j hci hcj hij => by rw [A.tau_eq, hs, hs, hτs c i j hci hcj hij]⟩

/-! ### Choosing the orders -/

/-- For fixed `k ≥ 2` and all large `N`, every vector is the parity vector of an `OA(k, N)`. -/
theorem eventually_parityVector {k : ℕ} (hk : 2 ≤ k) :
    ∃ N₀, ∀ N ≥ N₀, ∀ v : Pairs k → ZMod 2, ∃ A : OA k N, A.parityVector = v := by
  classical
  let K := k + 1
  let Q := K.factorial ^ K
  have hQ0 : 0 < Q := pow_pos K.factorial_pos K
  have hpQ : ∀ p, p.Prime → p < K → p ^ K ∣ Q := fun p hp hpK =>
    pow_dvd_pow_of_dvd ((hp.dvd_factorial).2 hpK.le) K
  have : NeZero Q := ⟨hQ0.ne'⟩
  -- a prime `q` with `q + 1` divisible by `Q`
  obtain ⟨q, hqK, hq, hqQ⟩ := Nat.forall_exists_prime_gt_and_eq_mod
    (q := Q) (a := -1) isUnit_one.neg (K + 2)
  have hqQ' : Q ∣ q + 1 := by
    rw [← ZMod.natCast_eq_zero_iff]; push_cast; rw [hqQ]; ring
  obtain ⟨D⟩ := exists_OA_of_good (K := K) (q + 1) fun p hp hpK _ => (hpQ p hp hpK).trans hqQ'
  refine ⟨q * (Q + q + q * Q + k * k), fun N hN v => ?_⟩
  -- the primes below `K` that do not divide `N`
  let s := (Finset.range K).filter fun p => p.Prime ∧ ¬ p ∣ N
  let d := ∏ p ∈ s, p
  have hds : ∀ p, p.Prime → (p ∣ d ↔ p ∈ s) := fun p hp => by
    constructor
    · intro h
      obtain ⟨r, hr, hpr⟩ := (Nat.Prime.prime hp).exists_mem_finset_dvd h
      have hr' : r.Prime := (Finset.mem_filter.1 hr).2.1
      rwa [(Nat.prime_dvd_prime_iff_eq hp hr').1 hpr]
    · exact fun h => Finset.dvd_prod_of_mem _ h
  have hdK : d ∣ K.factorial := Finset.prod_primes_dvd _
    (fun p hp => (Finset.mem_filter.1 hp).2.1.prime)
    (fun p hp => ((Finset.mem_filter.1 hp).2.1.dvd_factorial).2
      (Finset.mem_range.1 (Finset.mem_filter.1 hp).1).le)
  have ht0 : d ^ K ≤ Q := Nat.le_of_dvd hQ0 (pow_dvd_pow_of_dvd hdK K)
  -- `N = q * t + u`
  let T := N / q
  have hT : Q + q + q * Q + k * k ≤ T := (Nat.le_div_iff_mul_le hq.pos).2 (by linarith)
  let t := d ^ K + Q * ((T - d ^ K) / Q)
  have htT : t ≤ T := by
    have := Nat.mul_div_le (T - d ^ K) Q
    simp only [t]; omega
  have htT' : T < t + Q := by
    have := Nat.lt_mul_div_succ (T - d ^ K) hQ0
    rw [Nat.mul_succ] at this
    simp only [t]; omega
  have hqt : q * t ≤ N := (Nat.mul_le_mul_left q htT).trans (Nat.mul_div_le N q)
  obtain ⟨u, hu⟩ := Nat.exists_eq_add_of_le hqt
  have hut : u < q + q * Q := by
    have h1 := Nat.lt_mul_div_succ N hq.pos
    have h2 : q * T ≤ q * (t + Q) := Nat.mul_le_mul_left q htT'.le
    rw [Nat.mul_succ] at h1
    rw [Nat.mul_add] at h2
    change N < q * T + q at h1
    omega
  have hpt : ∀ p, p.Prime → p < K → p ∣ t → p ∈ s := fun p hp hpK hpt => by
    have h1 : p ∣ Q := (dvd_pow_self p (by simp [K])).trans (hpQ p hp hpK)
    exact (hds p hp).1 (hp.dvd_of_dvd_pow ((Nat.dvd_add_left (h1.mul_right _)).1 hpt))
  have hst : ∀ p ∈ s, p ^ K ∣ t := fun p hp => by
    have hp' := Finset.mem_filter.1 hp
    exact dvd_add (pow_dvd_pow_of_dvd ((hds p hp'.2.1).2 hp) K)
      ((hpQ p hp'.2.1 (Finset.mem_range.1 hp'.1)).mul_right _)
  obtain ⟨B⟩ := exists_OA_of_good (K := K) t fun p hp hpK h => hst p (hpt p hp hpK h)
  obtain ⟨E⟩ := exists_OA_of_good (K := K) u fun p hp hpK h => by
    exfalso
    by_cases hpN : p ∣ N
    · rw [hu, Nat.dvd_add_left h, hp.dvd_mul] at hpN
      rcases hpN with h1 | h1
      · have := (Nat.prime_dvd_prime_iff_eq hp hq).1 h1
        omega
      · have h2 := (Finset.mem_filter.1 (hpt p hp hpK h1)).2.2
        exact h2 (by rw [hu]; exact dvd_add (h1.mul_left q) h)
    · have h1 : p ∈ s := Finset.mem_filter.2 ⟨Finset.mem_range.2 hpK, hp, hpN⟩
      have h2 : p ∣ t := (dvd_pow_self p (by simp [K])).trans (hst p h1)
      exact hpN (by rw [hu]; exact dvd_add (h2.mul_left q) h)
  have hqodd : Odd q := hq.odd_of_ne_two (by omega)
  obtain ⟨F, _, _, rfl⟩ := exists_field hq.isPrimePow
  have hcard : Fintype.card (Pairs k) ≤ t := by
    refine (card_pairs_le hk).trans ((Nat.mul_le_mul (Nat.sub_le k 1) (Nat.sub_le k 1)).trans ?_)
    omega
  rw [hu]
  exact exists_parityVector_wilson (ringChar_ne_two hqodd) hk (by omega) B
    (D.restrict (Nat.le_succ k)) (E.restrict (Nat.le_succ k)) (by omega) hcard v

/-- **Theorem 1.1** (Conjecture 4.9 of Francetić, Herke and Wanless). For any fixed `k ≥ 3` and
all sufficiently large `N`, every plausible `τ`-parity is actual for `(k, N)`. -/
theorem plausible_actual {k : ℕ} (hk : 3 ≤ k) :
    ∃ N₀, ∀ N ≥ N₀, ∀ τ, Plausible k N τ → Actual k N τ := by
  obtain ⟨N₀, h⟩ := eventually_parityVector (k := k) (by omega)
  exact ⟨N₀, fun N hN _ hτ => actual_of_parityVector hk (h N hN) hτ⟩

end MolsParity

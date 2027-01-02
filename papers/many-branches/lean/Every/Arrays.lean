/-
Orthogonal arrays (MacNeish's theorem) and the sieve condition.
Taken from the Lean proof of paper 8 (`MolsParity`), with a shorter construction over a field.
-/
import Every.Pieces

open Finset

namespace Every

theorem HasOA.ofFintype {R S : Type} [Fintype S] {k n : ℕ} (h : Fintype.card S = n) {A : R → Fin k → S}
    (hA : IsOA A) : HasOA k n := by
  let e := Fintype.equivFinOfCardEq h
  exact ⟨R, fun r i => e (A r i), fun i j hij => (e.prodCongr e).bijective.comp (hA i j hij)⟩

theorem HasOA.prod {k m n : ℕ} (A : HasOA k m) (B : HasOA k n) : HasOA k (m * n) := by
  obtain ⟨R, A, hA⟩ := A
  obtain ⟨S, B, hB⟩ := B
  refine HasOA.ofFintype (S := Fin m × Fin n) (R := R × S) (A := fun r i => (A r.1 i, B r.2 i)) (by simp) ?_
  exact fun i j hij => (((Equiv.ofBijective _ (hA i j hij)).prodCongr
    (Equiv.ofBijective _ (hB i j hij))).trans (Equiv.prodProdProdComm _ _ _ _)).bijective

theorem hasOA_zero (k : ℕ) : HasOA k 0 :=
  ⟨Empty, fun e => e.elim, fun _ _ _ => ⟨fun e => e.elim, fun p => p.1.elim0⟩⟩

theorem hasOA_one (k : ℕ) : HasOA k 1 :=
  ⟨Unit, fun _ _ => 0, fun _ _ _ => ⟨fun _ _ _ => rfl, fun _ => ⟨(), Subsingleton.elim _ _⟩⟩⟩

theorem hasOA_primePow {k p n : ℕ} (hp : p.Prime) (hn : n ≠ 0) (hk : k ≤ p ^ n + 1) : HasOA k (p ^ n) := by
  classical
  have : Fact p.Prime := ⟨hp⟩
  let F := GaloisField p n
  let _ : Fintype F := Fintype.ofFinite _
  have hF : Fintype.card F = p ^ n := by rw [← Nat.card_eq_fintype_card, GaloisField.card p n hn]
  obtain ⟨c⟩ : Nonempty (Fin k ↪ Option F) :=
    Function.Embedding.nonempty_of_card_le (by simpa [hF] using hk)
  let f : Option F → F × F → F := fun o x => o.elim x.2 fun a => x.1 + a * x.2
  refine HasOA.ofFintype (S := F) (R := F × F) (A := fun x i => f (c i) x) hF fun i j hij => ?_
  rw [Fintype.bijective_iff_injective_and_card]
  refine ⟨fun x y h => ?_, rfl⟩
  obtain ⟨h1, h2⟩ := Prod.mk.inj h
  have hc := c.injective.ne hij
  simp only at h1 h2
  generalize c i = a at h1 hc
  generalize c j = b at h2 hc
  rcases a with _ | a <;> rcases b with _ | b <;> simp only [f, Option.elim] at h1 h2
  · exact absurd rfl hc
  · rw [h1] at h2; exact Prod.ext (add_right_cancel h2) h1
  · rw [h2] at h1; exact Prod.ext (add_right_cancel h1) h2
  · have hab : a - b ≠ 0 := sub_ne_zero.2 fun h => hc (by rw [h])
    have h3 : x.2 = y.2 := mul_left_cancel₀ hab (by linear_combination h1 - h2)
    rw [h3] at h1; exact Prod.ext (add_right_cancel h1) h3

/-- Every prime power that exactly divides `n` is at least `K`. -/
def Rough (K n : ℕ) : Prop := ∀ p, p.Prime → p ∣ n → K ≤ p ^ n.factorization p

theorem Rough.left {K a b : ℕ} (hab : a.Coprime b) (h : Rough K (a * b)) : Rough K a := by
  rcases Nat.eq_zero_or_pos a with rfl | ha
  · simpa using h
  intro p hp hpa
  have := h p hp (hpa.mul_right b)
  rwa [Nat.factorization_eq_of_coprime_left hab
    (Nat.mem_primeFactorsList ha.ne' |>.2 ⟨hp, hpa⟩)] at this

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


/-- MacNeish's theorem. -/
theorem hasOA_of_rough {k K : ℕ} (hk : k ≤ K + 1) : ∀ n, Rough K n → HasOA k n := by
  intro n
  induction n using Nat.recOnPosPrimePosCoprime with
  | zero => exact fun _ => hasOA_zero k
  | one => exact fun _ => hasOA_one k
  | prime_pow p n hp hn =>
    intro h
    have h1 := h p hp (dvd_pow_self p hn.ne')
    rw [hp.factorization_pow, Finsupp.single_eq_same] at h1
    exact hasOA_primePow hp hn.ne' (by omega)
  | coprime a b ha hb hab iha ihb =>
    intro h
    exact (iha (h.left hab)).prod (ihb (Rough.left hab.symm (by rwa [mul_comm])))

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

end Every

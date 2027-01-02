import OrderTwo.PrimeCount
/-! # Partial difference sets whose group order is prime to the eigenvalue gap

`D` is a regular partial difference set in `K` with integer eigenvalues `r`, `t` and no prime divisor
of `|K|` divides `r - t`. Then `|K|` is odd, no element of `K` has order divisible by primes of both
kinds (`p ∣ k - r` and `p ∣ k - t`), and the elements of the two kinds are counted by the two
multiplicities. -/
namespace OrderTwo.Prime
open Finset

variable {K : Type*} [Group K] [Fintype K] [DecidableEq K]

/-- the order of `K` is odd -/
theorem coprime_odd {D : Finset K} {k l m : ℕ} (hD : IsPDS D k l m) {r t : ℤ}
    (hs : r + t = (l : ℤ) - m) (hc : ∀ p : ℕ, p.Prime → p ∣ Fintype.card K → ¬ (p : ℤ) ∣ r - t)
    (hm : 0 < m) (hmk : m < k) (hn : k + 1 < Fintype.card K) : Odd (Fintype.card K) := by
  by_contra h
  rw [Nat.not_odd_iff_even] at h
  have h2 := hc 2 Nat.prime_two h.two_dvd
  refine absurd (hD.odd_card ?_ hm hmk hn) (Nat.not_odd_iff_even.2 h)
  rw [Nat.odd_iff]
  push_cast at h2
  omega

/-- the two kinds of elements -/
def Kind (k : ℕ) (r : ℤ) (g : K) : Prop := ∀ p : ℕ, p.Prime → p ∣ orderOf g → (p : ℤ) ∣ k - r

/-- **No mixed elements.** For `g ≠ 1`, either all primes in the order of `g` divide `k - r` and none
divides `k - t`, and then `x g x⁻¹ ∈ D` for exactly `k - r` elements `x`, or the same holds with `r`
and `t` exchanged. -/
theorem no_mixed {D : Finset K} {k l m : ℕ} (hD : IsPDS D k l m) {r t : ℤ}
    (hs : r + t = (l : ℤ) - m) (hpr : r * t = (m : ℤ) - k) (hrt : r ≠ t)
    (hc : ∀ p : ℕ, p.Prime → p ∣ Fintype.card K → ¬ (p : ℤ) ∣ r - t) {g : K} (hg : g ≠ 1) :
    (Kind k r g ∧ ¬ Kind k t g ∧ (#{x : K | x * g * x⁻¹ ∈ D} : ℤ) = k - r) ∨
    (Kind k t g ∧ ¬ Kind k r g ∧ (#{x : K | x * g * x⁻¹ ∈ D} : ℤ) = k - t) := by
  have hpar := srg_param hD.srg Fintype.card_pos hs hpr
  have A : ∀ p : ℕ, p.Prime → p ∣ orderOf g →
      (¬ (p : ℤ) ∣ k - t ∧ (p : ℤ) ∣ k - r ∧ (#{x : K | x * g * x⁻¹ ∈ D} : ℤ) = k - r) ∨
      (¬ (p : ℤ) ∣ k - r ∧ (p : ℤ) ∣ k - t ∧ (#{x : K | x * g * x⁻¹ ∈ D} : ℤ) = k - t) := by
    intro p hp hpg
    have : Fact p.Prime := ⟨hp⟩
    have hpn := hpg.trans (orderOf_dvd_card (x := g))
    have h1 := hc p hp hpn
    have hd : (p : ℤ) ∣ (k - t) * (k - r) := by
      rw [← hpar]; exact (Int.natCast_dvd_natCast.2 hpn).mul_right _
    by_cases h2 : (p : ℤ) ∣ k - t
    · have h3 : ¬ (p : ℤ) ∣ k - r := fun h3 => h1 (by
        have := dvd_sub h2 h3
        rwa [show (k : ℤ) - t - (k - r) = r - t by ring] at this)
      refine Or.inr ⟨h3, h2, pds_count_gen hD (by linarith) (by linarith) (fun h => h1 ?_) h3 hpg⟩
      rw [← neg_sub, dvd_neg]; exact h
    · exact Or.inl ⟨h2, ((Nat.prime_iff_prime_int.1 hp).dvd_or_dvd hd).resolve_left h2,
        pds_count_gen hD hs hpr h1 h2 hpg⟩
  obtain ⟨p, hp, hpg⟩ := Nat.exists_prime_and_dvd (fun e => hg (orderOf_eq_one_iff.1 e))
  rcases A p hp hpg with ⟨h1, -, h3⟩ | ⟨h1, -, h3⟩
  · refine Or.inl ⟨fun q hq hqg => ?_, fun h => h1 (h p hp hpg), h3⟩
    rcases A q hq hqg with ⟨-, h, -⟩ | ⟨-, -, h⟩
    · exact h
    · exact absurd (by linarith) hrt
  · refine Or.inr ⟨fun q hq hqg => ?_, fun h => h1 (h p hp hpg), h3⟩
    rcases A q hq hqg with ⟨-, -, h⟩ | ⟨-, h, -⟩
    · exact absurd (by linarith) hrt
    · exact h

open Classical in
/-- **The multiplicities count elements.** If `a` is the number of elements `g ≠ 1` of the first kind
and `b` the number of the second kind, then `a + b = |K| - 1` and `k + a r + b t = 0`. These are the two
equations that define the multiplicities of the eigenvalues `r` and `t`. -/
theorem multiplicities {D : Finset K} {k l m : ℕ} (hD : IsPDS D k l m) {r t : ℤ}
    (hs : r + t = (l : ℤ) - m) (hpr : r * t = (m : ℤ) - k) (hrt : r ≠ t)
    (hc : ∀ p : ℕ, p.Prime → p ∣ Fintype.card K → ¬ (p : ℤ) ∣ r - t) :
    #{g : K | g ≠ 1 ∧ Kind k r g} + #{g : K | g ≠ 1 ∧ Kind k t g} + 1 = Fintype.card K ∧
    (k : ℤ) + #{g : K | g ≠ 1 ∧ Kind k r g} * r + #{g : K | g ≠ 1 ∧ Kind k t g} * t = 0 := by
  have tot : ∑ g : K, (#{x : K | x * g * x⁻¹ ∈ D} : ℤ) = Fintype.card K * k := by
    simp_rw [card_filter]
    push_cast
    rw [sum_comm]
    have : ∀ x : K, ∑ g : K, (if x * g * x⁻¹ ∈ D then (1 : ℤ) else 0) = k := fun x => by
      refine (Equiv.sum_comp (MulAut.conj x).toEquiv (fun g => if g ∈ D then (1 : ℤ) else 0)).trans ?_
      simp [← hD.card]
    simp [this]
  have pt : ∀ g : K, (#{x : K | x * g * x⁻¹ ∈ D} : ℤ) =
      (if g ≠ 1 ∧ Kind k r g then (k - r : ℤ) else 0) + (if g ≠ 1 ∧ Kind k t g then (k - t : ℤ) else 0) := by
    intro g
    by_cases hg : g = 1
    · subst hg; simp [hD.one]
    · rcases no_mixed hD hs hpr hrt hc hg with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ <;> simp [hg, h1, h2, h3]
  have pt1 : ∀ g : K, (1 : ℕ) = (if g ≠ 1 ∧ Kind k r g then 1 else 0) +
      (if g ≠ 1 ∧ Kind k t g then 1 else 0) + if g = 1 then 1 else 0 := by
    intro g
    by_cases hg : g = 1
    · simp [hg]
    · rcases no_mixed hD hs hpr hrt hc hg with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ <;> simp [hg, h1, h2]
  have c1 : #{g : K | g ≠ 1 ∧ Kind k r g} + #{g : K | g ≠ 1 ∧ Kind k t g} + 1 = Fintype.card K := by
    rw [← card_univ, card_eq_sum_ones univ, sum_congr rfl fun g _ => pt1 g, sum_add_distrib,
      sum_add_distrib, card_filter, card_filter]
    simp
  refine ⟨c1, ?_⟩
  rw [sum_congr rfl fun g _ => pt g, sum_add_distrib, ← sum_filter, ← sum_filter, sum_const,
    sum_const, nsmul_eq_mul, nsmul_eq_mul] at tot
  have c2 : (#{g : K | g ≠ 1 ∧ Kind k r g} : ℤ) + #{g : K | g ≠ 1 ∧ Kind k t g} + 1 =
    Fintype.card K := by exact_mod_cast c1
  linear_combination -tot + (k : ℤ) * c2

end OrderTwo.Prime

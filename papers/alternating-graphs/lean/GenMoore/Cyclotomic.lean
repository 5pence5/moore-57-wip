import GenMoore.Symmetry

/-! # Which integers are squares in the field of `p`-th roots of unity -/

namespace GenMoore

open Module

theorem exists_field {p : ℕ} (hp : p.Prime) :
    ∃ (K : Type) (_ : Field K) (_ : CharZero K), IsCyclotomicExtension {p} ℚ K := by
  have : NeZero ((p : ℕ) : ℚ) := ⟨by exact_mod_cast hp.ne_zero⟩
  refine ⟨CyclotomicField p ℚ, inferInstance, inferInstance, ?_⟩
  have : NeZero p := ⟨hp.ne_zero⟩
  have h := CyclotomicField.isCyclotomicExtension p ℚ
  convert h
  exact Subsingleton.elim _ _

/-- A positive integer that is a square in `ℚ(ζ_p)`, for an odd prime `p`, is a square, or `p ≡ 1 (mod 4)`
and its product with `p` is a square. -/
theorem isSquare_cyclotomic {p : ℕ} [hp : Fact p.Prime] (hp2 : p ≠ 2) (K : Type) [Field K]
    [CharZero K] [IsCyclotomicExtension {p} ℚ K] {m : ℤ} (hm : 0 < m) (h : IsSquare ((m : ℤ) : K)) :
    IsSquare m ∨ (p % 4 = 1 ∧ IsSquare ((p : ℤ) * m)) := by
  have : NeZero p := ⟨hp.1.ne_zero⟩
  have hζ := IsCyclotomicExtension.zeta_spec p ℚ K
  have : FiniteDimensional ℚ K := IsCyclotomicExtension.finiteDimensional {p} ℚ K
  have : IsGalois ℚ K := IsCyclotomicExtension.isGalois {p} ℚ K
  have : IsCyclic (K ≃ₐ[ℚ] K) :=
    isCyclic_of_injective (IsCyclotomicExtension.autEquivPow K
      (Polynomial.cyclotomic.irreducible_rat hp.1.pos)).toMonoidHom
      (IsCyclotomicExtension.autEquivPow K (Polynomial.cyclotomic.irreducible_rat hp.1.pos)).injective
  obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := K ≃ₐ[ℚ] K)
  -- what `g` fixes is rational
  have rat : ∀ x : K, g x = x → ∃ r : ℚ, algebraMap ℚ K r = x := fun x hx => by
    refine (IsGalois.mem_bot_iff_fixed x).2 fun τ => ?_
    obtain ⟨i, rfl⟩ := Subgroup.mem_zpowers_iff.1 (hg τ)
    have : g ∈ MulAction.stabilizer (K ≃ₐ[ℚ] K) x := hx
    exact Subgroup.zpow_mem _ this i
  have sgn : ∀ (x : K) (r : ℚ), x * x = algebraMap ℚ K r → g x = x ∨ g x = -x := fun x r hx => by
    have h1 : g x * g x = x * x := by rw [← map_mul, hx, AlgEquiv.commutes]
    exact mul_self_eq_mul_self_iff.1 h1
  have down : ∀ (x : K) (r : ℤ), x * x = (r : K) → g x = x → IsSquare r := fun x r hx hgx => by
    obtain ⟨t, rfl⟩ := rat x hgx
    rw [← Rat.isSquare_intCast_iff]
    refine ⟨t, (algebraMap ℚ K).injective ?_⟩
    rw [map_mul, hx]; simp
  obtain ⟨s, hs⟩ := h
  -- the quadratic Gauss sum
  let χ : MulChar (ZMod p) K := (quadraticChar (ZMod p)).ringHomComp (Int.castRingHom K)
  have hc2 : ringChar (ZMod p) ≠ 2 := by rw [ZMod.ringChar_zmod_n]; exact hp2
  have hχ1 : χ ≠ 1 := by
    intro h1
    refine quadraticChar_ne_one hc2 ?_
    exact (MulChar.ringHomComp_eq_one_iff (RingHom.injective_int (Int.castRingHom K))).1 h1
  have hχ2 : χ.IsQuadratic := (quadraticChar_isQuadratic (ZMod p)).comp _
  let ψ : AddChar (ZMod p) K := AddChar.zmodChar p hζ.pow_eq_one
  have hψ : ψ.IsPrimitive := AddChar.zmodChar_primitive_of_primitive_root p hζ
  have gs := gaussSum_sq hχ1 hχ2 hψ
  rw [ZMod.card] at gs
  obtain ⟨u, hu, hu'⟩ : ∃ u : ℤ, χ (-1) = (u : K) ∧ (u = 1 ∨ u = -1) := by
    refine ⟨quadraticChar (ZMod p) (-1), rfl, ?_⟩
    exact quadraticChar_dichotomy (neg_ne_zero.2 one_ne_zero)
  have gs' : gaussSum χ ψ * gaussSum χ ψ = ((u * p : ℤ) : K) := by
    rw [← pow_two, gs, hu]; push_cast; rfl
  have npsq : ¬ IsSquare (u * (p : ℤ)) := by
    rintro ⟨t, ht⟩
    have h1 : (p : ℤ) ∣ t * t := ⟨u, by rw [← ht]; ring⟩
    have h2 : (p : ℤ) ∣ t := (Nat.prime_iff_prime_int.1 hp.1).dvd_of_dvd_pow (n := 2) (by rwa [pow_two])
    obtain ⟨w, rfl⟩ := h2
    have hp0 : (p : ℤ) ≠ 0 := by exact_mod_cast hp.1.ne_zero
    have h3 : u = p * (w * w) := mul_right_cancel₀ hp0 (by rw [ht]; ring)
    have h4 : (p : ℤ) ∣ 1 := by
      rcases hu' with h5 | h5
      · exact ⟨w * w, by rw [← h3, h5]⟩
      · exact ⟨-(w * w), by linarith⟩
    have := Int.le_of_dvd one_pos h4
    have := hp.1.two_le
    omega
  rcases sgn s m (by rw [← hs]; simp) with h1 | h1
  · exact Or.inl (down s m hs.symm h1)
  right
  have h2 : g (gaussSum χ ψ) = -gaussSum χ ψ :=
    (sgn _ (u * p : ℤ) (by rw [gs']; simp)).resolve_left fun h => npsq (down _ _ gs' h)
  have h3 : IsSquare (u * p * m) := by
    refine down (gaussSum χ ψ * s) _ ?_ (by rw [map_mul, h1, h2]; ring)
    push_cast at gs' hs ⊢
    linear_combination s * s * gs' - (u : K) * p * hs
  have hpos : (0 : ℤ) < p := by exact_mod_cast hp.1.pos
  have u1 : u = 1 := by
    rcases hu' with h5 | h5
    · exact h5
    · exfalso
      obtain ⟨t, ht⟩ := h3
      rw [h5] at ht
      nlinarith [mul_self_nonneg t, mul_pos hpos hm]
  subst u1
  refine ⟨?_, by simpa using h3⟩
  have h4 : quadraticChar (ZMod p) (-1) = 1 := by
    have : ((quadraticChar (ZMod p) (-1) : ℤ) : K) = ((1 : ℤ) : K) := hu
    exact_mod_cast this
  have h5 : IsSquare (-1 : ZMod p) := (quadraticChar_one_iff_isSquare (neg_ne_zero.2 one_ne_zero)).1 h4
  have h6 := ZMod.exists_sq_eq_neg_one_iff.1 h5
  rcases hp.1.eq_two_or_odd with h7 | h7 <;> omega

open Finset in
/-- **Proposition 5.1.** `A` solves the equation with period 2 on `k² + 1` vertices and `σ` is a symmetry
of odd prime order `p` with `d` orbits of length `p`, where `d` is odd. Then `4k - 3` or `4k - 7` is a
square, or `p ≡ 1 (mod 4)` and one of them times `p` is a square. -/
theorem symmetry_odd {V : Type*} [Fintype V] [DecidableEq V] {k : ℤ} {A B : Matrix V V ℤ}
    (h : Pair k A B) (hk : 2 ≤ k) {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) {σ : Equiv.Perm V}
    (hσ : σ ^ p = 1) (hA : ∀ x y, A (σ x) (σ y) = A x y) {d : ℕ}
    (hd : d * p + Fintype.card {x // σ x = x} = Fintype.card V) (hodd : Odd d) :
    IsSquare (4 * k - 3) ∨ IsSquare (4 * k - 7) ∨
      (p % 4 = 1 ∧ (IsSquare (p * (4 * k - 3)) ∨ IsSquare (p * (4 * k - 7)))) := by
  have : Fact p.Prime := ⟨hp⟩
  have : NeZero p := ⟨hp.ne_zero⟩
  obtain ⟨K, _, _, _⟩ := exists_field hp
  have hζ := IsCyclotomicExtension.zeta_spec p ℚ K
  rcases symmetry_square h hp hσ hA hζ hd hodd with h1 | h1 <;>
    rcases isSquare_cyclotomic hp2 K (by linarith) h1 with h2 | h2 <;> tauto

/-- The same for order two. -/
theorem symmetry_two {V : Type*} [Fintype V] [DecidableEq V] {k : ℤ} {A B : Matrix V V ℤ}
    (h : Pair k A B) {σ : Equiv.Perm V} (hσ : σ ^ 2 = 1) (hA : ∀ x y, A (σ x) (σ y) = A x y) {d : ℕ}
    (hd : d * 2 + Fintype.card {x // σ x = x} = Fintype.card V) (hodd : Odd d) :
    IsSquare (4 * k - 3) ∨ IsSquare (4 * k - 7) := by
  have hζ : IsPrimitiveRoot (-1 : ℚ) 2 := IsPrimitiveRoot.neg_one 0 (by norm_num)
  have := symmetry_square h Nat.prime_two hσ hA hζ hd hodd
  rwa [Rat.isSquare_intCast_iff, Rat.isSquare_intCast_iff] at this

/-- For even `k`, if neither number is a square or `p` times a square, then `σ` fixes an odd number of
vertices. -/
theorem odd_fixed {V : Type*} [Fintype V] [DecidableEq V] {k : ℤ} {A B : Matrix V V ℤ}
    (h : Pair k A B) (hk : 2 ≤ k) (hke : Even k) {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    {σ : Equiv.Perm V} (hσ : σ ^ p = 1) (hA : ∀ x y, A (σ x) (σ y) = A x y)
    (h1 : ¬ IsSquare (4 * k - 7)) (h2 : ¬ IsSquare (p * (4 * k - 3))) (h3 : ¬ IsSquare (p * (4 * k - 7))) :
    Odd (Fintype.card {x // σ x = x}) := by
  have : NeZero p := ⟨hp.ne_zero⟩
  obtain ⟨K, _, _, _⟩ := exists_field hp
  have hz := IsCyclotomicExtension.zeta_spec p ℚ K
  have hd := finrank_twist hp hσ hz
  by_contra hf
  rw [Nat.not_odd_iff_even] at hf
  have hn : Odd (Fintype.card V) := by
    have : Odd ((Fintype.card V : ℕ) : ℤ) := by rw [h.card]; exact (hke.pow_of_ne_zero two_ne_zero).add_one
    exact_mod_cast this
  have hodd : Odd (finrank K (twist K σ
      (IsCyclotomicExtension.zeta p ℚ K))) := by
    rw [← hd, Nat.odd_add] at hn
    exact (Nat.odd_mul.1 (hn.2 hf)).1
  rcases symmetry_odd h hk hp hp2 hσ hA hd hodd with h4 | h4 | ⟨-, h4 | h4⟩
  · obtain ⟨r, hr⟩ := h4
    obtain ⟨t, ht⟩ := hke
    have h5 : r % 2 = 1 := by
      rcases Int.emod_two_eq_zero_or_one r with h6 | h6
      · obtain ⟨w, hw⟩ : ∃ w, r = 2 * w := ⟨r / 2, by omega⟩
        rw [hw] at hr
        have : 4 * k - 3 = 4 * (w * w) := by rw [hr]; ring
        omega
      · exact h6
    obtain ⟨w, hw⟩ : ∃ w, r = 2 * w + 1 := ⟨r / 2, by omega⟩
    obtain ⟨z, hz⟩ := Int.even_mul_succ_self w
    have : 4 * k - 3 = 4 * (w * (w + 1)) + 1 := by rw [hr, hw]; ring
    omega
  · exact h1 h4
  · exact h2 h4
  · exact h3 h4

end GenMoore

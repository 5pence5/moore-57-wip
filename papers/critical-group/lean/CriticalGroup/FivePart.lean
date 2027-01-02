import Mathlib

/-!
# A finite abelian group from its extension

`K` is an extension of `(Z/50)^1728` by `(Z/65)^1519`, and `K/5K` has order `5^(3249-e)`. Then `K` is
determined by `e`.
-/

namespace CriticalGroup.Five

/-- The orders of cyclic factors that can occur. -/
def m : Fin 6 → ℕ := ![1, 2, 13, 5, 25, 125]

instance (j : Fin 6) : NeZero (m j) := ⟨by fin_cases j <;> decide⟩

theorem prime_power {p e : ℕ} (hp : p.Prime) (h : p ^ e ∣ 3250) : ∃ j, p ^ e = m j := by
  rcases Nat.eq_zero_or_pos e with rfl | he
  · exact ⟨0, by simp [m]⟩
  have hp' : p = 2 ∨ p = 5 ∨ p = 13 := by
    have h1 : p ∣ 2 * 5 ^ 3 * 13 := (dvd_pow_self p he.ne').trans h
    rcases (hp.dvd_mul).1 h1 with h1 | h1
    · rcases (hp.dvd_mul).1 h1 with h1 | h1
      · exact Or.inl ((Nat.prime_dvd_prime_iff_eq hp (by norm_num)).1 h1)
      · exact Or.inr (Or.inl ((Nat.prime_dvd_prime_iff_eq hp (by norm_num)).1 (hp.dvd_of_dvd_pow h1)))
    · exact Or.inr (Or.inr ((Nat.prime_dvd_prime_iff_eq hp (by norm_num)).1 h1))
  have up : ∀ c, ¬ p ^ c ∣ 3250 → e < c := fun c hc => by
    by_contra hlt
    exact hc ((pow_dvd_pow p (not_lt.1 hlt)).trans h)
  rcases hp' with rfl | rfl | rfl
  · have := up 2 (by norm_num)
    obtain rfl : e = 1 := by omega
    exact ⟨1, by simp [m]⟩
  · have := up 4 (by norm_num)
    interval_cases e
    · exact ⟨3, by simp [m]⟩
    · exact ⟨4, by simp [m]⟩
    · exact ⟨5, by simp [m]⟩
  · have := up 2 (by norm_num)
    obtain rfl : e = 1 := by omega
    exact ⟨2, by simp [m]⟩

/-- A finite group killed by 3250 is a product of these factors. -/
theorem decompose {K : Type*} [AddCommGroup K] [Finite K] (h : ∀ g : K, 3250 • g = 0) :
    ∃ (ι : Type) (_ : Fintype ι) (c : ι → Fin 6), Nonempty (K ≃+ ∀ i, ZMod (m (c i))) := by
  classical
  obtain ⟨ι, hι, p, hp, e, ⟨E⟩⟩ := AddCommGroup.equiv_directSum_zmod_of_finite K
  let E' := E.trans (DirectSum.addEquivProd fun i => ZMod (p i ^ e i))
  have h1 : ∀ i, ∃ j, p i ^ e i = m j := fun i => by
    refine prime_power (hp i) ((ZMod.natCast_eq_zero_iff _ _).1 ?_)
    have h2 := congrFun (congrArg E' (h (E'.symm (Pi.single i 1)))) i
    rw [map_nsmul, E'.apply_symm_apply, map_zero] at h2
    simpa using h2
  choose c hc using h1
  refine ⟨ι, hι, c, ⟨?_⟩⟩
  have : (fun i => p i ^ e i) = fun i => m (c i) := funext hc
  exact E'.trans (AddEquiv.piCongrRight fun i => (ZMod.ringEquivCongr (hc i)).toAddEquiv)

theorem card_sub {ι : Type} [Fintype ι] {c : ι → Fin 6} (P : ∀ j, ZMod (m j) → Prop) (u : Fin 6 → ℕ)
    (hu : ∀ j, Nat.card {x // P j x} = u j) :
    Nat.card {x : ∀ i, ZMod (m (c i)) // ∀ i, P _ (x i)} =
      ∏ j, u j ^ Nat.card {i // c i = j} := by
  classical
  rw [Nat.card_congr (Equiv.subtypePiEquivPi (p := fun i x => P (c i) x)), Nat.card_pi]
  simp_rw [hu]
  rw [← Finset.prod_fiberwise' Finset.univ c u]
  refine Finset.prod_congr rfl fun j _ => ?_
  rw [Finset.prod_const, Nat.card_eq_fintype_card, Fintype.card_subtype]

theorem exps {a b c a' b' c' : ℕ} (h : 2 ^ a * 13 ^ b * 5 ^ c = 2 ^ a' * 13 ^ b' * 5 ^ c') :
    a = a' ∧ b = b' ∧ c = c' := by
  have p2 : Nat.Prime 2 := by norm_num
  have p5 : Nat.Prime 5 := by norm_num
  have p13 : Nat.Prime 13 := by norm_num
  have key : ∀ q, (2 ^ a * 13 ^ b * 5 ^ c).factorization q = (2 ^ a' * 13 ^ b' * 5 ^ c').factorization q :=
    fun q => by rw [h]
  have ex : ∀ x y z q, (2 ^ x * 13 ^ y * 5 ^ z).factorization q =
      x * (if 2 = q then 1 else 0) + y * (if 13 = q then 1 else 0) + z * (if 5 = q then 1 else 0) := by
    intro x y z q
    rw [Nat.factorization_mul (by positivity) (by positivity),
      Nat.factorization_mul (by positivity) (by positivity), p2.factorization_pow,
      p13.factorization_pow, p5.factorization_pow]
    simp [Finsupp.single_apply, eq_comm]
  have k2 := key 2; have k13 := key 13; have k5 := key 5
  rw [ex, ex] at k2 k13 k5
  norm_num at k2 k13 k5
  exact ⟨k2, k13, k5⟩

theorem split_order (a b : ℕ) : 65 ^ a * 50 ^ b = 2 ^ b * 13 ^ a * 5 ^ (a + 2 * b) := by
  rw [show 65 = 13 * 5 by norm_num, show 50 = 2 * 5 ^ 2 by norm_num, mul_pow, mul_pow, pow_add,
    pow_mul]
  ring

theorem solve {A B C N1 N2 N3 N4 N5 e : ℕ}
    (n0 : 65 ^ A * 50 ^ B = 2 ^ N1 * 13 ^ N2 * 5 ^ N3 * 25 ^ N4 * 125 ^ N5)
    (hQ : 5 ^ N3 * 5 ^ N4 * 5 ^ N5 * 5 ^ e = 5 ^ C)
    (cH : 2 ^ N1 * 13 ^ N2 * 5 ^ N3 * 5 ^ N4 * 25 ^ N5 * 5 ^ B = 65 ^ A * 50 ^ B) :
    B = N1 ∧ A = N2 ∧ A + 2 * B = N3 + 2 * N4 + 3 * N5 ∧ N3 + N4 + N5 + e = C ∧
      N3 + N4 + 2 * N5 + B = A + 2 * B := by
  have p25 : ∀ k, (25 : ℕ) ^ k = 5 ^ (2 * k) := fun k => by rw [pow_mul]; norm_num
  have p125 : ∀ k, (125 : ℕ) ^ k = 5 ^ (3 * k) := fun k => by rw [pow_mul]; norm_num
  rw [p25, p125, split_order] at n0
  rw [p25, split_order] at cH
  have x0 := exps (a' := N1) (b' := N2) (c' := N3 + 2 * N4 + 3 * N5)
    (n0.trans (by rw [pow_add, pow_add]; ring))
  have x1 := Nat.pow_right_injective (le_refl 2 |>.trans (by norm_num : 2 ≤ 5))
    (show 5 ^ (N3 + N4 + N5 + e) = 5 ^ C by rw [pow_add, pow_add, pow_add, hQ])
  have x2 := exps (a := N1) (b := N2) (c := N3 + N4 + 2 * N5 + B)
    (Eq.trans (by rw [pow_add, pow_add, pow_add]; ring) cH)
  exact ⟨x0.1, x0.2.1, x0.2.2, x1, x2.2.2⟩

theorem torsion_card (j : Fin 6) :
    Nat.card {x : ZMod (m j) // 5 • x = 0} = (![1, 1, 1, 5, 5, 5] : Fin 6 → ℕ) j := by
  have c0 : Nat.card {x : ZMod 1 // 5 • x = 0} = 1 := by rw [Nat.card_eq_fintype_card]; decide +kernel
  have c1 : Nat.card {x : ZMod 2 // 5 • x = 0} = 1 := by rw [Nat.card_eq_fintype_card]; decide +kernel
  have c2 : Nat.card {x : ZMod 13 // 5 • x = 0} = 1 := by rw [Nat.card_eq_fintype_card]; decide +kernel
  have c3 : Nat.card {x : ZMod 5 // 5 • x = 0} = 5 := by rw [Nat.card_eq_fintype_card]; decide +kernel
  have c4 : Nat.card {x : ZMod 25 // 5 • x = 0} = 5 := by rw [Nat.card_eq_fintype_card]; decide +kernel
  have c5 : Nat.card {x : ZMod 125 // 5 • x = 0} = 5 := by rw [Nat.card_eq_fintype_card]; decide +kernel
  fin_cases j
  exacts [c0, c1, c2, c3, c4, c5]

theorem half_card (j : Fin 6) : Nat.card {x : ZMod (m j) // ∃ y : ZMod (m j), 5 • x = 25 • y} =
    (![1, 2, 13, 5, 5, 25] : Fin 6 → ℕ) j := by
  have c0 : Nat.card {x : ZMod 1 // ∃ y : ZMod 1, 5 • x = 25 • y} = 1 := by rw [Nat.card_eq_fintype_card]; decide +kernel
  have c1 : Nat.card {x : ZMod 2 // ∃ y : ZMod 2, 5 • x = 25 • y} = 2 := by rw [Nat.card_eq_fintype_card]; decide +kernel
  have c2 : Nat.card {x : ZMod 13 // ∃ y : ZMod 13, 5 • x = 25 • y} = 13 := by rw [Nat.card_eq_fintype_card]; decide +kernel
  have c3 : Nat.card {x : ZMod 5 // ∃ y : ZMod 5, 5 • x = 25 • y} = 5 := by rw [Nat.card_eq_fintype_card]; decide +kernel
  have c4 : Nat.card {x : ZMod 25 // ∃ y : ZMod 25, 5 • x = 25 • y} = 5 := by rw [Nat.card_eq_fintype_card]; decide +kernel
  have c5 : Nat.card {x : ZMod 125 // ∃ y : ZMod 125, 5 • x = 25 • y} = 25 := by rw [Nat.card_eq_fintype_card]; decide +kernel
  fin_cases j
  exacts [c0, c1, c2, c3, c4, c5]

theorem total_card (j : Fin 6) : Nat.card {_x : ZMod (m j) // True} = m j := by
  rw [Nat.card_congr (Equiv.subtypeUnivEquiv fun _ => trivial), Nat.card_zmod]

theorem z50 : ∀ x : ZMod 50, 5 • x = 0 → ZMod.castHom (by norm_num : 5 ∣ 50) (ZMod 5) x = 0 := by
  decide +kernel
theorem z50' : ∀ x : ZMod 50, ZMod.castHom (by norm_num : 5 ∣ 50) (ZMod 5) x = 0 → ∃ y, x = 5 • y := by
  decide +kernel
theorem z50'' : ∀ x : ZMod 50, 50 • x = 0 := by decide +kernel
theorem z5 : ∀ x : ZMod 5, 5 • x = 0 := by decide +kernel
theorem z65 : ∀ x : ZMod 65, 5 • x = 25 • (8 • x) := by decide +kernel
theorem z65' : ∀ x : ZMod 65, 65 • x = 0 := by decide +kernel

/-- The order of a group is the order of the kernel times the order of the image. -/
theorem card_ker {K Q : Type*} [AddCommGroup K] [AddCommGroup Q] (f : K →+ Q)
    (hf : Function.Surjective f) : Nat.card K = Nat.card f.ker * Nat.card Q := by
  rw [← f.ker.card_mul_index, AddSubgroup.index_ker, AddMonoidHom.range_eq_top.2 hf]
  simp

/-- **The group lemma.** -/
theorem structure_of_extension {K Q : Type*} [AddCommGroup K] [AddCommGroup Q] {e : ℕ}
    (i : (Fin 1519 → ZMod 65) →+ K) (q : K →+ (Fin 1728 → ZMod 50))
    (hi : Function.Injective i) (hq : Function.Surjective q) (hex : ∀ g, q g = 0 ↔ ∃ a, i a = g)
    (π : K →+ Q) (hπ : Function.Surjective π) (hker : ∀ g, π g = 0 ↔ ∃ h, g = 5 • h)
    (hQ : Nat.card Q * 5 ^ e = 5 ^ 3249) :
    2 ≤ e ∧ e ≤ 1521 ∧ Nonempty (K ≃+ (Fin 1728 → ZMod 2) × (Fin 1519 → ZMod 13) ×
      (Fin (1521 - e) → ZMod 5) × (Fin (1730 - e) → ZMod 25) × (Fin (e - 2) → ZMod 125)) := by
  classical
  -- the order of `K`
  have eA : Nat.card q.ker = 65 ^ 1519 := by
    have : q.ker = i.range := by ext g; exact (hex g)
    rw [this, ← Nat.card_congr (AddMonoidHom.ofInjective hi).toEquiv, Nat.card_pi]
    simp only [Nat.card_zmod, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  have cK : Nat.card K = 65 ^ 1519 * 50 ^ 1728 := by
    rw [card_ker q hq, eA, Nat.card_pi]
    simp only [Nat.card_zmod, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  have : Finite K := Nat.finite_of_card_ne_zero (by rw [cK]; positivity)
  have kill : ∀ g : K, 3250 • g = 0 := by
    intro g
    have h1 : q (50 • g) = 0 := by rw [map_nsmul]; funext x; exact z50'' _
    obtain ⟨a, ha⟩ := (hex _).1 h1
    rw [show 3250 = 65 * 50 by norm_num, mul_smul, ← ha, ← map_nsmul,
      show 65 • a = 0 from funext fun x => z65' _, map_zero]
  -- the order of the 5-torsion
  have cT : Nat.card {g : K // 5 • g = 0} = Nat.card Q := by
    have h1 := card_ker π hπ
    let t : K →+ K := nsmulAddMonoidHom 5
    have h2 := card_ker t.rangeRestrict t.rangeRestrict_surjective
    have h3 : π.ker = t.range := by
      ext g; exact (hker g).trans ⟨fun ⟨h, hh⟩ => ⟨h, hh.symm⟩, fun ⟨h, hh⟩ => ⟨h, hh.symm⟩⟩
    have h4 : Nat.card t.rangeRestrict.ker = Nat.card {g : K // 5 • g = 0} := by
      rw [AddMonoidHom.ker_rangeRestrict]; rfl
    rw [h3] at h1
    rw [h4, h1, mul_comm] at h2
    exact (Nat.eq_of_mul_eq_mul_right Nat.card_pos h2).symm
  -- the elements `g` with `5 g` in `25 K`
  have cH : Nat.card {g : K // ∃ h : K, 5 • g = 25 • h} * 5 ^ 1728 = Nat.card K := by
    let ρ : (Fin 1728 → ZMod 50) →+ (Fin 1728 → ZMod 5) :=
      AddMonoidHom.compLeft (ZMod.castHom (by norm_num : 5 ∣ 50) (ZMod 5)).toAddMonoidHom _
    have hρ : Function.Surjective ρ := fun x => by
      choose y hy using fun k => ZMod.castHom_surjective (by norm_num : 5 ∣ 50) (x k)
      exact ⟨y, funext hy⟩
    have h1 := card_ker (ρ.comp q) (hρ.comp hq)
    have h2 : Nat.card (ρ.comp q).ker = Nat.card {g : K // ∃ h : K, 5 • g = 25 • h} := by
      refine Nat.card_congr (Equiv.subtypeEquivRight fun g => ?_)
      change ρ (q g) = 0 ↔ _
      constructor
      · intro hg
        choose y hy using fun k => z50' (q g k) (congrFun hg k)
        obtain ⟨h, hh⟩ := hq y
        have h3 : q (g - 5 • h) = 0 := by
          rw [map_sub, map_nsmul, hh, sub_eq_zero]; exact funext hy
        obtain ⟨a, ha⟩ := (hex _).1 h3
        refine ⟨h + 8 • i a, ?_⟩
        have h4 : 5 • i a = 25 • (8 • i a) := by
          rw [← map_nsmul, ← map_nsmul, ← map_nsmul]; exact congrArg i (funext fun x => z65 _)
        rw [smul_add, ← h4, ha, smul_sub, smul_smul]; abel
      · rintro ⟨h, hh⟩
        funext k
        have h3 : 5 • (q g k - 5 • q h k) = 0 := by
          have := congrFun (congrArg q hh) k
          rw [map_nsmul, map_nsmul] at this
          rw [smul_sub, smul_smul, sub_eq_zero]; exact this
        have h4 := z50 _ h3
        rw [map_sub, map_nsmul, z5, sub_zero] at h4
        exact h4
    rw [h1, h2, Nat.card_pi]
    simp only [Nat.card_zmod, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  -- the decomposition and its counts
  obtain ⟨ι, hι, c, ⟨E⟩⟩ := decompose kill
  have n0 := card_sub (c := c) (fun j (_ : ZMod (m j)) => True) m total_card
  have n1 := card_sub (c := c) (fun j (x : ZMod (m j)) => 5 • x = 0) _ torsion_card
  have n2 := card_sub (c := c) (fun j x => ∃ y : ZMod (m j), 5 • x = 25 • y) _ half_card
  have a0 : Nat.card {x : ∀ i, ZMod (m (c i)) // ∀ _ : ι, True} = Nat.card K :=
    Nat.card_congr ((Equiv.subtypeUnivEquiv fun _ _ => trivial).trans E.symm.toEquiv)
  have a1 : Nat.card {x : ∀ i, ZMod (m (c i)) // ∀ i, 5 • x i = 0} =
      Nat.card {g : K // 5 • g = 0} := by
    refine (Nat.card_congr (E.toEquiv.subtypeEquiv fun g => ?_)).symm
    change _ ↔ ∀ i, 5 • E g i = 0
    rw [← E.map_eq_zero_iff, map_nsmul, funext_iff]; rfl
  have a2 : Nat.card {x : ∀ i, ZMod (m (c i)) // ∀ i, ∃ y : ZMod (m (c i)), 5 • x i = 25 • y} =
      Nat.card {g : K // ∃ h : K, 5 • g = 25 • h} := by
    refine (Nat.card_congr (E.toEquiv.subtypeEquiv fun g => ?_)).symm
    change _ ↔ ∀ i, ∃ y : ZMod (m (c i)), 5 • E g i = 25 • y
    constructor
    · rintro ⟨h, hh⟩ i
      refine ⟨E h i, ?_⟩
      have := congrFun (congrArg E hh) i
      rwa [map_nsmul, map_nsmul] at this
    · intro h
      choose y hy using h
      refine ⟨E.symm y, E.injective ?_⟩
      rw [map_nsmul, map_nsmul, E.apply_symm_apply]; exact funext hy
  rw [a0, cK] at n0
  rw [a1, cT] at n1
  rw [a2] at n2
  rw [cK, n2] at cH
  rw [n1] at hQ
  simp only [Fin.prod_univ_six, m] at n0 hQ cH
  generalize hN : (fun j => Nat.card {i // c i = j}) = N at *
  have hN' : ∀ j, Nat.card {i // c i = j} = N j := fun j => congrFun hN j
  simp only [hN'] at n0 hQ cH
  simp at n0 hQ cH
  obtain ⟨s1, s2, s3, s4, s5⟩ := solve n0 hQ cH
  have fe : ∀ {j : Fin 6} {k : ℕ}, N j = k → Nonempty (Fin k ≃ {i // c i = j}) := fun {j k} h =>
    ⟨(Finite.equivFinOfCardEq ((hN' j).trans h)).symm⟩
  obtain ⟨e1⟩ := fe s1.symm
  obtain ⟨e2⟩ := fe s2.symm
  obtain ⟨e3⟩ := fe (show N 3 = 1521 - e by omega)
  obtain ⟨e4⟩ := fe (show N 4 = 1730 - e by omega)
  obtain ⟨e5⟩ := fe (show N 5 = e - 2 by omega)
  refine ⟨by omega, by omega, ⟨E.trans ?_⟩⟩
  let α : (∀ j : Fin 6, {i // c i = j} → ZMod (m j)) →+ ∀ i, ZMod (m (c i)) :=
    { toFun := fun g i => g (c i) ⟨i, rfl⟩, map_zero' := rfl, map_add' := fun _ _ => rfl }
  have hα : Function.Bijective α := by
    constructor
    · intro g g' h
      funext j ⟨i, hi⟩
      subst hi
      exact congrFun h i
    · intro f
      exact ⟨fun j i => i.2 ▸ f i.1, rfl⟩
  let β : (∀ j : Fin 6, {i // c i = j} → ZMod (m j)) →+ (Fin 1728 → ZMod 2) × (Fin 1519 → ZMod 13) ×
      (Fin (1521 - e) → ZMod 5) × (Fin (1730 - e) → ZMod 25) × (Fin (e - 2) → ZMod 125) :=
    { toFun := fun g => (g 1 ∘ e1, g 2 ∘ e2, g 3 ∘ e3, g 4 ∘ e4, g 5 ∘ e5)
      map_zero' := rfl
      map_add' := fun _ _ => rfl }
  have hβ : Function.Bijective β := by
    constructor
    · intro g g' h
      have h1 := congrArg Prod.fst h
      have h2 := congrArg (·.2.1) h
      have h3 := congrArg (·.2.2.1) h
      have h4 := congrArg (·.2.2.2.1) h
      have h5 := congrArg (·.2.2.2.2) h
      funext j
      fin_cases j
      · funext x; exact @Subsingleton.elim (ZMod 1) _ _ _
      · exact e1.surjective.injective_comp_right h1
      · exact e2.surjective.injective_comp_right h2
      · exact e3.surjective.injective_comp_right h3
      · exact e4.surjective.injective_comp_right h4
      · exact e5.surjective.injective_comp_right h5
    · rintro ⟨f1, f2, f3, f4, f5⟩
      refine ⟨Fin.cons (fun _ => 0) (Fin.cons (f1 ∘ e1.symm) (Fin.cons (f2 ∘ e2.symm)
        (Fin.cons (f3 ∘ e3.symm) (Fin.cons (f4 ∘ e4.symm) (Fin.cons (f5 ∘ e5.symm) finZeroElim))))), ?_⟩
      have cc : ∀ {A B C : Type} (f : A → C) (e : A ≃ B), (f ∘ e.symm) ∘ e = f := fun f e => by
        funext x; simp
      exact Prod.ext (cc _ _) (Prod.ext (cc _ _) (Prod.ext (cc _ _) (Prod.ext (cc _ _) (cc _ _))))
  exact (AddEquiv.ofBijective α hα).symm.trans (AddEquiv.ofBijective β hβ)

end CriticalGroup.Five

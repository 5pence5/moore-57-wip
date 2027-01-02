import Mathlib

/-! # Normal subgroups of prime power order in finite solvable groups

A finite group with no Fitting subgroup theory at hand: `N` is a normal nilpotent subgroup of largest
order, and the centraliser of `N` lies in `N`. -/

set_option autoImplicit false

open scoped commutatorElement

namespace GenMoore



variable {Γ : Type*} [Group Γ] [Finite Γ]

/-- A nontrivial normal subgroup of a solvable group contains a nontrivial abelian normal subgroup. -/
theorem exists_abelian_normal {Q : Type*} [Group Q] [Group.IsSolvable Q] (K : Subgroup Q) [hK : K.Normal]
    (h : K ≠ ⊥) : ∃ D : Subgroup Q, D ≤ K ∧ D.Normal ∧ D ≠ ⊥ ∧ ∀ x ∈ D, ∀ y ∈ D, x * y = y * x := by
  classical
  have ex : ∃ n, K ⊓ Subgroup.derivedSeries Q n = ⊥ := by
    obtain ⟨n, hn⟩ := (Group.isSolvable_def Q).1 inferInstance
    exact ⟨n, by rw [hn, inf_bot_eq]⟩
  obtain ⟨m, hm⟩ : ∃ m, Nat.find ex = m + 1 := Nat.exists_eq_succ_of_ne_zero fun h0 => h (by
    have := Nat.find_spec ex
    rwa [h0, Subgroup.derivedSeries_zero, inf_top_eq] at this)
  have h1 : K ⊓ Subgroup.derivedSeries Q (m + 1) = ⊥ := by rw [← hm]; exact Nat.find_spec ex
  have := Subgroup.derivedSeries_normal Q m
  refine ⟨K ⊓ Subgroup.derivedSeries Q m, inf_le_left, inferInstance, Nat.find_min ex (by omega), ?_⟩
  rintro x ⟨hx, hx'⟩ y ⟨hy, hy'⟩
  have h2 : ⁅x, y⁆ ∈ K ⊓ Subgroup.derivedSeries Q (m + 1) := by
    refine ⟨?_, ?_⟩
    · rw [commutatorElement_def]
      exact K.mul_mem (K.mul_mem (K.mul_mem hx hy) (K.inv_mem hx)) (K.inv_mem hy)
    · rw [Subgroup.derivedSeries_succ]; exact Subgroup.commutator_mem_commutator hx' hy'
  rw [h1, Subgroup.mem_bot, commutatorElement_eq_one_iff_mul_comm] at h2
  exact h2

/-- There is a normal nilpotent subgroup that contains its centraliser. -/
theorem exists_fitting [Group.IsSolvable Γ] : ∃ N : Subgroup Γ, N.Normal ∧ Group.IsNilpotent N ∧
    Subgroup.centralizer (N : Set Γ) ≤ N := by
  classical
  have := Fintype.ofFinite (Subgroup Γ)
  obtain ⟨N, hN, hmax⟩ := Finset.exists_max_image
    (Finset.univ.filter fun N : Subgroup Γ => N.Normal ∧ Group.IsNilpotent N) (fun N => Nat.card N)
    ⟨⊥, by simp only [Finset.mem_filter, Finset.mem_univ, true_and]; exact ⟨inferInstance, inferInstance⟩⟩
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hN hmax
  obtain ⟨hNn, hNil⟩ := hN
  refine ⟨N, hNn, hNil, ?_⟩
  by_contra hK
  let K := Subgroup.centralizer (N : Set Γ)
  have hKn : K.Normal := inferInstance
  let π := QuotientGroup.mk' N
  have hπ : Function.Surjective π := QuotientGroup.mk'_surjective N
  have hKb : (K.map π) ≠ ⊥ := fun h0 => hK (by
    have := (Subgroup.map_eq_bot_iff K).1 h0
    rwa [QuotientGroup.ker_mk'] at this)
  have hKbn : (K.map π).Normal := hKn.map π hπ
  obtain ⟨D, hDK, hDn, hD0, hDc⟩ := exists_abelian_normal (K.map π) hKb
  let M := D.comap π ⊓ K
  have hMn : M.Normal := inferInstance
  have hMN : ¬ M ≤ N := fun hle => hD0 (by
    rw [eq_bot_iff]
    intro d hd
    obtain ⟨k, hk, rfl⟩ := hDK hd
    have : k ∈ N := hle ⟨hd, hk⟩
    rw [Subgroup.mem_bot]; exact (QuotientGroup.eq_one_iff k).2 this)
  have comm : ∀ n ∈ N, ∀ m ∈ M, n * m = m * n := fun n hn m hm => Subgroup.mem_centralizer_iff.1 hm.2 n hn
  have hMnil : Group.IsNilpotent M := by
    let f : M →* D := (π.comp M.subtype).codRestrict D fun m => m.2.1
    letI : CommGroup D := { (inferInstance : Group D) with mul_comm := fun x y => Subtype.ext (hDc _ x.2 _ y.2) }
    have hD : Group.IsNilpotent D := CommGroup.isNilpotent
    refine Subgroup.isNilpotent_of_ker_le_center f fun m hm => ?_
    rw [Subgroup.mem_center_iff]
    intro m'
    have h1 : (m : Γ) ∈ N := by
      have := congrArg Subtype.val (MonoidHom.mem_ker.1 hm)
      exact (QuotientGroup.eq_one_iff (m : Γ)).1 this
    exact Subtype.ext (comm _ h1 _ m'.2).symm
  -- the product of `N` and `M`
  let φ : N × M →* Γ :=
    { toFun := fun x => x.1 * x.2
      map_one' := by simp
      map_mul' := fun x y => by
        have := comm y.1 y.1.2 x.2 x.2.2
        simp only [Prod.fst_mul, Prod.snd_mul, Subgroup.coe_mul]
        calc (x.1 : Γ) * y.1 * (x.2 * y.2) = x.1 * (y.1 * x.2) * y.2 := by group
          _ = x.1 * (x.2 * y.1) * y.2 := by rw [this]
          _ = _ := by group }
  have hr : φ.range = N ⊔ M := by
    refine le_antisymm ?_ (sup_le ?_ ?_)
    · rintro _ ⟨x, rfl⟩
      exact mul_mem (Subgroup.mem_sup_left x.1.2) (Subgroup.mem_sup_right x.2.2)
    · intro n hn; exact ⟨(⟨n, hn⟩, 1), by simp [φ]⟩
    · intro m hm; exact ⟨(1, ⟨m, hm⟩), by simp [φ]⟩
  have hnil : Group.IsNilpotent (N ⊔ M : Subgroup Γ) := by
    rw [← hr]
    exact Group.nilpotent_of_surjective φ.rangeRestrict φ.rangeRestrict_surjective
  have h1 := hmax (N ⊔ M) ⟨inferInstance, hnil⟩
  have h2 : N = N ⊔ M := Subgroup.eq_of_le_of_card_ge le_sup_left h1
  exact hMN (h2 ▸ le_sup_right)

/-- **A source of normal subgroups.** Let `q` divide the order of a finite solvable group. If elements of
order `q` commute with every normal subgroup of prime power order for the other primes, then there is a
nontrivial normal `q`-subgroup. -/
theorem exists_normal_qgroup [Group.IsSolvable Γ] {q : ℕ} [hq : Fact q.Prime] (hqΓ : q ∣ Nat.card Γ)
    (H : ∀ p : ℕ, p.Prime → p ≠ q → ∀ P : Subgroup Γ, P.Normal → IsPGroup p P →
      ∀ g : Γ, g ^ q = 1 → ∀ x ∈ P, g * x = x * g) :
    ∃ P : Subgroup Γ, P.Normal ∧ IsPGroup q P ∧ P ≠ ⊥ := by
  obtain ⟨N, hN, hNil, hC⟩ := exists_fitting (Γ := Γ)
  have syl : ∀ (p : ℕ) [Fact p.Prime] (S : Sylow p N), ((S : Subgroup N).map N.subtype).Normal := fun p _ S => by
    have h0 : ∀ (p : ℕ) (_ : Fact p.Prime) (P : Sylow p N), (P : Subgroup N).Normal :=
      ((Group.isNilpotent_of_finite_tfae (G := N)).out 1 4).1 hNil
    have h1 : (S : Subgroup N).Normal := h0 p ‹_› S
    have h2 := Sylow.characteristic_of_normal S h1
    infer_instance
  by_cases hqN : q ∣ Nat.card N
  · obtain ⟨S⟩ : Nonempty (Sylow q N) := inferInstance
    refine ⟨(S : Subgroup N).map N.subtype, syl q S, S.isPGroup.map _, fun h0 => ?_⟩
    have h1 : (S : Subgroup N) = ⊥ := by
      rw [Subgroup.map_eq_bot_iff, Subgroup.ker_subtype, le_bot_iff] at h0; exact h0
    exact S.ne_bot_of_dvd_card hqN h1
  · exfalso
    obtain ⟨g, hg⟩ := exists_prime_orderOf_dvd_card' q hqΓ
    have hgq : g ^ q = 1 := by rw [← hg]; exact pow_orderOf_eq_one g
    let C : Subgroup N := (Subgroup.centralizer {g}).comap N.subtype
    have hCtop : C = ⊤ := by
      refine Subgroup.eq_top_of_le_card _ (Nat.le_of_dvd Nat.card_pos ?_)
      rw [Nat.dvd_iff_prime_pow_dvd_dvd]
      intro p k hp hk
      have : Fact p.Prime := ⟨hp⟩
      obtain ⟨S⟩ : Nonempty (Sylow p N) := inferInstance
      rcases Nat.eq_zero_or_pos k with rfl | hk0
      · simp
      have hpq : p ≠ q := by rintro rfl; exact hqN ((dvd_pow_self _ hk0.ne').trans hk)
      have h1 : (S : Subgroup N) ≤ C := fun x hx => by
        have := H p hp hpq _ (syl p S) (S.isPGroup.map _) g hgq _ ⟨x, hx, rfl⟩
        exact Subgroup.mem_centralizer_singleton_iff.2 this.symm
      exact (S.pow_dvd_card_of_pow_dvd_card hk).trans (Subgroup.card_dvd_of_le h1)
    have h2 : g ∈ N := hC (Subgroup.mem_centralizer_iff.2 fun x hx => by
      have : (⟨x, hx⟩ : N) ∈ C := hCtop ▸ Subgroup.mem_top _
      exact Subgroup.mem_centralizer_singleton_iff.1 this)
    refine hqN (hg ▸ ?_)
    rw [← Subgroup.orderOf_mk g h2]
    exact orderOf_dvd_natCard _

/-- Conjugation by an element of order `q` on a `p`-group of order `p^a` is trivial if `q` divides no
difference `p^a - p^b`. -/
theorem commute_of_orders {p q : ℕ} [Fact p.Prime] [Fact q.Prime] (P : Subgroup Γ) [hP : P.Normal]
    (hPp : IsPGroup p P) (hno : ∀ a b, p ^ a = Nat.card P → b < a → ¬ p ^ a ≡ p ^ b [MOD q])
    {g : Γ} (hg : g ^ q = 1) {x : Γ} (hx : x ∈ P) : g * x = x * g := by
  let Z := Subgroup.zpowers g
  have hZ : IsPGroup q Z := IsPGroup.of_card (n := (Nat.card Z).factorization q) (by
    have h1 : Nat.card Z ∣ q := by rw [Nat.card_zpowers]; exact orderOf_dvd_of_pow_eq_one hg
    rcases (Nat.dvd_prime Fact.out).1 h1 with h2 | h2
    · rw [h2]; simp
    · rw [h2, Nat.Prime.factorization_self Fact.out, pow_one])
  let C : Subgroup P := (Subgroup.centralizer {g}).comap P.subtype
  letI : MulAction Z P := MulAction.compHom P ((MulAut.conjNormal (H := P)).comp Z.subtype)
  have hact : ∀ (z : Z) (y : P), ((z • y : P) : Γ) = z * y * (z : Γ)⁻¹ := fun z y => rfl
  have hfix : MulAction.fixedPoints Z P = (C : Set P) := by
    ext y
    constructor
    · intro hy
      have h1 := congrArg Subtype.val (hy ⟨g, Subgroup.mem_zpowers g⟩)
      rw [hact] at h1
      exact Subgroup.mem_centralizer_singleton_iff.2 (mul_inv_eq_iff_eq_mul.1 h1).symm
    · rintro hy ⟨z, hz⟩
      refine Subtype.ext ?_
      rw [hact]
      have h1 : Commute g (y : Γ) := (Subgroup.mem_centralizer_singleton_iff.1 hy).symm
      obtain ⟨j, rfl⟩ := Subgroup.mem_zpowers_iff.1 hz
      exact mul_inv_eq_iff_eq_mul.2 (h1.zpow_left j)
  have hmod := hZ.card_modEq_card_fixedPoints P
  rw [hfix] at hmod
  obtain ⟨a, ha⟩ := IsPGroup.iff_card.1 hPp
  obtain ⟨b, hb⟩ := IsPGroup.iff_card.1 (hPp.to_subgroup C)
  have hmod' : p ^ a ≡ p ^ b [MOD q] := by rw [← ha, ← hb]; exact hmod
  have hba : b ≤ a := (Nat.pow_le_pow_iff_right (Fact.out : p.Prime).one_lt).1 (by
    rw [← ha, ← hb]; exact Nat.le_of_dvd Nat.card_pos (Subgroup.card_subgroup_dvd_card C))
  have hab : b = a := by
    rcases hba.lt_or_eq with h1 | h1
    · exact absurd hmod' (hno a b ha.symm h1)
    · exact h1
  have hCtop : C = ⊤ := Subgroup.eq_top_of_card_eq _ (by rw [hb, ha, hab])
  have : (⟨x, hx⟩ : P) ∈ C := hCtop ▸ Subgroup.mem_top _
  exact (Subgroup.mem_centralizer_singleton_iff.1 this).symm

end GenMoore
#print axioms GenMoore.exists_normal_qgroup
#print axioms GenMoore.commute_of_orders

import Mathlib
/-! # Shared matchings: the sign identity behind Proposition 4.4, with no Pfaffian constants -/
namespace PetersenParity
open Equiv Equiv.Perm

/-- A permutation of `T × Bool` that acts only on `T` is even. -/
theorem sign_of_bool {T : Type*} [Fintype T] [DecidableEq T] (F : Perm (T × Bool)) (g : T → T)
    (h : ∀ t e, F (t, e) = (g t, e)) : sign F = 1 := by
  have hg : Function.Injective g := by
    intro s t hst
    have : F (s, false) = F (t, false) := by rw [h, h, hst]
    simpa using congrArg Prod.fst (F.injective this)
  let g' : Perm T := Equiv.ofBijective g (Finite.injective_iff_bijective.1 hg)
  have : F = prodCongrLeft (fun _ : Bool => g') := by
    ext ⟨t, e⟩ <;> simp [h, g', prodCongrLeft]
  rw [this, sign_prodCongrLeft]
  simp

/-- Every fixed-point-free involution of a linear order can be listed as pairs, smaller first. -/
theorem exists_pairing {K : Type*} [Fintype K] [LinearOrder K] {n : ℕ}
    (hn : Fintype.card K = 2 * n) (μ : Perm K) (h2 : ∀ x, μ (μ x) = x) (h1 : ∀ x, μ x ≠ x) :
    ∃ p : Fin n × Bool ≃ K, ∀ i, p (i, false) < p (i, true) ∧ μ (p (i, false)) = p (i, true) := by
  classical
  let H := {x : K // x < μ x}
  let q : H × Bool → K := fun t => if t.2 then μ t.1.1 else t.1.1
  have hq : Function.Bijective q := by
    constructor
    · rintro ⟨⟨x, hx⟩, e⟩ ⟨⟨y, hy⟩, f⟩ hxy
      cases e <;> cases f <;> simp [q] at hxy ⊢
      · exact Subtype.ext hxy
      · subst hxy; rw [h2] at hx; exact absurd hx (not_lt.2 hy.le)
      · subst hxy; rw [h2] at hy; exact absurd hy (not_lt.2 hx.le)
      · exact Subtype.ext hxy
    · intro x
      rcases lt_or_gt_of_ne (h1 x) with h | h
      · exact ⟨(⟨μ x, by rwa [h2]⟩, true), by simp [q, h2]⟩
      · exact ⟨(⟨x, h⟩, false), by simp [q]⟩
  let q' := Equiv.ofBijective q hq
  have hc : Fintype.card H = n := by
    have := Fintype.card_congr q'
    rw [Fintype.card_prod, Fintype.card_bool, hn] at this
    omega
  let e : Fin n ≃ H := (Fintype.equivFinOfCardEq hc).symm
  refine ⟨(e.prodCongr (Equiv.refl Bool)).trans q', fun i => ⟨?_, ?_⟩⟩
  · simpa [q', q] using (e i).2
  · simp [q', q]

theorem prod_symm_eq_one {K : Type*} [Fintype K] [DecidableEq K] (f : K → K → ℤˣ)
    (hs : ∀ a b, f a b = f b a) (hd : ∀ a, f a a = 1) : ∏ a, ∏ b, f a b = 1 := by
  rw [← Fintype.prod_prod_type']
  refine Finset.prod_involution (fun p _ => (p.2, p.1)) ?_ ?_ ?_ ?_
  · rintro ⟨a, b⟩ _; simp [hs b a]
  · rintro ⟨a, b⟩ _ h hab
    simp only [Prod.mk.injEq] at hab
    exact h (by simp [hab.1, hd])
  · simp
  · simp

/-- **Shared matchings.** `M a b = M b a` are fixed-point-free involutions for `a ≠ b`, and for
each `a` and `x` the values `M a b x` run once over `K`. Then the signs of all these rows
multiply to `1`. -/
theorem prod_rows {K : Type*} [Fintype K] [LinearOrder K] {n : ℕ}
    (hn : Fintype.card K = 2 * n) (M : K → K → Perm K) (θ : K → K → Perm K)
    (hθ : ∀ a x b, θ a x b = M a b x) (hsymm : ∀ a b, M a b = M b a) (hdiag : ∀ a, M a a = 1)
    (h2 : ∀ a b x, M a b (M a b x) = x) (h1 : ∀ a b x, a ≠ b → M a b x ≠ x) :
    ∏ a, ∏ x, sign (θ a x) = 1 := by
  classical
  obtain ⟨p0⟩ : Nonempty (Fin n × Bool ≃ K) :=
    ⟨Fintype.equivOfCardEq (by simp [hn, mul_comm])⟩
  -- a listing that depends only on the matching
  have hP : ∀ μ : Perm K, ∃ p : Fin n × Bool ≃ K, (μ = 1 → p = p0) ∧
      ((∀ x, μ (μ x) = x) → (∀ x, μ x ≠ x) →
        ∀ i, p (i, false) < p (i, true) ∧ μ (p (i, false)) = p (i, true)) := by
    intro μ
    by_cases h : (∀ x, μ (μ x) = x) ∧ ∀ x, μ x ≠ x
    · obtain ⟨p, hp⟩ := exists_pairing hn μ h.1 h.2
      by_cases h' : μ = 1
      · refine ⟨p0, fun _ => rfl, fun _ _ i => absurd (by simp [h']) (h.2 (p0 (i, false)))⟩
      · exact ⟨p, fun q => absurd q h', fun _ _ => hp⟩
    · exact ⟨p0, fun _ => rfl, fun a b => absurd ⟨a, b⟩ h⟩
  choose P hP1 hP2 using hP
  let A : K → Perm (K × K) := fun a =>
    prodCongrLeft (fun b => p0.symm.trans (P (M a b)))
  let T : K → Perm (K × K) := fun a => prodCongrRight (fun x => θ a x)
  let E : K → ((Fin n × Bool) × K ≃ K × K) := fun a =>
    ((p0.prodCongr (Equiv.refl K)).trans (A a)).trans (T a)
  have hE : ∀ a i b, E a (i, b) = (P (M a b) i, M a b (P (M a b) i)) := by
    intro a i b; simp [E, A, T, hθ, prodCongrLeft, prodCongrRight]
  have hEd : ∀ a i, E a (i, a) = (p0 i, p0 i) := by
    intro a i; rw [hE, hdiag, hP1 1 rfl]; rfl
  have hEf : ∀ a b, a ≠ b → ∀ i, E a ((i, false), b) =
      (P (M a b) (i, false), P (M a b) (i, true)) := by
    intro a b hab i
    rw [hE, (hP2 (M a b) (h2 a b) (fun x => h1 a b x hab) i).2]
  have hEt : ∀ a b, a ≠ b → ∀ i, E a ((i, true), b) =
      (P (M a b) (i, true), P (M a b) (i, false)) := by
    intro a b hab i
    rw [hE, ← (hP2 (M a b) (h2 a b) (fun x => h1 a b x hab) i).2, h2]
  have hlt : ∀ a b, a ≠ b → ∀ i, P (M a b) (i, false) < P (M a b) (i, true) := 
    fun a b hab i => (hP2 (M a b) (h2 a b) (fun x => h1 a b x hab) i).1
  -- all `E a` have the same sign
  have key : ∀ a a', sign (A a) * sign (T a) = sign (A a') * sign (T a') := by
    intro a a'
    let W : Perm ((Fin n × Bool) × K) := prodCongrRight (fun _ => swap a a')
    have hW : sign W = 1 := by
      simp only [W, sign_prodCongrRight]
      simp [Finset.prod_const, pow_mul]
    let F : Perm ((Fin n × Bool) × K) := (W.trans (E a')).trans (E a).symm
    have hF : ∀ i b, ∃ j c, ∀ e, F ((i, e), b) = ((j, e), c) := by
      intro i b
      by_cases hb : b = a
      · subst hb
        refine ⟨i, b, fun e => ?_⟩
        show (E b).symm (E a' ((i, e), swap b a' b)) = _
        rw [Equiv.symm_apply_eq, swap_apply_left, hEd, hEd]
      · have hb' : a' ≠ swap a a' b := by
          intro h
          have := congrArg (swap a a') h
          rw [swap_apply_right, swap_apply_self] at this
          exact hb this.symm
        obtain ⟨⟨⟨j, e⟩, c⟩, hj⟩ := (E a).surjective (E a' ((i, false), swap a a' b))
        have hl := hlt a' _ hb' i
        rw [hEf a' _ hb'] at hj
        have hc : a ≠ c := by
          rintro rfl
          rw [hEd, Prod.mk.injEq] at hj
          exact hl.ne (hj.1.symm.trans hj.2)
        cases e
        · rw [hEf a c hc, Prod.mk.injEq] at hj
          refine ⟨j, c, fun e => ?_⟩
          show (E a).symm (E a' ((i, e), swap a a' b)) = _
          rw [Equiv.symm_apply_eq]
          cases e
          · rw [hEf a' _ hb', hEf a c hc, hj.1, hj.2]
          · rw [hEt a' _ hb', hEt a c hc, hj.1, hj.2]
        · rw [hEt a c hc, Prod.mk.injEq] at hj
          rw [← hj.1, ← hj.2] at hl
          exact absurd hl (not_lt.2 (hlt a c hc j).le)
    have hF1 : sign F = 1 := by
      choose j c hjc using hF
      let r : (Fin n × Bool) × K ≃ (Fin n × K) × Bool :=
        { toFun := fun t => ((t.1.1, t.2), t.1.2)
          invFun := fun t => ((t.1.1, t.2), t.1.2)
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl }
      rw [← sign_permCongr r F]
      refine sign_of_bool _ (fun t => (j t.1 t.2, c t.1 t.2)) ?_
      rintro ⟨i, b⟩ e
      simp [Equiv.permCongr_apply, r, hjc]
    have h3 : sign F = sign W * sign (((A a').trans (T a')).trans ((A a).trans (T a)).symm) := by
      have : F = ((p0.prodCongr (Equiv.refl K)).symm.permCongr
          (((A a').trans (T a')).trans ((A a).trans (T a)).symm)) * W := by
        ext1 t; rfl
      rw [this, Perm.sign_mul, sign_permCongr, mul_comm]
    rw [hF1, hW, one_mul, sign_trans, sign_symm, sign_trans, sign_trans] at h3
    have h4 := congrArg (· * (sign (T a) * sign (A a))) h3
    simp only [one_mul] at h4
    rw [mul_comm (sign (A a)), h4, mul_right_comm, Int.units_mul_self, one_mul, mul_comm]
  have hA : ∏ a, sign (A a) = 1 := by
    simp only [A, sign_prodCongrLeft]
    refine prod_symm_eq_one _ (fun a b => by rw [hsymm]) (fun a => ?_)
    rw [hdiag, hP1 1 rfl]; simp
  have hT : ∏ a, sign (T a) = ∏ a, ∏ x, sign (θ a x) := by
    simp only [T, sign_prodCongrRight]
  have hAT : (∏ a, sign (A a)) * ∏ a, sign (T a) = 1 := by
    rw [← Finset.prod_mul_distrib]
    rcases isEmpty_or_nonempty K with h | ⟨⟨a0⟩⟩
    · simp
    · rw [Finset.prod_congr rfl (fun a _ => key a a0)]
      simp [hn, pow_mul]
  rwa [hA, one_mul, hT] at hAT

end PetersenParity

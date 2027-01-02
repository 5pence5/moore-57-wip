import Mathlib
/-! # The parity of a Latin square -/
namespace PetersenParity
open Equiv Equiv.Perm

theorem sign_swapCoords {K : Type*} [Fintype K] [DecidableEq K] :
    sign (Equiv.prodComm K K) = (-1) ^ (Fintype.card K).choose 2 := by
  have h2 : (Equiv.prodComm K K : Perm (K × K)) ^ 2 = 1 := by ext1 ⟨a, b⟩; rfl
  have hf : Fintype.card (Function.fixedPoints (Equiv.prodComm K K)) = Fintype.card K := by
    refine Fintype.card_congr ⟨fun p => p.1.1, fun a => ⟨(a, a), rfl⟩, ?_, fun _ => rfl⟩
    rintro ⟨⟨a, b⟩, h⟩
    have : b = a := congrArg Prod.fst h
    subst this; rfl
  rw [sign_of_pow_two_eq_one h2, hf, Fintype.card_prod, Nat.choose_two_right, Nat.mul_sub_one]

/-- **Latin square parity.** The signs of the rows, columns and symbols of a Latin square of order `t`
multiply to `(-1)^(t choose 2)`. Here `S c` carries a row to the column where it has symbol `c`. -/
theorem latin_parity {K : Type*} [Fintype K] [DecidableEq K] (R C S : K → Perm K)
    (h1 : ∀ x y, R x y = C y x) (h2 : ∀ x y, S (R x y) x = y) :
    (∏ x, sign (R x)) * (∏ y, sign (C y)) * (∏ c, sign (S c)) =
      (-1) ^ (Fintype.card K).choose 2 := by
  let τ : Perm (K × K) := Equiv.prodComm K K
  -- `(x,y) ↦ (x,c) ↦ (c,x) ↦ (c,y)` agrees with `(x,y) ↦ (y,x) ↦ (y,c) ↦ (c,y)`
  have h : ((prodCongrRight R).trans τ).trans (prodCongrRight S) =
      (τ.trans (prodCongrRight C)).trans τ := by
    ext1 ⟨x, y⟩
    simp [τ, prodCongrRight, h2, ← h1]
  have h' := congrArg sign h
  simp only [sign_trans, sign_prodCongrRight] at h'
  rw [← sign_swapCoords]
  have hτ := Int.units_mul_self (sign τ)
  have hC := Int.units_mul_self (∏ y, sign (C y))
  have hT := congrArg (fun z => z * (∏ y, sign (C y)) * sign τ) h'
  simp only at hT
  calc _ = ((∏ c, sign (S c)) * (sign τ * ∏ x, sign (R x))) * (∏ y, sign (C y)) * sign τ *
        1 := by
        rw [mul_one]
        calc _ = ((∏ x, sign (R x)) * (∏ y, sign (C y)) * ∏ c, sign (S c)) * (sign τ * sign τ) := by
              rw [hτ, mul_one]
          _ = _ := by ac_rfl
    _ = (sign τ * ((∏ y, sign (C y)) * sign τ)) * (∏ y, sign (C y)) * sign τ * 1 := by rw [h']
    _ = (sign τ * sign τ) * ((∏ y, sign (C y)) * ∏ y, sign (C y)) * sign τ := by
        rw [mul_one]; ac_rfl
    _ = sign τ := by rw [hτ, hC, one_mul, one_mul]

/-- The same for permutations of a larger set that fix every point outside `P`. -/
theorem latin_parity_on {J : Type*} [Fintype J] [DecidableEq J] (P : J → Prop) [DecidablePred P]
    (R C S : J → Perm J) (fR : ∀ x, P x → ∀ y, ¬ P y → R x y = y)
    (fC : ∀ x, P x → ∀ y, ¬ P y → C x y = y) (fS : ∀ x, P x → ∀ y, ¬ P y → S x y = y)
    (h1 : ∀ x y, P x → P y → R x y = C y x) (h2 : ∀ x y, P x → P y → S (R x y) x = y) :
    (∏ x with P x, sign (R x)) * (∏ y with P y, sign (C y)) * (∏ c with P c, sign (S c)) =
      (-1) ^ (Finset.univ.filter P).card.choose 2 := by
  have pres : ∀ f : Perm J, (∀ y, ¬ P y → f y = y) → ∀ y, P (f y) ↔ P y := by
    intro f hf y
    constructor
    · intro h; by_contra hy; rw [hf y hy] at h; exact hy h
    · intro h; by_contra hy
      have := f.injective (hf _ hy); rw [this] at hy; exact hy h
  have supp : ∀ f : Perm J, (∀ y, ¬ P y → f y = y) → ∀ y, f y ≠ y → P y := by
    intro f hf y h; by_contra hy; exact h (hf y hy)
  let r : {x // P x} → Perm {x // P x} := fun x => (R x).subtypePerm (pres _ (fR x x.2))
  let c : {x // P x} → Perm {x // P x} := fun x => (C x).subtypePerm (pres _ (fC x x.2))
  let s : {x // P x} → Perm {x // P x} := fun x => (S x).subtypePerm (pres _ (fS x x.2))
  have := latin_parity r c s (fun x y => Subtype.ext (h1 x y x.2 y.2))
    (fun x y => Subtype.ext (h2 x y x.2 y.2))
  rw [Fintype.card_subtype] at this
  rw [← this]
  have conv : ∀ F : J → Perm J, ∏ x with P x, sign (F x) = ∏ x : {x // P x}, sign (F x) :=
    fun F => (Finset.prod_subtype _ (by simp) _)
  rw [conv, conv, conv]
  congr 1
  · congr 1
    · exact Finset.prod_congr rfl fun x _ => (sign_subtypePerm _ _ (supp _ (fR x x.2))).symm
    · exact Finset.prod_congr rfl fun x _ => (sign_subtypePerm _ _ (supp _ (fC x x.2))).symm
  · exact Finset.prod_congr rfl fun x _ => (sign_subtypePerm _ _ (supp _ (fS x x.2))).symm

end PetersenParity

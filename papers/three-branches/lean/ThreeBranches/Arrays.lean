/-
Three branches of a Moore graph (public paper 12): the arrays,.

An array on `m = g + 2` symbols is given by `g (g + 2)` triples `(x, y, z)`, each in one of `g`
classes. A class and one coordinate, or two coordinates, determine the triple, and two coordinates
of a triple are never equal or joined by `σ`. Since the numbers fit, every class contains every
symbol once in each coordinate, and every other pair of symbols occurs exactly once.
-/
import Mathlib

open Finset

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace Three

structure IsArr {S C I : Type} (σ : S → S) (c : I → C) (x y z : I → S) : Prop where
  cx : Function.Injective fun i => (c i, x i)
  cy : Function.Injective fun i => (c i, y i)
  cz : Function.Injective fun i => (c i, z i)
  xy : Function.Injective fun i => (x i, y i)
  yz : Function.Injective fun i => (y i, z i)
  xz : Function.Injective fun i => (x i, z i)
  axy : ∀ i, y i ≠ x i ∧ y i ≠ σ (x i)
  ayz : ∀ i, z i ≠ y i ∧ z i ≠ σ (y i)
  axz : ∀ i, z i ≠ x i ∧ z i ≠ σ (x i)

/-- An array with `g` classes on the symbols `G ⊕ Bool`, where `σ` exchanges the last two. -/
def HasOn (G : Type) [Fintype G] : Prop :=
  ∃ (I : Type) (_ : Fintype I) (σ : G ⊕ Bool → G ⊕ Bool) (c : I → G) (x y z : I → G ⊕ Bool),
    Fintype.card I = Fintype.card G * (Fintype.card G + 2) ∧ Function.Injective σ ∧
    (∀ b, σ (.inr b) = .inr !b) ∧ (∀ s, σ s ≠ s) ∧ IsArr σ c x y z

abbrev Has (g : ℕ) : Prop := HasOn (Fin g)

/-- Renaming of symbols and classes. -/
theorem IsArr.map {S C I S' C' : Type} {σ : S → S} {c : I → C} {x y z : I → S}
    (h : IsArr σ c x y z) (e : S ≃ S') (f : C ≃ C') :
    IsArr (fun s => e (σ (e.symm s))) (fun i => f (c i)) (fun i => e (x i)) (fun i => e (y i))
      (fun i => e (z i)) where
  cx := fun i j hij => h.cx (by simpa using hij)
  cy := fun i j hij => h.cy (by simpa using hij)
  cz := fun i j hij => h.cz (by simpa using hij)
  xy := fun i j hij => h.xy (by simpa using hij)
  yz := fun i j hij => h.yz (by simpa using hij)
  xz := fun i j hij => h.xz (by simpa using hij)
  axy := fun i => by simpa using h.axy i
  ayz := fun i => by simpa using h.ayz i
  axz := fun i => by simpa using h.axz i

theorem HasOn.congr {G H : Type} [Fintype G] [Fintype H] (h : HasOn G)
    (e : Fintype.card G = Fintype.card H) : HasOn H := by
  obtain ⟨I, _, σ, c, x, y, z, h1, h2, h3, h4, h5⟩ := h
  let f := Fintype.equivOfCardEq e
  refine ⟨I, inferInstance, _, _, _, _, _, by rw [h1, e], ?_, ?_, ?_,
    h5.map (Equiv.sumCongr f (Equiv.refl Bool)) f⟩
  · intro s t hst
    exact (Equiv.sumCongr f (Equiv.refl Bool)).symm.injective
      (h2 ((Equiv.sumCongr f (Equiv.refl Bool)).injective hst))
  · intro b; simp [h3]
  · intro s hs
    exact h4 ((Equiv.sumCongr f (Equiv.refl Bool)).symm s)
      ((Equiv.sumCongr f (Equiv.refl Bool)).injective (by rw [Equiv.apply_symm_apply]; exact hs))

/-! ### Even `m` -/

/-- Classes `(x, x + a, x + θ a)` for `a ≠ 0, h` in the integers modulo `2h`. -/
theorem even_of (h : ℕ) (hh : 0 < h) (θ ψ : ℕ → ℕ)
    (H : ∀ a < 2 * h, a ≠ 0 → a ≠ h → θ a < 2 * h ∧ θ a ≠ 0 ∧ θ a ≠ h ∧ ψ a < 2 * h ∧ ψ a ≠ 0 ∧
      ψ a ≠ h ∧ (θ a = a + ψ a ∨ θ a + 2 * h = a + ψ a))
    (h1 : ∀ a < 2 * h, ∀ b < 2 * h, a ≠ 0 → a ≠ h → b ≠ 0 → b ≠ h → θ a = θ b → a = b)
    (h2 : ∀ a < 2 * h, ∀ b < 2 * h, a ≠ 0 → a ≠ h → b ≠ 0 → b ≠ h → ψ a = ψ b → a = b) :
    Has (2 * h - 2) := by
  have : NeZero (2 * h) := ⟨by omega⟩
  let G := {a : Fin (2 * h) // (a : ℕ) ≠ 0 ∧ (a : ℕ) ≠ h}
  have cG : Fintype.card G = 2 * h - 2 := by
    rw [Fintype.card_subtype]
    have : (univ.filter fun a : Fin (2 * h) => (a : ℕ) ≠ 0 ∧ (a : ℕ) ≠ h)
        = (univ.erase ⟨0, by omega⟩).erase ⟨h, by omega⟩ := by
      ext a; simp only [mem_filter, mem_univ, true_and, mem_erase, ne_eq, Fin.ext_iff, and_true]; tauto
    rw [this, card_erase_of_mem (by
        simp only [mem_erase, mem_univ, and_true, ne_eq, Fin.ext_iff]; omega),
      card_erase_of_mem (mem_univ _), card_univ, Fintype.card_fin]
    omega
  have inj : ∀ a b : ℕ, a < 2 * h → b < 2 * h → (a : ZMod (2 * h)) = b → a = b := by
    intro a b ha hb hab
    rw [ZMod.natCast_eq_natCast_iff'] at hab
    rwa [Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] at hab
  have n0 : ∀ a : ℕ, a < 2 * h → a ≠ 0 → (a : ZMod (2 * h)) ≠ 0 := fun a ha h0 e =>
    h0 (inj a 0 ha (by omega) (by simpa using e))
  have nh : ∀ a : ℕ, a < 2 * h → a ≠ h → (a : ZMod (2 * h)) ≠ h := fun a ha h0 e =>
    h0 (inj a h ha (by omega) e)
  have hhh : (h : ZMod (2 * h)) + h = 0 := by
    have : ((2 * h : ℕ) : ZMod (2 * h)) = 0 := ZMod.natCast_self _
    push_cast at this; linear_combination this
  let S := ZMod (2 * h)
  let F : G ⊕ Bool → S := Sum.elim (fun a => ((a.1 : ℕ) : S)) fun b => if b then (h : S) else 0
  have hF : Function.Bijective F := by
    rw [Fintype.bijective_iff_injective_and_card]
    constructor
    · rintro (a | a) (b | b) hab
      · have := inj _ _ a.1.2 b.1.2 hab
        rw [Subtype.ext (Fin.ext this)]
      · cases b
        · exact absurd hab (n0 _ a.1.2 a.2.1)
        · exact absurd hab (nh _ a.1.2 a.2.2)
      · cases a
        · exact absurd hab.symm (n0 _ b.1.2 b.2.1)
        · exact absurd hab.symm (nh _ b.1.2 b.2.2)
      · have := n0 h (by omega) (by omega)
        cases a <;> cases b
        · rfl
        · exact absurd hab.symm this
        · exact absurd hab this
        · rfl
    · rw [Fintype.card_sum, cG, ZMod.card, Fintype.card_bool]; omega
  let e : S ≃ G ⊕ Bool := (Equiv.ofBijective F hF).symm
  have e0 : ∀ s, e.symm s = F s := fun s => rfl
  have hψ : ∀ a : G, ((θ a.1 : ℕ) : S) = (a.1 : ℕ) + (ψ a.1 : ℕ) := by
    intro a
    have := (H a.1 a.1.2 a.2.1 a.2.2).2.2.2.2.2.2
    rcases this with t | t
    · rw [t]; push_cast; rfl
    · have t2 := congrArg (fun n : ℕ => (n : S)) t
      push_cast at t2
      linear_combination t2 - hhh
  have A : IsArr (S := S) (C := G) (I := G × S) (fun s => s + h) (fun i => i.1) (fun i => i.2)
      (fun i => i.2 + (i.1.1 : ℕ)) (fun i => i.2 + (θ i.1.1 : ℕ)) := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rintro ⟨a, x⟩ ⟨b, y⟩ hh; simpa using hh
    · rintro ⟨a, x⟩ ⟨b, y⟩ hh
      simp only [Prod.mk.injEq] at hh ⊢
      obtain ⟨rfl, hh⟩ := hh; exact ⟨rfl, by simpa using hh⟩
    · rintro ⟨a, x⟩ ⟨b, y⟩ hh
      simp only [Prod.mk.injEq] at hh ⊢
      obtain ⟨rfl, hh⟩ := hh; exact ⟨rfl, by simpa using hh⟩
    · rintro ⟨a, x⟩ ⟨b, y⟩ hh
      simp only [Prod.mk.injEq] at hh ⊢
      obtain ⟨rfl, hh⟩ := hh
      exact ⟨Subtype.ext (Fin.ext (inj _ _ a.1.2 b.1.2 (by simpa using hh))), rfl⟩
    · rintro ⟨a, x⟩ ⟨b, y⟩ hh
      simp only [Prod.mk.injEq] at hh ⊢
      obtain ⟨h3, h4⟩ := hh
      have A := H a.1 a.1.2 a.2.1 a.2.2
      have B := H b.1 b.1.2 b.2.1 b.2.2
      have h5 : ((ψ a.1 : ℕ) : S) = (ψ b.1 : ℕ) := by
        linear_combination h4 - h3 - hψ a + hψ b
      have h6 := h2 _ a.1.2 _ b.1.2 a.2.1 a.2.2 b.2.1 b.2.2 (inj _ _ A.2.2.2.1 B.2.2.2.1 h5)
      have h7 : a = b := Subtype.ext (Fin.ext h6)
      subst h7; exact ⟨rfl, by simpa using h3⟩
    · rintro ⟨a, x⟩ ⟨b, y⟩ hh
      simp only [Prod.mk.injEq] at hh ⊢
      obtain ⟨rfl, hh⟩ := hh
      have A := H a.1 a.1.2 a.2.1 a.2.2
      have B := H b.1 b.1.2 b.2.1 b.2.2
      have h6 := h1 _ a.1.2 _ b.1.2 a.2.1 a.2.2 b.2.1 b.2.2 (inj _ _ A.1 B.1 (by simpa using hh))
      exact ⟨Subtype.ext (Fin.ext h6), rfl⟩
    · rintro ⟨a, x⟩
      exact ⟨by simpa using n0 _ a.1.2 a.2.1, by simpa using nh _ a.1.2 a.2.2⟩
    · rintro ⟨a, x⟩
      have A := H a.1 a.1.2 a.2.1 a.2.2
      refine ⟨fun e => n0 _ A.2.2.2.1 A.2.2.2.2.1 ?_, fun e => nh _ A.2.2.2.1 A.2.2.2.2.2.1 ?_⟩
      · have e : x + ((θ a.1 : ℕ) : S) = x + ((a.1 : ℕ) : S) := e
        linear_combination e - hψ a
      · have e : x + ((θ a.1 : ℕ) : S) = x + ((a.1 : ℕ) : S) + h := e
        linear_combination e - hψ a
    · rintro ⟨a, x⟩
      have A := H a.1 a.1.2 a.2.1 a.2.2
      exact ⟨by simpa using n0 _ A.1 A.2.1, by simpa using nh _ A.1 A.2.2.1⟩
  have R : HasOn G := by
    refine ⟨G × S, inferInstance, _, _, _, _, _, ?_, ?_, ?_, ?_, A.map e (Equiv.refl G)⟩
    · rw [Fintype.card_prod, cG, ZMod.card]; congr 1; omega
    · intro s t hst
      simpa using e.injective hst
    · intro b
      rw [e0]
      apply e.symm.injective
      rw [Equiv.symm_apply_apply, e0]
      cases b
      · simp [F]
      · simp [F, hhh]
    · intro s hs
      have := congrArg e.symm hs
      rw [Equiv.symm_apply_apply] at this
      exact n0 h (by omega) (by omega) (by simpa using this)
  exact R.congr (by rw [cG]; simp)

def evenAT (n a : ℕ) : ℕ := if a = 1 then 2 * n - 1 else if a = 2 then 2 * n + 3 else if a = n then 2 else if a = n + 1 then 1 else if a = 3 * n - 1 then 4 * n - 2 else if a = 3 * n + 1 then 4 * n - 1 else if a = 4 * n - 1 then 2 * n - 2 else 
  if a < 2 * n then 2 * a - 2 else 2 * a + 1 - 4 * n
def evenAP (n a : ℕ) : ℕ := if a = 1 then 2 * n - 2 else if a = 2 then 2 * n + 1 else if a = n then 3 * n + 2 else if a = n + 1 then 3 * n else if a = 3 * n - 1 then n - 1 else if a = 3 * n + 1 then n - 2 else if a = 4 * n - 1 then 2 * n - 1 else 
  if a < 2 * n then a - 2 else a + 1

theorem evenAD (n a : ℕ) (hn : 3 ≤ n) (ha : a < 2 * (2 * n)) (h0 : a ≠ 0) (h1 : a ≠ 2 * n) :
    (a = 1 ∧ evenAT n a = 2 * n - 1 ∧ evenAP n a = 2 * n - 2) ∨
    (a = 2 ∧ evenAT n a = 2 * n + 3 ∧ evenAP n a = 2 * n + 1) ∨
    (a = n ∧ evenAT n a = 2 ∧ evenAP n a = 3 * n + 2) ∨
    (a = n + 1 ∧ evenAT n a = 1 ∧ evenAP n a = 3 * n) ∨
    (a = 3 * n - 1 ∧ evenAT n a = 4 * n - 2 ∧ evenAP n a = n - 1) ∨
    (a = 3 * n + 1 ∧ evenAT n a = 4 * n - 1 ∧ evenAP n a = n - 2) ∨
    (a = 4 * n - 1 ∧ evenAT n a = 2 * n - 2 ∧ evenAP n a = 2 * n - 1) ∨
    (a < 2 * n ∧ a ≠ 1 ∧ a ≠ 2 ∧ a ≠ n ∧ a ≠ n + 1 ∧ a ≠ 3 * n - 1 ∧ a ≠ 3 * n + 1 ∧ a ≠ 4 * n - 1 ∧ evenAT n a = 2 * a - 2 ∧ evenAP n a = a - 2) ∨
    (2 * n < a ∧ a ≠ 1 ∧ a ≠ 2 ∧ a ≠ n ∧ a ≠ n + 1 ∧ a ≠ 3 * n - 1 ∧ a ≠ 3 * n + 1 ∧ a ≠ 4 * n - 1 ∧
      evenAT n a = 2 * a + 1 - 4 * n ∧ evenAP n a = a + 1) := by
  by_cases c0 : a = 1
  · left
    exact ⟨c0, by rw [evenAT, ite_eq_left c0], by rw [evenAP, ite_eq_left c0]⟩
  by_cases c1 : a = 2
  · right; left
    exact ⟨c1, by rw [evenAT, ite_eq_right c0, ite_eq_left c1], by rw [evenAP, ite_eq_right c0, ite_eq_left c1]⟩
  by_cases c2 : a = n
  · right; right; left
    exact ⟨c2, by rw [evenAT, ite_eq_right c0, ite_eq_right c1, ite_eq_left c2], by rw [evenAP, ite_eq_right c0, ite_eq_right c1, ite_eq_left c2]⟩
  by_cases c3 : a = n + 1
  · right; right; right; left
    exact ⟨c3, by rw [evenAT, ite_eq_right c0, ite_eq_right c1, ite_eq_right c2, ite_eq_left c3], by rw [evenAP, ite_eq_right c0, ite_eq_right c1, ite_eq_right c2, ite_eq_left c3]⟩
  by_cases c4 : a = 3 * n - 1
  · right; right; right; right; left
    exact ⟨c4, by rw [evenAT, ite_eq_right c0, ite_eq_right c1, ite_eq_right c2, ite_eq_right c3, ite_eq_left c4], by rw [evenAP, ite_eq_right c0, ite_eq_right c1, ite_eq_right c2, ite_eq_right c3, ite_eq_left c4]⟩
  by_cases c5 : a = 3 * n + 1
  · right; right; right; right; right; left
    exact ⟨c5, by rw [evenAT, ite_eq_right c0, ite_eq_right c1, ite_eq_right c2, ite_eq_right c3, ite_eq_right c4, ite_eq_left c5], by rw [evenAP, ite_eq_right c0, ite_eq_right c1, ite_eq_right c2, ite_eq_right c3, ite_eq_right c4, ite_eq_left c5]⟩
  by_cases c6 : a = 4 * n - 1
  · right; right; right; right; right; right; left
    exact ⟨c6, by rw [evenAT, ite_eq_right c0, ite_eq_right c1, ite_eq_right c2, ite_eq_right c3, ite_eq_right c4, ite_eq_right c5, ite_eq_left c6], by rw [evenAP, ite_eq_right c0, ite_eq_right c1, ite_eq_right c2, ite_eq_right c3, ite_eq_right c4, ite_eq_right c5, ite_eq_left c6]⟩
  by_cases c7 : a < 2 * n
  · right; right; right; right; right; right; right; left
    exact ⟨c7, c0, c1, c2, c3, c4, c5, c6, by rw [evenAT, ite_eq_right c0, ite_eq_right c1, ite_eq_right c2, ite_eq_right c3, ite_eq_right c4, ite_eq_right c5, ite_eq_right c6, ite_eq_left c7], by rw [evenAP, ite_eq_right c0, ite_eq_right c1, ite_eq_right c2, ite_eq_right c3, ite_eq_right c4, ite_eq_right c5, ite_eq_right c6, ite_eq_left c7]⟩
  · right; right; right; right; right; right; right; right
    exact ⟨by omega, c0, c1, c2, c3, c4, c5, c6, by rw [evenAT, ite_eq_right c0, ite_eq_right c1, ite_eq_right c2, ite_eq_right c3, ite_eq_right c4, ite_eq_right c5, ite_eq_right c6, ite_eq_right c7], by rw [evenAP, ite_eq_right c0, ite_eq_right c1, ite_eq_right c2, ite_eq_right c3, ite_eq_right c4, ite_eq_right c5, ite_eq_right c6, ite_eq_right c7]⟩

set_option maxHeartbeats 2000000 in
theorem evenA (n : ℕ) (hn : 3 ≤ n) : Has (2 * (2 * n) - 2) := by
  refine even_of (2 * n) (by omega) (evenAT n) (evenAP n) ?_ ?_ ?_
  · intro a ha h0 h1
    rcases evenAD n a hn ha h0 h1 with A | A | A | A | A | A | A | A | A <;> omega
  · intro a ha b hb a0 a1 b0 b1 e
    rcases evenAD n a hn ha a0 a1 with A | A | A | A | A | A | A | A | A <;>
      rcases evenAD n b hn hb b0 b1 with B | B | B | B | B | B | B | B | B <;> omega
  · intro a ha b hb a0 a1 b0 b1 e
    rcases evenAD n a hn ha a0 a1 with A | A | A | A | A | A | A | A | A <;>
      rcases evenAD n b hn hb b0 b1 with B | B | B | B | B | B | B | B | B <;> omega

def evenBT (n a : ℕ) : ℕ := if a = 1 then 2 * n + 3 else if a = 2 then 2 * n + 2 else if a = n then 1 else if a = n + 2 then 2 else if a = 3 * n + 1 then 4 * n + 1 else if a = 3 * n + 2 then 4 * n else if a = 4 * n + 1 then 2 * n - 2 else 
  if a < 2 * n + 1 then 2 * a - 2 else 2 * a + 1 - (4 * n + 2)
def evenBP (n a : ℕ) : ℕ := if a = 1 then 2 * n + 2 else if a = 2 then 2 * n else if a = n then 3 * n + 3 else if a = n + 2 then 3 * n + 2 else if a = 3 * n + 1 then n else if a = 3 * n + 2 then n - 2 else if a = 4 * n + 1 then 2 * n - 1 else 
  if a < 2 * n + 1 then a - 2 else a + 1

theorem evenBD (n a : ℕ) (hn : 3 ≤ n) (ha : a < 2 * (2 * n + 1)) (h0 : a ≠ 0) (h1 : a ≠ 2 * n + 1) :
    (a = 1 ∧ evenBT n a = 2 * n + 3 ∧ evenBP n a = 2 * n + 2) ∨
    (a = 2 ∧ evenBT n a = 2 * n + 2 ∧ evenBP n a = 2 * n) ∨
    (a = n ∧ evenBT n a = 1 ∧ evenBP n a = 3 * n + 3) ∨
    (a = n + 2 ∧ evenBT n a = 2 ∧ evenBP n a = 3 * n + 2) ∨
    (a = 3 * n + 1 ∧ evenBT n a = 4 * n + 1 ∧ evenBP n a = n) ∨
    (a = 3 * n + 2 ∧ evenBT n a = 4 * n ∧ evenBP n a = n - 2) ∨
    (a = 4 * n + 1 ∧ evenBT n a = 2 * n - 2 ∧ evenBP n a = 2 * n - 1) ∨
    (a < 2 * n + 1 ∧ a ≠ 1 ∧ a ≠ 2 ∧ a ≠ n ∧ a ≠ n + 2 ∧ a ≠ 3 * n + 1 ∧ a ≠ 3 * n + 2 ∧ a ≠ 4 * n + 1 ∧ evenBT n a = 2 * a - 2 ∧ evenBP n a = a - 2) ∨
    (2 * n + 1 < a ∧ a ≠ 1 ∧ a ≠ 2 ∧ a ≠ n ∧ a ≠ n + 2 ∧ a ≠ 3 * n + 1 ∧ a ≠ 3 * n + 2 ∧ a ≠ 4 * n + 1 ∧
      evenBT n a = 2 * a + 1 - (4 * n + 2) ∧ evenBP n a = a + 1) := by
  by_cases c0 : a = 1
  · left
    exact ⟨c0, by rw [evenBT, ite_eq_left c0], by rw [evenBP, ite_eq_left c0]⟩
  by_cases c1 : a = 2
  · right; left
    exact ⟨c1, by rw [evenBT, ite_eq_right c0, ite_eq_left c1], by rw [evenBP, ite_eq_right c0, ite_eq_left c1]⟩
  by_cases c2 : a = n
  · right; right; left
    exact ⟨c2, by rw [evenBT, ite_eq_right c0, ite_eq_right c1, ite_eq_left c2], by rw [evenBP, ite_eq_right c0, ite_eq_right c1, ite_eq_left c2]⟩
  by_cases c3 : a = n + 2
  · right; right; right; left
    exact ⟨c3, by rw [evenBT, ite_eq_right c0, ite_eq_right c1, ite_eq_right c2, ite_eq_left c3], by rw [evenBP, ite_eq_right c0, ite_eq_right c1, ite_eq_right c2, ite_eq_left c3]⟩
  by_cases c4 : a = 3 * n + 1
  · right; right; right; right; left
    exact ⟨c4, by rw [evenBT, ite_eq_right c0, ite_eq_right c1, ite_eq_right c2, ite_eq_right c3, ite_eq_left c4], by rw [evenBP, ite_eq_right c0, ite_eq_right c1, ite_eq_right c2, ite_eq_right c3, ite_eq_left c4]⟩
  by_cases c5 : a = 3 * n + 2
  · right; right; right; right; right; left
    exact ⟨c5, by rw [evenBT, ite_eq_right c0, ite_eq_right c1, ite_eq_right c2, ite_eq_right c3, ite_eq_right c4, ite_eq_left c5], by rw [evenBP, ite_eq_right c0, ite_eq_right c1, ite_eq_right c2, ite_eq_right c3, ite_eq_right c4, ite_eq_left c5]⟩
  by_cases c6 : a = 4 * n + 1
  · right; right; right; right; right; right; left
    exact ⟨c6, by rw [evenBT, ite_eq_right c0, ite_eq_right c1, ite_eq_right c2, ite_eq_right c3, ite_eq_right c4, ite_eq_right c5, ite_eq_left c6], by rw [evenBP, ite_eq_right c0, ite_eq_right c1, ite_eq_right c2, ite_eq_right c3, ite_eq_right c4, ite_eq_right c5, ite_eq_left c6]⟩
  by_cases c7 : a < 2 * n + 1
  · right; right; right; right; right; right; right; left
    exact ⟨c7, c0, c1, c2, c3, c4, c5, c6, by rw [evenBT, ite_eq_right c0, ite_eq_right c1, ite_eq_right c2, ite_eq_right c3, ite_eq_right c4, ite_eq_right c5, ite_eq_right c6, ite_eq_left c7], by rw [evenBP, ite_eq_right c0, ite_eq_right c1, ite_eq_right c2, ite_eq_right c3, ite_eq_right c4, ite_eq_right c5, ite_eq_right c6, ite_eq_left c7]⟩
  · right; right; right; right; right; right; right; right
    exact ⟨by omega, c0, c1, c2, c3, c4, c5, c6, by rw [evenBT, ite_eq_right c0, ite_eq_right c1, ite_eq_right c2, ite_eq_right c3, ite_eq_right c4, ite_eq_right c5, ite_eq_right c6, ite_eq_right c7], by rw [evenBP, ite_eq_right c0, ite_eq_right c1, ite_eq_right c2, ite_eq_right c3, ite_eq_right c4, ite_eq_right c5, ite_eq_right c6, ite_eq_right c7]⟩

set_option maxHeartbeats 2000000 in
theorem evenB (n : ℕ) (hn : 3 ≤ n) : Has (2 * (2 * n + 1) - 2) := by
  refine even_of (2 * n + 1) (by omega) (evenBT n) (evenBP n) ?_ ?_ ?_
  · intro a ha h0 h1
    rcases evenBD n a hn ha h0 h1 with A | A | A | A | A | A | A | A | A <;> omega
  · intro a ha b hb a0 a1 b0 b1 e
    rcases evenBD n a hn ha a0 a1 with A | A | A | A | A | A | A | A | A <;>
      rcases evenBD n b hn hb b0 b1 with B | B | B | B | B | B | B | B | B <;> omega
  · intro a ha b hb a0 a1 b0 b1 e
    rcases evenBD n a hn ha a0 a1 with A | A | A | A | A | A | A | A | A <;>
      rcases evenBD n b hn hb b0 b1 with B | B | B | B | B | B | B | B | B <;> omega

def θ8 : ℕ → ℕ := fun a => [0, 2, 1, 6, 0, 7, 3, 5].getD a 0
def θ10 : ℕ → ℕ := fun a => [0, 4, 8, 7, 2, 0, 3, 6, 9, 1].getD a 0

theorem has_6 : Has 6 :=
  even_of 4 (by norm_num) θ8 (fun a => (θ8 a + 8 - a) % 8)
    (by intro a ha; norm_num at ha; interval_cases a <;> decide)
    (by intro a ha b hb; norm_num at ha hb; interval_cases a <;> interval_cases b <;> decide)
    (by intro a ha b hb; norm_num at ha hb; interval_cases a <;> interval_cases b <;> decide)

theorem has_8 : Has 8 :=
  even_of 5 (by norm_num) θ10 (fun a => (θ10 a + 10 - a) % 10)
    (by intro a ha; norm_num at ha; interval_cases a <;> decide)
    (by intro a ha b hb; norm_num at ha hb; interval_cases a <;> interval_cases b <;> decide)
    (by intro a ha b hb; norm_num at ha hb; interval_cases a <;> interval_cases b <;> decide)

theorem has_even (g : ℕ) (hg : 6 ≤ g) (h2 : Even g) : Has g := by
  obtain ⟨r, hr⟩ := h2
  by_cases h6 : g = 6
  · subst h6; exact has_6
  by_cases h8 : g = 8
  · subst h8; exact has_8
  rcases Nat.even_or_odd' r with ⟨n, hn | hn⟩
  · have := evenB n (by omega)
    rwa [show 2 * (2 * n + 1) - 2 = g by omega] at this
  · have := evenA (n + 1) (by omega)
    rwa [show 2 * (2 * (n + 1)) - 2 = g by omega] at this


/-- No triple has two special symbols in these places, the differences are not `0` or `s`, and
different triples have different differences. -/
def Good {q : ℕ} {J : Type} (X Y : J → ZMod q ⊕ Bool) (s : ZMod q) : Prop :=
  (∀ i, match X i, Y i with
    | .inl a, .inl b => b - a ≠ 0 ∧ b - a ≠ s
    | .inr _, .inr _ => False
    | _, _ => True) ∧
  ∀ i j, match X i, Y i, X j, Y j with
    | .inl a, .inl b, .inl a', .inl b' => b - a = b' - a' → i = j
    | _, _, _, _ => True

instance {q : ℕ} {J : Type} [Fintype J] [DecidableEq J] (X Y : J → ZMod q ⊕ Bool)
    (s : ZMod q) : Decidable (Good X Y s) := by
  unfold Good
  refine @instDecidableAnd _ _ (@Fintype.decidableForallFintype _ _ (fun i => ?_) _)
    (@Fintype.decidableForallFintype _ _ (fun i => @Fintype.decidableForallFintype _ _
      (fun j => ?_) _) _)
  · rcases X i with a | a <;> rcases Y i with b | b <;> dsimp only <;> infer_instance
  · rcases X i with a | a <;> rcases Y i with b | b <;> rcases X j with a' | a' <;>
      rcases Y j with b' | b' <;> dsimp only <;> infer_instance

/-! ### Odd `m` -/

/-- A class on the integers modulo `q` and two fixed symbols, and its translates. -/
theorem cyc (q : ℕ) [NeZero q] {J : Type} [Fintype J] (hJ : Fintype.card J = q + 2)
    (X Y Z : J → ZMod q ⊕ Bool) (s : ZMod q) (hs : s ≠ 0)
    (hX : Function.Injective X) (hY : Function.Injective Y) (hZ : Function.Injective Z)
    (hXY : Good X Y s) (hYZ : Good Y Z s) (hXZ : Good X Z s) : Has q := by
  let sh : ZMod q → ZMod q ⊕ Bool → ZMod q ⊕ Bool := fun t => Sum.map (· + t) id
  have shi : ∀ t, Function.Injective (sh t) := fun t => by
    rintro (a | a) (b | b) h <;> simp_all [sh]
  let σ : ZMod q ⊕ Bool → ZMod q ⊕ Bool := Sum.map (· + s) not
  have key : ∀ X Y : J → ZMod q ⊕ Bool, Function.Injective X → Function.Injective Y →
      Good X Y s → Function.Injective (fun i : J × ZMod q => (sh i.2 (X i.1), sh i.2 (Y i.1))) ∧
      ∀ i : J × ZMod q, sh i.2 (Y i.1) ≠ sh i.2 (X i.1) ∧ sh i.2 (Y i.1) ≠ σ (sh i.2 (X i.1)) := by
    intro X Y hX hY hg
    constructor
    · rintro ⟨i, t⟩ ⟨j, u⟩ h
      simp only [Prod.mk.injEq] at h ⊢
      obtain ⟨h1, h2⟩ := h
      have g1 := hg.1 i
      have g3 := hg.2 i j
      rcases e1 : X i with a | a <;> rcases e2 : X j with a' | a' <;>
        rcases e3 : Y i with b | b <;> rcases e4 : Y j with b' | b' <;>
        simp only [e1, e2, e3, e4, sh, Sum.map_inl, Sum.map_inr, Sum.inl.injEq, Sum.inr.injEq,
          reduceCtorEq, id] at h1 h2 g1 g3
      · have := g3 (by linear_combination h2 - h1)
        subst this
        rw [e1] at e2
        have := Sum.inl.inj e2
        subst this
        exact ⟨rfl, by simpa using h1⟩
      · have : i = j := hY (by rw [e3, e4, h2])
        subst this
        rw [e1] at e2
        have := Sum.inl.inj e2
        subst this
        exact ⟨rfl, by simpa using h1⟩
      · have : i = j := hX (by rw [e1, e2, h1])
        subst this
        rw [e3] at e4
        have := Sum.inl.inj e4
        subst this
        exact ⟨rfl, by simpa using h2⟩
    · rintro ⟨i, t⟩
      have g1 := hg.1 i
      dsimp only
      rcases e1 : X i with a | a <;> rcases e3 : Y i with b | b <;>
        simp only [e1, e3] at g1 <;> simp [sh, σ]
      exact ⟨fun h => g1.1 (by rw [h]; ring), fun h => g1.2 (by linear_combination h)⟩
  have kc : ∀ X : J → ZMod q ⊕ Bool, Function.Injective X →
      Function.Injective (fun i : J × ZMod q => (i.2, sh i.2 (X i.1))) := by
    rintro X hX ⟨i, t⟩ ⟨j, u⟩ h
    simp only [Prod.mk.injEq] at h ⊢
    obtain ⟨rfl, h⟩ := h
    exact ⟨hX (shi _ h), rfl⟩
  have R : HasOn (ZMod q) := by
    refine ⟨J × ZMod q, inferInstance, σ, fun i => i.2, fun i => sh i.2 (X i.1),
      fun i => sh i.2 (Y i.1), fun i => sh i.2 (Z i.1), ?_, ?_, fun b => rfl, ?_,
      ⟨kc X hX, kc Y hY, kc Z hZ, (key X Y hX hY hXY).1, (key Y Z hY hZ hYZ).1,
        (key X Z hX hZ hXZ).1, (key X Y hX hY hXY).2, (key Y Z hY hZ hYZ).2,
        (key X Z hX hZ hXZ).2⟩⟩
    · rw [Fintype.card_prod, hJ, ZMod.card]; ring
    · rintro (a | a) (b | b) h <;> simp_all [σ]
    · rintro (a | a) <;> simp [σ, hs]
  exact R.congr (by rw [ZMod.card, Fintype.card_fin])

def X9 : Fin 11 → ZMod 9 ⊕ Bool := ![.inr true, .inl 5, .inl 7, .inl 8, .inl 1, .inr false, .inl 6, .inl 2, .inl 4, .inl 3, .inl 0]
def Y9 : Fin 11 → ZMod 9 ⊕ Bool := ![.inl 8, .inl 0, .inl 3, .inl 2, .inl 7, .inl 5, .inl 4, .inl 1, .inl 6, .inr false, .inr true]
def Z9 : Fin 11 → ZMod 9 ⊕ Bool := ![.inl 5, .inl 2, .inl 1, .inl 6, .inl 3, .inl 4, .inr false, .inr true, .inl 0, .inl 7, .inl 8]

theorem has_9 : Has 9 :=
  cyc 9 (by simp) X9 Y9 Z9 1 (by decide) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

def X15 : Fin 17 → ZMod 15 ⊕ Bool := ![.inl 2, .inl 3, .inl 8, .inl 1, .inl 4, .inl 0, .inl 9, .inl 14, .inl 12, .inl 11, .inl 10, .inl 7, .inl 5, .inl 13, .inl 6, .inr true, .inr false]
def Y15 : Fin 17 → ZMod 15 ⊕ Bool := ![.inr false, .inl 9, .inl 7, .inl 13, .inl 14, .inr true, .inl 11, .inl 8, .inl 0, .inl 4, .inl 6, .inl 5, .inl 12, .inl 3, .inl 10, .inl 2, .inl 1]
def Z15 : Fin 17 → ZMod 15 ⊕ Bool := ![.inl 7, .inl 0, .inl 1, .inl 12, .inl 6, .inl 9, .inl 4, .inl 3, .inl 11, .inl 2, .inl 8, .inl 10, .inr true, .inr false, .inl 13, .inl 14, .inl 5]

theorem has_15 : Has 15 :=
  cyc 15 (by simp) X15 Y15 Z15 1 (by decide) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

def X21 : Fin 23 → ZMod 21 ⊕ Bool := ![.inl 17, .inl 0, .inl 10, .inl 6, .inl 20, .inl 15, .inr true, .inl 8, .inl 7, .inr false, .inl 12, .inl 13, .inl 16, .inl 11, .inl 19, .inl 4, .inl 9, .inl 3, .inl 5, .inl 1, .inl 2, .inl 14, .inl 18]
def Y21 : Fin 23 → ZMod 21 ⊕ Bool := ![.inl 12, .inl 6, .inl 8, .inl 13, .inl 7, .inl 9, .inl 1, .inl 10, .inl 17, .inl 11, .inl 0, .inl 3, .inl 19, .inl 4, .inl 15, .inl 16, .inl 14, .inl 2, .inl 18, .inl 5, .inl 20, .inr false, .inr true]
def Z21 : Fin 23 → ZMod 21 ⊕ Bool := ![.inl 0, .inl 18, .inl 15, .inl 17, .inl 2, .inl 1, .inl 20, .inl 7, .inl 19, .inl 5, .inl 8, .inl 6, .inl 4, .inl 9, .inl 14, .inl 12, .inl 3, .inl 13, .inl 11, .inr false, .inr true, .inl 16, .inl 10]

theorem has_21 : Has 21 :=
  cyc 21 (by simp) X21 Y21 Z21 1 (by decide) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

def X27 : Fin 29 → ZMod 27 ⊕ Bool := ![.inl 25, .inl 2, .inl 22, .inl 18, .inl 16, .inl 3, .inl 1, .inl 21, .inl 20, .inl 13, .inl 23, .inl 17, .inl 4, .inl 6, .inl 11, .inl 10, .inl 8, .inl 15, .inl 9, .inl 0, .inl 12, .inl 19, .inl 7, .inl 5, .inl 26, .inr false, .inr true, .inl 14, .inl 24]
def Y27 : Fin 29 → ZMod 27 ⊕ Bool := ![.inl 19, .inl 6, .inl 24, .inl 11, .inl 7, .inl 26, .inl 12, .inl 13, .inl 18, .inl 20, .inl 5, .inl 4, .inl 16, .inl 23, .inl 8, .inl 9, .inl 3, .inl 21, .inl 22, .inl 15, .inl 1, .inl 0, .inl 17, .inl 10, .inl 2, .inl 25, .inl 14, .inr false, .inr true]
def Z27 : Fin 29 → ZMod 27 ⊕ Bool := ![.inl 4, .inl 0, .inr false, .inl 22, .inl 26, .inl 2, .inl 17, .inl 15, .inl 11, .inl 18, .inr true, .inl 1, .inl 12, .inl 9, .inl 3, .inl 23, .inl 20, .inl 10, .inl 5, .inl 24, .inl 19, .inl 7, .inl 21, .inl 25, .inl 8, .inl 6, .inl 13, .inl 16, .inl 14]

theorem has_27 : Has 27 :=
  cyc 27 (by simp) X27 Y27 Z27 1 (by decide) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)


/-- Value of a table entry modulo `q`. -/
def cst (q : ℕ) : ℤ ⊕ Bool → ZMod q ⊕ Bool := Sum.map (fun a => (a : ZMod q)) id

/-- The exceptional triples. The other triples are `(x, 2x + 2, 3x + 4)`. -/
def X0 : Fin 7 → ℤ ⊕ Bool := ![.inl (-3), .inl (-2), .inl (-1), .inl 0, .inl 1, .inr false, .inr true]
def Y0 : Fin 7 → ℤ ⊕ Bool := ![.inl 0, .inr false, .inl (-2), .inr true, .inl 2, .inl (-4), .inl 4]
def Z0 : Fin 7 → ℤ ⊕ Bool := ![.inl 1, .inl 4, .inr false, .inl (-2), .inr true, .inl (-5), .inl 7]

/-- Different entries stay different modulo every `q` prime to 6. -/
def okV (v : Fin 7 → ℤ ⊕ Bool) : Prop := ∀ i j, match v i, v j with
  | .inl a, .inl b => i = j ∨ (a - b) ∣ 72
  | .inr a, .inr b => i = j ∨ a ≠ b
  | _, _ => True

instance (v) : Decidable (okV v) :=
  @Fintype.decidableForallFintype _ _ (fun i => @Fintype.decidableForallFintype _ _ (fun j => by
    rcases v i with a | a <;> rcases v j with b | b <;> dsimp only <;> infer_instance) _) _

/-- The same for the differences. -/
def okD (u v : Fin 7 → ℤ ⊕ Bool) : Prop := ∀ i j, match u i, v i, u j, v j with
  | .inl a, .inl b, .inl a', .inl b' => i = j ∨ (b - a - (b' - a')) ∣ 72
  | _, _, _, _ => True

instance (u v) : Decidable (okD u v) :=
  @Fintype.decidableForallFintype _ _ (fun i => @Fintype.decidableForallFintype _ _ (fun j => by
    rcases u i with a | a <;> rcases v i with b | b <;> rcases u j with a' | a' <;>
      rcases v j with b' | b' <;> dsimp only <;> infer_instance) _) _

/-- The entries are values of `α x + β` at the exceptional points `-3, ..., 1`. -/
def okE (α β : ℤ) (v : Fin 7 → ℤ ⊕ Bool) : Prop := ∀ i, match v i with
  | .inl b => ∃ e : Fin 5, b = α * (((e : ℕ) : ℤ) - 3) + β
  | _ => True

instance (α β v) : Decidable (okE α β v) :=
  @Fintype.decidableForallFintype _ _ (fun i => by
    rcases v i with a | a <;> dsimp only <;> infer_instance) _

def okF (α β : ℤ) (v w : Fin 7 → ℤ ⊕ Bool) : Prop := ∀ i, match v i, w i with
  | .inl a, .inl b => (∃ e : Fin 5, b - a = α * (((e : ℕ) : ℤ) - 3) + β) ∧
      (b - a) ∣ 72 ∧ (b - a - 2) ∣ 72
  | .inr _, .inr _ => False
  | _, _ => True

instance (α β v w) : Decidable (okF α β v w) :=
  @Fintype.decidableForallFintype _ _ (fun i => by
    rcases v i with a | a <;> rcases w i with b | b <;> dsimp only <;> infer_instance) _

/-- For `q` prime to 6, one formula gives an array on `q + 2` symbols. -/
theorem has_coprime (q : ℕ) (hq : 1 < q) (h6 : Nat.Coprime q 6) : Has q := by
  have : NeZero q := ⟨by omega⟩
  have u : ∀ n : ℤ, n ∣ 72 → IsUnit (n : ZMod q) := by
    intro n hn
    have h1 : IsUnit ((72 : ℕ) : ZMod q) := by
      rw [ZMod.isUnit_iff_coprime]
      have h3 : Nat.Coprime (6 ^ 3) q := Nat.Coprime.pow_left 3 h6.symm
      exact Nat.Coprime.coprime_dvd_left (by norm_num) h3
    obtain ⟨c, hc⟩ := hn
    have h3 : ((72 : ℕ) : ZMod q) = (n : ZMod q) * (c : ZMod q) := by
      have := congrArg (fun z : ℤ => (z : ZMod q)) hc
      push_cast at this ⊢; exact this
    rw [h3] at h1
    exact isUnit_of_mul_isUnit_left h1
  have : Nontrivial (ZMod q) := by
    have : Fact (1 < q) := ⟨hq⟩
    infer_instance
  have nz : ∀ n : ℤ, n ∣ 72 → (n : ZMod q) ≠ 0 := fun n hn => (u n hn).ne_zero
  let E := {x : ZMod q // ∀ e : Fin 5, x ≠ ((((e : ℕ) : ℤ) - 3 : ℤ) : ZMod q)}
  let L : ℤ → ℤ → (Fin 7 → ℤ ⊕ Bool) → E ⊕ Fin 7 → ZMod q ⊕ Bool := fun α β v =>
    Sum.elim (fun x => .inl (α * x.1 + β)) (fun i => cst q (v i))
  have hx : ∀ (α β : ℤ), α ∣ 72 → ∀ (x : E) (b : ℤ),
      (∃ e : Fin 5, b = α * (((e : ℕ) : ℤ) - 3) + β) → (α : ZMod q) * x.1 + β ≠ b := by
    rintro α β hα x b ⟨e, rfl⟩ h
    apply x.2 e
    apply (u _ hα).mul_left_cancel
    push_cast at h ⊢
    linear_combination h
  have Linj : ∀ (α β : ℤ) (v : Fin 7 → ℤ ⊕ Bool), α ∣ 72 → okV v → okE α β v →
      Function.Injective (L α β v) := by
    intro α β v hα hv he
    have hx' : ∀ (x : E) i, L α β v (.inl x) ≠ L α β v (.inr i) := by
      intro x i h
      have h2 := he i
      rcases e1 : v i with b | b
      · rw [e1] at h2
        simp only [L, Sum.elim_inl, Sum.elim_inr, e1, cst, Sum.map_inl, Sum.inl.injEq] at h
        exact hx α β hα x b h2 h
      · simp [L, e1, cst] at h
    rintro (x | i) (y | j) h
    · simp only [L, Sum.elim_inl, Sum.inl.injEq, add_left_inj] at h
      rw [Subtype.ext ((u α hα).mul_left_cancel h)]
    · exact absurd h (hx' x j)
    · exact absurd h.symm (hx' y i)
    · have h2 := hv i j
      simp only [L, Sum.elim_inr, cst] at h
      rcases e1 : v i with a | a <;> rcases e2 : v j with b | b <;> rw [e1, e2] at h h2 <;>
        simp only [Sum.map_inl, Sum.map_inr, Sum.inl.injEq, Sum.inr.injEq, reduceCtorEq, id] at h h2
      · rcases h2 with h2 | h2
        · rw [h2]
        · exact absurd (by push_cast; rw [h]; ring) (nz _ h2)
      · rcases h2 with h2 | h2
        · rw [h2]
        · exact absurd h h2
  have Lgood : ∀ (α β α' β' : ℤ) (v w : Fin 7 → ℤ ⊕ Bool), (α' - α) ∣ 72 → okD v w →
      okF (α' - α) (β' - β) v w →
      (∃ e : Fin 5, 0 = (α' - α) * (((e : ℕ) : ℤ) - 3) + (β' - β)) →
      (∃ e : Fin 5, 2 = (α' - α) * (((e : ℕ) : ℤ) - 3) + (β' - β)) →
      Good (L α β v) (L α' β' w) 2 := by
    intro α β α' β' v w hα hd hE h0 h2
    have hx2 : ∀ (x : E) (b : ℤ), (∃ e : Fin 5, b = (α' - α) * (((e : ℕ) : ℤ) - 3) + (β' - β)) →
        ((α' : ZMod q) * x.1 + β') - (α * x.1 + β) ≠ b := by
      intro x b hb h
      apply hx _ _ hα x b hb
      push_cast
      linear_combination h
    have mix : ∀ (x : E) i a b, v i = .inl a → w i = .inl b →
        ((α' : ZMod q) * x.1 + β') - (α * x.1 + β) ≠ (b : ZMod q) - a := by
      intro x i a b e1 e2
      have := hE i
      rw [e1, e2] at this
      have h := hx2 x _ this.1
      push_cast at h; exact h
    constructor
    · rintro (x | i)
      · simp only [L, Sum.elim_inl]
        exact ⟨by simpa using hx2 x 0 h0, by simpa using hx2 x 2 h2⟩
      · have := hE i
        simp only [L, Sum.elim_inr, cst]
        rcases e1 : v i with a | a <;> rcases e2 : w i with b | b <;> rw [e1, e2] at this <;>
          simp only [Sum.map_inl, Sum.map_inr] at this ⊢
        refine ⟨fun h => nz _ this.2.1 (by push_cast; exact h), fun h => nz _ this.2.2 ?_⟩
        push_cast; rw [h]; ring
    · rintro (x | i) (y | j)
      · simp only [L, Sum.elim_inl]
        intro h
        rw [Subtype.ext ((u _ hα).mul_left_cancel (b := (x.1 : ZMod q)) (c := y.1)
          (by push_cast; linear_combination h))]
      · simp only [L, Sum.elim_inl, Sum.elim_inr, cst]
        rcases e1 : v j with a | a <;> rcases e2 : w j with b | b <;>
          simp only [Sum.map_inl, Sum.map_inr]
        exact fun h => absurd h (mix x j a b e1 e2)
      · simp only [L, Sum.elim_inl, Sum.elim_inr, cst]
        rcases e1 : v i with a | a <;> rcases e2 : w i with b | b <;>
          simp only [Sum.map_inl, Sum.map_inr]
        exact fun h => absurd h.symm (mix y i a b e1 e2)
      · have h2 := hd i j
        simp only [L, Sum.elim_inr, cst]
        rcases e1 : v i with a | a <;> rcases e2 : w i with b | b <;>
          rcases e3 : v j with a' | a' <;> rcases e4 : w j with b' | b' <;>
          rw [e1, e2, e3, e4] at h2 <;> simp only [Sum.map_inl, Sum.map_inr] at h2 ⊢
        intro h
        rcases h2 with h2 | h2
        · rw [h2]
        · exact absurd (by push_cast; rw [h]; ring) (nz _ h2)
  have cE : Fintype.card (E ⊕ Fin 7) = q + 2 := by
    have h1 : Function.Injective (fun e : Fin 5 => ((((e : ℕ) : ℤ) - 3 : ℤ) : ZMod q)) := by
      intro e f h
      by_contra hn
      have h2 : ∀ e f : Fin 5, e ≠ f → (((e : ℕ) : ℤ) - ((f : ℕ) : ℤ)) ∣ 72 := by decide
      apply nz _ (h2 e f hn)
      push_cast at h ⊢
      linear_combination h
    have h2 : Fintype.card E = q - 5 := by
      rw [Fintype.card_subtype]
      have : (univ.filter fun x : ZMod q => ∀ e : Fin 5, x ≠ ((((e : ℕ) : ℤ) - 3 : ℤ) : ZMod q))
          = univ \ univ.image (fun e : Fin 5 => ((((e : ℕ) : ℤ) - 3 : ℤ) : ZMod q)) := by
        ext x
        simp only [mem_filter, mem_univ, true_and, mem_sdiff, mem_image, not_exists]
        exact forall_congr' fun e => ne_comm
      rw [this, card_sdiff_of_subset (subset_univ _), card_image_of_injective _ h1, card_univ,
        card_univ, ZMod.card, Fintype.card_fin]
    have h3 : 5 ≤ q := by
      have := Fintype.card_le_of_injective _ h1
      rwa [Fintype.card_fin, ZMod.card] at this
    rw [Fintype.card_sum, h2, Fintype.card_fin]; omega
  exact cyc q cE (L 1 0 X0) (L 2 2 Y0) (L 3 4 Z0) 2 (by simpa using nz 2 (by norm_num))
    (Linj _ _ _ (by norm_num) (by decide +kernel) (by decide +kernel))
    (Linj _ _ _ (by norm_num) (by decide +kernel) (by decide +kernel))
    (Linj _ _ _ (by norm_num) (by decide +kernel) (by decide +kernel))
    (Lgood _ _ _ _ _ _ (by norm_num) (by decide +kernel) (by decide +kernel) (by decide)
      (by decide))
    (Lgood _ _ _ _ _ _ (by norm_num) (by decide +kernel) (by decide +kernel) (by decide)
      (by decide))
    (Lgood _ _ _ _ _ _ (by norm_num) (by decide +kernel) (by decide +kernel) (by decide)
      (by decide))

end Three

import Mathlib

/-!
# Planes as relations

A plane of order `n` as a relation `I` between points and lines. The dual plane is `flip I`.
-/

open Finset Classical

set_option linter.unusedSectionVars false

namespace DesarguesGap

noncomputable section

variable {P L : Type*} [Fintype P] [Fintype L]

/-- a projective plane of order `n` -/
structure Pl (I : P → L → Prop) (n : ℕ) : Prop where
  jn : ∀ x y, x ≠ y → ∃ m, I x m ∧ I y m
  mt : ∀ l m, l ≠ m → ∃ x, I x l ∧ I x m
  uq : ∀ {x y l m}, I x l → I y l → I x m → I y m → x = y ∨ l = m
  on : ∀ m, #{x | I x m} = n + 1
  th : ∀ x, #{m | I x m} = n + 1
  cP : Fintype.card P = n ^ 2 + n + 1
  cL : Fintype.card L = n ^ 2 + n + 1
  two : 2 ≤ n

variable {I J : P → L → Prop} {n : ℕ}

lemma Pl.dual (h : Pl I n) : Pl (flip I) n where
  jn := h.mt
  mt := h.jn
  uq := fun a b c d => (h.uq a c b d).symm
  on := h.th
  th := h.on
  cP := h.cL
  cL := h.cP
  two := h.two

/-- a set with few points on each line of a small family that covers it -/
lemma card_le_mul {α β : Type*} (S : Finset α) (T : Finset β) (p : α → β → Prop)
    [∀ a b, Decidable (p a b)] (d : ℕ)
    (h : ∀ a ∈ S, ∃ b ∈ T, p a b) (hd : ∀ b ∈ T, #{a ∈ S | p a b} ≤ d) : #S ≤ #T * d := by
  have : S ⊆ T.biUnion fun b => S.filter fun a => p a b := by
    intro a ha
    obtain ⟨b, hb, hp⟩ := h a ha
    exact mem_biUnion.2 ⟨b, hb, mem_filter.2 ⟨ha, hp⟩⟩
  exact (card_le_card this).trans (card_biUnion_le_card_mul _ _ _ hd)

/-- points of `m` in `I` that are not on `m` in `J` -/
def OO (I J : P → L → Prop) (m : L) : Finset P := {x | I x m ∧ ¬ J x m}
/-- lines through `x` in `J` that are not through `x` in `I` -/
def GG (I J : P → L → Prop) (x : P) : Finset L := {k | J x k ∧ ¬ I x k}

lemma mem_OO {m : L} {x : P} : x ∈ OO I J m ↔ I x m ∧ ¬ J x m := by simp [OO]
lemma mem_GG {k : L} {x : P} : k ∈ GG I J x ↔ J x k ∧ ¬ I x k := by simp [GG]

lemma card_OO_swap (hI : Pl I n) (hJ : Pl J n) (m : L) : #(OO I J m) = #(OO J I m) := by
  have h1 := card_sdiff_add_card_inter ({x | I x m} : Finset P) {x | J x m}
  have h2 := card_sdiff_add_card_inter ({x | J x m} : Finset P) {x | I x m}
  rw [hI.on] at h1; rw [hJ.on, inter_comm] at h2
  have e1 : OO I J m = ({x | I x m} : Finset P) \ ({x | J x m} : Finset P) := by ext; simp [OO]
  have e2 : OO J I m = ({x | J x m} : Finset P) \ ({x | I x m} : Finset P) := by ext; simp [OO]
  rw [e1, e2]; omega

lemma GG_flip (x : P) : GG I J x = OO (flip J) (flip I) x := rfl
lemma card_GG_swap (hI : Pl I n) (hJ : Pl J n) (x : P) : #(GG I J x) = #(GG J I x) := by
  rw [GG_flip, GG_flip]; exact card_OO_swap hJ.dual hI.dual x

/-- points of `m` at which the changes of `m` are not seen -/
def Bad (I J : P → L → Prop) (m : L) : Finset P :=
  {x | I x m ∧ ¬ (J x m ∧ ∀ o ∈ OO I J m, ∃ k ∈ GG I J x, I o k)}

lemma card_Bad (hI : Pl I n) (hJ : Pl J n) {R : ℕ} (hG : ∀ x, #(GG I J x) ≤ R)
    (hO : ∀ m, #(OO I J m) ≤ R) (m : L) : #(Bad I J m) ≤ R + R * R := by
  have h1 : Bad I J m ⊆ OO I J m ∪ (Bad I J m).filter fun x => J x m := by
    intro x hx
    have := (mem_filter.1 hx).2
    by_cases hj : J x m
    · exact mem_union_right _ (mem_filter.2 ⟨hx, hj⟩)
    · exact mem_union_left _ (mem_OO.2 ⟨this.1, hj⟩)
  refine (card_le_card h1).trans ((card_union_le _ _).trans (Nat.add_le_add (hO m) ?_))
  refine (card_le_mul _ (OO I J m) (fun x o => ∃ k ∈ GG I J o, J x k) R ?_ ?_).trans
    (Nat.mul_le_mul_right _ (hO m))
  · intro x hx
    obtain ⟨hx, hj⟩ := mem_filter.1 hx
    obtain ⟨-, him, hx⟩ := mem_filter.1 hx
    push Not at hx
    obtain ⟨o, ho, hx⟩ := hx hj
    refine ⟨o, ho, ?_⟩
    have ho' := mem_OO.1 ho
    have hne : o ≠ x := fun e => ho'.2 (e ▸ hj)
    obtain ⟨k, h1, h2⟩ := hJ.jn o x hne
    have hkm : k ≠ m := fun e => ho'.2 (e ▸ h1)
    refine ⟨k, mem_GG.2 ⟨h1, fun h3 => ?_⟩, h2⟩
    exact hx k (mem_GG.2 ⟨h2, fun h4 => (hI.uq h3 h4 ho'.1 him).elim hne hkm⟩) h3
  · intro o ho
    have ho' := mem_OO.1 ho
    refine (card_le_mul _ (GG I J o) (fun x k => J x k) 1 ?_ ?_).trans (by rw [mul_one]; exact hG o)
    · intro x hx
      obtain ⟨k, hk, h⟩ := (mem_filter.1 hx).2
      exact ⟨k, hk, h⟩
    · intro k hk
      have hkm : k ≠ m := fun e => ho'.2 (e ▸ (mem_GG.1 hk).1)
      refine card_le_one.2 fun x hx y hy => ?_
      obtain ⟨hx, h1⟩ := mem_filter.1 hx
      obtain ⟨hy, h2⟩ := mem_filter.1 hy
      exact (hJ.uq h1 h2 (mem_filter.1 (mem_filter.1 hx).1).2 (mem_filter.1 (mem_filter.1 hy).1).2).resolve_right hkm

/-- the changes at `x` are exactly those of `m` -/
def Gd (I J : P → L → Prop) (x : P) (m : L) : Prop :=
  I x m ∧ (∀ o ∈ OO I J m, ∃ k ∈ GG I J x, I o k) ∧ #(GG I J x) ≤ #(OO I J m)

lemma Gd_of (hI : Pl I n) (hJ : Pl J n) {x : P} {m : L} (h : I x m) (h1 : x ∉ Bad I J m)
    (h2 : m ∉ Bad (flip I) (flip J) x) : Gd I J x m := by
  have h1 : J x m ∧ ∀ o ∈ OO I J m, ∃ k ∈ GG I J x, I o k := by
    by_contra hh; exact h1 (mem_filter.2 ⟨mem_univ _, h, hh⟩)
  have h2 : ∀ k ∈ OO (flip I) (flip J) x, ∃ y ∈ GG (flip I) (flip J) m, I y k := by
    have : J x m ∧ ∀ k ∈ OO (flip I) (flip J) x, ∃ y ∈ GG (flip I) (flip J) m, I y k := by
      by_contra hh; exact h2 (mem_filter.2 ⟨mem_univ _, h, hh⟩)
    exact this.2
  refine ⟨h, h1.2, ?_⟩
  rw [card_GG_swap hI hJ, card_OO_swap hI hJ]
  change #(OO (flip I) (flip J) x) ≤ #(GG (flip I) (flip J) m)
  have : Nonempty P := ⟨x⟩
  choose! g hg hg' using h2
  refine card_le_card_of_injOn g (fun k hk => hg k hk) ?_
  intro k hk k' hk' e
  have a1 := mem_OO.1 hk
  have a2 := mem_OO.1 hk'
  have b := mem_GG.1 (hg k hk)
  have hne : x ≠ g k := fun e => b.2 (e ▸ h)
  exact (hI.uq a1.1 (hg' k hk) a2.1 (e ▸ hg' k' hk')).resolve_left hne

/-- the matching between the lines gained by `x` and the points lost by `m` -/
lemma Gd.bij (hI : Pl I n) {x : P} {m : L} (h : Gd I J x m) :
    #(GG I J x) = #(OO I J m) ∧ ∃ g : P → L, Set.BijOn g (OO I J m) (GG I J x) ∧
      ∀ o ∈ OO I J m, I o (g o) := by
  obtain ⟨h0, h1, h2⟩ := h
  have : Nonempty L := ⟨m⟩
  choose! g hg hg' using h1
  have inj : Set.InjOn g (OO I J m) := by
    intro o ho o' ho' e
    have a := mem_OO.1 ho
    have a' := mem_OO.1 ho'
    have hne : g o ≠ m := fun e => (mem_GG.1 (hg o ho)).2 (e ▸ h0)
    exact (hI.uq (hg' o ho) (e ▸ hg' o' ho') a.1 a'.1).resolve_right hne
  have hc := card_le_card_of_injOn g (fun o ho => hg o ho) inj
  have hc := le_antisymm h2 hc
  exact ⟨hc, g, ⟨fun o ho => hg o ho, inj, surjOn_of_injOn_of_card_le g (fun o ho => hg o ho) inj hc.le⟩, hg'⟩

lemma Gd.meets (hI : Pl I n) {x : P} {m k : L} (h : Gd I J x m) (hk : k ∈ GG I J x) :
    ∃ o ∈ OO I J m, I o k := by
  obtain ⟨-, g, hg, hg'⟩ := h.bij hI
  obtain ⟨o, ho, rfl⟩ := hg.surjOn hk
  exact ⟨o, ho, hg' o ho⟩

/-- the pairs that are not good -/
lemma card_not_Gd (hI : Pl I n) (hJ : Pl J n) {R : ℕ} (hG : ∀ x, #(GG I J x) ≤ R)
    (hO : ∀ m, #(OO I J m) ≤ R) :
    #{p : P × L | I p.1 p.2 ∧ ¬ Gd I J p.1 p.2} ≤ 2 * ((n ^ 2 + n + 1) * (R + R * R)) := by
  have h1 : ({p : P × L | I p.1 p.2 ∧ ¬ Gd I J p.1 p.2} : Finset (P × L)) ⊆
      ({p : P × L | p.1 ∈ Bad I J p.2} : Finset (P × L)) ∪
        ({p : P × L | p.2 ∈ Bad (flip I) (flip J) p.1} : Finset (P × L)) := by
    intro p hp
    have hp := (mem_filter.1 hp).2
    by_contra hh
    simp only [mem_union, mem_filter, mem_univ, true_and, not_or] at hh
    exact hp.2 (Gd_of hI hJ hp.1 hh.1 hh.2)
  have h2 : #{p : P × L | p.1 ∈ Bad I J p.2} ≤ (n ^ 2 + n + 1) * (R + R * R) := by
    rw [← hI.cL, ← card_univ]
    refine card_le_mul _ univ (fun p m => p.2 = m) _ (fun p _ => ⟨p.2, mem_univ _, rfl⟩) ?_
    intro m _
    refine le_trans (card_le_card_of_injOn Prod.fst (t := Bad I J m) ?_ ?_) (card_Bad hI hJ hG hO m)
    · intro p hp
      obtain ⟨h1, h2⟩ := mem_filter.1 hp
      have h1 := (mem_filter.1 h1).2
      rw [h2] at h1; exact h1
    · rintro ⟨a, b⟩ hp ⟨a', b'⟩ hp' e
      exact Prod.ext e ((mem_filter.1 hp).2.trans (mem_filter.1 hp').2.symm)
  have h3 : #{p : P × L | p.2 ∈ Bad (flip I) (flip J) p.1} ≤ (n ^ 2 + n + 1) * (R + R * R) := by
    rw [← hI.cP, ← card_univ]
    refine card_le_mul _ univ (fun p m => p.1 = m) _ (fun p _ => ⟨p.1, mem_univ _, rfl⟩) ?_
    intro x _
    refine le_trans (card_le_card_of_injOn Prod.snd (t := Bad (flip I) (flip J) x) ?_ ?_)
      (card_Bad hI.dual hJ.dual (fun m => ?_) (fun x => ?_) x)
    · intro p hp
      obtain ⟨h1, h2⟩ := mem_filter.1 hp
      have h1 := (mem_filter.1 h1).2
      rw [h2] at h1; exact h1
    · rintro ⟨a, b⟩ hp ⟨a', b'⟩ hp' e
      exact Prod.ext ((mem_filter.1 hp).2.trans (mem_filter.1 hp').2.symm) e
    · exact (card_OO_swap hI hJ m).symm.le.trans (hO m)
    · exact (card_GG_swap hI hJ x).symm.le.trans (hG x)
  have := (card_le_card h1).trans (card_union_le _ _)
  omega

end

end DesarguesGap

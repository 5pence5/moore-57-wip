import Mathlib

/-!
# From many complementary subgroups to a field

`Q` is a finite abelian group with subgroups `H D`, `D ∈ S`, any two of which meet only in `0`.
Endomorphisms need not respect all of them, only nearly all.
-/

open Finset Classical

set_option linter.unusedSectionVars false

namespace DesarguesGap

noncomputable section

universe u

variable {W : Type*} {Q : Type u} [AddCommGroup Q] [Fintype Q]

/-- a subset with more than half the elements of a finite subgroup, mapped into a subgroup, pulls
the whole subgroup along -/
lemma half_sub (G G' : AddSubgroup Q) (l : AddMonoid.End Q) (T : Finset Q)
    (hT : ∀ g ∈ T, g ∈ G ∧ l g ∈ G') (hc : Nat.card G < 2 * #T) : ∀ g ∈ G, l g ∈ G' := by
  intro g hg
  have h1 : #((T : Finset Q) ∪ T.image (fun t => g - t)) ≤ Nat.card G := by
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
    refine card_le_card fun x hx => mem_filter.2 ⟨mem_univ _, ?_⟩
    rcases mem_union.1 hx with h | h
    · exact (hT x h).1
    · obtain ⟨t, ht, rfl⟩ := mem_image.1 h
      exact sub_mem hg (hT t ht).1
  have h2 : ¬ Disjoint T (T.image (fun t => g - t)) := by
    intro hd
    rw [card_union_of_disjoint hd, card_image_of_injective _ sub_right_injective] at h1
    omega
  obtain ⟨x, h3, h4⟩ := not_disjoint_iff.1 h2
  obtain ⟨t, ht, e⟩ := mem_image.1 h4
  have : g = x + t := by rw [← e]; abel
  rw [this, map_add]
  exact add_mem (hT x h3).2 (hT t ht).2

/-- subgroups meeting in `0` -/
def Spr (S : Finset W) (H : W → AddSubgroup Q) : Prop :=
  ∀ D ∈ S, ∀ D' ∈ S, D ≠ D' → ∀ g, g ∈ H D → g ∈ H D' → g = 0

lemma card_mul_dvd {G G' : AddSubgroup Q} (h : ∀ g, g ∈ G → g ∈ G' → g = 0) :
    Nat.card G * Nat.card G' ∣ Nat.card Q := by
  have : Disjoint G G' := by
    rw [disjoint_iff_inf_le]; intro g hg; exact AddSubgroup.mem_bot.2 (h g hg.1 hg.2)
  have h1 : Nat.card (G × G') = Nat.card G * Nat.card G' := Nat.card_prod _ _
  let f : G × G' →+ Q := (G.subtype).coprod (G'.subtype)
  have hf : Function.Injective f := by
    rw [injective_iff_map_eq_zero]
    rintro ⟨a, b⟩ e
    have e : (a : Q) + b = 0 := e
    have h2 : (a : Q) = -b := eq_neg_of_add_eq_zero_left e
    have h3 : (a : Q) = 0 := h _ a.2 (h2 ▸ neg_mem b.2)
    have h4 : (b : Q) = 0 := by rw [h3, zero_add] at e; exact e
    exact Prod.ext (Subtype.ext h3) (Subtype.ext h4)
  rw [← h1]
  exact AddSubgroup.card_dvd_of_injective f hf

/-- three or more subgroups that are large enough all have the same size -/
theorem sizes {S : Finset W} {H : W → AddSubgroup Q} (hS : Spr S H) (h3 : 3 ≤ #S) {a : ℕ}
    (ha : ∀ D ∈ S, a ≤ Nat.card (H D)) (hQ : Nat.card Q < 2 * (a * a)) :
    ∃ s, Nat.card Q = s * s ∧ ∀ D ∈ S, Nat.card (H D) = s := by
  have key : ∀ D ∈ S, ∀ D' ∈ S, D ≠ D' → Nat.card (H D) * Nat.card (H D') = Nat.card Q := by
    intro D hD D' hD' hne
    obtain ⟨k, hk⟩ := card_mul_dvd (hS D hD D' hD' hne)
    have h1 := Nat.mul_le_mul (ha D hD) (ha D' hD')
    have h2 : 0 < Nat.card Q := Nat.card_pos
    have h4 : k < 2 := by
      by_contra hh
      push Not at hh
      have := Nat.mul_le_mul h1 hh
      rw [← hk] at this; omega
    have : k ≠ 0 := by rintro rfl; omega
    obtain rfl : k = 1 := by omega
    rw [hk, mul_one]
  obtain ⟨A, hA, B, hB, C, hC, h1, h2, h3⟩ := two_lt_card.1 (show 2 < #S by omega)
  have pos : ∀ D, 0 < Nat.card (H D) := fun D => Nat.card_pos
  have same : ∀ D ∈ S, Nat.card (H D) = Nat.card (H A) := by
    intro D hD
    by_cases hDA : D = A
    · rw [hDA]
    obtain ⟨E, hE, e1, e2⟩ : ∃ E ∈ S, E ≠ A ∧ E ≠ D := by
      by_cases h : B = D
      · exact ⟨C, hC, h2.symm, fun h' => h3 (h.trans h'.symm)⟩
      · exact ⟨B, hB, h1.symm, h⟩
    exact Nat.eq_of_mul_eq_mul_right (pos E) ((key D hD E hE e2.symm).trans (key A hA E hE e1.symm).symm)
  refine ⟨Nat.card (H A), ?_, same⟩
  rw [← key A hA B hB h1, same B hB]

/-- the subgroups not respected by `l` -/
def br (S : Finset W) (H : W → AddSubgroup Q) (l : AddMonoid.End Q) : Finset W :=
  {D ∈ S | ¬ ∀ g ∈ H D, l g ∈ H D}

variable {S : Finset W} {H : W → AddSubgroup Q} {s : ℕ}

lemma br_add (l l' : AddMonoid.End Q) : #(br S H (l + l')) ≤ #(br S H l) + #(br S H l') := by
  refine (card_le_card fun D hD => ?_).trans (card_union_le _ _)
  obtain ⟨h1, h2⟩ := mem_filter.1 hD
  by_contra h
  simp only [br, mem_union, mem_filter, h1, true_and, not_or, not_not] at h
  exact h2 fun g hg => add_mem (h.1 g hg) (h.2 g hg)

lemma br_neg (l : AddMonoid.End Q) : #(br S H (-l)) ≤ #(br S H l) := by
  refine card_le_card fun D hD => ?_
  obtain ⟨h1, h2⟩ := mem_filter.1 hD
  refine mem_filter.2 ⟨h1, fun h => h2 fun g hg => ?_⟩
  exact neg_mem (h g hg)

lemma br_mul (l l' : AddMonoid.End Q) : #(br S H (l * l')) ≤ #(br S H l) + #(br S H l') := by
  refine (card_le_card fun D hD => ?_).trans (card_union_le _ _)
  obtain ⟨h1, h2⟩ := mem_filter.1 hD
  by_contra h
  simp only [br, mem_union, mem_filter, h1, true_and, not_or, not_not] at h
  exact h2 fun g hg => h.1 _ (h.2 g hg)

/-- two different subgroups together give everything -/
lemma exists_split (hS : Spr S H) (hs : ∀ D ∈ S, Nat.card (H D) = s) (hQ : Nat.card Q = s * s)
    {D D' : W} (hD : D ∈ S) (hD' : D' ∈ S) (hne : D ≠ D') (z : Q) :
    ∃ a ∈ H D, ∃ b ∈ H D', a + b = z := by
  let f : H D × H D' → Q := fun p => p.1 + p.2
  have hf : Function.Injective f := by
    rintro ⟨a, b⟩ ⟨a', b'⟩ e
    have e : (a : Q) + b = a' + b' := e
    have h1 : (a : Q) - a' = b' - b := by
      rw [sub_eq_sub_iff_add_eq_add, e]; abel
    have h2 := hS D hD D' hD' hne _ (sub_mem a.2 a'.2) (h1 ▸ sub_mem b'.2 b.2)
    have h3 : (a : Q) = a' := sub_eq_zero.1 h2
    have h4 : (b : Q) = b' := by rw [h3] at e; exact add_left_cancel e
    exact Prod.ext (Subtype.ext h3) (Subtype.ext h4)
  have hb : Function.Bijective f := by
    rw [Nat.bijective_iff_injective_and_card]
    exact ⟨hf, by rw [Nat.card_prod, hs D hD, hs D' hD', hQ]⟩
  obtain ⟨⟨a, b⟩, e⟩ := hb.2 z
  exact ⟨a, a.2, b, b.2, e⟩

/-- an endomorphism respecting well over half of the subgroups is zero or injective -/
lemma zero_of_kills (hS : Spr S H) (hs : ∀ D ∈ S, Nat.card (H D) = s) (hQ : Nat.card Q = s * s)
    (l : AddMonoid.End Q) (hl : s + 6 < 2 * (#S - #(br S H l))) {z : Q} (hz : z ≠ 0) (h0 : l z = 0) :
    l = 0 := by
  set T := S \ br S H l with hT
  have cT : #T = #S - #(br S H l) := by
    rw [hT, card_sdiff_of_subset (show br S H l ⊆ S from filter_subset _ _)]
  have mT : ∀ {D}, D ∈ T → D ∈ S ∧ ∀ g ∈ H D, l g ∈ H D := by
    intro D hD
    obtain ⟨h1, h2⟩ := mem_sdiff.1 hD
    refine ⟨h1, ?_⟩
    by_contra h
    exact h2 (mem_filter.2 ⟨h1, h⟩)
  have c1 : #{D ∈ T | z ∈ H D} ≤ 1 := by
    rw [card_le_one]
    intro D hD D' hD'
    by_contra hne
    exact hz (hS D (mT (mem_filter.1 hD).1).1 D' (mT (mem_filter.1 hD').1).1 hne z (mem_filter.1 hD).2
      (mem_filter.1 hD').2)
  set T' := {D ∈ T | z ∉ H D} with hT'
  have cT' : #T ≤ #T' + 1 := by
    have := card_filter_add_card_filter_not (s := T) (fun D => z ∈ H D)
    change _ + #T' = _ at this
    omega
  have kill : ∀ D ∈ T', ∀ g ∈ H D, l g = 0 := by
    intro D hD
    obtain ⟨hDT, hzD⟩ := mem_filter.1 hD
    have hex : ∀ D' ∈ T'.erase D, ∃ a, a ∈ H D ∧ z - a ∈ H D' ∧ l a = 0 := by
      intro D' hD'
      obtain ⟨hne, hD'⟩ := mem_erase.1 hD'
      obtain ⟨hDT', hzD'⟩ := mem_filter.1 hD'
      obtain ⟨a, ha, b, hb, e⟩ := exists_split hS hs hQ (mT hDT).1 (mT hDT').1 hne.symm z
      have e' : z - a = b := by rw [← e]; abel
      refine ⟨a, ha, e' ▸ hb, ?_⟩
      rw [← e, map_add] at h0
      have h1 : l a = -l b := eq_neg_of_add_eq_zero_left h0
      exact hS D (mT hDT).1 D' (mT hDT').1 hne.symm _ ((mT hDT).2 a ha) (h1 ▸ neg_mem ((mT hDT').2 b hb))
    choose! f hf using hex
    have hinj : Set.InjOn f (T'.erase D : Finset W) := by
      intro D₁ h1 D₂ h2 e
      by_contra hne
      have a1 := (hf D₁ h1).2.1
      have a2 := (hf D₂ h2).2.1
      rw [← e] at a2
      have a3 := hS D₁ (mT (mem_filter.1 (mem_erase.1 h1).2).1).1 D₂ (mT (mem_filter.1 (mem_erase.1 h2).2).1).1
        hne _ a1 a2
      exact hzD ((sub_eq_zero.1 a3) ▸ (hf D₁ h1).1)
    have h2 := half_sub (H D) ⊥ l ((T'.erase D).image f) (by
      intro g hg
      obtain ⟨D', hD', rfl⟩ := mem_image.1 hg
      exact ⟨(hf D' hD').1, AddSubgroup.mem_bot.2 (hf D' hD').2.2⟩) (by
      rw [card_image_of_injOn hinj, card_erase_of_mem hD, hs D (mT hDT).1]; omega)
    intro g hg
    exact AddSubgroup.mem_bot.1 (h2 g hg)
  obtain ⟨D, hD, D', hD', hne⟩ := one_lt_card.1 (show 1 < #T' by omega)
  ext g
  obtain ⟨a, ha, b, hb, e⟩ := exists_split hS hs hQ (mT (mem_filter.1 hD).1).1 (mT (mem_filter.1 hD').1).1 hne g
  rw [← e, map_add, kill D hD a ha, kill D' hD' b hb]; simp

/-- **The field.** Enough endomorphisms that respect nearly all subgroups, and one fixed subgroup,
generate a field of `s` elements acting on `Q`. -/
theorem exists_field (hS : Spr S H) (hs : ∀ D ∈ S, Nat.card (H D) = s) (hQ : Nat.card Q = s * s)
    (hsS : 9 * s ≤ 10 * #S) (h100 : 100 ≤ s) {D₀ : W} (hD₀ : D₀ ∈ S) {h₀ : Q} (hh : h₀ ∈ H D₀)
    (h00 : h₀ ≠ 0) (E : Finset (AddMonoid.End Q)) (hE : ∀ l ∈ E, 50 * #(br S H l) ≤ #S)
    (hE' : ∀ l ∈ E, ∀ g ∈ H D₀, l g ∈ H D₀) (hc : s < 2 * #(E.image fun l => l h₀)) :
    ∃ (K : Type u) (_ : Field K) (_ : Fintype K) (_ : Module K Q), Fintype.card K = s ∧
      ∀ l ∈ E, ∃ k : K, ∀ g, l g = k • g := by
  -- elements with the right value at `h₀` are differences of elements of `E`
  have dif : ∀ g ∈ H D₀, ∃ l ∈ E, ∃ l' ∈ E, l h₀ - l' h₀ = g := by
    intro g hg
    have h1 : #((E.image fun l => l h₀) ∪ (E.image fun l => l h₀).image (fun t => g + t)) ≤ s := by
      rw [← hs D₀ hD₀, Nat.card_eq_fintype_card, Fintype.card_subtype]
      refine card_le_card fun x hx => mem_filter.2 ⟨mem_univ _, ?_⟩
      rcases mem_union.1 hx with h | h
      · obtain ⟨l, hl, rfl⟩ := mem_image.1 h; exact hE' l hl _ hh
      · obtain ⟨t, ht, rfl⟩ := mem_image.1 h
        obtain ⟨l, hl, rfl⟩ := mem_image.1 ht; exact add_mem hg (hE' l hl _ hh)
    have h2 : ¬ Disjoint (E.image fun l => l h₀) ((E.image fun l => l h₀).image (fun t => g + t)) := by
      intro hd
      rw [card_union_of_disjoint hd, card_image_of_injective _ (add_right_injective g)] at h1
      omega
    obtain ⟨x, h3, h4⟩ := not_disjoint_iff.1 h2
    obtain ⟨t, ht, e⟩ := mem_image.1 h4
    obtain ⟨l, hl, rfl⟩ := mem_image.1 h3
    obtain ⟨l', hl', rfl⟩ := mem_image.1 ht
    exact ⟨l, hl, l', hl', by rw [← e]; abel⟩
  have dbr : ∀ l ∈ E, ∀ l' ∈ E, 25 * #(br S H (l - l')) ≤ #S := by
    intro l hl l' hl'
    have h1 := br_add (S := S) (H := H) l (-l')
    have h2 := br_neg (S := S) (H := H) l'
    have h3 := hE l hl
    have h4 := hE l' hl'
    rw [← sub_eq_add_neg] at h1
    omega
  have small : ∀ l : AddMonoid.End Q, 5 * #(br S H l) ≤ #S → l h₀ ∈ H D₀ →
      ∃ m ∈ E, ∃ m' ∈ E, l = m - m' := by
    intro l h1 h2
    obtain ⟨m, hm, m', hm', e⟩ := dif _ h2
    refine ⟨m, hm, m', hm', ?_⟩
    have h3 := br_add (S := S) (H := H) l (-(m - m'))
    have h4 := br_neg (S := S) (H := H) (m - m')
    have h5 := dbr m hm m' hm'
    have h6 := zero_of_kills hS hs hQ (l + -(m - m')) (by omega) h00 (by
      change l h₀ + -(m h₀ - m' h₀) = 0
      rw [e]; abel)
    rw [← sub_eq_add_neg] at h6
    exact sub_eq_zero.1 h6
  let R : Subring (AddMonoid.End Q) :=
    { carrier := {l | 5 * #(br S H l) ≤ #S ∧ ∀ g ∈ H D₀, l g ∈ H D₀}
      mul_mem' := by
        rintro l l' ⟨h1, h2⟩ ⟨h3, h4⟩
        refine ⟨?_, fun g hg => h2 _ (h4 g hg)⟩
        obtain ⟨m, hm, m', hm', rfl⟩ := small l h1 (h2 _ hh)
        obtain ⟨k, hk, k', hk', rfl⟩ := small l' h3 (h4 _ hh)
        have := br_mul (S := S) (H := H) (m - m') (k - k')
        have := dbr m hm m' hm'
        have := dbr k hk k' hk'
        omega
      add_mem' := by
        rintro l l' ⟨h1, h2⟩ ⟨h3, h4⟩
        refine ⟨?_, fun g hg => add_mem (h2 _ hg) (h4 g hg)⟩
        obtain ⟨m, hm, m', hm', rfl⟩ := small l h1 (h2 _ hh)
        obtain ⟨k, hk, k', hk', rfl⟩ := small l' h3 (h4 _ hh)
        have := br_add (S := S) (H := H) (m - m') (k - k')
        have := dbr m hm m' hm'
        have := dbr k hk k' hk'
        omega
      one_mem' := by
        refine ⟨?_, fun g hg => hg⟩
        have : br S H (1 : AddMonoid.End Q) = ∅ := filter_eq_empty_iff.2 fun D _ h => h fun g hg => hg
        rw [this]; simp
      zero_mem' := by
        refine ⟨?_, fun g hg => zero_mem _⟩
        have : br S H (0 : AddMonoid.End Q) = ∅ := filter_eq_empty_iff.2 fun D _ h => h fun g hg => zero_mem _
        rw [this]; simp
      neg_mem' := by
        rintro l ⟨h1, h2⟩
        exact ⟨by have := br_neg (S := S) (H := H) l; omega, fun g hg => neg_mem (h2 g hg)⟩ }
  have inj : ∀ l ∈ R, ∀ z, z ≠ 0 → l z = 0 → l = 0 := by
    intro l hl z hz h0
    have := hl.1
    exact zero_of_kills hS hs hQ l (by omega) hz h0
  have : Finite (AddMonoid.End Q) := Finite.of_injective (fun l : AddMonoid.End Q => (l : Q → Q))
    DFunLike.coe_injective
  have : Finite R := inferInstance
  have : Nontrivial R := ⟨0, 1, fun h => h00 (by
    have := congrArg (fun l : R => (l : AddMonoid.End Q) h₀) h
    exact this.symm)⟩
  have : NoZeroDivisors R := ⟨by
    intro l l' h
    by_cases h' : l' = 0
    · exact Or.inr h'
    left
    have h1 : (l' : AddMonoid.End Q) h₀ ≠ 0 := fun h2 => h' (Subtype.ext (inj _ l'.2 _ h00 h2))
    exact Subtype.ext (inj _ l.2 _ h1 (congrArg (fun l : R => (l : AddMonoid.End Q) h₀) h))⟩
  have : IsDomain R := NoZeroDivisors.to_isDomain R
  let _ : Fintype R := Fintype.ofFinite R
  let _ : DivisionRing R := Fintype.divisionRingOfIsDomain R
  let fK : Field R := littleWedderburn R
  have hcard : Fintype.card R = s := by
    rw [← hs D₀ hD₀, ← Nat.card_eq_fintype_card]
    refine Nat.card_congr (Equiv.ofBijective (fun l : R => (⟨(l : AddMonoid.End Q) h₀, l.2.2 _ hh⟩ : H D₀))
      ⟨?_, ?_⟩)
    · intro l l' h
      have h1 : ((l : AddMonoid.End Q) - l') h₀ = 0 := sub_eq_zero.2 (congrArg Subtype.val h)
      exact Subtype.ext (sub_eq_zero.1 (inj _ (sub_mem l.2 l'.2) _ h00 h1))
    · rintro ⟨g, hg⟩
      obtain ⟨l, hl, l', hl', e⟩ := dif g hg
      exact ⟨⟨l - l', by have := dbr l hl l' hl'; omega,
        fun g hg => sub_mem (hE' l hl g hg) (hE' l' hl' g hg)⟩, Subtype.ext e⟩
  let mK : @Module R Q (fK.toDivisionRing.toRing.toSemiring) _ :=
    { smul := fun l g => (l : AddMonoid.End Q) g
      one_smul := fun _ => rfl
      mul_smul := fun _ _ _ => rfl
      smul_zero := fun l => map_zero (l : AddMonoid.End Q)
      smul_add := fun l => map_add (l : AddMonoid.End Q)
      add_smul := fun _ _ _ => rfl
      zero_smul := fun g => show ((0 : R) : AddMonoid.End Q) g = 0 from rfl }
  exact ⟨R, fK, inferInstance, mK, hcard, fun l hl =>
    ⟨⟨l, by have := hE l hl; omega, hE' l hl⟩, fun g => rfl⟩⟩

end

end DesarguesGap

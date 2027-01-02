import Sub
import FieldK
import Hom99

/-!
# Scalings become endomorphisms

`σ a` moves the points along the lines through `O`. Almost all of these maps respect almost all sums,
so they come from endomorphisms of the group.
-/

open Finset Classical

set_option linter.unusedSectionVars false

namespace DesarguesGap

noncomputable section

universe u

/-- a map that is nearly additive agrees with an endomorphism, with an error that is linear -/
lemma hom_lin {G : Type u} [AddCommGroup G] [Fintype G] (F : G → G)
    (h : 100 * #{p : G × G | F (p.1 + p.2) ≠ F p.1 + F p.2} ≤ Fintype.card G ^ 2) :
    ∃ l : AddMonoid.End G, Fintype.card G * #{b | l b ≠ F b} ≤
      2 * #{p : G × G | F (p.1 + p.2) ≠ F p.1 + F p.2} := by
  obtain ⟨l, hl⟩ := NearProjective.hom99 F (by convert h)
  refine ⟨l, ?_⟩
  have hl : 10 * #{b | l b ≠ F b} ≤ Fintype.card G := by convert hl
  set E : Finset G := {b | l b ≠ F b}
  have h1 : ∀ b ∈ E, Fintype.card G ≤ 2 * #{h | F (b + h) ≠ F b + F h} := by
    intro b hb
    have h2 : (univ : Finset G) ⊆ ({h | F (b + h) ≠ F b + F h} : Finset G) ∪ (E ∪ E.image (fun x => x - b)) := by
      intro h _
      by_contra hh
      simp only [mem_union, mem_filter, mem_univ, true_and, not_or, not_not, mem_image, not_exists, not_and] at hh
      obtain ⟨h3, h4, h5⟩ := hh
      have h4 : l h = F h := by by_contra hh; exact h4 (mem_filter.2 ⟨mem_univ _, hh⟩)
      have h5 : l (b + h) = F (b + h) := by
        by_contra hh; exact h5 (b + h) (mem_filter.2 ⟨mem_univ _, hh⟩) (by abel)
      rw [map_add, h3, h4] at h5
      exact (mem_filter.1 hb).2 (add_right_cancel h5)
    have h3 := card_le_card h2
    have h4 := card_union_le ({h | F (b + h) ≠ F b + F h} : Finset G) (E ∪ E.image (fun x => x - b))
    have h5 := card_union_le E (E.image (fun x => x - b))
    have h6 : #(E.image (fun x => x - b)) ≤ #E := card_image_le
    rw [card_univ] at h3
    omega
  have h2 := sum_le_sum h1
  rw [sum_const, smul_eq_mul, ← mul_sum, ← card_sigma, mul_comm] at h2
  refine h2.trans (Nat.mul_le_mul_left _ (card_le_card_of_injOn (fun t => (t.1, t.2)) ?_ ?_))
  · rintro ⟨b, c⟩ ht
    exact mem_coe.2 (mem_filter.2 ⟨mem_univ _, (mem_filter.1 (mem_sigma.1 (mem_coe.1 ht)).2).2⟩)
  · rintro ⟨b, c⟩ _ ⟨b', c'⟩ _ e
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj e; rfl

variable {A W ι : Type*} {Q : Type u} [Fintype A] [Fintype W] [Fintype ι] [AddCommGroup Q] [Fintype Q]

/-- `σ a` respects the sum `x + y` -/
def Ad (St : W → A → A → Prop) (O : A) (ad : A → A → A) (σ : ι → A → A) (DA : W) (a : ι) (p : A × A) : Prop :=
  ¬ St DA O p.1 ∧ ¬ St DA O p.2 ∧ ¬ St DA O (ad p.1 p.2) ∧ ad (σ a p.1) (σ a p.2) = σ a (ad p.1 p.2)

/-- scalings that respect most sums -/
structure Scaling (St : W → A → A → Prop) (O : A) (ad : A → A → A) (σ : ι → A → A) (DA : W)
    (n w : ℕ) : Prop where
  cι : Fintype.card ι + 1 = n
  cW : Fintype.card W = n + 1
  cov : ∀ X, ∃ D, St D O X
  line : ∀ {a D X}, ¬ St DA O X → St D O X → St D O (σ a X)
  inj1 : ∀ {a X Y}, ¬ St DA O X → ¬ St DA O Y → σ a X = σ a Y → X = Y
  inj2 : ∀ {a b X}, ¬ St DA O X → σ a X = σ b X → a = b
  neO : ∀ {a X}, ¬ St DA O X → σ a X ≠ O
  fail : ∑ a, #{p | ¬ Ad St O ad σ DA a p} ≤ w * n ^ 3

variable {St : W → A → A → Prop} {O : A} {ad : A → A → A} {φ : A → Q} {U : Finset A}
  {Bad : Finset (A × A)} {n w : ℕ} {σ : ι → A → A} {DA : W}

/-- the scaling carried over to the group -/
def Fs (φ : A → Q) (U : Finset A) (σ : ι → A → A) (a : ι) (g : Q) : Q :=
  if h : ∃ x ∈ U, φ x = g then φ (σ a h.choose) else 0

variable (H : Affine St O ad φ U Bad n) (T : Scaling St O ad σ DA n w)

include H in
lemma Fs_eq (a : ι) {x : A} (hx : x ∈ U) : Fs φ U σ a (φ x) = φ (σ a x) := by
  have hex : ∃ y ∈ U, φ y = φ x := ⟨x, hx, rfl⟩
  have : Fs φ U σ a (φ x) = φ (σ a hex.choose) := dite_eq_left hex
  rw [this, H.inj hex.choose_spec.1 hx hex.choose_spec.2]

include H in
lemma mem_Bad_of {c : A} (h : c ∉ U) (Y : A) : (c, Y) ∈ Bad := by
  by_contra hh; exact h (H.ok c Y hh).1

include H T in
lemma card_BadS (hB : ∑ D, #{p ∈ Bad | St D O p.1} ≤ w * n ^ 2) : #Bad ≤ w * n ^ 2 := by
  refine le_trans ?_ hB
  rw [← card_sigma]
  choose d hd using T.cov
  refine card_le_card_of_injOn (fun p => ⟨d p.1, p⟩) (fun p hp => ?_) ?_
  · exact mem_coe.2 (mem_sigma.2 ⟨mem_univ _, mem_filter.2 ⟨hp, hd _⟩⟩)
  · intro p _ q _ e
    simpa using (Sigma.mk.inj e).2

include H in
lemma card_Uc (hn : 0 < n) (hB : #Bad ≤ w * n ^ 2) : #Uᶜ ≤ w := by
  have h1 : #(Uᶜ ×ˢ (univ : Finset A)) ≤ #Bad := card_le_card fun p hp =>
    mem_Bad_of H (mem_compl.1 (mem_product.1 hp).1) p.2
  rw [card_product, card_univ, H.card] at h1
  exact Nat.le_of_mul_le_mul_right (h1.trans hB) (by positivity)

include H T in
/-- bad pairs of one scaling -/
lemma card_bp (hn : 0 < n) (hB : #Bad ≤ w * n ^ 2) (hQ : Fintype.card Q ≤ n ^ 2 + w) (a : ι) :
    #{p : Q × Q | Fs φ U σ a (p.1 + p.2) ≠ Fs φ U σ a p.1 + Fs φ U σ a p.2} ≤
      4 * (w * Fintype.card Q) + 2 * (w * n ^ 2) + #{p | ¬ Ad St O ad σ DA a p} := by
  have hU := card_Uc H hn hB
  set V : Finset Q := (U.image φ)ᶜ with hV
  have cV : #V ≤ 2 * w := by
    have h1 : #(U.image φ) = #U := card_image_of_injOn H.inj
    have h3 := card_add_card_compl U
    rw [H.card] at h3
    rw [hV, card_compl, h1]
    omega
  set f : A × A → Q × Q := fun p => (φ p.1, φ p.2)
  have cover : ({p : Q × Q | Fs φ U σ a (p.1 + p.2) ≠ Fs φ U σ a p.1 + Fs φ U σ a p.2} : Finset _) ⊆
      ((V ×ˢ univ) ∪ (univ ×ˢ V)) ∪ (((Bad.image f) ∪
        ({p : A × A | (¬ St DA O p.1 ∧ ¬ St DA O p.2) ∧ (σ a p.1, σ a p.2) ∈ Bad} : Finset _).image f) ∪
          ({p | ¬ Ad St O ad σ DA a p} : Finset (A × A)).image f) := by
    rintro ⟨g, h⟩ hp
    by_contra hh
    simp only [mem_union, not_or, mem_product, mem_univ, and_true, true_and] at hh
    obtain ⟨⟨h1, h2⟩, ⟨h3, h4⟩, h5⟩ := hh
    have h1 := not_not.1 (fun h => h1 (mem_compl.2 h))
    have h2 := not_not.1 (fun h => h2 (mem_compl.2 h))
    obtain ⟨x, hx, rfl⟩ := mem_image.1 h1
    obtain ⟨y, hy, rfl⟩ := mem_image.1 h2
    have h3 : (x, y) ∉ Bad := fun h => h3 (mem_image.2 ⟨(x, y), h, rfl⟩)
    have h5 : Ad St O ad σ DA a (x, y) := by
      by_contra h; exact h5 (mem_image.2 ⟨(x, y), mem_filter.2 ⟨mem_univ _, h⟩, rfl⟩)
    have h4 : (σ a x, σ a y) ∉ Bad := fun h =>
      h4 (mem_image.2 ⟨(x, y), mem_filter.2 ⟨mem_univ _, ⟨h5.1, h5.2.1⟩, h⟩, rfl⟩)
    obtain ⟨-, -, a3, a4⟩ := H.ok _ _ h3
    obtain ⟨-, -, b3, b4⟩ := H.ok _ _ h4
    refine (mem_filter.1 hp).2 ?_
    change Fs φ U σ a (φ x + φ y) = Fs φ U σ a (φ x) + Fs φ U σ a (φ y)
    rw [← a4, Fs_eq H a a3, Fs_eq H a hx, Fs_eq H a hy, ← b4, h5.2.2.2]
  have c1 : #({p : A × A | (¬ St DA O p.1 ∧ ¬ St DA O p.2) ∧ (σ a p.1, σ a p.2) ∈ Bad} : Finset _) ≤ #Bad := by
    refine card_le_card_of_injOn (fun p => (σ a p.1, σ a p.2)) (fun p hp => (mem_filter.1 hp).2.2) ?_
    intro p hp q hq e
    obtain ⟨e1, e2⟩ := Prod.mk.inj e
    have hp := (mem_filter.1 hp).2.1
    have hq := (mem_filter.1 hq).2.1
    exact Prod.ext (T.inj1 hp.1 hq.1 e1) (T.inj1 hp.2 hq.2 e2)
  have c2 : #(V ×ˢ (univ : Finset Q)) ≤ 2 * (w * Fintype.card Q) := by
    rw [card_product, card_univ, ← mul_assoc]; exact Nat.mul_le_mul_right _ cV
  have c3 : #((univ : Finset Q) ×ˢ V) ≤ 2 * (w * Fintype.card Q) := by
    rw [card_product, card_univ, mul_comm, ← mul_assoc]; exact Nat.mul_le_mul_right _ cV
  refine (card_le_card cover).trans ((card_union_le _ _).trans ?_)
  have d1 := card_union_le (V ×ˢ (univ : Finset Q)) ((univ : Finset Q) ×ˢ V)
  refine (Nat.add_le_add (d1.trans (Nat.add_le_add c2 c3)) ((card_union_le _ _).trans (Nat.add_le_add
    ((card_union_le _ _).trans (Nat.add_le_add card_image_le (card_image_le.trans c1))) card_image_le))).trans ?_
  omega

end

end DesarguesGap

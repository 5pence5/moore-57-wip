import Mathlib

/-!
# Nearly perfect difference sets

`D` is a set of `n + 1` elements of a finite abelian group.  `rep D g` counts the ways to write
`g = a - b` with `a, b` in `D`; `D` is a perfect (planar) difference set when `rep D g = 1` for
every `g ≠ 0`.  `err D g = rep D g - 1` for `g ≠ 0`, and `defect D` is the sum of all `|err D g|`.
-/

open Finset

set_option linter.unusedSectionVars false

namespace PerfectGap

variable {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]

/-- Number of ways to write `g` as a difference of two elements of `D`. -/
def rep (D : Finset G) (g : G) : ℕ := #{p ∈ D ×ˢ D | p.1 - p.2 = g}

/-- How far `g` is from being represented exactly once (zero at `g = 0`). -/
def err (D : Finset G) (g : G) : ℤ := if g = 0 then 0 else (rep D g : ℤ) - 1

/-- Total amount by which the rule "every nonzero element once" fails. -/
def defect (D : Finset G) : ℕ := ∑ g, (err D g).natAbs

/-- Indicator. -/
def ind (D : Finset G) (g : G) : ℤ := if g ∈ D then 1 else 0

lemma ind_nonneg (D : Finset G) (g : G) : 0 ≤ ind D g := by unfold ind; split_ifs <;> simp
lemma ind_le (D : Finset G) (g : G) : ind D g ≤ 1 := by unfold ind; split_ifs <;> simp

lemma sum_ind (D : Finset G) : ∑ g, ind D g = #D := by simp [ind]

lemma sum_ind_mul (D : Finset G) (f : G → ℤ) : ∑ g, ind D g * f g = ∑ g ∈ D, f g := by
  simp [ind, ite_mul, Finset.sum_ite_mem]

lemma rep_zero (D : Finset G) : rep D 0 = #D := by
  unfold rep
  rw [← Finset.card_image_of_injective D (f := fun a => (a, a)) (fun a b h => by simpa using h)]
  congr 1
  ext ⟨a, b⟩
  simp only [mem_filter, mem_product, mem_image, Prod.mk.injEq, sub_eq_zero]
  constructor
  · rintro ⟨⟨h1, h2⟩, rfl⟩; exact ⟨a, h1, rfl, rfl⟩
  · rintro ⟨c, h, rfl, rfl⟩; exact ⟨⟨h, h⟩, rfl⟩

lemma rep_eq (D : Finset G) {n : ℕ} (hk : #D = n + 1) (g : G) :
    (rep D g : ℤ) = 1 + err D g + if g = 0 then (n : ℤ) else 0 := by
  unfold err
  split_ifs with h
  · subst h; rw [rep_zero, hk]; push_cast; ring
  · ring

lemma sum_rep (D : Finset G) (f : G → ℤ) :
    ∑ a ∈ D, ∑ b ∈ D, f (a - b) = ∑ g, (rep D g : ℤ) * f g := by
  rw [← Finset.sum_product', ← Finset.sum_fiberwise (D ×ˢ D) (fun p => p.1 - p.2)]
  refine Finset.sum_congr rfl fun g _ => ?_
  rw [Finset.sum_congr rfl (g := fun _ => f g)]
  · simp [rep]
  · intro p hp; rw [(mem_filter.mp hp).2]

/-- The basic identity: summing over differences is summing over the group, up to `err`. -/
lemma sum_diff (D : Finset G) {n : ℕ} (hk : #D = n + 1) (f : G → ℤ) :
    ∑ a ∈ D, ∑ b ∈ D, f (a - b) = n * f 0 + ∑ g, f g + ∑ g, err D g * f g := by
  rw [sum_rep]
  simp only [rep_eq D hk, add_mul, one_mul, Finset.sum_add_distrib, ite_mul, zero_mul,
    Finset.sum_ite_eq', mem_univ, ite_true]
  ring

/-- Unordered pairs: one set of pairs works for every symmetric function. -/
lemma exists_pairs (D : Finset G) : ∃ P : Finset (G × G), ∀ f : G → G → ℤ,
    (∀ a b, f a b = f b a) →
    ∑ a ∈ D, ∑ b ∈ D, f a b = ∑ a ∈ D, f a a + 2 * ∑ p ∈ P, f p.1 p.2 := by
  induction D using Finset.induction with
  | empty => exact ⟨∅, by simp⟩
  | insert x D hx ih =>
    obtain ⟨P, hP⟩ := ih
    classical
    refine ⟨(P.filter fun p => p.1 ≠ x) ∪ D.image (fun b => (x, b)), fun f hf => ?_⟩
    by_cases hall : ∀ p ∈ P, p.1 ≠ x
    · rw [Finset.filter_true_of_mem hall, Finset.sum_union, Finset.sum_image]
      · simp only [Finset.sum_insert hx, Finset.sum_add_distrib]
        rw [hP f hf, Finset.sum_congr rfl (fun a _ => hf a x)]
        ring
      · intro a _ b _ h; simpa using h
      · rw [Finset.disjoint_left]
        intro p hp hp'
        obtain ⟨b, _, rfl⟩ := mem_image.mp hp'
        exact hall _ hp rfl
    · exfalso
      push Not at hall
      obtain ⟨p, hp, hpx⟩ := hall
      -- pairs in `P` only involve elements of `D`: test with an indicator
      let f : G → G → ℤ := fun a b => if a = x ∨ b = x then 1 else 0
      have h := hP f (fun a b => by simp only [f, or_comm])
      have h1 : ∑ a ∈ D, ∑ b ∈ D, f a b = 0 :=
        Finset.sum_eq_zero fun a ha => Finset.sum_eq_zero fun b hb => by
          have : a ≠ x := fun h => hx (h ▸ ha)
          have : b ≠ x := fun h => hx (h ▸ hb)
          simp [f, *]
      have h2 : ∑ a ∈ D, f a a = 0 := Finset.sum_eq_zero fun a ha => by
          have : a ≠ x := fun h => hx (h ▸ ha)
          simp [f, *]
      have h3 : 1 ≤ ∑ p ∈ P, f p.1 p.2 := by
        have : f p.1 p.2 ≤ ∑ p ∈ P, f p.1 p.2 :=
          Finset.single_le_sum (f := fun p : G × G => f p.1 p.2)
            (fun q _ => by simp only [f]; split_ifs <;> simp) hp
        simpa [f, hpx] using this
      omega

/-! ### Simple bounds -/

lemma abs_sum (D : Finset G) : ∑ g, |err D g| = (defect D : ℤ) := by
  simp [defect]

lemma card_pos_le (D : Finset G) : #{g | 1 ≤ err D g} ≤ defect D := by
  unfold defect
  rw [Finset.card_eq_sum_ones]
  calc ∑ g with 1 ≤ err D g, 1 ≤ ∑ g with 1 ≤ err D g, (err D g).natAbs :=
        Finset.sum_le_sum fun g hg => by have := (mem_filter.mp hg).2; omega
    _ ≤ _ := Finset.sum_le_sum_of_subset (Finset.subset_univ _)

lemma one_le_err (D : Finset G) {p q : G × G} (hp : p.1 ∈ D ∧ p.2 ∈ D) (hq : q.1 ∈ D ∧ q.2 ∈ D)
    (hpq : p ≠ q) (h : p.1 - p.2 = q.1 - q.2) (h0 : p.1 ≠ p.2) : 1 ≤ err D (p.1 - p.2) := by
  have : 2 ≤ rep D (p.1 - p.2) := by
    rw [← Finset.card_pair hpq]
    apply Finset.card_le_card
    intro r hr
    simp only [mem_insert, mem_singleton] at hr
    rcases hr with rfl | rfl
    · simp [hp]
    · simp [hq, h]
  have h1 : p.1 - p.2 ≠ 0 := sub_ne_zero.mpr h0
  simp only [err, h1, ite_false]
  omega

/-- An element is a sum `x + y` in at most `defect + 2` ways. -/
lemma card_sum_le (D : Finset G) (h : G) : #{x ∈ D | h - x ∈ D} ≤ defect D + 2 := by
  rcases Finset.eq_empty_or_nonempty {x ∈ D | h - x ∈ D} with h0 | ⟨x0, hx0⟩
  · simp [h0]
  have hx0' := mem_filter.mp hx0
  have hsub : {x ∈ D | h - x ∈ D} ⊆
      insert x0 (insert (h - x0) ((({g | 1 ≤ err D g} : Finset G)).image (· + x0))) := by
    intro x hx
    have hx' := mem_filter.mp hx
    simp only [mem_insert, mem_image, mem_filter, mem_univ, true_and]
    by_cases h1 : x = x0
    · exact Or.inl h1
    by_cases h2 : x = h - x0
    · exact Or.inr (Or.inl h2)
    refine Or.inr (Or.inr ⟨x - x0, ?_, by abel⟩)
    exact one_le_err D (p := (x, x0)) (q := (h - x0, h - x)) ⟨hx'.1, hx0'.1⟩ ⟨hx0'.2, hx'.2⟩
      (fun e => h2 (congrArg Prod.fst e)) (by simp) h1
  calc _ ≤ _ := Finset.card_le_card hsub
    _ ≤ _ := (Finset.card_insert_le _ _).trans (Nat.add_le_add_right
        ((Finset.card_insert_le _ _).trans (Nat.add_le_add_right
          (Finset.card_image_le.trans (card_pos_le D)) 1)) 1)

/-- At most `defect + 1` elements of `D` have the same double. -/
lemma card_double_le (D : Finset G) (h : G) : #{x ∈ D | x + x = h} ≤ defect D + 1 := by
  rcases Finset.eq_empty_or_nonempty {x ∈ D | x + x = h} with h0 | ⟨x0, hx0⟩
  · simp [h0]
  have hx0' := mem_filter.mp hx0
  have hsub : {x ∈ D | x + x = h} ⊆
      insert x0 ((({g | 1 ≤ err D g} : Finset G)).image (· + x0)) := by
    intro x hx
    have hx' := mem_filter.mp hx
    simp only [mem_insert, mem_image, mem_filter, mem_univ, true_and]
    by_cases h1 : x = x0
    · exact Or.inl h1
    refine Or.inr ⟨x - x0, ?_, by abel⟩
    refine one_le_err D (p := (x, x0)) (q := (x0, x)) ⟨hx'.1, hx0'.1⟩ ⟨hx0'.1, hx'.1⟩
      (fun e => h1 (congrArg Prod.fst e)) ?_ h1
    have : x + x = x0 + x0 := hx'.2.trans hx0'.2.symm
    simp only
    rw [sub_eq_sub_iff_add_eq_add, this]
  calc _ ≤ _ := Finset.card_le_card hsub
    _ ≤ _ := (Finset.card_insert_le _ _).trans (Nat.add_le_add_right
          (Finset.card_image_le.trans (card_pos_le D)) 1)

/-- Order of the group. -/
lemma card_group (D : Finset G) {n : ℕ} (hk : #D = n + 1) :
    ((n : ℤ) + 1) ^ 2 = n + Fintype.card G + ∑ g, err D g := by
  have := sum_diff D hk (fun _ => 1)
  simp [hk] at this
  rw [← this]; ring

end PerfectGap

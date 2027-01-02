import LatinExample
/-! # Squares of prime order that attain the least number -/
open Finset Equiv
set_option linter.unusedSectionVars false
open scoped Classical
namespace NearGroup
section
variable {p : ℕ} (h5 : 5 ≤ p) (odd : ¬ 2 ∣ p)
include h5

theorem val_up [NeZero p] (x : ZMod p) : (x + 1).val = if x.val + 1 = p then 0 else x.val + 1 := by
  have : Fact (1 < p) := ⟨by omega⟩
  have := x.val_lt
  rw [ZMod.val_add, ZMod.val_one]
  split_ifs with h
  · rw [h, Nat.mod_self]
  · exact Nat.mod_eq_of_lt (by omega)

theorem val_dn [NeZero p] (x : ZMod p) : (x - 1).val = if x.val = 0 then p - 1 else x.val - 1 := by
  have h := val_up h5 (x - 1)
  rw [sub_add_cancel] at h
  have := (x - 1).val_lt
  have := x.val_lt
  split_ifs at h ⊢ <;> omega

/-- Exchange `0` and `1`. -/
def s1 (x : ZMod p) : ZMod p := if x.val = 0 then x + 1 else if x.val = 1 then x - 1 else x
/-- Exchange `1, 2`, then `3, 4`, and so on; fix `0`. -/
def s2 (x : ZMod p) : ZMod p := if x.val = 0 then x else if x.val % 2 = 1 then x + 1 else x - 1
/-- Exchange `2, 3`, then `4, 5`, and so on, and `p - 1, 0`; fix `1`. -/
def s3 (x : ZMod p) : ZMod p :=
  if x.val = 0 then x - 1 else if x.val = 1 then x else if x.val % 2 = 1 then x - 1 else x + 1

include odd in
theorem s1_inv [NeZero p] (x : ZMod p) : s1 (s1 x) = x := by
  have := x.val_lt
  have u := val_up h5 x
  have d := val_dn h5 x
  unfold s1
  split_ifs at * <;> first | rfl | omega | ring1

include odd in
theorem s2_inv [NeZero p] (x : ZMod p) : s2 (s2 x) = x := by
  have := x.val_lt
  have u := val_up h5 x
  have d := val_dn h5 x
  unfold s2
  split_ifs at * <;> first | rfl | omega | ring1

include odd in
theorem s3_inv [NeZero p] (x : ZMod p) : s3 (s3 x) = x := by
  have := x.val_lt
  have u := val_up h5 x
  have d := val_dn h5 x
  unfold s3
  split_ifs at * <;> first | rfl | omega | ring1
end

theorem exists_prime_square {p : ℕ} (h5 : 5 ≤ p) (hp : p.Prime) :
    ∃ S : Finset (Perm (ZMod p)), Sharp S ∧ 1 ∈ S ∧ S.card = p ∧
      (¬ ∀ u ∈ S, ∀ v ∈ S, Commute u v) ∧ np S ≤ 2 * (3 * p - 9) := by
  have : Fact p.Prime := ⟨hp⟩
  have odd : ¬ 2 ∣ p := fun h => by have := (Nat.prime_dvd_prime_iff_eq Nat.prime_two hp).1 h; omega
  have one : (1 : ZMod p) ≠ 0 := one_ne_zero
  have two : (2 : ZMod p) ≠ 0 := by
    simpa using small_mul h5 one 2 (by norm_num) (by norm_num)
  have three : (3 : ZMod p) ≠ 0 := by
    simpa using small_mul h5 one 3 (by norm_num) (by norm_num)
  let sh : ZMod p → Perm (ZMod p) := fun c => Equiv.addRight c
  have hsh : ∀ c x, sh c x = x + c := fun c x => rfl
  let e : Perm (ZMod p) := (Function.Involutive.toPerm s1 (s1_inv h5 odd)).trans (sh 2)
  let f : Perm (ZMod p) := (Function.Involutive.toPerm s2 (s2_inv h5 odd)).trans (sh 2)
  let g : Perm (ZMod p) := (Function.Involutive.toPerm s3 (s3_inv h5 odd)).trans (sh 2)
  have he : ∀ x, e x = s1 x + 2 := fun x => rfl
  have hf : ∀ x, f x = s2 x + 2 := fun x => rfl
  have hg : ∀ x, g x = s3 x + 2 := fun x => rfl
  have ef : ∀ x, e x ≠ f x := fun x h => by
    rw [he, hf] at h; unfold s1 s2 at h
    split_ifs at h <;> first | omega | exact one (by linear_combination h) | exact one (by linear_combination -h) | exact two (by linear_combination h) | exact two (by linear_combination -h)
  have eg : ∀ x, e x ≠ g x := fun x h => by
    rw [he, hg] at h; unfold s1 s3 at h
    split_ifs at h <;> first | omega | exact one (by linear_combination h) | exact one (by linear_combination -h) | exact two (by linear_combination h) | exact two (by linear_combination -h)
  have fg : ∀ x, f x ≠ g x := fun x h => by
    rw [hf, hg] at h; unfold s2 s3 at h
    split_ifs at h <;> first | omega | exact one (by linear_combination h) | exact one (by linear_combination -h) | exact two (by linear_combination h) | exact two (by linear_combination -h)
  let K : Finset (ZMod p) := univ \ {1, 2, 3}
  have n12 : (1 : ZMod p) ≠ 2 := fun h => one (by linear_combination -h)
  have n13 : (1 : ZMod p) ≠ 3 := fun h => two (by linear_combination -h)
  have n23 : (2 : ZMod p) ≠ 3 := fun h => one (by linear_combination -h)
  have cK : K.card = p - 3 := by
    rw [card_sdiff_of_subset (subset_univ _), card_univ, ZMod.card, card_eq_three.2
      ⟨1, 2, 3, n12, n13, n23, rfl⟩]
  have out : ∀ r : Perm (ZMod p), r = e ∨ r = f ∨ r = g → ∀ c ∈ K, ∀ x, r x ≠ sh c x := by
    intro r hr c hc x h
    have hc : c ≠ 1 ∧ c ≠ 2 ∧ c ≠ 3 := by simpa [K] using hc
    obtain ⟨c1, c2, c3⟩ := hc
    rw [hsh] at h
    rcases hr with rfl | rfl | rfl
    · rw [he] at h; unfold s1 at h
      split_ifs at h <;> first | exact c1 (by linear_combination -h) | exact c2 (by linear_combination -h) | exact c3 (by linear_combination -h)
    · rw [hf] at h; unfold s2 at h
      split_ifs at h <;> first | exact c1 (by linear_combination -h) | exact c2 (by linear_combination -h) | exact c3 (by linear_combination -h)
    · rw [hg] at h; unfold s3 at h
      split_ifs at h <;> first | exact c1 (by linear_combination -h) | exact c2 (by linear_combination -h) | exact c3 (by linear_combination -h)
  have shi : Function.Injective sh := fun a b h => by
    have := congrArg (fun q : Perm (ZMod p) => q 0) h
    simpa [hsh] using this
  let A := K.image sh
  let N := (K.erase 0).image sh
  let O : Finset (Perm (ZMod p)) := {e, f, g}
  have nef : e ≠ f := fun h => ef 0 (by rw [h])
  have neg : e ≠ g := fun h => eg 0 (by rw [h])
  have nfg : f ≠ g := fun h => fg 0 (by rw [h])
  have cO : O.card = 3 := card_eq_three.2 ⟨e, f, g, nef, neg, nfg, rfl⟩
  have mO : ∀ r ∈ O, r = e ∨ r = f ∨ r = g := fun r hr => by simpa [O] using hr
  have zK : (0 : ZMod p) ∈ K := by simp [K, one.symm, two.symm, three.symm]
  have cN : N.card = p - 4 := by
    rw [card_image_of_injective _ shi, card_erase_of_mem zK, cK]; omega
  have dis : Disjoint A O := by
    rw [disjoint_left]
    intro r hr hr'
    obtain ⟨c, hc, rfl⟩ := mem_image.1 hr
    exact out _ (mO _ hr') c hc 0 rfl
  refine ⟨A ∪ O, ?_, ?_, ?_, ?_, ?_⟩
  · intro u hu v hv x h
    rcases mem_union.1 hu with hu | hu <;> rcases mem_union.1 hv with hv | hv
    · obtain ⟨a, ha, rfl⟩ := mem_image.1 hu
      obtain ⟨b, hb, rfl⟩ := mem_image.1 hv
      rw [hsh, hsh] at h; rw [add_left_cancel h]
    · obtain ⟨a, ha, rfl⟩ := mem_image.1 hu
      exact absurd h.symm (out _ (mO _ hv) a ha x)
    · obtain ⟨a, ha, rfl⟩ := mem_image.1 hv
      exact absurd h (out _ (mO _ hu) a ha x)
    · rcases mO _ hu with rfl | rfl | rfl <;> rcases mO _ hv with rfl | rfl | rfl
      · rfl
      · exact absurd h (ef x)
      · exact absurd h (eg x)
      · exact absurd h.symm (ef x)
      · rfl
      · exact absurd h (fg x)
      · exact absurd h.symm (eg x)
      · exact absurd h.symm (fg x)
      · rfl
  · have : sh 0 = 1 := Perm.ext fun x => by rw [hsh, add_zero]; rfl
    rw [← this]
    exact mem_union_left _ (mem_image_of_mem _ zK)
  · rw [card_union_of_disjoint dis, card_image_of_injective _ shi, cK, cO]; omega
  · intro hall
    have v0 : ((0 : ZMod p)).val = 0 := ZMod.val_zero
    have v4 : ((4 : ℕ) : ZMod p).val = 4 := ZMod.val_natCast_of_lt (by omega)
    have k4 : ((4 : ℕ) : ZMod p) ∈ K := by
      have : ((4 : ℕ) : ZMod p) ≠ 1 ∧ ((4 : ℕ) : ZMod p) ≠ 2 ∧ ((4 : ℕ) : ZMod p) ≠ 3 := by
        push_cast
        exact ⟨fun h => three (by linear_combination h), fun h => two (by linear_combination h),
          fun h => one (by linear_combination h)⟩
      simpa [K] using this
    have := congrArg (fun q : Perm (ZMod p) => q 0) (hall e (mem_union_right _ (by simp [O])) (sh (4 : ℕ))
      (mem_union_left _ (mem_image_of_mem _ k4))).eq
    simp only [Perm.coe_mul, Function.comp_apply, hsh, zero_add] at this
    rw [he, he] at this
    unfold s1 at this
    rw [v4, v0] at this
    norm_num at this
    exact one (by linear_combination -this)
  · have sub : (((A ∪ O) ×ˢ (A ∪ O)).filter fun q => ¬ Commute q.1 q.2) ⊆
        (O ×ˢ N ∪ N ×ˢ O) ∪ O.offDiag := by
      rintro ⟨u, v⟩ hq
      obtain ⟨h1, h2⟩ := mem_filter.1 hq
      obtain ⟨hu, hv⟩ := mem_product.1 h1
      have inN : ∀ c ∈ K, ∀ r, ¬ Commute r (sh c) → sh c ∈ N := fun c hc r hn =>
        mem_image_of_mem _ (mem_erase.2 ⟨by
          rintro rfl
          exact hn (by
            have : sh 0 = 1 := Perm.ext fun x => by rw [hsh, add_zero]; rfl
            rw [this]; exact Commute.one_right _), hc⟩)
      rcases mem_union.1 hu with hu | hu <;> rcases mem_union.1 hv with hv | hv
      · obtain ⟨a, ha, rfl⟩ := mem_image.1 hu
        obtain ⟨b, hb, rfl⟩ := mem_image.1 hv
        exact absurd (Perm.ext fun x => by
          simp only [Perm.coe_mul, Function.comp_apply, hsh]; ring) h2
      · obtain ⟨a, ha, rfl⟩ := mem_image.1 hu
        exact mem_union_left _ (mem_union_right _ (mem_product.2 ⟨inN a ha v fun h => h2 h.symm, hv⟩))
      · obtain ⟨a, ha, rfl⟩ := mem_image.1 hv
        exact mem_union_left _ (mem_union_left _ (mem_product.2 ⟨hu, inN a ha u h2⟩))
      · exact mem_union_right _ (mem_offDiag.2 ⟨hu, hv, fun h => h2 (by
          have h : u = v := h
          rw [h])⟩)
    have c0 := card_le_card sub
    have c1 := card_union_le (O ×ˢ N ∪ N ×ˢ O) O.offDiag
    have c2 := card_union_le (O ×ˢ N) (N ×ˢ O)
    rw [card_product, card_product, cO, cN] at c2
    rw [offDiag_card, cO] at c1
    unfold np
    omega

/-- The least number of pairs of rows that do not commute, as a function of the order. -/
def leastPairs (m : ℕ) : ℕ :=
  if m.Prime then 3 * m - 9 else 2 * (m - 2 - m / m.minFac) + (if 4 ∣ m then 0 else 1)

/-- **The least number for every order from 5 on.** Among the Latin squares of order `m` whose rows do not
all commute, the least number of pairs of rows that do not commute is `leastPairs m`. -/
theorem least_all (m : ℕ) (hm : 5 ≤ m) :
    IsLeast {k | ∃ S : Finset (Perm (ZMod m)), Sharp S ∧ 1 ∈ S ∧ S.card = m ∧
      (¬ ∀ u ∈ S, ∀ v ∈ S, Commute u v) ∧ np S = 2 * k} (leastPairs m) := by
  unfold leastPairs
  have h6 : ¬ m.Prime → 6 ≤ m := fun h => by
    rcases Nat.lt_or_ge 5 m with h' | h'
    · exact h'
    · have : m = 5 := by omega
      subst this; norm_num at h
  split_ifs with hp h4
  · have : NeZero m := ⟨by omega⟩
    have low : ∀ S : Finset (Perm (ZMod m)), Sharp S → S.card = m →
        (¬ ∀ u ∈ S, ∀ v ∈ S, Commute u v) → 2 * (3 * m - 9) ≤ np S := by
      intro S h hc hn
      have := prime_lower h (by rw [ZMod.card, hc]) (by omega) (by rwa [hc]) hn
      rwa [hc] at this
    constructor
    · obtain ⟨S, h1, h0, h2, h3, h4⟩ := exists_prime_square (by omega) hp
      exact ⟨S, h1, h0, h2, h3, le_antisymm h4 (low S h1 h2 h3)⟩
    · rintro k ⟨S, h1, -, h2, h3, h4⟩
      have := low S h1 h2 h3
      rw [h4] at this
      exact Nat.le_of_mul_le_mul_left this (by norm_num)
  · have := least_noncommuting m (h6 hp) hp
    rwa [ite_eq_left h4] at this
  · have := least_noncommuting m (h6 hp) hp
    rwa [ite_eq_right h4] at this
end NearGroup

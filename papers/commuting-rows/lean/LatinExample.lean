import LatinSmall
/-! # Squares that attain the least number -/
open Finset Equiv
set_option linter.unusedSectionVars false
open scoped Classical
namespace NearGroup

section Ex
variable {m p : ℕ} [NeZero m] (hpm : p ∣ m) (d : ZMod m)

/-- Residue modulo `p`. -/
abbrev res : ZMod m →+* ZMod p := ZMod.castHom hpm (ZMod p)

/-- Shift by `1` on the multiples of `p`, by `1 + d` elsewhere. -/
noncomputable def rowE (hd : res hpm d = 0) (s t : ZMod m) (hs : res hpm s = 0) (ht : res hpm t = 0) :
    Perm (ZMod m) where
  toFun x := if res hpm x = 0 then x + 1 + s else x + 1 + t
  invFun y := if res hpm y = 1 then y - 1 - s else y - 1 - t
  left_inv x := by
    by_cases h : res hpm x = 0
    · have : res hpm (x + 1 + s) = 1 := by rw [map_add, map_add, h, hs, map_one]; ring
      simp only [h, if_true, this]; ring
    · have : res hpm (x + 1 + t) ≠ 1 := by rw [map_add, map_add, ht, map_one]; simpa using h
      simp only [h, if_false, this]; ring
  right_inv y := by
    by_cases h : res hpm y = 1
    · have : res hpm (y - 1 - s) = 0 := by rw [map_sub, map_sub, h, hs, map_one]; ring
      simp only [h, if_true, this]; ring
    · have : res hpm (y - 1 - t) ≠ 0 := by
        rw [map_sub, map_sub, ht, map_one, sub_zero]; exact fun e => h (sub_eq_zero.1 e)
      simp only [h, if_false, this]; ring
end Ex

theorem card_res {p n : ℕ} [NeZero (p * n)] (hpm : p ∣ p * n) :
    n ≤ (univ.filter fun c : ZMod (p * n) => res hpm c = 0).card := by
  have h0 : p * n ≠ 0 := NeZero.ne _
  have hp : 0 < p := Nat.pos_of_ne_zero (by rintro rfl; simp at h0)
  have : ((range n).image fun k => ((p * k : ℕ) : ZMod (p * n))).card = n := by
    rw [card_image_of_injOn, card_range]
    intro a ha b hb e
    have ha := mem_range.1 ha
    have hb := mem_range.1 hb
    have e := congrArg ZMod.val e
    simp only at e
    rw [ZMod.val_natCast, ZMod.val_natCast, Nat.mod_eq_of_lt (Nat.mul_lt_mul_of_pos_left ha hp),
      Nat.mod_eq_of_lt (Nat.mul_lt_mul_of_pos_left hb hp)] at e
    exact Nat.eq_of_mul_eq_mul_left hp e
  refine this.symm.le.trans (card_le_card fun c hc => ?_)
  obtain ⟨k, -, rfl⟩ := mem_image.1 hc
  refine mem_filter.2 ⟨mem_univ _, ?_⟩
  rw [map_natCast]; simp

/-- **Examples.** For `m = p * n` and a nonzero `d` that is a multiple of `p`, there is a Latin square
whose rows do not all commute and with few failing pairs. -/
theorem exists_square {p n : ℕ} [NeZero (p * n)] (hp : 2 ≤ p) (h4 : 4 < p * n) (hpm : p ∣ p * n)
    (d : ZMod (p * n)) (hd0 : d ≠ 0) (hd : res hpm d = 0) :
    ∃ S : Finset (Perm (ZMod (p * n))), Sharp S ∧ 1 ∈ S ∧ S.card = p * n ∧
      (¬ ∀ u ∈ S, ∀ v ∈ S, Commute u v) ∧
      np S ≤ 2 * (2 * (p * n - 2 - n) + (if p = 2 ∧ d + d = 0 then 0 else 1)) := by
  have z : res hpm (0 : ZMod (p * n)) = 0 := map_zero _
  have one0 : (1 : ZMod p) ≠ 0 := by
    have : Fact (1 < p) := ⟨by omega⟩
    exact one_ne_zero
  let e : Perm (ZMod (p * n)) := rowE hpm d hd 0 d z hd
  let f : Perm (ZMod (p * n)) := rowE hpm d hd d 0 hd z
  have he : ∀ x, e x = if res hpm x = 0 then x + 1 else x + 1 + d := fun x => by
    change (if res hpm x = 0 then x + 1 + 0 else x + 1 + d) = _; rw [add_zero]
  have hf : ∀ x, f x = if res hpm x = 0 then x + 1 + d else x + 1 := fun x => by
    change (if res hpm x = 0 then x + 1 + d else x + 1 + 0) = _; rw [add_zero]
  let sh : ZMod (p * n) → Perm (ZMod (p * n)) := fun c => Equiv.addRight c
  have hsh : ∀ c x, sh c x = x + c := fun c x => rfl
  have shi : Function.Injective sh := fun a b h => by
    have := congrArg (fun q : Perm (ZMod (p * n)) => q 0) h
    simpa [hsh] using this
  have d1 : (1 : ZMod (p * n)) ≠ 1 + d := fun h => hd0 (by simpa using h.symm)
  let K : Finset (ZMod (p * n)) := univ.filter fun c => c ≠ 1 ∧ c ≠ 1 + d
  have cK : K.card = p * n - 2 := by
    have : K = univ \ {1, 1 + d} := by ext c; simp [K]
    rw [this, card_sdiff_of_subset (subset_univ _), card_univ, ZMod.card, card_pair d1]
  have ef : ∀ x, e x ≠ f x := fun x h => by
    rw [he, hf] at h
    split_ifs at h
    · exact hd0 (by simpa using h.symm)
    · exact hd0 (by simpa using h)
  have es : ∀ c ∈ K, ∀ x, e x ≠ sh c x := fun c hc x h => by
    obtain ⟨-, h1, h2⟩ := mem_filter.1 hc
    rw [he, hsh] at h
    split_ifs at h
    · exact h1 (add_left_cancel h).symm
    · rw [add_assoc] at h; exact h2 (add_left_cancel h).symm
  have fs : ∀ c ∈ K, ∀ x, f x ≠ sh c x := fun c hc x h => by
    obtain ⟨-, h1, h2⟩ := mem_filter.1 hc
    rw [hf, hsh] at h
    split_ifs at h
    · rw [add_assoc] at h; exact h2 (add_left_cancel h).symm
    · exact h1 (add_left_cancel h).symm
  have ss : ∀ a b x, sh a x = sh b x → sh a = sh b := fun a b x h => by
    rw [hsh, hsh] at h; rw [add_left_cancel h]
  have eK : e ∉ K.image sh := fun h => by
    obtain ⟨c, hc, h⟩ := mem_image.1 h; exact es c hc 0 (by rw [h])
  have fK : f ∉ insert e (K.image sh) := fun h => by
    rcases mem_insert.1 h with h | h
    · exact ef 0 (by rw [h])
    · obtain ⟨c, hc, h⟩ := mem_image.1 h; exact fs c hc 0 (by rw [h])
  let N := (K.filter fun c => res hpm c ≠ 0).image sh
  have cN : N.card ≤ p * n - 2 - n := by
    have h1 := card_filter_add_card_filter_not (s := (univ : Finset (ZMod (p * n))))
      (fun c => res hpm c = 0)
    rw [card_univ, ZMod.card] at h1
    have h2 := card_res (p := p) (n := n) hpm
    have h3 : insert 1 (insert (1 + d) (K.filter fun c => res hpm c ≠ 0)) ⊆
        univ.filter fun c => ¬ res hpm c = 0 := by
      intro c hc
      refine mem_filter.2 ⟨mem_univ _, ?_⟩
      rcases mem_insert.1 hc with rfl | hc
      · rw [map_one]; exact one0
      rcases mem_insert.1 hc with rfl | hc
      · rw [map_add, map_one, hd, add_zero]; exact one0
      · exact (mem_filter.1 hc).2
    have h4 := card_le_card h3
    rw [card_insert_of_notMem (by simp [K, d1]), card_insert_of_notMem (by simp [K])] at h4
    have := card_image_le (s := K.filter fun c => res hpm c ≠ 0) (f := sh)
    have : N.card ≤ _ := this
    omega
  have com : ∀ g : Perm (ZMod (p * n)), g = e ∨ g = f → ∀ c, res hpm c = 0 → Commute g (sh c) := by
    intro g hg c hc
    refine Perm.ext fun x => ?_
    have hr : res hpm (x + c) = res hpm x := by rw [map_add, hc, add_zero]
    simp only [Perm.coe_mul, Function.comp_apply, hsh]
    rcases hg with rfl | rfl
    · rw [he, he, hr]; split_ifs <;> ring
    · rw [hf, hf, hr]; split_ifs <;> ring
  have cef : p = 2 ∧ d + d = 0 → Commute e f := by
    rintro ⟨rfl, hdd⟩
    have z2 : ∀ y : ZMod 2, y ≠ 0 → y + 1 = 0 := by decide
    refine Perm.ext fun x => ?_
    simp only [Perm.coe_mul, Function.comp_apply]
    by_cases hx : res hpm x = 0
    · have r1 : res hpm (x + 1 + d) ≠ 0 := by rw [map_add, map_add, hx, hd, map_one]; decide
      have r2 : res hpm (x + 1) ≠ 0 := by rw [map_add, hx, map_one]; decide
      rw [hf x, he x, ite_eq_left hx, ite_eq_left hx, he, hf, ite_eq_right r1, ite_eq_right r2]
      linear_combination hdd
    · have r2 : res hpm (x + 1) = 0 := by rw [map_add, map_one]; exact z2 _ hx
      have r1 : res hpm (x + 1 + d) = 0 := by rw [map_add, r2, hd, add_zero]
      rw [hf x, he x, ite_eq_right hx, ite_eq_right hx, he, hf, ite_eq_left r1, ite_eq_left r2]
      linear_combination -hdd
  let W : Finset (Perm (ZMod (p * n)) × Perm (ZMod (p * n))) :=
    if p = 2 ∧ d + d = 0 then ∅ else {(e, f), (f, e)}
  have cW : W.card ≤ 2 * (if p = 2 ∧ d + d = 0 then 0 else 1) := by
    simp only [W]; split_ifs
    · simp
    · exact card_le_two
  refine ⟨insert f (insert e (K.image sh)), ?_, ?_, ?_, ?_, ?_⟩
  · intro u hu v hv x h
    simp only [mem_insert, mem_image] at hu hv
    rcases hu with rfl | rfl | ⟨a, ha, rfl⟩ <;> rcases hv with rfl | rfl | ⟨b, hb, rfl⟩
    · rfl
    · exact absurd h.symm (ef x)
    · exact absurd h (fs b hb x)
    · exact absurd h (ef x)
    · rfl
    · exact absurd h (es b hb x)
    · exact absurd h.symm (fs a ha x)
    · exact absurd h.symm (es a ha x)
    · exact ss a b x h
  · have k0 : (0 : ZMod (p * n)) ∈ K := by
      have a1 : (0 : ZMod (p * n)) ≠ 1 := fun h => one0 (by rw [← map_one (res hpm), ← h, z])
      have a2 : (0 : ZMod (p * n)) ≠ 1 + d := fun h => one0 (by
        rw [← z, h, map_add, map_one, hd, add_zero])
      exact mem_filter.2 ⟨mem_univ _, a1, a2⟩
    have : sh 0 = 1 := Perm.ext fun x => by rw [hsh, add_zero]; rfl
    rw [← this]
    exact mem_insert_of_mem (mem_insert_of_mem (mem_image_of_mem _ k0))
  · rw [card_insert_of_notMem fK, card_insert_of_notMem eK, card_image_of_injective _ shi, cK]; omega
  · intro hall
    have bad : ∀ c : ZMod (p * n), c ≠ 1 → c ≠ 1 + d → res hpm c ≠ 0 → False := fun c h1 h2 h3 => by
      have hc : c ∈ K := mem_filter.2 ⟨mem_univ _, h1, h2⟩
      have := congrArg (fun q : Perm (ZMod (p * n)) => q 0) (hall e (by simp) (sh c) (by
        simp only [mem_insert, mem_image]; exact Or.inr (Or.inr ⟨c, hc, rfl⟩))).eq
      simp only [Perm.coe_mul, Function.comp_apply, hsh, zero_add] at this
      rw [he, he, ite_eq_right h3, ite_eq_left z] at this
      exact hd0 (by linear_combination this)
    have cast : ∀ i j : ℕ, i < p * n → j < p * n → (i : ZMod (p * n)) = j → i = j := fun i j hi hj h => by
      have := congrArg ZMod.val h
      rwa [ZMod.val_natCast, ZMod.val_natCast, Nat.mod_eq_of_lt hi, Nat.mod_eq_of_lt hj] at this
    have val : ∀ i : ℕ, i < p → res hpm (i : ZMod (p * n)) = 0 → i = 0 := fun i hi h => by
      rw [map_natCast, ZMod.natCast_eq_zero_iff] at h
      exact Nat.eq_zero_of_dvd_of_lt h hi
    by_cases h2 : p = 2
    · subst h2
      have r : ∀ k : ℕ, res hpm ((2 * k + 1 : ℕ) : ZMod (2 * n)) ≠ 0 := fun k h => by
        rw [map_natCast, ZMod.natCast_eq_zero_iff] at h; omega
      have h3 : ((3 : ℕ) : ZMod (2 * n)) ≠ 1 := fun h => by
        have := cast 3 1 (by omega) (by omega) (by rw [h]; simp); omega
      have h5 : ((5 : ℕ) : ZMod (2 * n)) ≠ 1 := fun h => by
        have := cast 5 1 (by omega) (by omega) (by rw [h]; simp); omega
      have h6 : ((3 : ℕ) : ZMod (2 * n)) ≠ (5 : ℕ) := fun h => by
        have := cast 3 5 (by omega) (by omega) h; omega
      by_cases h7 : ((3 : ℕ) : ZMod (2 * n)) = 1 + d
      · exact bad _ h5 (fun h => h6 (h7.trans h.symm)) (r 2)
      · exact bad _ h3 h7 (r 1)
    · have h21 : res hpm ((2 : ℕ) : ZMod (p * n)) ≠ 1 := fun h => one0 (by
        rw [map_natCast] at h; push_cast at h; linear_combination h)
      exact bad ((2 : ℕ) : ZMod (p * n)) (fun h => h21 (by rw [h, map_one]))
        (fun h => h21 (by rw [h, map_add, map_one, hd, add_zero]))
        (fun h => by have := val 2 (by omega) h; omega)
  · have sub : ((insert f (insert e (K.image sh)) ×ˢ insert f (insert e (K.image sh))).filter
        fun q => ¬ Commute q.1 q.2) ⊆ (({e, f} : Finset _) ×ˢ N ∪ N ×ˢ ({e, f} : Finset _)) ∪ W := by
      rintro ⟨u, v⟩ hq
      obtain ⟨h1, h2⟩ := mem_filter.1 hq
      obtain ⟨hu, hv⟩ := mem_product.1 h1
      have inN : ∀ g : Perm (ZMod (p * n)), g = e ∨ g = f → ∀ c ∈ K, ¬ Commute g (sh c) → sh c ∈ N :=
        fun g hg c hc hn => mem_image_of_mem _ (mem_filter.2 ⟨hc, fun h => hn (com g hg c h)⟩)
      have inW : ¬ Commute e f → (e, f) ∈ W ∧ (f, e) ∈ W := fun h => by
        simp only [W]; rw [ite_eq_right (fun hh => h (cef hh))]; simp
      simp only [mem_insert, mem_image] at hu hv
      have E : e ∈ ({e, f} : Finset (Perm (ZMod (p * n)))) := by simp
      have F : f ∈ ({e, f} : Finset (Perm (ZMod (p * n)))) := by simp
      rcases hu with rfl | rfl | ⟨a, ha, rfl⟩ <;> rcases hv with rfl | rfl | ⟨b, hb, rfl⟩
      · exact absurd (Commute.refl _) h2
      · exact mem_union_right _ (inW fun h => h2 h.symm).2
      · exact mem_union_left _ (mem_union_left _ (mem_product.2 ⟨F, inN f (Or.inr rfl) b hb h2⟩))
      · exact mem_union_right _ (inW h2).1
      · exact absurd (Commute.refl _) h2
      · exact mem_union_left _ (mem_union_left _ (mem_product.2 ⟨E, inN e (Or.inl rfl) b hb h2⟩))
      · exact mem_union_left _ (mem_union_right _ (mem_product.2
          ⟨inN f (Or.inr rfl) a ha fun h => h2 h.symm, F⟩))
      · exact mem_union_left _ (mem_union_right _ (mem_product.2
          ⟨inN e (Or.inl rfl) a ha fun h => h2 h.symm, E⟩))
      · exact absurd (Perm.ext fun x => by
          simp only [Perm.coe_mul, Function.comp_apply, hsh]; ring) h2
    have c0 := card_le_card sub
    have c1 := card_union_le (({e, f} : Finset _) ×ˢ N ∪ N ×ˢ ({e, f} : Finset _)) W
    have c2 := card_union_le (({e, f} : Finset _) ×ˢ N) (N ×ˢ ({e, f} : Finset _))
    rw [card_product, card_product] at c2
    have c3 : ({e, f} : Finset (Perm (ZMod (p * n)))).card ≤ 2 := card_le_two
    have c4 : ({e, f} : Finset (Perm (ZMod (p * n)))).card * N.card ≤ 2 * N.card :=
      Nat.mul_le_mul_right _ c3
    rw [mul_comm N.card] at c2
    unfold np
    omega

/-- **The least number, orders that are not prime.** Let `m ≥ 6` be not prime, with largest proper divisor
`n`. Among the Latin squares of order `m` whose rows do not all commute, the least number of pairs of rows
that do not commute is `2 * (m - 2 - n)` if `4` divides `m`, and one more otherwise. -/
theorem least_noncommuting (m : ℕ) (h6 : 6 ≤ m) (np1 : ¬ m.Prime) :
    IsLeast {k | ∃ S : Finset (Perm (ZMod m)), Sharp S ∧ 1 ∈ S ∧ S.card = m ∧
      (¬ ∀ u ∈ S, ∀ v ∈ S, Commute u v) ∧ np S = 2 * k}
      (2 * (m - 2 - m / m.minFac) + (if 4 ∣ m then 0 else 1)) := by
  have : NeZero m := ⟨by omega⟩
  have low : ∀ S : Finset (Perm (ZMod m)), Sharp S → S.card = m →
      (¬ ∀ u ∈ S, ∀ v ∈ S, Commute u v) → 2 * least m ≤ np S := by
    intro S h hc hn
    have hX : S.card = Fintype.card (ZMod m) := by rw [ZMod.card, hc]
    have cases : (m = 6 ∨ m = 9 ∨ m = 10 ∨ m = 14 ∨ m = 15 ∨ m = 25) ∨
        ((m = 8 ∨ m = 12 ∨ 16 ≤ m) ∧ 2 ∣ m) ∨ ((m = 21 ∨ 27 ≤ m) ∧ ¬ 2 ∣ m) := by
      have : m ≠ 7 ∧ m ≠ 11 ∧ m ≠ 13 ∧ m ≠ 17 ∧ m ≠ 19 ∧ m ≠ 23 := by
        refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> (rintro rfl; norm_num at np1)
      omega
    rcases cases with h1 | ⟨h1, h2⟩ | ⟨h1, h2⟩
    · have := semi_lower h hX (by rwa [hc]) hn
      rwa [hc] at this
    · have := even_lower h hX (by rwa [hc]) (by rwa [hc]) hn
      rwa [hc] at this
    · have := odd_lower h hX (by rwa [hc]) (by rwa [hc]) (by rwa [hc]) hn
      rwa [hc] at this
  have up : ∃ S : Finset (Perm (ZMod m)), Sharp S ∧ 1 ∈ S ∧ S.card = m ∧
      (¬ ∀ u ∈ S, ∀ v ∈ S, Commute u v) ∧ np S ≤ 2 * least m := by
    have key : ∀ p n : ℕ, p = m.minFac → n = big m → p * n = m → ∃ S : Finset (Perm (ZMod m)),
        Sharp S ∧ 1 ∈ S ∧ S.card = m ∧ (¬ ∀ u ∈ S, ∀ v ∈ S, Commute u v) ∧
        np S ≤ 2 * (2 * (m - 2 - n) + (if 4 ∣ m then 0 else 1)) := by
      intro p n hp hn hpn
      have pp : p.Prime := hp ▸ Nat.minFac_prime (by omega)
      have p2 := pp.two_le
      have n2 : 2 ≤ n := by
        have sq := Nat.minFac_sq_le_self (by omega : 0 < m) np1
        rw [← hp] at sq
        by_contra hh
        nlinarith
      subst hpn
      have cast0 : ∀ i : ℕ, 0 < i → i < p * n → (i : ZMod (p * n)) ≠ 0 := fun i h0 hi h => by
        rw [ZMod.natCast_eq_zero_iff] at h
        exact absurd (Nat.le_of_dvd h0 h) (by omega)
      by_cases h4 : 4 ∣ p * n
      · have hp2 : p = 2 := by
          rw [hp]; exact (Nat.minFac_eq_two_iff _).2 (dvd_trans (by norm_num) h4)
        have hn2 : 2 ∣ n := by subst hp2; omega
        obtain ⟨S, h1, h0, h2, h3, h5⟩ := exists_square p2 (by omega) (Dvd.intro n rfl) (n : ZMod (p * n))
          (cast0 n (by omega) (by subst hp2; omega))
          (by rw [map_natCast, ZMod.natCast_eq_zero_iff, hp2]; exact hn2)
        refine ⟨S, h1, h0, h2, h3, ?_⟩
        rw [ite_eq_left ⟨hp2, by
          have := ZMod.natCast_self (p * n)
          rw [← this, hp2]; push_cast; ring⟩] at h5
        rwa [ite_eq_left h4]
      · obtain ⟨S, h1, h0, h2, h3, h5⟩ := exists_square p2 (by omega) (Dvd.intro n rfl) (p : ZMod (p * n))
          (cast0 p (by omega) (by nlinarith))
          (by rw [map_natCast, ZMod.natCast_eq_zero_iff])
        refine ⟨S, h1, h0, h2, h3, h5.trans ?_⟩
        rw [ite_eq_right h4]
        have : (if p = 2 ∧ (p : ZMod (p * n)) + p = 0 then 0 else 1) ≤ 1 := by split_ifs <;> omega
        omega
    exact key _ _ rfl rfl (Nat.mul_div_cancel' (Nat.minFac_dvd m))
  constructor
  · obtain ⟨S, h1, h0, h2, h3, h4⟩ := up
    exact ⟨S, h1, h0, h2, h3, le_antisymm h4 (low S h1 h2 h3)⟩
  · rintro k ⟨S, h1, -, h2, h3, h4⟩
    have := low S h1 h2 h3
    rw [h4] at this
    exact Nat.le_of_mul_le_mul_left this (by norm_num)
end NearGroup

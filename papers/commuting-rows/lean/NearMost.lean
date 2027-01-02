import LatinSmall
/-! # Most pairs commute

`S` is a set of `s` permutations of `m` points, no two of which agree anywhere, and `D = 2 s - m > 0`. If
fewer than `D ^ 2 / 8` ordered pairs fail to commute, all but `q < D / 4` members lie in one commuting part,
and at least `q (D - 2 q)` ordered pairs fail. -/
open Finset Equiv
set_option linter.unusedSectionVars false
open scoped Classical
namespace NearGroup
variable {X : Type*} [Fintype X]

/-- If `c` agrees at a point with a product of two members that commute with `c'`, and `c`, `g`, `k` have
few failures, then `c` commutes with `c'`. -/
theorem factor {S : Finset (Perm X)} (h : Sharp S) {c c' g k : Perm X} (hg : Commute c' g) (hk : Commute c' k)
    {x : X} (hx : k (g x) = c x) (hn : ¬ Commute c c') :
    2 * S.card ≤ Fintype.card X + 2 * (fl S c + fl S g + fl S k) := by
  by_contra hlt
  let T := S.filter fun v => Commute c v ∧ Commute k v ∧ Commute g v
  have cT : S.card ≤ T.card + (fl S c + fl S g + fl S k) := by
    have cov : S ⊆ T ∪ ((S.filter fun v => ¬ Commute c v) ∪ ((S.filter fun v => ¬ Commute k v) ∪
        (S.filter fun v => ¬ Commute g v))) := by
      intro v hv
      simp only [T, mem_union, mem_filter, hv, true_and]
      tauto
    have := card_le_card cov
    have a1 := card_union_le T ((S.filter fun v => ¬ Commute c v) ∪
      ((S.filter fun v => ¬ Commute k v) ∪ (S.filter fun v => ¬ Commute g v)))
    have a2 := card_union_le (S.filter fun v => ¬ Commute c v)
      ((S.filter fun v => ¬ Commute k v) ∪ (S.filter fun v => ¬ Commute g v))
    have a3 := card_union_le (S.filter fun v => ¬ Commute k v) (S.filter fun v => ¬ Commute g v)
    unfold fl; omega
  have hw : c⁻¹ * (k * g) = 1 := by
    refine rigid (T := T) (h.mono (filter_subset _ _)) (by omega) ?_ (x := x) (by simp [hx])
    intro t ht
    obtain ⟨-, t1, t2, t3⟩ := mem_filter.1 ht
    exact (t1.inv_left).mul_left (t2.mul_left t3)
  refine hn ?_
  rw [inv_mul_eq_one.1 hw]
  exact hk.symm.mul_left hg.symm

/-- **The inequality for one pair that does not commute.** -/
theorem pair_ineq [Nonempty X] {S : Finset (Perm X)} (h : Sharp S) {c c' : Perm X} (hc : c ∈ S)
    (hn : ¬ Commute c c') {a : ℕ} (ha : ∀ v ∈ S, ¬ Commute c' v → a ≤ fl S v) (hca : fl S c = a)
    (hb : Fintype.card X + 2 * fl S c' ≤ 2 * S.card) :
    (2 * (S.card : ℤ) - Fintype.card X - 2 * a) * (2 * (S.card : ℤ) - Fintype.card X - 2 * fl S c')
      + 4 * a * fl S c' ≤ 4 * np S := by
  obtain ⟨x⟩ := ‹Nonempty X›
  set N := S.filter fun v => Commute c' v with hN
  have hNS : N ⊆ S := filter_subset _ _
  have cN : N.card + fl S c' = S.card := card_filter_add_card_filter_not _
  -- the members `g` for which some `k` completes the product
  let G := N.filter fun g => ∃ k ∈ N, k (g x) = c x
  have ch : ∀ g ∈ G, ∃ k ∈ N, k (g x) = c x := fun g hg => (mem_filter.1 hg).2
  choose! η hη1 hη2 using ch
  have inj : Set.InjOn η G := by
    intro u hu v hv e
    have e1 := hη2 u hu
    have e2 := hη2 v hv
    rw [← e, ← e1] at e2
    exact h u (hNS (mem_filter.1 hu).1) v (hNS (mem_filter.1 hv).1) x ((η u).injective e2).symm
  have cG : 2 * N.card ≤ G.card + Fintype.card X := by
    have i1 := (h.mono hNS).card_image x
    have i2 : (N.image fun t => t⁻¹ (c x)).card = N.card := by
      refine card_image_of_injOn fun u hu v hv e => ?_
      refine h u (hNS hu) v (hNS hv) (u⁻¹ (c x)) ?_
      have e' : u⁻¹ (c x) = v⁻¹ (c x) := e
      conv_rhs => rw [e']
      simp
    have sub : (N.image fun t => t x) ∩ (N.image fun t => t⁻¹ (c x)) ⊆ G.image fun t => t x := by
      intro z hz
      obtain ⟨g, hg, rfl⟩ := mem_image.1 (mem_inter.1 hz).1
      obtain ⟨k, hk, hkz⟩ := mem_image.1 (mem_inter.1 hz).2
      exact mem_image_of_mem _ (mem_filter.2 ⟨hg, k, hk, by rw [← hkz]; simp⟩)
    have := card_union_add_card_inter (N.image fun t => t x) (N.image fun t => t⁻¹ (c x))
    have := card_le_univ ((N.image fun t => t x) ∪ (N.image fun t => t⁻¹ (c x)))
    have := (card_le_card sub).trans card_image_le
    omega
  have s1 : ∑ g ∈ G, fl S g ≤ ∑ g ∈ N, fl S g := sum_le_sum_of_subset (filter_subset _ _)
  have s2 : ∑ g ∈ G, fl S (η g) ≤ ∑ g ∈ N, fl S g := by
    rw [← sum_image (f := fl S) inj]
    exact sum_le_sum_of_subset (image_subset_iff.2 hη1)
  have s3 : (∑ g ∈ N, fl S g) + a * fl S c' ≤ np S := by
    rw [np_sum, ← sum_filter_add_sum_filter_not S (fun v => Commute c' v)]
    refine Nat.add_le_add_left ?_ _
    calc a * fl S c' = ∑ _v ∈ S.filter fun v => ¬ Commute c' v, a := by
          rw [sum_const, smul_eq_mul, mul_comm]; rfl
      _ ≤ _ := sum_le_sum fun v hv => ha v (mem_filter.1 hv).1 (mem_filter.1 hv).2
  have s4 : ∀ g ∈ G, 2 * (S.card : ℤ) - Fintype.card X - 2 * a ≤ 2 * (fl S g + fl S (η g)) := fun g hg => by
    have := factor h (S := S) (mem_filter.1 (mem_filter.1 hg).1).2 (mem_filter.1 (hη1 g hg)).2 (hη2 g hg) hn
    rw [hca] at this; push_cast [← Nat.cast_le (α := ℤ)] at this ⊢; linarith
  have s5 := sum_le_sum s4
  rw [sum_const, nsmul_eq_mul, ← mul_sum, sum_add_distrib] at s5
  have s6 : (G.card : ℤ) * (2 * (S.card : ℤ) - Fintype.card X - 2 * a) ≤ 4 * (np S - a * fl S c') := by
    push_cast [← Nat.cast_le (α := ℤ)] at s1 s2 s3
    linarith
  by_cases hp : 0 ≤ 2 * (S.card : ℤ) - Fintype.card X - 2 * a
  · have : 2 * (S.card : ℤ) - Fintype.card X - 2 * fl S c' ≤ G.card := by
      have := cG; have := cN; omega
    nlinarith
  · have h1 : (a : ℤ) * fl S c' ≤ np S := by
      have : a * fl S c' ≤ np S := by omega
      exact_mod_cast this
    have h2 : 0 ≤ 2 * (S.card : ℤ) - Fintype.card X - 2 * fl S c' := by omega
    nlinarith
/-- **Most pairs commute.** -/
theorem most_commute {S : Finset (Perm X)} (h : Sharp S) {D : ℕ} (hD : Fintype.card X + D = 2 * S.card)
    (hN : 8 * np S < D ^ 2) :
    ∃ A ⊆ S, (∀ u ∈ A, ∀ v ∈ A, Commute u v) ∧ (∀ e ∈ S, e ∉ A → ∃ t ∈ A, ¬ Commute e t) ∧
      Fintype.card X < 2 * A.card ∧ 4 * (S \ A).card < D ∧
      (S \ A).card * (D - 2 * (S \ A).card) ≤ np S := by
  have D0 : 0 < D := Nat.pos_of_ne_zero fun h => by simp [h] at hN
  rcases isEmpty_or_nonempty X with hX | hX
  · have h0 : Fintype.card X = 0 := Fintype.card_eq_zero
    exact ⟨S, Subset.rfl, fun u _ v _ => by rw [Subsingleton.elim u v], fun e he hn => absurd he hn,
      by omega, by simpa using D0, by simp⟩
  -- the members with few failures commute
  let B := S.filter fun r => 4 * fl S r ≤ D
  have hB : ∀ u ∈ B, ∀ v ∈ B, Commute u v := by
    by_contra hh
    push Not at hh
    obtain ⟨u, hu, v, hv, huv⟩ := hh
    obtain ⟨uS, u4⟩ := mem_filter.1 hu
    obtain ⟨vS, v4⟩ := mem_filter.1 hv
    obtain ⟨c, hc, cm⟩ := (S.filter fun w => ¬ Commute v w).exists_min_image (fl S)
      ⟨u, mem_filter.2 ⟨uS, fun e => huv e.symm⟩⟩
    obtain ⟨cS, cv⟩ := mem_filter.1 hc
    have c4 := cm u (mem_filter.2 ⟨uS, fun e => huv e.symm⟩)
    have := pair_ineq h cS (fun e => cv e.symm) (fun w hw hn => cm w (mem_filter.2 ⟨hw, hn⟩)) rfl (by omega)
    have e : 2 * (S.card : ℤ) - Fintype.card X = D := by omega
    rw [e] at this
    have p : 0 ≤ ((D : ℤ) - 4 * fl S c) * (D - 4 * fl S v) := mul_nonneg (by omega) (by omega)
    have hN' : 8 * (np S : ℤ) < D ^ 2 := by exact_mod_cast hN
    nlinarith
  have cB : (S \ B).card * (D + 1) ≤ 4 * np S := by
    rw [np_sum, mul_sum, ← smul_eq_mul, ← sum_const]
    refine (sum_le_sum fun r hr => ?_).trans (sum_le_sum_of_subset (sdiff_subset (t := B)))
    obtain ⟨r1, r2⟩ := mem_sdiff.1 hr
    have : ¬ 4 * fl S r ≤ D := fun h => r2 (mem_filter.2 ⟨r1, h⟩)
    omega
  have cB2 : 2 * (S \ B).card < D := by nlinarith
  have cB3 : (S \ B).card + B.card = S.card := card_sdiff_add_card_eq_card (filter_subset _ _)
  obtain ⟨M, hBM, hM⟩ := (Set.toFinite {M : Finset (Perm X) | M ⊆ S ∧ ∀ c ∈ M, ∀ d ∈ M,
    Commute c d}).exists_le_maximal (show B ∈ {M : Finset (Perm X) | M ⊆ S ∧ ∀ c ∈ M, ∀ d ∈ M,
    Commute c d} from ⟨filter_subset _ _, hB⟩)
  obtain ⟨hMS, hMc⟩ := hM.prop
  have out : ∀ e ∈ S, e ∉ M → ∃ t ∈ M, ¬ Commute e t := by
    intro e heS he
    by_contra hh
    push Not at hh
    refine he (hM.le_of_ge (y := insert e M) ⟨insert_subset heS hMS, ?_⟩ (subset_insert e M)
      (mem_insert_self e M))
    intro c hc d hd
    rcases mem_insert.1 hc with rfl | hc1 <;> rcases mem_insert.1 hd with rfl | hd1
    · exact Commute.refl _
    · exact hh d hd1
    · exact (hh c hc1).symm
    · exact hMc c hc1 d hd1
  have c1 := card_le_card hBM
  have hT : Fintype.card X < 2 * M.card := by omega
  have cM : (S \ M).card + M.card = S.card := card_sdiff_add_card_eq_card hMS
  have hk : ∀ e ∈ S \ M, D - 2 * (S \ M).card ≤ 2 * fl M e := by
    intro e he
    obtain ⟨e1, e2⟩ := mem_sdiff.1 he
    have := outsider (h.mono hMS) hT hMc hX.some (out e e1 e2)
    have := fl_add M e
    omega
  -- failures seen from inside
  have inside : ∑ e ∈ S \ M, fl M e ≤ ∑ t ∈ M, fl S t := by
    have e1 : ∑ e ∈ S \ M, fl M e = ∑ t ∈ M, fl (S \ M) t := by
      unfold fl
      simp only [card_filter]
      rw [sum_comm]
      refine sum_congr rfl fun t _ => sum_congr rfl fun e _ => ?_
      have : Commute e t ↔ Commute t e := ⟨Commute.symm, Commute.symm⟩
      simp only [this]
    rw [e1]
    exact sum_le_sum fun t _ => fl_mono sdiff_subset t
  have tot : (∑ e ∈ S \ M, fl S e) + ∑ t ∈ M, fl S t = np S := by rw [np_sum, sum_sdiff hMS]
  have i0 : (S \ M).card * (D - 2 * (S \ M).card) ≤ 2 * ∑ e ∈ S \ M, fl M e := by
    rw [mul_sum, ← smul_eq_mul, ← sum_const]; exact sum_le_sum hk
  have i1 : ∑ e ∈ S \ M, fl M e ≤ ∑ e ∈ S \ M, fl S e := sum_le_sum fun e _ => fl_mono hMS e
  have i2 : (S \ M).card * (D + 1) ≤ 4 * ∑ e ∈ S \ M, fl S e := by
    rw [mul_sum, ← smul_eq_mul, ← sum_const]
    refine sum_le_sum fun r hr => ?_
    obtain ⟨r1, r2⟩ := mem_sdiff.1 hr
    have : ¬ 4 * fl S r ≤ D := fun h => r2 (hBM (mem_filter.2 ⟨r1, h⟩))
    omega
  refine ⟨M, hMS, hMc, out, hT, ?_, by omega⟩
  by_contra hq
  have q2 : 2 * (S \ M).card < D := by omega
  obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_lt q2
  have e : D - 2 * (S \ M).card = k + 1 := by omega
  rw [e] at i0
  nlinarith

/-- **Lower bound, order not prime**, other than 9 and 15. -/
theorem comp_lower {S : Finset (Perm X)} (h : Sharp S) (hm : S.card = Fintype.card X) (h6 : 6 ≤ S.card)
    (h9 : S.card ≠ 9) (h15 : S.card ≠ 15) (hp : ¬ S.card.Prime)
    (hn : ¬ ∀ u ∈ S, ∀ v ∈ S, Commute u v) : 2 * least S.card ≤ np S := by
  by_contra hlt
  have ev := np_even S
  have b2 : 2 * big S.card ≤ S.card := (big_half (by omega)).resolve_right (by omega)
  have hl : least S.card ≤ 2 * (S.card - big S.card) - 3 := by unfold least; split_ifs <;> omega
  have small : 8 * np S < S.card ^ 2 := by
    by_cases he : 2 ∣ S.card
    · have hb := big_even he
      by_cases h4 : 4 ∣ S.card
      · have : least S.card = S.card - 4 := by unfold least; rw [hb, ite_eq_left h4]; omega
        obtain ⟨k, hk⟩ := h4
        rw [hk] at this hlt ⊢
        have : np S + 10 ≤ 8 * k := by omega
        nlinarith [sq_nonneg ((k : ℤ) - 2)]
      · have : 2 * least S.card ≤ 2 * S.card - 6 := by rw [hb] at hl; omega
        have h8 : np S + 8 ≤ 2 * S.card := by omega
        have n8 : (S.card : ℤ) - 8 ≠ 0 := by omega
        have := sq_pos_of_ne_zero n8
        zify at h8 ⊢
        nlinarith
    · have e : big S.card * S.card.minFac = S.card := Nat.div_mul_cancel (Nat.minFac_dvd _)
      have b3 : 3 ≤ big S.card := by
        have sq := Nat.minFac_sq_le_self (by omega : 0 < S.card) hp
        have : S.card.minFac ≤ big S.card := by
          by_contra hh
          nlinarith [Nat.minFac_pos S.card]
        have p2 : S.card.minFac ≠ 2 := fun h => he ((Nat.minFac_eq_two_iff _).1 h)
        have := (Nat.minFac_prime (by omega : S.card ≠ 1)).two_le
        omega
      have n11 : S.card ≠ 7 ∧ S.card ≠ 11 ∧ S.card ≠ 13 ∧ S.card ≠ 17 ∧ S.card ≠ 19 ∧ S.card ≠ 23 := by
        refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> (intro h; rw [h] at hp; norm_num at hp)
      obtain h21 | h25 | h27 : S.card = 21 ∨ S.card = 25 ∨ 27 ≤ S.card := by omega
      · have : big 21 = 7 := by unfold big; norm_num
        rw [h21, this] at hl
        rw [h21] at hlt ⊢; omega
      · have : big 25 = 5 := by unfold big; norm_num
        rw [h25, this] at hl
        rw [h25] at hlt ⊢; omega
      · have : np S + 20 ≤ 4 * S.card := by omega
        nlinarith
  obtain ⟨A, hAS, hA, -, hA2, hq, -⟩ := most_commute h (D := S.card) (by omega) small
  have cq := card_sdiff_add_card_eq_card hAS
  refine hlt (stop_row h hm (by omega) hn hAS hA ((S \ A).card + 1) _ (by omega) (by omega)
    (fun q q3 qQ => Or.inl (hl.trans ?_)) (Or.inr le_rfl))
  obtain ⟨c, hc⟩ : ∃ c, S.card = big S.card + q + 3 + c := ⟨S.card - big S.card - q - 3, by omega⟩
  obtain ⟨r, rfl⟩ : ∃ r, q = 3 + r := ⟨q - 3, by omega⟩
  generalize big S.card = B at *
  have e1 : S.card - (3 + r) - B = 3 + c := by omega
  have e2 : 2 * (S.card - B) - 3 = 9 + 2 * r + 2 * c := by omega
  rw [e1, e2]; nlinarith
end NearGroup

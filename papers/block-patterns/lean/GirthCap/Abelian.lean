import GirthCap.Main

/-! **Abelian group theorem.** In a finite abelian group `A` of order `n` join `x ≠ y` when
`x + y ∈ S`. If the graph has no triangle and no 4-cycle, then `#S ≤ (1/√2 + o(1)) √n`. -/

open Finset

namespace GirthCap

variable {A : Type*} [AddCommGroup A] [Fintype A] [DecidableEq A]

/-- The sum graph of `S`. -/
def sumGraph (S : Finset A) : SimpleGraph A where
  Adj x y := x ≠ y ∧ x + y ∈ S
  symm := ⟨fun _ _ h => ⟨h.1.symm, by rw [add_comm]; exact h.2⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

instance (S : Finset A) : DecidableRel (sumGraph S).Adj := fun x y =>
  inferInstanceAs (Decidable (x ≠ y ∧ x + y ∈ S))

omit [Fintype A] in
set_option linter.unusedSectionVars false in
/-- Three distinct elements of `S` whose sum is a double give a triangle. -/
theorem no_triple {S : Finset A}
    (hT : ∀ x y z, (sumGraph S).Adj x y → (sumGraph S).Adj y z → (sumGraph S).Adj z x → False)
    {a b c : A} (ha : a ∈ S) (hb : b ∈ S) (hc : c ∈ S) (hab : a ≠ b) (hbc : b ≠ c) (hca : c ≠ a)
    (w : A) (h : a + b + c = w + w) : False := by
  have e : a + c - b = (w - b) + (w - b) := by
    have : a + c - b = (a + b + c) - b - b := by abel
    rw [this, h]; abel
  set x := w - b
  have e1 : x + (a - x) = a := by abel
  have e2 : (a - x) + (c - x) = b := by
    have : (a - x) + (c - x) = (a + c - b) + b - (x + x) := by abel
    rw [this, e]; abel
  have e3 : (c - x) + x = c := by abel
  refine hT x (a - x) (c - x) ⟨fun h => ?_, by rwa [e1]⟩ ⟨fun h => ?_, by rwa [e2]⟩
    ⟨fun h => ?_, by rwa [e3]⟩
  · refine hbc (sub_eq_zero.1 ?_)
    calc b - c = ((a - x) + (c - x)) - c := by rw [e2]
      _ = (a - x) - x := by abel
      _ = 0 := sub_eq_zero.2 h.symm
  · refine hca (sub_eq_zero.1 ?_)
    calc c - a = (c - x) - (a - x) := by abel
      _ = 0 := sub_eq_zero.2 h.symm
  · refine hab (sub_eq_zero.1 ?_)
    calc a - b = a - ((a - x) + (c - x)) := by rw [e2]
      _ = x - (c - x) := by abel
      _ = 0 := sub_eq_zero.2 h.symm

/-- Two nonzero elements of `S` do not differ by an element of order 2. -/
theorem no_half {S : Finset A}
    (hC : ∀ u v, u ≠ v → #(univ.filter fun z => (sumGraph S).Adj z u ∧ (sumGraph S).Adj z v) ≤ 1)
    {s t : A} (hs : s ∈ S) (ht : t ∈ S) (hs0 : s ≠ 0) (ht0 : t ≠ 0) (h : s + s = t + t) : s = t := by
  by_contra hne
  have e1 : s + (s - t) = t := by
    have : s + (s - t) = (s + s) - t := by abel
    rw [this, h]; abel
  have e2 : t + (s - t) = s := by abel
  have : ({s, t} : Finset A) ⊆
      univ.filter fun z => (sumGraph S).Adj z 0 ∧ (sumGraph S).Adj z (s - t) := by
    intro z hz
    rcases mem_insert.1 hz with rfl | hz
    · exact mem_filter.2 ⟨mem_univ _, ⟨hs0, by simpa⟩,
        ⟨fun h' => ht0 (sub_eq_self.1 h'.symm), by rwa [e1]⟩⟩
    · rw [mem_singleton.1 hz]
      refine mem_filter.2 ⟨mem_univ _, ⟨ht0, by simpa⟩, ⟨fun h' => hs0 ?_, by rwa [e2]⟩⟩
      have a1 : t + t = s := by 
        have a0 : t + (s - t) = t + t := congrArg (t + ·) h'.symm
        rw [← a0]; exact e2
      rw [← h] at a1
      simpa using a1
  have := (card_le_card this).trans (hC 0 (s - t) (by
    intro h'; exact hne (sub_eq_zero.1 h'.symm)))
  rw [card_pair hne] at this
  omega

/-- **Abelian group theorem.** -/
theorem abelian_sum (ε : ℝ) (hε : 0 < ε) : ∃ N : ℕ,
    ∀ (A : Type*) [AddCommGroup A] [Fintype A] [DecidableEq A], N ≤ Fintype.card A →
      ∀ S : Finset A,
      (∀ u v, u ≠ v → #(univ.filter fun z => (sumGraph S).Adj z u ∧ (sumGraph S).Adj z v) ≤ 1) →
      (∀ x y z, (sumGraph S).Adj x y → (sumGraph S).Adj y z → (sumGraph S).Adj z x → False) →
      (#S : ℝ) ≤ (1 / √2 + ε) * √(Fintype.card A) := by
  obtain ⟨N, hN⟩ := block_theorem 4 (ε / 2) (by positivity)
  refine ⟨max N (⌈(6 / ε) ^ 2⌉₊ + 16), ?_⟩
  intro A _ _ _ hA S hC hT
  have hA1 : N ≤ Fintype.card A := (le_max_left _ _).trans hA
  have hA2 : ⌈(6 / ε) ^ 2⌉₊ + 16 ≤ Fintype.card A := (le_max_right _ _).trans hA
  set n : ℝ := (Fintype.card A : ℝ) with hn
  have hn16 : (16 : ℝ) ≤ n := by rw [hn]; exact_mod_cast (by omega : 16 ≤ Fintype.card A)
  have hn0 : 0 < n := by linarith
  have hr : 0 < √n := Real.sqrt_pos.2 hn0
  have hr2 : √n * √n = n := Real.mul_self_sqrt hn0.le
  have hr4 : 4 ≤ √n := Real.le_sqrt_of_sq_le (by linarith)
  have hr6 : 3 ≤ ε / 2 * √n := by
    have h1 : 6 / ε ≤ √n := Real.le_sqrt_of_sq_le ((Nat.le_ceil _).trans (by
      rw [hn]; exact_mod_cast (Nat.le_add_right _ _).trans hA2))
    have := (div_le_iff₀ hε).1 h1
    linarith
  have hσ : (1 / 2 : ℝ) < 1 / √2 := by
    have h1 : 0 < 1 / √2 := by positivity
    have h2 : (1 / √2) ^ 2 = (1 / 2 : ℝ) := by rw [div_pow, Real.sq_sqrt (by norm_num)]; norm_num
    nlinarith
  by_cases hsmall : (#S : ℝ) ≤ 1 / 2 * √n
  · refine hsmall.trans (mul_le_mul_of_nonneg_right (by linarith) hr.le)
  push Not at hsmall
  -- doubling map
  let φ : A →+ A := AddMonoidHom.mk' (fun x => x + x) fun a b => by abel
  let R : AddSubgroup A := φ.range
  have hφ : ∀ x, φ x = x + x := fun _ => rfl
  have hker : Nat.card (A ⧸ R) = Nat.card φ.ker := by
    have h1 := R.card_eq_card_quotient_mul_card_addSubgroup
    have h2 := φ.ker.card_eq_card_quotient_mul_card_addSubgroup
    have h3 : Nat.card (A ⧸ φ.ker) = Nat.card R :=
      Nat.card_congr (QuotientAddGroup.quotientKerEquivRange φ).toEquiv
    have h4 : 0 < Nat.card R := Nat.card_pos
    rw [h3, mul_comm] at h2
    exact Nat.eq_of_mul_eq_mul_right h4 (h1.symm.trans h2)
  have hinj : #(S.erase 0) * Nat.card φ.ker ≤ Fintype.card A := by
    classical
    have : Function.Injective fun p : (S.erase 0 : Finset A) × φ.ker => (p.1 : A) + p.2 := by
      rintro ⟨⟨s, hs⟩, ⟨k, hk⟩⟩ ⟨⟨t, ht⟩, ⟨l, hl⟩⟩ h
      have h : s + k = t + l := h
      have hk : k + k = 0 := hk
      have hl : l + l = 0 := hl
      have hst : s + s = t + t := by
        have : (s + k) + (s + k) = (t + l) + (t + l) := by rw [h]
        calc s + s = (s + k) + (s + k) - (k + k) := by abel
          _ = (t + l) + (t + l) - (l + l) := by rw [this, hk, hl]
          _ = _ := by abel
      have e := no_half hC (mem_erase.1 hs).2 (mem_erase.1 ht).2 (mem_erase.1 hs).1 (mem_erase.1 ht).1 hst
      subst e
      have e' := add_left_cancel h
      subst e'
      rfl
    have := Nat.card_le_card_of_injective _ this
    have e : Nat.card (S.erase 0 : Finset A) = #(S.erase 0) := by
      rw [Nat.card_eq_fintype_card, Fintype.card_coe]
    rw [Nat.card_prod, e, Nat.card_eq_fintype_card (α := A)] at this
    exact this
  let _ : Fintype (A ⧸ R) := Fintype.ofFinite _
  have hS1 : (#S : ℝ) - 1 ≤ #(S.erase 0) := by
    have := pred_card_le_card_erase (s := S) (a := (0 : A))
    have : #S ≤ #(S.erase 0) + 1 := by omega
    have : (#S : ℝ) ≤ #(S.erase 0) + 1 := by exact_mod_cast this
    linarith
  have hq : (Fintype.card (A ⧸ R) : ℝ) ≤ 4 * √n := by
    rw [← Nat.card_eq_fintype_card, hker]
    have h1 : (#(S.erase 0) : ℝ) * (Nat.card φ.ker : ℝ) ≤ n := by rw [hn]; exact_mod_cast hinj
    have h2 : √n / 4 ≤ #(S.erase 0) := by linarith
    have h3 := mul_le_mul_of_nonneg_right h2 (Nat.cast_nonneg (α := ℝ) (Nat.card φ.ker))
    have h4 : √n * (Nat.card φ.ker : ℝ) ≤ √n * (4 * √n) := by nlinarith
    exact le_of_mul_le_mul_left h4 hr
  -- remove the elements of `S` that are doubles
  classical
  let S' := S.filter fun s => s ∉ R
  have hS' : #S ≤ #S' + 2 := by
    have h1 : #(S.filter fun s => s ∈ R) ≤ 2 := by
      by_contra h
      obtain ⟨a, b, c, ha, hb, hc, hab, hac, hbc⟩ := two_lt_card_iff.1 (not_le.1 h)
      have ha := mem_filter.1 ha
      have hb := mem_filter.1 hb
      have hc := mem_filter.1 hc
      obtain ⟨w, hw⟩ := R.add_mem (R.add_mem ha.2 hb.2) hc.2
      exact no_triple hT ha.1 hb.1 hc.1 hab hbc hac.symm w hw.symm
    have h2 : S ⊆ (S.filter fun s => s ∈ R) ∪ S' := fun s hs => by
      by_cases h : s ∈ R
      · exact mem_union_left _ (mem_filter.2 ⟨hs, h⟩)
      · exact mem_union_right _ (mem_filter.2 ⟨hs, h⟩)
    have h3 := (card_le_card h2).trans (card_union_le _ _)
    omega
  have hsub : ∀ {x y}, (sumGraph S').Adj x y → (sumGraph S).Adj x y := fun h =>
    ⟨h.1, (mem_filter.1 h.2).1⟩
  have key := hN A hA1 (sumGraph S')
    (fun u v h => (card_le_card fun z hz => by
      have := (mem_filter.1 hz).2
      exact mem_filter.2 ⟨mem_univ _, hsub this.1, hsub this.2⟩).trans (hC u v h))
    (A ⧸ R) (fun x => (x : A ⧸ R)) hq (by
      intro u v u' v' u'' v'' a b c h1 h2 h3
      have ha := mem_filter.1 a.2
      have hb := mem_filter.1 b.2
      have hc := mem_filter.1 c.2
      have h1 : -v + u' ∈ R := QuotientAddGroup.eq.1 h1
      have h2 : -v' + u'' ∈ R := QuotientAddGroup.eq.1 h2
      have h3 : -v'' + u ∈ R := QuotientAddGroup.eq.1 h3
      have db : ∀ x, x + x ∈ R := fun x => ⟨x, rfl⟩
      have hs : (u + v) + (u' + v') + (u'' + v'') ∈ R := by
        have : (u + v) + (u' + v') + (u'' + v'') = (-v + u') + (v + v) + ((-v' + u'') + (v' + v'))
            + ((-v'' + u) + (v'' + v'')) := by abel
        rw [this]
        exact R.add_mem (R.add_mem (R.add_mem h1 (db _)) (R.add_mem h2 (db _))) (R.add_mem h3 (db _))
      have n1 : u + v ≠ u' + v' := fun e => hc.2 (by
        rw [e] at hs; simpa using R.sub_mem hs (db (u' + v')))
      have n2 : u' + v' ≠ u'' + v'' := fun e => ha.2 (by
        rw [e, add_assoc] at hs; simpa using R.sub_mem hs (db (u'' + v'')))
      have n3 : u'' + v'' ≠ u + v := fun e => hb.2 (by
        rw [e] at hs
        have := R.sub_mem hs (db (u + v))
        have e2 : u + v + (u' + v') + (u + v) - (u + v + (u + v)) = u' + v' := by abel
        rwa [e2] at this)
      obtain ⟨w, hw⟩ := hs
      exact no_triple hT ha.1 hb.1 hc.1 n1 n2 n3 w hw.symm)
  have hdeg : ∀ v, (#S' : ℝ) - 1 ≤ ((sumGraph S').degree v : ℝ) := by
    intro v
    have h1 : #S' ≤ (sumGraph S').degree v + 1 := by
      rw [← dT_univ, dT]
      have h2 : (S'.image fun s => s - v) ⊆ insert v (univ.filter ((sumGraph S').Adj v)) := by
        intro y hy
        obtain ⟨s, hs, rfl⟩ := mem_image.1 hy
        by_cases h : v = s - v
        · rw [← h]; exact mem_insert_self _ _
        · exact mem_insert_of_mem (mem_filter.2 ⟨mem_univ _, h, by
            change v + (s - v) ∈ S'; rwa [add_sub_cancel]⟩)
      have h3 := (card_le_card h2).trans (card_insert_le _ _)
      rwa [card_image_of_injective _ sub_left_injective] at h3
    have : (#S' : ℝ) ≤ (sumGraph S').degree v + 1 := by exact_mod_cast h1
    linarith
  have h5 : n * ((#S : ℝ) - 3) ≤ ∑ v, ((sumGraph S').degree v : ℝ) := by
    have h6 : (#S : ℝ) ≤ #S' + 2 := by exact_mod_cast hS'
    calc n * ((#S : ℝ) - 3) = ∑ _v : A, ((#S : ℝ) - 3) := by simp [hn]; ring
      _ ≤ _ := sum_le_sum fun v _ => by linarith [hdeg v]
  have h7 : n * ((#S : ℝ) - 3) ≤ n * ((1 / √2 + ε / 2) * √n) := by
    refine (h5.trans key).trans (le_of_eq ?_); ring
  have h8 := le_of_mul_le_mul_left h7 hn0
  nlinarith

end GirthCap


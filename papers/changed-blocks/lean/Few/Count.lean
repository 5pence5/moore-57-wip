import Mathlib

/-!
# How many blocks must change

Two lists of blocks with the same pair counts. `few`: if the blocks of the first list have at least
`M (q^2+q+1)` points, two blocks share at most `M` points, every point lies on at most `q^2` changed
blocks and `3 ≤ q`, then no block changes or some list changes in at least `(q+1)(q^2+1)` blocks.
-/

namespace Few

open Finset

set_option linter.unusedSectionVars false

variable {α ι κ : Type*} [DecidableEq α] [DecidableEq ι] [DecidableEq κ]

/-- Blocks on a point. -/
def deg (T : ι → Finset α) (I : Finset ι) (x : α) : ℕ := #{i ∈ I | x ∈ T i}

/-- A set `D` in which every two points are joined by a block, with no block containing `D`. -/
theorem shape (T : ι → Finset α) (I : Finset ι) (D : Finset α) (M : ℕ) (h0 : D.Nonempty)
    (hM : ∀ i ∈ I, ∀ j ∈ I, i ≠ j → #(T i ∩ T j) ≤ M)
    (hp : ∀ x ∈ D, ∀ y ∈ D, ∃ i ∈ I, x ∈ T i ∧ y ∈ T i) (hn : ∀ i ∈ I, ¬ D ⊆ T i) :
    ∃ L ⊆ D, L.Nonempty ∧ #L < #D ∧ (∀ z ∈ D, #D - 1 ≤ deg T I z * (#L - 1)) ∧
      ∀ z ∈ D \ L, #L ≤ deg T I z * M := by
  obtain ⟨x0, hx0⟩ := h0
  obtain ⟨i0, hi0, h1, -⟩ := hp x0 hx0 x0 hx0
  obtain ⟨b, hb, hmax⟩ := exists_max_image I (fun i => #(D ∩ T i)) ⟨i0, hi0⟩
  refine ⟨D ∩ T b, inter_subset_left, ?_, ?_, fun z hz => ?_, fun z hz => ?_⟩
  · exact card_pos.1 (lt_of_lt_of_le (card_pos.2 ⟨x0, mem_inter.2 ⟨hx0, h1⟩⟩) (hmax i0 hi0))
  · exact card_lt_card ⟨inter_subset_left, fun h => hn b hb (h.trans inter_subset_right)⟩
  · have cov : D.erase z ⊆ {i ∈ I | z ∈ T i}.biUnion fun i => (D ∩ T i).erase z := by
      intro y hy
      obtain ⟨hyz, hy⟩ := mem_erase.1 hy
      obtain ⟨i, hi, h1, h2⟩ := hp z hz y hy
      exact mem_biUnion.2 ⟨i, by simp [hi, h1], by simp [hyz, hy, h2]⟩
    have h1 := (card_le_card cov).trans (card_biUnion_le_card_mul _ _ (#(D ∩ T b) - 1) fun i hi => by
      rw [mem_filter] at hi
      rw [card_erase_of_mem (by simp [hz, hi.2])]
      exact Nat.sub_le_sub_right (hmax i hi.1) 1)
    rwa [card_erase_of_mem hz] at h1
  · rw [mem_sdiff, mem_inter, not_and] at hz
    have cov : D ∩ T b ⊆ {i ∈ I | z ∈ T i}.biUnion fun i => if i = b then ∅ else T b ∩ T i := by
      intro y hy
      obtain ⟨hy, hyb⟩ := mem_inter.1 hy
      obtain ⟨i, hi, h1, h2⟩ := hp z hz.1 y hy
      have : i ≠ b := fun h => hz.2 hz.1 (h ▸ h1)
      exact mem_biUnion.2 ⟨i, by simp [hi, h1], by simp [this, hyb, h2]⟩
    refine (card_le_card cov).trans (card_biUnion_le_card_mul _ _ _ fun i hi => ?_)
    split_ifs with h
    · simp
    · exact hM b hb i (mem_filter.1 hi).1 (Ne.symm h)

/-- Blocks of a linear list meet one of its blocks seldom. -/
theorem upper (T : ι → Finset α) (I : Finset ι) (M : ℕ) {d : ι} (hd : d ∈ I)
    (hM : ∀ i ∈ I, ∀ j ∈ I, i ≠ j → #(T i ∩ T j) ≤ M) :
    ∑ z ∈ T d, deg T I z ≤ #(T d) + M * (#I - 1) := by
  have h1 : ∑ z ∈ T d, deg T I z = ∑ i ∈ I, #(T d ∩ T i) := by
    simp_rw [deg, card_filter]; rw [sum_comm]
    refine sum_congr rfl fun i _ => ?_
    rw [← card_filter, filter_mem_eq_inter]
  rw [h1, ← add_sum_erase _ _ hd, inter_self]
  refine Nat.add_le_add_left ((sum_le_card_nsmul _ _ M fun i hi => ?_).trans ?_) _
  · exact hM d hd i (mem_erase.1 hi).2 (mem_erase.1 hi).1.symm
  · rw [card_erase_of_mem hd, smul_eq_mul, mul_comm]

/-- The sum of the degrees, from lower bounds on and off `L`. -/
theorem sum_low {D L : Finset α} (hL : L ⊆ D) (t : α → ℕ) (u v : ℕ) (hu : ∀ z ∈ L, u ≤ t z)
    (hv : ∀ z ∈ D \ L, v ≤ t z) : #L * u + (#D - #L) * v ≤ ∑ z ∈ D, t z := by
  rw [← sum_sdiff hL, ← card_sdiff_of_subset hL, add_comm]
  exact add_le_add (by simpa using card_nsmul_le_sum _ _ _ hv) (by simpa using card_nsmul_le_sum _ _ _ hu)

theorem ar1 {q g : ℕ} (hq : 3 ≤ q) (h1 : q + 2 ≤ g) (h2 : g < q ^ 2) :
    q ^ 3 + q ^ 2 + q + g * g ≤ (q ^ 2 + q + 1) * g := by
  zify at *
  have h3 : (0 : ℤ) ≤ (g - (q + 2)) * (q ^ 2 - 1 - g) := mul_nonneg (by linarith) (by linarith)
  nlinarith

theorem ar2 {q M l e : ℕ} (hq : 3 ≤ q) (h1 : l ≤ q ^ 2 * M) (h2 : M * (q ^ 2 + q + 1) ≤ l + e) :
    l + e + M * (q ^ 3 + q ^ 2 + q) ≤ e * q ^ 2 + l * 2 := by
  zify at *
  have hq2 : (9 : ℤ) ≤ q ^ 2 := by nlinarith
  have h3 : (0 : ℤ) ≤ (q ^ 2 * M - l) * (q ^ 2 - 2) := mul_nonneg (by linarith) (by linarith)
  have h4 : (0 : ℤ) ≤ (l + e - M * (q ^ 2 + q + 1)) * (q ^ 2 - 1) := mul_nonneg (by linarith) (by linarith)
  have h5 : (0 : ℤ) ≤ M * (q ^ 2 - 2 * q - 1) := mul_nonneg (by positivity) (by nlinarith)
  nlinarith

/-- The arithmetic of the main theorem. -/
theorem arith {D L : Finset α} (hL : L ⊆ D) (h0 : L.Nonempty) (h1 : #L < #D) (t : α → ℕ) {q M : ℕ}
    (hq : 3 ≤ q) (hM : 1 ≤ M) (hD : M * (q ^ 2 + q + 1) ≤ #D) (ht : ∀ z ∈ D, t z ≤ q ^ 2)
    (ha : ∀ z ∈ D, #D - 1 ≤ t z * (#L - 1)) (ho : ∀ z ∈ D \ L, #L ≤ t z * M) :
    #D + M * (q ^ 3 + q ^ 2 + q) ≤ ∑ z ∈ D, t z := by
  have hc : 1 ≤ #L := card_pos.2 h0
  obtain ⟨c, hcL⟩ : ∃ c, #L = c + 1 := ⟨#L - 1, by omega⟩
  obtain ⟨n, hn⟩ : ∃ n, #D = n + 1 := ⟨#D - 1, by omega⟩
  by_cases hA : #L ≤ M * (q + 1)
  · have h2 : ∀ z ∈ D, q + 1 ≤ t z := fun z hz => by
      by_contra h
      have h3 := ha z hz
      rw [hcL, hn] at h3
      simp only [Nat.add_sub_cancel] at h3
      have h4 : t z * c ≤ q * c := Nat.mul_le_mul_right _ (by omega)
      have h5 : q * (c + 1) ≤ q * (M * (q + 1)) := Nat.mul_le_mul_left _ (by omega)
      nlinarith
    have h3 : #D * (q + 1) ≤ ∑ z ∈ D, t z := by simpa using card_nsmul_le_sum _ _ _ h2
    nlinarith [Nat.mul_le_mul_right q hD]
  push Not at hA
  obtain ⟨z0, hz0⟩ : (D \ L).Nonempty := card_pos.1 (by rw [card_sdiff_of_subset hL]; omega)
  have hz1 := (mem_sdiff.1 hz0).1
  -- the least degree off `L`
  obtain ⟨z1, hz1', hmin⟩ := exists_min_image (D \ L) t ⟨z0, hz0⟩
  have hg2 := ht z1 (mem_sdiff.1 hz1').1
  have hgc : #L ≤ t z1 * M := ho z1 hz1'
  generalize t z1 = g at hmin hg2 hgc
  have hg1 : q + 2 ≤ g := by
    by_contra h
    have : g * M ≤ (q + 1) * M := Nat.mul_le_mul_right _ (by omega)
    nlinarith
  have hon : ∀ z ∈ D, 2 ≤ t z ∧ #D ≤ t z * #L := fun z hz => by
    have h3 := ha z hz
    rw [hcL, hn] at h3 ⊢
    simp only [Nat.add_sub_cancel] at h3
    have h5 : 2 ≤ t z := by
      by_contra h
      have : t z * c ≤ 1 * c := Nat.mul_le_mul_right _ (by omega)
      omega
    exact ⟨h5, by nlinarith⟩
  have off : (#D - #L) * g ≤ ∑ z ∈ D \ L, t z := by
    rw [← card_sdiff_of_subset hL]; simpa using card_nsmul_le_sum _ _ _ hmin
  have spl : ∑ z ∈ D \ L, t z + ∑ z ∈ L, t z = ∑ z ∈ D, t z := sum_sdiff hL
  obtain ⟨e, he⟩ : ∃ e, #D = #L + e := ⟨#D - #L, by omega⟩
  have he' : #D - #L = e := by omega
  rw [he'] at off
  rcases Nat.lt_or_ge g (q ^ 2) with hlt | hge
  · have h3 : #D ≤ ∑ z ∈ L, t z := by
      have : #L * #D ≤ (∑ z ∈ L, t z) * #L := by
        rw [sum_mul]; simpa using card_nsmul_le_sum L (fun z => t z * #L) _ fun z hz => (hon z (hL hz)).2
      rw [mul_comm] at this
      exact Nat.le_of_mul_le_mul_right this hc
    have h4 : M * (q ^ 3 + q ^ 2 + q) ≤ e * g := by
      have h5 : M * (q ^ 2 + q + 1) ≤ g * M + e := by omega
      have h6 := ar1 hq hg1 hlt
      have h7 := Nat.mul_le_mul_right g h5
      have h8 := Nat.mul_le_mul_left M h6
      nlinarith
    omega
  · have hgq : g = q ^ 2 := by omega
    rw [hgq] at off hgc
    have h3 : #L * 2 ≤ ∑ z ∈ L, t z := by
      simpa using card_nsmul_le_sum L t _ fun z hz => (hon z (hL hz)).1
    have h4 := ar2 (M := M) (l := #L) (e := e) hq hgc (by omega)
    omega

/-- Changed blocks of the first list. -/
def new (T : ι → Finset α) (T' : κ → Finset α) (I : Finset ι) (I' : Finset κ) : Finset ι :=
  {i ∈ I | ∀ j ∈ I', T' j ≠ T i}

theorem new_sub (T : ι → Finset α) (T' : κ → Finset α) (I : Finset ι) (I' : Finset κ) :
    new T T' I I' ⊆ I := filter_subset _ _

theorem mem_new {T : ι → Finset α} {T' : κ → Finset α} {I : Finset ι} {I' : Finset κ} {i : ι} :
    i ∈ new T T' I I' ↔ i ∈ I ∧ ∀ j ∈ I', T' j ≠ T i := mem_filter

theorem count_old (T : ι → Finset α) (T' : κ → Finset α) (I : Finset ι) (I' : Finset κ)
    (i1 : ∀ i ∈ I, ∀ j ∈ I, T i = T j → i = j)
    (i2 : ∀ i ∈ I', ∀ j ∈ I', (∃ k ∈ I, T k = T' i) → T' i = T' j → i = j)
    (p : Finset α → Prop) [DecidablePred p] :
    #{i ∈ I | p (T i) ∧ ¬ ∀ j ∈ I', T' j ≠ T i} = #{j ∈ I' | p (T' j) ∧ ¬ ∀ i ∈ I, T i ≠ T' j} := by
  have key : ∀ i ∈ I, (¬ ∀ j ∈ I', T' j ≠ T i) → ∃ j ∈ I', T' j = T i := fun i _ h => by
    push Not at h; exact h
  refine card_bij (fun i hi => (key i (mem_filter.1 hi).1 (mem_filter.1 hi).2.2).choose) ?_ ?_ ?_
  · intro i hi
    have h := (key i (mem_filter.1 hi).1 (mem_filter.1 hi).2.2).choose_spec
    refine mem_filter.2 ⟨h.1, by rw [h.2]; exact (mem_filter.1 hi).2.1, fun h2 => h2 i (mem_filter.1 hi).1 h.2.symm⟩
  · intro i hi j hj e
    have h := (key i (mem_filter.1 hi).1 (mem_filter.1 hi).2.2).choose_spec
    have h' := (key j (mem_filter.1 hj).1 (mem_filter.1 hj).2.2).choose_spec
    exact i1 i (mem_filter.1 hi).1 j (mem_filter.1 hj).1 (by rw [← h.2, ← h'.2]; exact congrArg T' e)
  · intro j hj
    obtain ⟨hj1, hj2, hj3⟩ := mem_filter.1 hj
    push Not at hj3
    obtain ⟨i, hi, e⟩ := hj3
    have hm : i ∈ {i ∈ I | p (T i) ∧ ¬ ∀ j ∈ I', T' j ≠ T i} :=
      mem_filter.2 ⟨hi, by rw [e]; exact hj2, fun h => h j hj1 e.symm⟩
    refine ⟨i, hm, ?_⟩
    have h := (key i (mem_filter.1 hm).1 (mem_filter.1 hm).2.2).choose_spec
    exact i2 _ h.1 j hj1 ⟨i, hi, h.2.symm⟩ (h.2.trans e)

/-- The changed parts of two lists with the same pair counts have the same pair counts. -/
theorem count_new (T : ι → Finset α) (T' : κ → Finset α) (I : Finset ι) (I' : Finset κ)
    (i1 : ∀ i ∈ I, ∀ j ∈ I, T i = T j → i = j)
    (i2 : ∀ i ∈ I', ∀ j ∈ I', (∃ k ∈ I, T k = T' i) → T' i = T' j → i = j)
    (p : Finset α → Prop) [DecidablePred p] (h : #{i ∈ I | p (T i)} = #{j ∈ I' | p (T' j)}) :
    #{i ∈ new T T' I I' | p (T i)} = #{j ∈ new T' T I' I | p (T' j)} := by
  have h1 := count_old T T' I I' i1 i2 p
  have h2 := card_filter_add_card_filter_not (s := {i ∈ I | p (T i)}) (fun i => ∀ j ∈ I', T' j ≠ T i)
  have h3 := card_filter_add_card_filter_not (s := {j ∈ I' | p (T' j)}) (fun j => ∀ i ∈ I, T i ≠ T' j)
  simp only [filter_filter] at h2 h3
  have e1 : {i ∈ new T T' I I' | p (T i)} = {i ∈ I | p (T i) ∧ ∀ j ∈ I', T' j ≠ T i} := by
    ext i; simp only [new, mem_filter]; tauto
  have e2 : {j ∈ new T' T I' I | p (T' j)} = {j ∈ I' | p (T' j) ∧ ∀ i ∈ I, T i ≠ T' j} := by
    ext i; simp only [new, mem_filter]; tauto
  rw [e1, e2]; omega

/-- **From a changed block to a count.** `f` is any lower bound for `∑ (deg - 1)` over a set of at
least `n` pairwise joined points that is in no block. -/
theorem general (T : ι → Finset α) (T' : κ → Finset α) (I : Finset ι) (I' : Finset κ) {n m M f : ℕ}
    (hn : M < n) (hs : ∀ i ∈ I, n ≤ #(T i))
    (hM : ∀ i ∈ I, ∀ j ∈ I, i ≠ j → #(T i ∩ T j) ≤ M)
    (hM' : ∀ i ∈ I', ∀ j ∈ I', i ≠ j → #(T' i ∩ T' j) ≤ M)
    (hc : ∀ x y, #{i ∈ I | x ∈ T i ∧ y ∈ T i} = #{j ∈ I' | x ∈ T' j ∧ y ∈ T' j})
    (hm : ∀ x, deg T (new T T' I I') x ≤ m)
    (hf : ∀ (D L : Finset α) (t : α → ℕ), ((∃ i ∈ I, T i = D) ∨ ∃ i ∈ I', T' i = D) → L ⊆ D → L.Nonempty → #L < #D → n ≤ #D → (∀ z ∈ D, t z ≤ m) →
      (∀ z ∈ D, #D - 1 ≤ t z * (#L - 1)) → (∀ z ∈ D \ L, #L ≤ t z * M) → #D + M * f ≤ ∑ z ∈ D, t z)
    (hM0 : 1 ≤ M) :
    (new T T' I I' = ∅) ∨ f < #(new T T' I I') ∨ f < #(new T' T I' I) := by
  by_contra! hcon
  obtain ⟨hne, hc1, hc2⟩ := hcon
  have i1 : ∀ i ∈ I, ∀ j ∈ I, T i = T j → i = j := fun i hi j hj e => by
    by_contra h
    have := hM i hi j hj h
    rw [e, inter_self] at this
    have := hs j hj; omega
  have i2 : ∀ i ∈ I', ∀ j ∈ I', (∃ k ∈ I, T k = T' i) → T' i = T' j → i = j := by
    rintro i hi j hj ⟨k, hk, e1⟩ e
    by_contra h
    have := hM' i hi j hj h
    rw [← e, inter_self, ← e1] at this
    have := hs k hk; omega
  have C : ∀ x y, #{i ∈ new T T' I I' | x ∈ T i ∧ y ∈ T i} = #{j ∈ new T' T I' I | x ∈ T' j ∧ y ∈ T' j} :=
    fun x y => count_new T T' I I' i1 i2 (fun s => x ∈ s ∧ y ∈ s) (hc x y)
  have Cd : ∀ x, deg T (new T T' I I') x = deg T' (new T' T I' I) x := fun x => by simpa [deg] using C x x
  have J : ∀ x y, (∃ i ∈ new T T' I I', x ∈ T i ∧ y ∈ T i) ↔ ∃ j ∈ new T' T I' I, x ∈ T' j ∧ y ∈ T' j := by
    intro x y
    have e1 : (∃ i ∈ new T T' I I', x ∈ T i ∧ y ∈ T i) ↔ 0 < #{i ∈ new T T' I I' | x ∈ T i ∧ y ∈ T i} := by
      rw [card_pos]; simp [Finset.Nonempty, mem_filter]
    have e2 : (∃ i ∈ new T' T I' I, x ∈ T' i ∧ y ∈ T' i) ↔ 0 < #{i ∈ new T' T I' I | x ∈ T' i ∧ y ∈ T' i} := by
      rw [card_pos]; simp [Finset.Nonempty, mem_filter]
    rw [e1, e2, C]
  have sub : new T T' I I' ⊆ I := filter_subset _ _
  have sub' : new T' T I' I ⊆ I' := filter_subset _ _
  obtain ⟨d, hd⟩ := hne
  by_cases hin : ∃ j ∈ new T' T I' I, T d ⊆ T' j
  · obtain ⟨j, hj, hdj⟩ := hin
    have hbig : n ≤ #(T' j) := (hs d (sub hd)).trans (card_le_card hdj)
    have hout : ∀ i ∈ new T T' I I', ¬ T' j ⊆ T i := fun i hi h => by
      have : d = i := by
        by_contra hne
        have h1 := hM d (sub hd) i (sub hi) hne
        rw [inter_eq_left.2 (hdj.trans h)] at h1
        have := hs d (sub hd); omega
      subst this
      exact (mem_filter.1 hi).2 j (sub' hj) (h.antisymm hdj)
    obtain ⟨L, l1, l2, l3, l4, l5⟩ := shape T (new T T' I I') (T' j) M (card_pos.1 (by omega))
      (fun a ha b hb => hM a (sub ha) b (sub hb)) (fun x hx y hy => (J x y).2 ⟨j, hj, hx, hy⟩) hout
    have h1 := hf _ L _ (.inr ⟨j, sub' hj, rfl⟩) l1 l2 l3 hbig (fun z _ => hm z) l4 l5
    have h2 := upper T' (new T' T I' I) M hj fun a ha b hb => hM' a (sub' ha) b (sub' hb)
    simp_rw [← Cd] at h2
    have h3 : M * f ≤ M * (#(new T' T I' I) - 1) := by omega
    have h4 := Nat.le_of_mul_le_mul_left h3 hM0
    have := card_pos.2 ⟨j, hj⟩
    omega
  · push Not at hin
    have hbig := hs d (sub hd)
    obtain ⟨L, l1, l2, l3, l4, l5⟩ := shape T' (new T' T I' I) (T d) M (card_pos.1 (by omega))
      (fun a ha b hb => hM' a (sub' ha) b (sub' hb)) (fun x hx y hy => (J x y).1 ⟨d, hd, hx, hy⟩) hin
    simp_rw [← Cd] at l4 l5
    have h1 := hf _ L _ (.inl ⟨d, sub hd, rfl⟩) l1 l2 l3 hbig (fun z _ => hm z) l4 l5
    have h2 := upper T (new T T' I I') M hd fun a ha b hb => hM a (sub ha) b (sub hb)
    have h3 : M * f ≤ M * (#(new T T' I I') - 1) := by omega
    have h4 := Nat.le_of_mul_le_mul_left h3 hM0
    have := card_pos.2 ⟨d, hd⟩
    omega

/-- **Main theorem.** -/
theorem few (T : ι → Finset α) (T' : κ → Finset α) (I : Finset ι) (I' : Finset κ) {q M : ℕ}
    (hq : 3 ≤ q) (hM0 : 1 ≤ M) (hs : ∀ i ∈ I, M * (q ^ 2 + q + 1) ≤ #(T i))
    (hM : ∀ i ∈ I, ∀ j ∈ I, i ≠ j → #(T i ∩ T j) ≤ M)
    (hM' : ∀ i ∈ I', ∀ j ∈ I', i ≠ j → #(T' i ∩ T' j) ≤ M)
    (hc : ∀ x y, #{i ∈ I | x ∈ T i ∧ y ∈ T i} = #{j ∈ I' | x ∈ T' j ∧ y ∈ T' j})
    (hm : ∀ x, deg T (new T T' I I') x ≤ q ^ 2) :
    (new T T' I I' = ∅) ∨ (q + 1) * (q ^ 2 + 1) ≤ #(new T T' I I') ∨
      (q + 1) * (q ^ 2 + 1) ≤ #(new T' T I' I) := by
  have h := general T T' I I' (f := q ^ 3 + q ^ 2 + q) (by nlinarith) hs hM hM' hc hm
    (fun D L t _ h1 h2 h3 h4 h5 h6 h7 => arith h1 h2 h3 t hq hM0 h4 h5 h6 h7) hM0
  have e : (q + 1) * (q ^ 2 + 1) = q ^ 3 + q ^ 2 + q + 1 := by ring
  rw [e]; exact h

end Few

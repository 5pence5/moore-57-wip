import LevelThree.Main

open Finset Matrix

namespace LevelThree

set_option linter.unusedSectionVars false

variable {P L : Type*} [Fintype P] [Fintype L] [DecidableEq P] [DecidableEq L]
  {k l : ℕ} {M : Matrix P L ℤ}

namespace IsLevelThree

lemma gram_self (h : IsLevelThree k l M) (p : P) : (M * Mᵀ) p p = k := by
  rw [← h.row p, Matrix.mul_apply, card_filter]
  push_cast
  refine Finset.sum_congr rfl fun b _ => ?_
  rcases h.entry p b with h1 | h1 | h1 <;> simp [Matrix.transpose_apply, h1]

lemma gram_of_common (h : IsLevelThree k l M) {p q : P} (hpq : p ≠ q) {b : L}
    (hp : M p b ≠ 0) (hq : M q b ≠ 0) : (M * Mᵀ) p q = M p b * M q b := by
  rw [Matrix.mul_apply, Finset.sum_eq_single b]
  · rfl
  · intro b' _ hb'
    by_contra hc
    rw [Matrix.transpose_apply] at hc
    exact hb' (h.girth p q b' b hpq (left_ne_zero_of_mul hc) (right_ne_zero_of_mul hc) hp hq)
  · simp

lemma exists_common {p q : P} (hG : (M * Mᵀ) p q ≠ 0) : ∃ b, M p b ≠ 0 ∧ M q b ≠ 0 := by
  rw [Matrix.mul_apply] at hG
  obtain ⟨b, _, hb⟩ := Finset.exists_ne_zero_of_sum_ne_zero hG
  exact ⟨b, left_ne_zero_of_mul hb, right_ne_zero_of_mul hb⟩

lemma gram_sq (h : IsLevelThree k l M) :
    (M * Mᵀ) * (M * Mᵀ) = ((k : ℤ) + l - 1) • (M * Mᵀ) := by
  rw [← Matrix.mul_assoc, h.cubic, Matrix.smul_mul]

/-- The number of points is a multiple of `(k+l-1)/gcd(k, k+l-1)`. -/
theorem dvd_card (h : IsLevelThree k l M) (hN : 2 ≤ k + l) :
    (k + l - 1) ∣ Fintype.card P * k := by
  set N : ℕ := k + l - 1 with hNdef
  have hN0 : (N : ℚ) ≠ 0 := by
    have : 0 < N := by omega
    positivity
  have hNZ : ((k : ℤ) + l - 1) = (N : ℤ) := by omega
  let G : Matrix P P ℚ := (M * Mᵀ).map (Int.cast : ℤ → ℚ)
  have hG : G * G = (N : ℚ) • G := by
    have h1 := congrArg (fun X : Matrix P P ℤ => X.map (Int.castRingHom ℚ)) h.gram_sq
    simp only [Matrix.map_mul] at h1
    rw [hNZ] at h1
    ext i j
    have h2 := congrFun (congrFun h1 i) j
    simp only [Matrix.map_apply, Matrix.smul_apply, smul_eq_mul, map_mul, Int.coe_castRingHom,
      Int.cast_natCast] at h2
    have e : G = M.map (Int.cast : ℤ → ℚ) * Mᵀ.map (Int.cast : ℤ → ℚ) :=
      Matrix.map_mul (f := Int.castRingHom ℚ)
    rw [Matrix.smul_apply, smul_eq_mul]
    change _ = (N : ℚ) * ((M * Mᵀ) i j : ℤ)
    rw [e, h2]
    push_cast
    rfl
  let f : (P → ℚ) →ₗ[ℚ] (P → ℚ) := Matrix.toLin' ((N : ℚ)⁻¹ • G)
  have hf : IsIdempotentElem f := by
    change f * f = f
    rw [Module.End.mul_eq_comp, ← Matrix.toLin'_mul]
    congr 1
    rw [Matrix.smul_mul, Matrix.mul_smul, hG, smul_smul, smul_smul]
    congr 1
    field_simp
  have ht := (LinearMap.IsIdempotentElem.isProj_range f hf).trace
  rw [Matrix.trace_toLin'_eq, Matrix.trace_smul] at ht
  have hG' : G.trace = (Fintype.card P : ℚ) * k := by
    simp only [Matrix.trace, Matrix.diag_apply, G, Matrix.map_apply, h.gram_self]
    simp
  rw [hG', smul_eq_mul] at ht
  refine ⟨Module.finrank ℚ (LinearMap.range f), ?_⟩
  have : (Fintype.card P : ℚ) * k = N * Module.finrank ℚ (LinearMap.range f) := by
    rw [← ht]; field_simp
  exact_mod_cast this

/-- Points not joined to `p`. -/
def far (M : Matrix P L ℤ) (p : P) : Finset P := {q | (M * Mᵀ) p q = 0}

lemma not_self_far (h : IsLevelThree k l M) (hk : 0 < k) {p q : P} (hq : q ∈ far M p) : p ≠ q := by
  rintro rfl
  have := (mem_filter.1 hq).2
  rw [h.gram_self] at this
  omega

lemma card_points (h : IsLevelThree k l M) (hk : 0 < k) (p : P) :
    Fintype.card P = 1 + k * (l - 1) + #(far M p) := by
  have h1 : #(far M p) + #({q | (M * Mᵀ) p q ≠ 0} : Finset P) = Fintype.card P := by
    rw [far, ← card_univ]; exact card_filter_add_card_filter_not _
  have h2 : ({q | (M * Mᵀ) p q ≠ 0} : Finset P) =
      insert p (({b | M p b ≠ 0} : Finset L).biUnion
        fun b => ({q | M q b ≠ 0} : Finset P).erase p) := by
    ext q
    simp only [mem_filter, mem_univ, true_and, mem_insert, mem_biUnion, mem_erase]
    constructor
    · intro hq
      by_cases hpq : q = p
      · exact Or.inl hpq
      · obtain ⟨b, hb, hb'⟩ := exists_common hq
        exact Or.inr ⟨b, hb, hpq, hb'⟩
    · rintro (rfl | ⟨b, hb, hpq, hb'⟩)
      · rw [h.gram_self]; omega
      · rw [h.gram_of_common (Ne.symm hpq) hb hb']; exact mul_ne_zero hb hb'
  have h3 : #({q | (M * Mᵀ) p q ≠ 0} : Finset P) = k * (l - 1) + 1 := by
    rw [h2, card_insert_of_notMem (by simp), card_biUnion, Finset.sum_congr rfl, sum_const, h.row p,
      smul_eq_mul]
    · intro b hb
      rw [card_erase_of_mem (by simpa using hb), h.col b]
    · intro b hb b' hb' hne
      refine disjoint_left.2 fun q hq hq' => hne ?_
      simp only [mem_erase, mem_filter, mem_univ, true_and, coe_filter, Set.mem_setOf_eq] at hq hq' hb hb'
      exact h.girth p q b b' (Ne.symm hq.1) hb hq.2 hb' hq'.2
  omega

/-- On a line missing `p`, the number of points joined to `p` is even. -/
lemma even_near (h : IsLevelThree k l M) {p : P} {b : L} (hb : M p b = 0) :
    Even #({q | M q b ≠ 0 ∧ (M * Mᵀ) p q ≠ 0} : Finset P) := by
  have h1 := congrFun (congrFun h.cubic p) b
  rw [Matrix.smul_apply, hb, smul_zero, Matrix.mul_apply] at h1
  have h2 := congrArg (Int.cast : ℤ → ZMod 2) h1
  push_cast at h2
  rw [← ZMod.natCast_eq_zero_iff_even, card_filter]
  push_cast
  refine Eq.trans ?_ h2
  refine Finset.sum_congr rfl fun q _ => ?_
  have e : ∀ x : ℤ, x = 1 ∨ x = -1 → (x : ZMod 2) = 1 := by
    rintro x (rfl | rfl) <;> decide
  by_cases hq : M q b = 0
  · simp [hq]
  by_cases hG : (M * Mᵀ) p q = 0
  · simp [hG]
  rw [ite_eq_left ⟨hq, hG⟩, e _ ((h.entry q b).resolve_left hq), mul_one]
  symm
  apply e
  have hpq : p ≠ q := by rintro rfl; exact hq hb
  obtain ⟨c, hc, hc'⟩ := exists_common hG
  rw [h.gram_of_common hpq hc hc']
  rcases (h.entry p c).resolve_left hc with h3 | h3 <;>
    rcases (h.entry q c).resolve_left hc' with h4 | h4 <;> simp [h3, h4]

lemma parity_far (h : IsLevelThree k l M) {p : P} {b : L} (hb : M p b = 0) :
    (Even #({q | M q b ≠ 0 ∧ (M * Mᵀ) p q = 0} : Finset P) ↔ Even l) := by
  have h1 := h.even_near hb
  have h2 : #({q | M q b ≠ 0 ∧ (M * Mᵀ) p q = 0} : Finset P) +
      #({q | M q b ≠ 0 ∧ (M * Mᵀ) p q ≠ 0} : Finset P) = l := by
    rw [← h.col b, ← filter_filter, ← filter_filter]
    exact card_filter_add_card_filter_not _
  rw [← h2, Nat.even_add]
  simp [h1]

/-- Lines through a point not joined to `p` miss `p`. -/
lemma miss (h : IsLevelThree k l M) (hk : 0 < k) {p q : P} (hq : q ∈ far M p) {b : L}
    (hb : M q b ≠ 0) : M p b = 0 := by
  by_contra hp
  have := (mem_filter.1 hq).2
  rw [h.gram_of_common (h.not_self_far hk hq) hp hb] at this
  exact mul_ne_zero hp hb this

/-- Lines of even size: if some point is not joined to `p`, at least `k+1` are not. -/
lemma far_even (h : IsLevelThree k l M) (hk : 0 < k) (hl : Even l) (p : P)
    (hne : (far M p).Nonempty) : k + 1 ≤ #(far M p) := by
  obtain ⟨q, hq⟩ := hne
  have hex : ∀ b : L, M q b ≠ 0 → ∃ q', q' ≠ q ∧ M q' b ≠ 0 ∧ q' ∈ far M p := by
    intro b hb
    have h1 := (h.parity_far (h.miss hk hq hb)).2 hl
    have hmem : q ∈ ({q | M q b ≠ 0 ∧ (M * Mᵀ) p q = 0} : Finset P) := by
      simpa using ⟨hb, (mem_filter.1 hq).2⟩
    have h2 : 1 < #({q | M q b ≠ 0 ∧ (M * Mᵀ) p q = 0} : Finset P) := by
      have := card_pos.2 ⟨q, hmem⟩
      obtain ⟨r, hr⟩ := h1
      omega
    obtain ⟨q', hq', hne'⟩ := exists_mem_ne h2 q
    simp only [mem_filter, mem_univ, true_and] at hq'
    exact ⟨q', hne', hq'.1, by simpa [far] using hq'.2⟩
  haveI : Nonempty P := ⟨p⟩
  choose! g hg using hex
  have h3 : k ≤ #((far M p).erase q) := by
    rw [← h.row q]
    refine card_le_card_of_injOn g ?_ ?_
    · intro b hb
      have := hg b (by simpa using hb)
      exact mem_coe.2 (mem_erase.2 ⟨this.1, this.2.2⟩)
    · intro b hb b' hb' he
      have hb := (by simpa using hb : M q b ≠ 0)
      have hb' := (by simpa using hb' : M q b' ≠ 0)
      have h1 := hg b hb
      have h2 := hg b' hb'
      exact h.girth q (g b) b b' (Ne.symm h1.1) hb h1.2.1 hb' (by rw [he]; exact h2.2.1)
  rw [card_erase_of_mem hq] at h3
  have := card_pos.2 ⟨q, hq⟩
  omega

/-- Lines of odd size: every line missing `p` has a point not joined to `p`. -/
lemma far_odd (h : IsLevelThree k l M) (hl : Odd l) (p : P) :
    Fintype.card L ≤ k + #(far M p) * k := by
  have h1 : Fintype.card L =
      #({b | M p b ≠ 0} : Finset L) + #({b | ¬ M p b ≠ 0} : Finset L) := by
    rw [← card_univ]; exact (card_filter_add_card_filter_not _).symm
  rw [h1, h.row p]
  gcongr
  calc #({b | ¬ M p b ≠ 0} : Finset L)
      ≤ #((far M p).biUnion fun q => ({b | M q b ≠ 0} : Finset L)) := by
        refine card_le_card fun b hb => ?_
        have hb : M p b = 0 := by simpa using hb
        have h2 : ¬ Even #({q | M q b ≠ 0 ∧ (M * Mᵀ) p q = 0} : Finset P) := by
          rw [h.parity_far hb]; exact Nat.not_even_iff_odd.2 hl
        have h3 : ({q | M q b ≠ 0 ∧ (M * Mᵀ) p q = 0} : Finset P).Nonempty := by
          rw [← card_pos]
          by_contra hc
          apply h2
          rw [show #({q | M q b ≠ 0 ∧ (M * Mᵀ) p q = 0} : Finset P) = 0 by omega]
          exact Even.zero
        obtain ⟨q, hq⟩ := h3
        simp only [mem_filter, mem_univ, true_and] at hq
        simp only [mem_biUnion, mem_filter, mem_univ, true_and]
        exact ⟨q, by simpa [far] using hq.2, hq.1⟩
    _ ≤ #(far M p) * k := by
        refine card_biUnion_le_card_mul _ _ _ fun q _ => (h.row q).le

lemma flags (h : IsLevelThree k l M) : Fintype.card P * k = Fintype.card L * l := by
  have h1 : ∑ p : P, #({b | M p b ≠ 0} : Finset L) = ∑ b : L, #({p | M p b ≠ 0} : Finset P) := by
    simp only [card_filter]; exact Finset.sum_comm
  simpa [h.row, h.col] using h1

/-- Renaming points and lines. -/
lemma reindex {P' L' : Type*} [Fintype P'] [Fintype L'] (h : IsLevelThree k l M)
    (e : P ≃ P') (f : L ≃ L') : IsLevelThree k l (Matrix.reindex e f M) where
  entry p b := h.entry _ _
  row p := by
    rw [← h.row (e.symm p)]
    exact card_bij (fun b _ => f.symm b)
      (fun b hb => mem_filter.2 ⟨mem_univ _, (mem_filter.1 hb).2⟩) (by simp)
      (fun b hb => ⟨f b, mem_filter.2 ⟨mem_univ _, by
        have := (mem_filter.1 hb).2
        simpa only [Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_apply_apply]
          using this⟩, by simp⟩)
  col b := by
    rw [← h.col (f.symm b)]
    exact card_bij (fun p _ => e.symm p)
      (fun p hp => mem_filter.2 ⟨mem_univ _, (mem_filter.1 hp).2⟩) (by simp)
      (fun p hp => ⟨e p, mem_filter.2 ⟨mem_univ _, by
        have := (mem_filter.1 hp).2
        simpa only [Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_apply_apply]
          using this⟩, by simp⟩)
  girth p p' b b' hp h1 h2 h3 h4 :=
    f.symm.injective (h.girth _ _ _ _ (fun hc => hp (e.symm.injective hc)) h1 h2 h3 h4)
  cubic := by
    have h1 := congrArg (Matrix.reindex e f) h.cubic
    simp only [Matrix.reindex_apply, Matrix.transpose_submatrix, Matrix.submatrix_mul_equiv,
      Matrix.submatrix_smul] at h1 ⊢
    exact h1

/-! ### Equal degrees -/

theorem dvd_card_self (h : IsLevelThree k k M) (hk : 1 ≤ k) : (2 * k - 1) ∣ Fintype.card P := by
  have h1 := h.dvd_card (by omega)
  rw [show k + k - 1 = 2 * k - 1 by omega] at h1
  refine Nat.Coprime.dvd_of_dvd_mul_right ?_ h1
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
  rw [show 2 * (j + 1) - 1 = (j + 1) + j by omega]
  simp

/-- Odd degree: at least `k²` points. -/
theorem card_ge_of_odd [Nonempty P] (h : IsLevelThree k k M) (hk : 2 ≤ k) (ho : Odd k) :
    k ^ 2 ≤ Fintype.card P := by
  obtain ⟨p⟩ := ‹Nonempty P›
  have h1 := h.card_points (by omega) p
  have h2 := h.far_odd ho p
  have h3 : Fintype.card P = Fintype.card L := Nat.eq_of_mul_eq_mul_right (by omega) h.flags
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
  simp only [Nat.add_sub_cancel] at h1
  set m := #(far M p)
  rw [← h3, h1] at h2
  have h4 : j * j ≤ j * m := by nlinarith
  have h5 : j ≤ m := Nat.le_of_mul_le_mul_left h4 (by omega)
  rw [h1]; nlinarith

/-- Even degree above two: at least `k² + 2` points. -/
theorem card_ge_of_even [Nonempty P] (h : IsLevelThree k k M) (hk : 3 ≤ k) (he : Even k) :
    k ^ 2 + 2 ≤ Fintype.card P := by
  obtain ⟨p⟩ := ‹Nonempty P›
  have h1 := h.card_points (by omega) p
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
  simp only [Nat.add_sub_cancel] at h1
  rcases (far M p).eq_empty_or_nonempty with h0 | h0
  · exfalso
    rw [h0, card_empty] at h1
    have h2 := h.dvd_card_self (by omega)
    rw [h1] at h2
    obtain ⟨c, hc⟩ := h2
    rw [show 2 * (j + 1) - 1 = 2 * j + 1 by omega] at hc
    -- 4 (j²+j+1) = (2j+1)² + 3
    have h3 : (2 * j + 1) ∣ 3 := by
      have e : 4 * (1 + (j + 1) * j + 0) = (2 * j + 1) * (2 * j + 1) + 3 := by ring
      rw [hc] at e
      exact (Nat.dvd_add_right (Dvd.intro (2 * j + 1) rfl)).1 (Dvd.intro (4 * c) (by rw [← e]; ring))
    have := Nat.le_of_dvd (by norm_num) h3
    omega
  · have h2 := h.far_even (by omega) he p h0
    rw [h1]; nlinarith

theorem three_min [Nonempty P] (h : IsLevelThree 3 3 M) : 10 ≤ Fintype.card P := by
  have h1 := h.card_ge_of_odd (by norm_num) (by decide)
  have h2 := h.dvd_card_self (by norm_num)
  omega

theorem four_min [Nonempty P] (h : IsLevelThree 4 4 M) : 21 ≤ Fintype.card P := by
  have h1 := h.card_ge_of_even (by norm_num) (by decide)
  have h2 := h.dvd_card_self (by norm_num)
  omega

theorem five_min [Nonempty P] (h : IsLevelThree 5 5 M) : 27 ≤ Fintype.card P := by
  have h1 := h.card_ge_of_odd (by norm_num) (by decide)
  have h2 := h.dvd_card_self (by norm_num)
  omega

theorem eight_min [Nonempty P] (h : IsLevelThree 8 8 M) : 75 ≤ Fintype.card P := by
  have h1 := h.card_ge_of_even (by norm_num) (by decide)
  have h2 := h.dvd_card_self (by norm_num)
  omega

end IsLevelThree

end LevelThree

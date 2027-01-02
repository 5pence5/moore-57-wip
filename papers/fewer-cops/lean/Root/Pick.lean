import Root.Diam

/-!
# Two simple random choices
-/

open Finset
open scoped Classical

set_option linter.unusedSectionVars false

namespace Nib

/-- Independent places: a sum of products below its mean. -/
lemma draw_sum {V J : Type*} [Fintype V] (π : V → ℝ) (hπ : ∀ p, 0 ≤ π p)
    (h1 : ∑ p, π p = 1) (K : ℕ) (S : Finset J) (g : J → V → ℝ)
    (h : ∑ j ∈ S, (∑ p, π p * g j p) ^ K < 1) :
    ∃ P : Fin K → V, ∑ j ∈ S, ∏ i, g j (P i) < 1 := by
  have hT : ∑ P : Fin K → V, ∏ i, π (P i) = 1 := by rw [← Fintype.sum_pow, h1, one_pow]
  have hE : ∑ P : Fin K → V, (∏ i, π (P i)) * ∑ j ∈ S, ∏ i, g j (P i)
      = ∑ j ∈ S, (∑ p, π p * g j p) ^ K := by
    simp only [mul_sum]
    rw [sum_comm]
    refine sum_congr rfl fun j _ => ?_
    rw [Fintype.sum_pow]
    exact sum_congr rfl fun P _ => (prod_mul_distrib).symm
  by_contra hcon
  push Not at hcon
  have : ∑ P : Fin K → V, (∏ i, π (P i)) * 1
      ≤ ∑ P : Fin K → V, (∏ i, π (P i)) * ∑ j ∈ S, ∏ i, g j (P i) :=
    sum_le_sum fun P _ => mul_le_mul_of_nonneg_left (hcon P) (prod_nonneg fun i _ => hπ _)
  rw [hE] at this
  simp only [mul_one, hT] at this
  linarith

/-- Each cop chooses its move by its own distribution; some choice misses at most the mean. -/
lemma pick {V : Type*} [Fintype V] {K : ℕ} (W : Fin K → V → ℝ) (h0 : ∀ i q, 0 ≤ W i q)
    (h1 : ∀ i, ∑ q, W i q = 1) (X : Finset V) (R : V → V → Prop) :
    ∃ f : Fin K → V, (∀ i, W i (f i) ≠ 0) ∧
      (#(X.filter fun u => ∀ i, ¬ R (f i) u) : ℝ)
        ≤ ∑ u ∈ X, ∏ i, ∑ q, W i q * if R q u then 0 else 1 := by
  set c := ∑ u ∈ X, ∏ i, ∑ q, W i q * if R q u then (0 : ℝ) else 1 with hc
  have hT : ∑ f : Fin K → V, ∏ i, W i (f i) = 1 := by
    have := Finset.prod_univ_sum (fun _ : Fin K => (univ : Finset V)) W
    rw [Fintype.piFinset_univ] at this
    rw [← this]; simp [h1]
  have hun : ∀ f : Fin K → V, (#(X.filter fun u => ∀ i, ¬ R (f i) u) : ℝ)
      = ∑ u ∈ X, ∏ i, if R (f i) u then (0 : ℝ) else 1 := by
    intro f
    rw [card_filter]; push_cast
    refine sum_congr rfl fun u _ => ?_
    by_cases h : ∀ i, ¬ R (f i) u
    · simp [h]
    · rw [ite_eq_right h]
      push Not at h
      obtain ⟨i, hi⟩ := h
      exact (prod_eq_zero (mem_univ i) (by simp [hi])).symm
  have hE : ∑ f : Fin K → V, (∏ i, W i (f i)) * (#(X.filter fun u => ∀ i, ¬ R (f i) u) : ℝ) = c := by
    simp only [hun, mul_sum]
    rw [sum_comm, hc]
    refine sum_congr rfl fun u _ => ?_
    have := Finset.prod_univ_sum (fun _ : Fin K => (univ : Finset V))
      (fun i q => W i q * if R q u then (0 : ℝ) else 1)
    rw [Fintype.piFinset_univ] at this
    rw [this]
    exact sum_congr rfl fun f _ => prod_mul_distrib.symm
  by_contra hcon
  push Not at hcon
  have hw0 : ∀ f : Fin K → V, 0 ≤ ∏ i, W i (f i) := fun f => prod_nonneg fun i _ => h0 _ _
  have h3 : ∀ f : Fin K → V, (∏ i, W i (f i)) * c
      ≤ (∏ i, W i (f i)) * (#(X.filter fun u => ∀ i, ¬ R (f i) u) : ℝ) := by
    intro f
    by_cases h : ∀ i, W i (f i) ≠ 0
    · exact mul_le_mul_of_nonneg_left (hcon f h).le (hw0 f)
    · push Not at h
      obtain ⟨i, hi⟩ := h
      rw [prod_eq_zero (mem_univ i) hi]; simp
  obtain ⟨f, -, hf⟩ : ∃ f ∈ (univ : Finset (Fin K → V)), 0 < ∏ i, W i (f i) := by
    by_contra h
    push Not at h
    have := sum_nonpos h
    linarith
  have h4 : (∏ i, W i (f i)) * c
      < (∏ i, W i (f i)) * (#(X.filter fun u => ∀ i, ¬ R (f i) u) : ℝ) :=
    mul_lt_mul_of_pos_left (hcon f fun i hi => by
      rw [prod_eq_zero (mem_univ i) hi] at hf; exact lt_irrefl _ hf) hf
  have h5 := sum_lt_sum (fun f _ => h3 f) ⟨f, mem_univ f, h4⟩
  rw [hE, ← sum_mul, hT, one_mul] at h5
  exact lt_irrefl _ h5

end Nib

namespace Root

open Cops Nib

/-- The end of a turn: `K` cops have moved and few neighbours of `r` are left, which the other cops
watch. -/
lemma finish {V : Type*} [Fintype V] {G : SimpleGraph V} {K m : ℕ}
    (hcom : ∀ u v, ∃ w, Step G u w ∧ Step G w v) (P : Fin K → V) (x₀ : V) (r : V)
    (f : Fin K → V) (hf : ∀ i, Step G (P i) (f i))
    (hc : (#((nb G r).filter fun u => ∀ i, ¬ Step G (f i) u) : ℝ) + 1 ≤ m) :
    Win G (Sum.elim P fun _ : Fin m => x₀) r := by
  set B := insert r ((nb G r).filter fun u => ∀ i, ¬ Step G (f i) u) with hBd
  have hBc : #B ≤ m := by
    have h3 := card_insert_le r ((nb G r).filter fun u => ∀ i, ¬ Step G (f i) u)
    have h4 : #((nb G r).filter fun u => ∀ i, ¬ Step G (f i) u) + 1 ≤ m := by exact_mod_cast hc
    exact h3.trans h4
  obtain ⟨e⟩ : Nonempty (B ↪ Fin m) := by
    rw [Function.Embedding.nonempty_iff_card_le]; simpa using hBc
  have : Nonempty B := ⟨⟨r, by rw [hBd]; exact mem_insert_self _ _⟩⟩
  let g : Fin m → V := fun j => (Function.invFun e j : B)
  choose h hm1 hm2 using fun j => hcom x₀ (g j)
  refine Win.step _ (Sum.elim f h) r ?_ ?_
  · rintro (i | j)
    · exact hf i
    · exact hm1 j
  · intro r' hr'
    have hwatch : ∀ u ∈ B, Win G (Sum.elim f h) u := by
      intro u hu
      refine Win.capture _ _ (Sum.inr (e ⟨u, hu⟩)) ?_
      have h2 : g (e ⟨u, hu⟩) = u := by
        simp only [g]; rw [Function.leftInverse_invFun e.injective]
      have := hm2 (e ⟨u, hu⟩)
      rw [h2] at this; exact this
    rcases hr' with rfl | hr'
    · exact hwatch _ (mem_insert_self _ _)
    · by_cases h : ∀ i, ¬ Step G (f i) r'
      · exact hwatch _ (mem_insert_of_mem (mem_filter.2 ⟨mem_nb.2 hr', h⟩))
      · push Not at h
        obtain ⟨i, hi⟩ := h
        exact Win.capture _ _ (Sum.inl i) hi

end Root

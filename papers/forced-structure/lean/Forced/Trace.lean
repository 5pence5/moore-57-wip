import Mathlib

/-!
# Sets covered by few blocks

`trace_bound`: let every two points of `K` lie in a common block, every point of `K` in at most `m`
blocks, and let two blocks share at most `M` points of `K`. Then `K` lies in a block or
`#K ≤ M (m (m - 1) + 1)`.
-/

namespace Forced

open Finset

set_option linter.unusedSectionVars false

variable {α ι : Type*} [DecidableEq α] [DecidableEq ι]

theorem swap_card (T : ι → Finset α) (J : Finset ι) (Z : Finset α) :
    ∑ i ∈ J, #{x ∈ Z | x ∈ T i} = ∑ x ∈ Z, #{i ∈ J | x ∈ T i} := by
  simp_rw [card_filter]; exact sum_comm

theorem swap_sum (T : ι → Finset α) (J : Finset ι) (Z : Finset α) (f : ι → ℚ) :
    ∑ z ∈ Z, ∑ i ∈ J with z ∈ T i, f i = ∑ i ∈ J, f i * #{z ∈ Z | z ∈ T i} := by
  simp_rw [sum_filter, card_filter, Nat.cast_sum, mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun i _ => sum_congr rfl fun z _ => ?_
  split_ifs <;> simp

theorem trace_bound (T : ι → Finset α) (I : Finset ι) (K : Finset α) (m M : ℕ)
    (hm : ∀ x ∈ K, #{i ∈ I | x ∈ T i} ≤ m)
    (hM : ∀ i ∈ I, ∀ j ∈ I, i ≠ j → #{x ∈ K | x ∈ T i ∧ x ∈ T j} ≤ M)
    (hp : ∀ x ∈ K, ∀ y ∈ K, ∃ i ∈ I, x ∈ T i ∧ y ∈ T i)
    (hn : ∀ i ∈ I, ¬ K ⊆ T i) : #K ≤ M * (m * (m - 1) + 1) := by
  rcases K.eq_empty_or_nonempty with rfl | ⟨x0, hx0⟩
  · simp
  obtain ⟨i0, hi0, hx1, -⟩ := hp x0 hx0 x0 hx0
  obtain ⟨b, hb, hmax⟩ := exists_max_image I (fun i => #{x ∈ K | x ∈ T i}) ⟨i0, hi0⟩
  set a := #{x ∈ K | x ∈ T b} with ha
  have ha1 : 1 ≤ a := le_trans (card_pos.2 ⟨x0, by simp [hx0, hx1]⟩) (hmax i0 hi0)
  let J := I.erase b
  let d : ι → ℕ := fun i => #{x ∈ {x ∈ K | x ∈ T b} | x ∈ T i}
  let Z := {z ∈ K | z ∉ T b}
  let g : ι → ℕ := fun i => #{z ∈ Z | z ∈ T i}
  obtain ⟨z0, hz0K, hz0⟩ := not_subset.1 (hn b hb)
  have hKcard : #K = a + #Z := (card_filter_add_card_filter_not (s := K) (fun x => x ∈ T b)).symm
  have F1 : ∑ i ∈ J, d i ≤ a * (m - 1) := by
    rw [swap_card]
    refine (sum_le_card_nsmul _ _ (m - 1) fun x hx => ?_).trans (by simp [ha])
    rw [mem_filter] at hx
    have h1 := hm x hx.1
    have h2 : {i ∈ J | x ∈ T i} = {i ∈ I | x ∈ T i}.erase b := by
      ext i; simp [J, and_assoc]
    rw [h2, card_erase_of_mem (by simp [hb, hx.2])]
    omega
  have F2 : ∀ z ∈ Z, a ≤ ∑ i ∈ J with z ∈ T i, d i := by
    intro z hz
    simp only [Z, mem_filter] at hz
    have : {x ∈ K | x ∈ T b} ⊆ {i ∈ J | z ∈ T i}.biUnion
        fun i => {x ∈ {x ∈ K | x ∈ T b} | x ∈ T i} := by
      intro x hx
      have hx' := mem_filter.1 hx
      obtain ⟨i, hi, hxi, hzi⟩ := hp x hx'.1 z hz.1
      have : i ≠ b := by rintro rfl; exact hz.2 hzi
      exact mem_biUnion.2 ⟨i, by simp [J, this, hi, hzi], mem_filter.2 ⟨hx, hxi⟩⟩
    exact (card_le_card this).trans card_biUnion_le
  have F3 : ∀ z ∈ Z, #{i ∈ J | z ∈ T i} ≤ m := fun z hz =>
    (card_le_card (filter_subset_filter _ (erase_subset _ _))).trans (hm z (mem_filter.1 hz).1)
  have F5 : ∀ i ∈ J, d i ≤ M := fun i hi => by
    have := hM b hb i (mem_of_mem_erase hi) (ne_of_mem_erase hi).symm
    simpa only [d, filter_filter] using this
  have F6 : ∀ i ∈ J, d i + g i ≤ a := fun i hi => by
    have h1 := hmax i (mem_of_mem_erase hi)
    have h2 := card_filter_add_card_filter_not (s := {x ∈ K | x ∈ T i}) (fun x => x ∈ T b)
    have h3 : d i = #{x ∈ {x ∈ K | x ∈ T i} | x ∈ T b} := by
      simp only [d, filter_filter]; congr 1; ext x; simp; tauto
    have h4 : g i = #{x ∈ {x ∈ K | x ∈ T i} | x ∉ T b} := by
      simp only [g, Z, filter_filter]; congr 1; ext x; simp; tauto
    omega
  have hzZ : z0 ∈ Z := by simp [Z, hz0K, hz0]
  have haM : a ≤ M * m := by
    refine (F2 z0 hzZ).trans ((sum_le_card_nsmul _ _ M fun i hi => F5 i (mem_filter.1 hi).1).trans ?_)
    rw [smul_eq_mul, mul_comm]; exact Nat.mul_le_mul_left _ (F3 z0 hzZ)
  have hm2 : 2 ≤ m := by
    by_contra h
    have h0 : m - 1 = 0 := by omega
    rw [h0, mul_zero, Nat.le_zero, sum_eq_zero_iff] at F1
    have := F2 z0 hzZ
    rw [sum_eq_zero fun i hi => F1 i (mem_filter.1 hi).1] at this
    omega
  -- pass to the rationals
  have hmQ : (2 : ℚ) ≤ m := by exact_mod_cast hm2
  have haQ : (1 : ℚ) ≤ a := by exact_mod_cast ha1
  have hm0 : (m : ℚ) ≠ 0 := by positivity
  set c : ℚ := a / m with hc
  have hcm : c * m = a := div_mul_cancel₀ _ hm0
  have hc0 : 0 < c := by positivity
  have hc2 : 2 * c ≤ a := by nlinarith
  have G1 : ∑ i ∈ J, (d i : ℚ) ≤ a * (m - 1) := by
    have : ((∑ i ∈ J, d i : ℕ) : ℚ) ≤ ((a * (m - 1) : ℕ) : ℚ) := by exact_mod_cast F1
    rwa [Nat.cast_mul, Nat.cast_sub (by omega), Nat.cast_one, Nat.cast_sum] at this
  have G2 : ∀ z ∈ Z, (a : ℚ) * (a - c) ≤ ∑ i ∈ J with z ∈ T i, (d i : ℚ) * (a - 2 * c + d i) := by
    intro z hz
    set s : ℚ := ∑ i ∈ J with z ∈ T i, (d i : ℚ) with hs
    have h1 : (a : ℚ) ≤ s := by rw [hs, ← Nat.cast_sum]; exact_mod_cast F2 z hz
    have h2 : s ^ 2 ≤ m * ∑ i ∈ J with z ∈ T i, (d i : ℚ) ^ 2 :=
      sq_sum_le_card_mul_sum_sq.trans
        (mul_le_mul_of_nonneg_right (by exact_mod_cast F3 z hz) (sum_nonneg fun _ _ => sq_nonneg _))
    set q : ℚ := ∑ i ∈ J with z ∈ T i, (d i : ℚ) ^ 2 with hq
    have h3 : ∑ i ∈ J with z ∈ T i, (d i : ℚ) * (a - 2 * c + d i) = (a - 2 * c) * s + q := by
      rw [hs, hq, mul_sum, ← sum_add_distrib]; exact sum_congr rfl fun _ _ => by ring
    have h4 : c * a ≤ q := by
      have : (c * a) * m ≤ q * m := by nlinarith
      exact le_of_mul_le_mul_right this (by linarith)
    rw [h3]; nlinarith
  have G3 : (#Z : ℚ) * (a * (a - c)) ≤ ∑ i ∈ J, (d i : ℚ) * (a - 2 * c + d i) * g i := by
    rw [← swap_sum T J Z (fun i => (d i : ℚ) * (a - 2 * c + d i)), ← nsmul_eq_mul]
    exact card_nsmul_le_sum _ _ _ G2
  have G4 : ∑ i ∈ J, (d i : ℚ) * (a - 2 * c + d i) * g i ≤ ∑ i ∈ J, (d i : ℚ) * (a - c) ^ 2 := by
    refine sum_le_sum fun i hi => ?_
    have h1 : (d i : ℚ) + g i ≤ a := by exact_mod_cast F6 i hi
    have h2 : (0 : ℚ) ≤ d i := by positivity
    have h3 : (a - 2 * c + d i) * g i ≤ (a - c) ^ 2 :=
      (mul_le_mul_of_nonneg_left (by linarith : (g i : ℚ) ≤ a - d i) (by linarith)).trans
        (by nlinarith [sq_nonneg ((d i : ℚ) - c)])
    rw [mul_assoc]; exact mul_le_mul_of_nonneg_left h3 h2
  have hac : 0 < (a : ℚ) - c := by linarith
  have G5 : (#Z : ℚ) * (a * (a - c)) ≤ (a * (m - 1)) * (a - c) ^ 2 := by
    refine G3.trans (G4.trans ?_)
    rw [← sum_mul]; exact mul_le_mul_of_nonneg_right G1 (sq_nonneg _)
  have G6 : (#Z : ℚ) ≤ (m - 1) * (a - c) := by
    have : (#Z : ℚ) * (a * (a - c)) ≤ ((m - 1) * (a - c)) * (a * (a - c)) := by linarith [G5]
    exact le_of_mul_le_mul_right this (by positivity)
  have hcM : c ≤ M := by
    have h : (a : ℚ) ≤ M * m := by exact_mod_cast haM
    exact le_of_mul_le_mul_right (by linarith : c * m ≤ M * m) (by linarith)
  have : (#K : ℚ) ≤ M * (m * (m - 1) + 1) := by
    have h1 : (#K : ℚ) = a + #Z := by exact_mod_cast hKcard
    have h2 : (a : ℚ) + (m - 1) * (a - c) = c * (m * (m - 1) + 1) := by rw [← hcm]; ring
    have h3 : (0 : ℚ) ≤ m * (m - 1) + 1 := by nlinarith
    nlinarith [mul_le_mul_of_nonneg_right hcM h3]
  have h5 : ((m - 1 : ℕ) : ℚ) = m - 1 := by rw [Nat.cast_sub (by omega), Nat.cast_one]
  have : (#K : ℚ) ≤ ((M * (m * (m - 1) + 1) : ℕ) : ℚ) := by push_cast [h5]; exact this
  exact_mod_cast this

/-- Two families of blocks that join the same pairs of points, with few blocks at each point and
small intersections, consist of the same blocks as soon as the blocks are large. -/
theorem same_blocks {κ : Type*} [DecidableEq κ] (T : ι → Finset α) (T' : κ → Finset α)
    (I : Finset ι) (I' : Finset κ) (X : Finset α) (m M : ℕ)
    (hX : ∀ i ∈ I, T i ⊆ X) (hX' : ∀ i ∈ I', T' i ⊆ X)
    (hm : ∀ x ∈ X, #{i ∈ I | x ∈ T i} ≤ m) (hm' : ∀ x ∈ X, #{i ∈ I' | x ∈ T' i} ≤ m)
    (hM : ∀ i ∈ I, ∀ j ∈ I, i ≠ j → #(T i ∩ T j) ≤ M)
    (hM' : ∀ i ∈ I', ∀ j ∈ I', i ≠ j → #(T' i ∩ T' j) ≤ M)
    (hp : ∀ x ∈ X, ∀ y ∈ X, (∃ i ∈ I, x ∈ T i ∧ y ∈ T i) ↔ ∃ i ∈ I', x ∈ T' i ∧ y ∈ T' i)
    {i : ι} (hi : i ∈ I) (hsz : M * (m * (m - 1) + 1) < #(T i)) :
    ∃ j ∈ I', T' j = T i := by
  have big : M < #(T i) := lt_of_le_of_lt (Nat.le_mul_of_pos_right _ (by omega)) hsz
  have h1 : ∃ j ∈ I', T i ⊆ T' j := by
    by_contra h
    push Not at h
    refine absurd (trace_bound T' I' (T i) m M (fun x hx => hm' x (hX i hi hx))
      (fun a ha b hb hab => (card_le_card fun x hx => ?_).trans (hM' a ha b hb hab))
      (fun x hx y hy => (hp x (hX i hi hx) y (hX i hi hy)).1 ⟨i, hi, hx, hy⟩) h) (by omega)
    simp only [mem_filter] at hx; exact mem_inter.2 hx.2
  obtain ⟨j, hj, hij⟩ := h1
  have h2 : ∃ k ∈ I, T' j ⊆ T k := by
    by_contra h
    push Not at h
    refine absurd (trace_bound T I (T' j) m M (fun x hx => hm x (hX' j hj hx))
      (fun a ha b hb hab => (card_le_card fun x hx => ?_).trans (hM a ha b hb hab))
      (fun x hx y hy => (hp x (hX' j hj hx) y (hX' j hj hy)).2 ⟨j, hj, hx, hy⟩) h)
      (by have := card_le_card hij; omega)
    simp only [mem_filter] at hx; exact mem_inter.2 hx.2
  obtain ⟨k, hk, hjk⟩ := h2
  have : i = k := by
    by_contra hne
    have := hM i hi k hk hne
    rw [inter_eq_left.2 (hij.trans hjk)] at this
    omega
  subst this
  exact ⟨j, hj, hjk.antisymm hij⟩

end Forced

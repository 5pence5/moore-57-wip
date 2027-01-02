import ClosePlanes.Main

/-!
# The structure of close pairs, up to distance `n ^ (5/2) / 100`
-/

namespace ClosePlanes

open Finset

theorem half_power {n f W c t s : ℤ} (hn : 1000 ≤ n) (hf : n < 2 * f) (h1 : c + f ≤ n + 1) (hc : 0 ≤ c)
    (h2 : 2 * t + f ≤ 2 * n + 3) (ht : 0 ≤ t) (hs : 7 * (n + 1) ≤ 8 * s)
    (h4 : s * (s - 1) ≤ W * t + c * (c - 1)) (h5 : t * (s - t) ≤ W + c) :
    n ^ 3 ≤ 36 * W ^ 2 ∧ 4 * n ≤ W := by
  have h6 : n ^ 2 ≤ 2 * (W * t) := by
    have h7 : 4 * (c * (c - 1)) ≤ n ^ 2 := by nlinarith
    have h8 : 64 * (s * (s - 1)) ≥ 49 * n ^ 2 := by nlinarith
    nlinarith
  have h7 : t * (n - 3) ≤ 8 * (W + c) := by nlinarith
  have h8 : n ≤ W := by
    by_contra h
    push Not at h
    have h9 : W * t ≤ n * t := mul_le_mul_of_nonneg_right h.le ht
    have h10 : n ≤ 2 * t := by
      by_contra h'
      push Not at h'
      nlinarith
    nlinarith
  have h9 : t * (n - 3) ≤ 16 * W := by linarith
  have h10 : n ^ 2 * (n - 3) ≤ 32 * W ^ 2 := by
    have h11 : n ^ 2 * (n - 3) ≤ 2 * (W * t) * (n - 3) := mul_le_mul_of_nonneg_right h6 (by linarith)
    have h12 : W * (t * (n - 3)) ≤ W * (16 * W) := mul_le_mul_of_nonneg_left h9 (by linarith)
    nlinarith
  have h11 : n ^ 3 ≤ 36 * W ^ 2 := by nlinarith [mul_nonneg (sq_nonneg n) (by linarith : (0 : ℤ) ≤ n - 27)]
  refine ⟨h11, ?_⟩
  by_contra h
  push Not at h
  have h12 : W ^ 2 ≤ (4 * n) ^ 2 := by nlinarith
  nlinarith [mul_nonneg (sq_nonneg n) (by linarith : (0 : ℤ) ≤ n - 1000), sq_pos_of_pos (by linarith : (0 : ℤ) < n)]

section

open Classical

variable {P L : Type*} [Fintype P] [Fintype L] {n : ℕ} {A B : P → L → Prop}

theorem fifth {n W T : ℤ} (hn : 0 ≤ n) (hW : 0 ≤ W) (h1 : n ^ 3 ≤ 36 * W ^ 2) (h2 : n * W ≤ 16 * T) :
    n ^ 5 ≤ 10000 * T ^ 2 := by
  have h3 : (n * W) ^ 2 ≤ (16 * T) ^ 2 := by
    have : 0 ≤ n * W := by positivity
    nlinarith
  have h4 : n ^ 2 * n ^ 3 ≤ n ^ 2 * (36 * W ^ 2) := mul_le_mul_of_nonneg_left h1 (by positivity)
  nlinarith [sq_nonneg T]

/-- If some point of a stable labelling loses more than half its lines, then the distance is at least
`n ^ (5/2) / 100`. -/
theorem very_far_of_heavy (hn : 1000 ≤ n) (hA : IsPlane n A) (hB : IsPlane n B) (hs : Stable A B) (x : P)
    (hx : n < 2 * lost A B x) : n ^ 5 ≤ 10000 * dist A B ^ 2 := by
  obtain ⟨h1, h2⟩ := split hA hB (by omega) hs x
  set S := (nb A x).filter (fun l => 2 * lost (dual A) (dual B) l ≤ n) with hS
  have hcard := card_filter_add_card_filter_not (s := nb A x) (fun l => 2 * lost (dual A) (dual B) l ≤ n)
  rw [hA.card_nb, ← hS] at hcard
  have hn' : (1000 : ℤ) ≤ n := by exact_mod_cast hn
  rcases Nat.lt_or_ge (8 * S.card) (7 * (n + 1)) with h3 | h3
  · set H := (nb A x).filter (fun l => ¬ 2 * lost (dual A) (dual B) l ≤ n) with hH
    obtain ⟨l, hl, hmin⟩ := exists_min_image H (near A B) (card_pos.1 (by omega))
    have h4 := card_nsmul_le_sum H (fun l => near A B l - n) (near A B l - n) fun m hm =>
      Nat.sub_le_sub_right (hmin m hm) n
    rw [smul_eq_mul] at h4
    have hl := (mem_filter.1 hl).2
    obtain ⟨c, t, h7, h8, h9, h10, h11⟩ := near_cost hA hB (by omega) hs l
    have h6 := half_power (n := n) (f := lost (dual A) (dual B) l) (W := near A B l) (c := c) (t := t) (s := n + 1)
      hn' (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
      (by rcases Nat.eq_zero_or_pos c with rfl | hc
          · zify at h10; simpa using h10
          · zify [hc] at h10; linarith)
      (by zify [h9] at h11; linarith)
    have h12 : n ≤ near A B l := by omega
    have h13 := h4.trans h1
    zify [h12] at h13 ⊢
    have h14 : (n : ℤ) ≤ 8 * H.card := by omega
    refine fifth (by linarith) (by linarith) h6.1 ?_
    have h15 : 0 ≤ (near A B l : ℤ) - n := by linarith
    nlinarith [mul_le_mul_of_nonneg_right h14 h15]
  · obtain ⟨c, t, h4, h5, h6, h7, h8, h9⟩ := cost_bound hA hB (by omega) hs.1 (x := x) (S := S) (filter_subset _ _)
    have h10 := half_power (n := n) (f := lost A B x) (W := (∑ l ∈ S, lost (dual A) (dual B) l : ℕ)) (c := c) (t := t)
      (s := S.card) hn' (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
      (by rcases Nat.eq_zero_or_pos c with rfl | hc
          · zify [(by omega : 1 ≤ S.card)] at h8; push_cast; simpa using h8
          · zify [(by omega : 1 ≤ S.card), hc] at h8; push_cast; linarith)
      (by zify [h7] at h9; push_cast; linarith)
    generalize ∑ l ∈ S, lost (dual A) (dual B) l = W at *
    have h11 : (S.card : ℤ) ≤ n + 1 := by omega
    zify at h2 ⊢
    refine fifth (by linarith) (by linarith) h10.1 ?_
    nlinarith

theorem IsPlane.card (hA : IsPlane n A) (x : P) : Fintype.card P = n ^ 2 + n + 1 := by
  have h := two_steps hA (fun _ => 1) x
  simp only [sum_const, smul_eq_mul, mul_one, hA.dual.card_nb, hA.card_nb, card_univ] at h
  nlinarith

/-- **Structure theorem.** Take a stable labelling of two planes of order `n ≥ 1000`, with
`0 < dist A B < n ^ (5/2) / 100`. Let `r` be the largest loss. Then `2 r ≤ n` and the distance lies between
`r ((n + 1 - r)² - n)` and `r (n² + n + 1)`. -/
theorem structure_theorem (hn : 1000 ≤ n) (hA : IsPlane n A) (hB : IsPlane n B) (hs : Stable A B)
    (h0 : 0 < dist A B) (hT : 10000 * dist A B ^ 2 < n ^ 5) :
    ∃ r : ℕ, 1 ≤ r ∧ 2 * r ≤ n ∧ (∀ p, lost A B p ≤ r) ∧ (∀ l, lost (dual A) (dual B) l ≤ r) ∧
      (r : ℤ) * (((n : ℤ) + 1 - r) ^ 2 - n) ≤ dist A B ∧ dist A B ≤ r * (n ^ 2 + n + 1) := by
  obtain ⟨p0, hp0⟩ : ∃ p, 1 ≤ lost A B p := by
    by_contra h
    push Not at h
    have : dist A B = 0 := sum_eq_zero fun p _ => by have := h p; omega
    omega
  obtain ⟨p, -, hp⟩ := exists_max_image univ (lost A B) ⟨p0, mem_univ _⟩
  obtain ⟨l0, -⟩ : (nb A p0).Nonempty := card_pos.1 (by rw [hA.card_nb]; omega)
  obtain ⟨l, -, hl⟩ := exists_max_image univ (lost (dual A) (dual B)) ⟨l0, mem_univ _⟩
  have hp1 := hp p0 (mem_univ _)
  have hup : ∀ r, (∀ p, lost A B p ≤ r) → dist A B ≤ r * (n ^ 2 + n + 1) := fun r hr => by
    have := sum_le_card_nsmul univ (lost A B) r fun p _ => hr p
    rw [card_univ, hA.card p0, smul_eq_mul, mul_comm] at this
    exact this
  have h1 : ∀ p, 2 * lost A B p ≤ n := fun p => by
    by_contra h
    exact absurd (very_far_of_heavy hn hA hB hs p (by omega)) (by omega)
  have h2 : ∀ l, 2 * lost (dual A) (dual B) l ≤ n := fun l => by
    by_contra h
    have := very_far_of_heavy hn hA.dual hB.dual hs.dual l (by omega)
    rw [dist_dual] at this
    omega
  rcases le_total (lost (dual A) (dual B) l) (lost A B p) with h | h
  · have hm : ∀ m, lost (dual A) (dual B) m ≤ lost A B p := fun m => (hl m (mem_univ _)).trans h
    exact ⟨_, by omega, h1 p, fun q => hp q (mem_univ _), hm, regular hA hB p hm, hup _ fun q => hp q (mem_univ _)⟩
  · have hm : ∀ q, lost A B q ≤ lost (dual A) (dual B) l := fun q => (hp q (mem_univ _)).trans h
    have := regular hA.dual hB.dual l hm
    rw [dist_dual] at this
    exact ⟨_, by omega, h2 l, hm, fun m => hl m (mem_univ _), this, hup _ hm⟩

end

end ClosePlanes

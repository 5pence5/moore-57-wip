import ClosePlanes.Stable

/-!
# Different projective planes differ in many incidences
-/

namespace ClosePlanes

open Finset

/-! ### Arithmetic -/

/-- `t` lies between `a` and `b`, so `t (s - t)` is at least its value at one of the ends. -/
theorem concave {a b t d s : ℤ} (h1 : a ≤ t) (h2 : t ≤ b) (ha : d ≤ a * (s - a)) (hb : d ≤ b * (s - b)) :
    d ≤ t * (s - t) := by
  rcases le_total (a + t) s with h | h
  · nlinarith [mul_nonneg (sub_nonneg.2 h1) (sub_nonneg.2 h)]
  · nlinarith [mul_nonneg (sub_nonneg.2 h2) (by linarith : (0 : ℤ) ≤ b + t - s)]

/-- a line that loses more than half of its points has losses of at least `5 n` next to it -/
theorem heavy_arith {n f N c t : ℤ} (hn : 64 ≤ n) (hf : n < 2 * f) (hf' : f ≤ n + 1)
    (h0 : f * (n + 1 - f) ≤ N) (h1 : c + f ≤ n + 1) (hc : 0 ≤ c) (h2 : 2 * t + f ≤ 2 * n + 3) (ht : 0 ≤ t)
    (h4 : (n + 1) * n ≤ N * t + c * (c - 1)) (h5 : t * (n + 1 - t) ≤ N + c) : 5 * n ≤ N := by
  by_contra hN
  push Not at hN
  have h6 : n + 1 - f ≤ 9 := by
    by_contra h
    push Not at h
    nlinarith
  have h7 : n ≤ 5 * t := by
    by_contra h
    push Not at h
    have : N * t ≤ 5 * n * t := mul_le_mul_of_nonneg_right hN.le ht
    nlinarith [mul_le_mul_of_nonneg_left h.le (by linarith : (0 : ℤ) ≤ n)]
  have h8 : 100 * (5 * n + 9) ≤ (10 * t) * (10 * (n + 1) - 10 * t) :=
    concave (a := 2 * n) (b := 5 * n + 55) (by linarith) (by linarith) (by nlinarith) (by nlinarith)
  nlinarith

/-- the other lines through a point that loses nearly all its lines -/
theorem light_arith {n r W c t s : ℤ} (hn : 64 ≤ n) (hr : n < 2 * r)
    (hT : r * ((n + 1 - r) ^ 2 - n) < n ^ 2 - n) (hr' : r ≤ n + 1)
    (h1 : c + r ≤ n + 1) (hc : 0 ≤ c) (h2 : 2 * t + r ≤ 2 * n + 3) (ht : 0 ≤ t) (hs : 3 * (n + 1) ≤ 4 * s)
    (hs' : s ≤ n + 1) (h4 : s * (s - 1) ≤ W * t + c * (c - 1)) (h5 : t * (s - t) ≤ W + c) :
    2 * (n - 1) + s ≤ W := by
  by_contra hN
  push Not at hN
  obtain ⟨d, hd⟩ : ∃ d, d = n + 1 - r := ⟨_, rfl⟩
  have hd0 : 0 ≤ d := by linarith
  have h6 : d ^ 2 < 3 * n := by
    rw [← hd] at hT
    by_contra h
    push Not at h
    nlinarith
  have h7 : 9 * d ≤ 2 * n := by
    by_contra h
    push Not at h
    nlinarith
  have h8 : n ≤ 6 * t := by
    by_contra h
    push Not at h
    have h9 : W * t ≤ (2 * (n - 1) + s) * t := mul_le_mul_of_nonneg_right hN.le ht
    have h10 : c * (c - 1) ≤ 3 * n := by nlinarith
    nlinarith
  have h9 : 36 * (2 * (n - 1) + s + d) ≤ (6 * t) * (6 * s - 6 * t) := by
    refine concave (a := n) (b := 3 * n + 6 + 3 * d) (by linarith) (by linarith) ?_ ?_
    · nlinarith
    · nlinarith
  nlinarith

section

open Classical

variable {P L : Type*} [Fintype P] [Fintype L] {n : ℕ} {A B : P → L → Prop}

/-- If `x` loses more than half its lines, the planes are far apart. -/
theorem far_of_heavy (hn : 64 ≤ n) (hA : IsPlane n A) (hB : IsPlane n B) (hs : Stable A B) (x : P)
    (hx : n < 2 * lost A B x)
    (hT : (lost A B x : ℤ) * (((n : ℤ) + 1 - lost A B x) ^ 2 - n) < (n : ℤ) ^ 2 - n) :
    n ^ 2 ≤ dist A B + n := by
  obtain ⟨h1, h2⟩ := split hA hB (by omega) hs x
  set S := (nb A x).filter (fun l => 2 * lost (dual A) (dual B) l ≤ n) with hS
  have hcard := card_filter_add_card_filter_not (s := nb A x) (fun l => 2 * lost (dual A) (dual B) l ≤ n)
  rw [hA.card_nb, ← hS] at hcard
  rcases Nat.lt_or_ge (4 * S.card) (3 * (n + 1)) with h3 | h3
  · have h4 : ∀ l ∈ (nb A x).filter (fun l => ¬ 2 * lost (dual A) (dual B) l ≤ n), 4 * n ≤ near A B l - n :=
      fun l hl => by
        have hl := (mem_filter.1 hl).2
        have h5 := near_flow hA hB l
        have h6 := lost_le (B := dual B) hA.dual l
        obtain ⟨c, t, h7, h8, h9, h10, h11⟩ := near_cost hA hB (by omega) hs l
        have h12 : 5 * (n : ℤ) ≤ near A B l := by
          refine heavy_arith (c := c) (t := t) (f := lost (dual A) (dual B) l) (by exact_mod_cast hn) (by omega) (by omega)
            ?_ (by omega) (by omega) (by omega) (by omega) ?_ ?_
          · zify [h6] at h5; linarith
          · rcases Nat.eq_zero_or_pos c with rfl | hc
            · zify at h10; simpa using h10
            · zify [hc] at h10; linarith
          · zify [h9] at h11; linarith
        omega
    have h5 := card_nsmul_le_sum _ _ _ h4
    rw [smul_eq_mul] at h5
    nlinarith
  · obtain ⟨c, t, h4, h5, h6, h7, h8, h9⟩ := cost_bound hA hB (by omega) hs.1 (x := x) (S := S) (filter_subset _ _)
    have h10 : 2 * ((n : ℤ) - 1) + S.card ≤ (∑ l ∈ S, lost (dual A) (dual B) l : ℕ) := by
      refine light_arith (c := c) (t := t) (r := lost A B x) (by exact_mod_cast hn) (by omega) hT (by omega) (by omega)
        (by omega) (by omega) (by omega) (by omega) (by omega) ?_ ?_
      · rcases Nat.eq_zero_or_pos c with rfl | hc
        · zify [(by omega : 1 ≤ S.card)] at h8; push_cast; simpa using h8
        · zify [(by omega : 1 ≤ S.card), hc] at h8; push_cast; linarith
      · zify [h7] at h9; push_cast; linarith
    zify at h2 ⊢
    push_cast at h10
    nlinarith [mul_le_mul_of_nonneg_left h10 (by positivity : (0 : ℤ) ≤ n)]

/-- **The regular range** (the second lemma of the paper). If no line loses more than `r = lost x`. -/
theorem regular (hA : IsPlane n A) (hB : IsPlane n B) (x : P)
    (hmax : ∀ l, lost (dual A) (dual B) l ≤ lost A B x) :
    (lost A B x : ℤ) * (((n : ℤ) + 1 - lost A B x) ^ 2 - n) ≤ dist A B := by
  have h1 : ∑ l ∈ nb A x, near A B l = dist A B + n * lost A B x := two_steps hA _ x
  have h2 := flow hA hB x
  have h3 := lost_le (B := B) hA x
  have h4 : (n + 1 - lost A B x) * ∑ l ∈ nb A x, lost (dual A) (dual B) l ≤ ∑ l ∈ nb A x, near A B l := by
    rw [mul_sum]
    refine sum_le_sum fun l _ => le_trans ?_ (near_flow hA hB l)
    rw [mul_comm]
    exact Nat.mul_le_mul_left _ (Nat.sub_le_sub_left (hmax l) _)
  have h5 := (Nat.mul_le_mul_left (n + 1 - lost A B x) h2).trans (h4.trans h1.le)
  zify [h3] at h5
  nlinarith

/-- The case where a point loses the most. -/
theorem far_of_max (hn : 64 ≤ n) (hA : IsPlane n A) (hB : IsPlane n B) (hs : Stable A B) (x : P)
    (hx : 1 ≤ lost A B x) (hmax : ∀ l, lost (dual A) (dual B) l ≤ lost A B x) :
    n ^ 2 ≤ dist A B + n := by
  have h1 := regular hA hB x hmax
  by_contra hT
  have hT' : (dist A B : ℤ) < (n : ℤ) ^ 2 - n := by zify at hT; linarith
  rcases Nat.lt_or_ge n (2 * lost A B x) with h2 | h2
  · exact hT (far_of_heavy hn hA hB hs x h2 (h1.trans_lt hT'))
  · generalize lost A B x = r at *
    have h3 := h1.trans_lt hT'
    zify at hn hx h2
    have h4 : (0 : ℤ) ≤ (r : ℤ) ^ 2 - (2 * n + 1) * r + n ^ 2 - n := by nlinarith
    nlinarith [mul_nonneg (sub_nonneg.2 hx) h4]

/-- A stable labelling of two planes of order `n ≥ 64` that is not perfect has distance at least
`n² - n`. -/
theorem stable_far (hn : 64 ≤ n) (hA : IsPlane n A) (hB : IsPlane n B) (hs : Stable A B)
    (h0 : 0 < dist A B) : n ^ 2 ≤ dist A B + n := by
  have hne : ∃ p, 1 ≤ lost A B p := by
    by_contra h
    push Not at h
    have : dist A B = 0 := sum_eq_zero fun p _ => by have := h p; omega
    omega
  obtain ⟨p0, hp0⟩ := hne
  obtain ⟨p, -, hp⟩ := exists_max_image univ (lost A B) ⟨p0, mem_univ _⟩
  obtain ⟨l0, -⟩ : (nb A p0).Nonempty := card_pos.1 (by rw [hA.card_nb]; omega)
  obtain ⟨l, -, hl⟩ := exists_max_image univ (lost (dual A) (dual B)) ⟨l0, mem_univ _⟩
  have hp1 := hp p0 (mem_univ _)
  rcases le_total (lost (dual A) (dual B) l) (lost A B p) with h | h
  · exact far_of_max hn hA hB hs p (by omega) fun m => (hl m (mem_univ _)).trans h
  · have := far_of_max hn hA.dual hB.dual hs.dual l (by omega) fun q => (hp q (mem_univ _)).trans h
    rwa [dist_dual] at this

/-! ### Relabelling -/

/-- `B` with its points and lines relabelled. -/
def move (B : P → L → Prop) (σ : Equiv.Perm P) (τ : Equiv.Perm L) : P → L → Prop :=
  fun p l => B (σ p) (τ l)

theorem IsPlane.move (hB : IsPlane n B) (σ : Equiv.Perm P) (τ : Equiv.Perm L) : IsPlane n (move B σ τ) where
  lines p := by rw [← hB.lines (σ p)]; exact Nat.card_congr (τ.subtypeEquiv fun _ => Iff.rfl)
  points l := by rw [← hB.points (τ l)]; exact Nat.card_congr (σ.subtypeEquiv fun _ => Iff.rfl)
  join p q h := by
    obtain ⟨l, hl, hu⟩ := hB.join (σ p) (σ q) (σ.injective.ne h)
    exact ⟨τ.symm l, by simpa [ClosePlanes.move] using hl, fun m hm => by rw [← hu (τ m) hm]; simp⟩
  meet l m h := by
    obtain ⟨p, hp, hu⟩ := hB.meet (τ l) (τ m) (τ.injective.ne h)
    exact ⟨σ.symm p, by simpa [ClosePlanes.move] using hp, fun q hq => by rw [← hu (σ q) hq]; simp⟩

/-- Exchanging two point labels. -/
theorem dist_swap (hA : IsPlane n A) {p q : P} (hpq : p ≠ q) :
    dist A (fun x l => B (Equiv.swap p q x) l) + (common A B p q + common A B q p) =
      dist A B + (common A B p p + common A B q q) := by
  have h1 : ∀ C : P → L → Prop, dist A C = ∑ u ∈ (univ.erase p).erase q, lost A C u + lost A C q + lost A C p :=
    fun C => by
      rw [dist, ← sum_erase_add _ _ (mem_univ p), ← sum_erase_add _ _ (mem_erase.2 ⟨hpq.symm, mem_univ q⟩)]
  rw [h1, h1]
  have h2 : ∑ u ∈ (univ.erase p).erase q, lost A (fun x l => B (Equiv.swap p q x) l) u =
      ∑ u ∈ (univ.erase p).erase q, lost A B u := sum_congr rfl fun u hu => by
    have h3 := ne_of_mem_erase hu
    have h4 := ne_of_mem_erase (mem_of_mem_erase hu)
    simp only [lost, Equiv.swap_apply_of_ne_of_ne h4 h3]
  have h3 := common_add_lost (B := fun x l => B (Equiv.swap p q x) l) hA p
  have h4 := common_add_lost (B := fun x l => B (Equiv.swap p q x) l) hA q
  have h5 := common_add_lost (B := B) hA p
  have h6 := common_add_lost (B := B) hA q
  have h7 : common A (fun x l => B (Equiv.swap p q x) l) p p = common A B p q := by
    simp only [common, Equiv.swap_apply_left]
  have h8 : common A (fun x l => B (Equiv.swap p q x) l) q q = common A B q p := by
    simp only [common, Equiv.swap_apply_right]
  omega

/-- A labelling with the least distance is stable. -/
theorem exists_stable (hA : IsPlane n A) :
    ∃ σ τ, Stable A (move B σ τ) ∧ dist A (move B σ τ) ≤ dist A B := by
  obtain ⟨⟨σ, τ⟩, -, h⟩ := exists_min_image univ
    (fun z : Equiv.Perm P × Equiv.Perm L => dist A (move B z.1 z.2)) ⟨(1, 1), mem_univ _⟩
  refine ⟨σ, τ, ⟨fun p q hpq => ?_, fun l m hlm => ?_⟩, h (1, 1) (mem_univ _)⟩
  · have h1 := h (σ * Equiv.swap p q, τ) (mem_univ _)
    have h2 := dist_swap (B := move B σ τ) hA hpq
    have h3 : (fun x l => move B σ τ (Equiv.swap p q x) l) = move B (σ * Equiv.swap p q) τ := rfl
    rw [h3] at h2
    simp only at h1
    omega
  · have h1 := h (σ, τ * Equiv.swap l m) (mem_univ _)
    have h2 := dist_swap (B := dual (move B σ τ)) hA.dual hlm
    have h3 : (fun x p => dual (move B σ τ) (Equiv.swap l m x) p) = dual (move B σ (τ * Equiv.swap l m)) := rfl
    rw [h3, dist_dual (A := A) (B := move B σ τ), dist_dual (A := A) (B := move B σ (τ * Equiv.swap l m))] at h2
    simp only at h1
    omega

/-- **Main theorem.** If two projective planes of order `n ≥ 64` on the same labels have fewer than
`n² - n` incidences of `A` missing from `B`, then they are isomorphic. -/
theorem iso_of_close (hn : 64 ≤ n) (hA : IsPlane n A) (hB : IsPlane n B) (h : dist A B < n ^ 2 - n) :
    ∃ (σ : Equiv.Perm P) (τ : Equiv.Perm L), ∀ p l, A p l ↔ B (σ p) (τ l) := by
  obtain ⟨σ, τ, h1, h2⟩ := exists_stable (B := B) hA
  refine ⟨σ, τ, ?_⟩
  have hM := hB.move σ τ
  have h3 : dist A (move B σ τ) = 0 := by
    by_contra h3
    have := stable_far hn hA hM h1 (Nat.pos_of_ne_zero h3)
    omega
  have h4 : ∀ p, lost A (move B σ τ) p = 0 := fun p => (sum_eq_zero_iff.1 h3) p (mem_univ _)
  intro p l
  constructor
  · intro hl
    by_contra hb
    have := card_eq_zero.1 (h4 p)
    exact notMem_empty l (this ▸ mem_filter.2 ⟨mem_univ _, hl, hb⟩)
  · intro hl
    by_contra hb
    have := card_eq_zero.1 ((lost_symm hA hM p).trans (h4 p))
    exact notMem_empty l (this ▸ mem_filter.2 ⟨mem_univ _, hl, hb⟩)

end

end ClosePlanes

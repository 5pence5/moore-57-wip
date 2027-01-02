import Mathlib

/-! # Standing guards

`ℓ p v` is the length of the road from `p` to `v` and `A p v` says that there is one. A cop standing at
`c` guards the move of the robber from `p` to `v` if she is joined to `v` by a road that is not longer.
Few guards leave at most `s` free moves at every vertex, for any lengths whatever. -/

namespace Chase
open Finset

variable {V : Type} [Fintype V] (A : V → V → Prop) (ℓ : V → V → ℝ)

open Classical in
/-- Moves from `p` that no cop in `C` guards. -/
noncomputable def free (C : Finset V) (p : V) : Finset V :=
  univ.filter fun v => A p v ∧ ∀ c ∈ C, ¬ (A c v ∧ ℓ c v ≤ ℓ p v)

open Classical in
/-- At least half of all ordered pairs. -/
lemma half_pairs (S : Finset V) (f : V → ℝ) :
    (#S : ℝ) ^ 2 ≤ 2 * ∑ c ∈ S, (#{p ∈ S | f c ≤ f p} : ℝ) := by
  have h1 : ∑ c ∈ S, (#{p ∈ S | f c ≤ f p} : ℝ) = ∑ c ∈ S, ∑ p ∈ S, if f c ≤ f p then (1 : ℝ) else 0 := by
    simp
  have h2 := sum_comm (s := S) (t := S) (f := fun c p => if f c ≤ f p then (1 : ℝ) else 0)
  have h3 : (#S : ℝ) ^ 2 = ∑ _c ∈ S, ∑ _p ∈ S, (1 : ℝ) := by simp [sq]
  rw [h1, two_mul]
  nth_rw 2 [h2]
  rw [h3, ← sum_add_distrib]
  refine sum_le_sum fun c _ => ?_
  rw [← sum_add_distrib]
  refine sum_le_sum fun p _ => ?_
  rcases le_total (f c) (f p) with h | h
  · rw [if_pos h]; split_ifs <;> norm_num
  · rw [if_pos h]; split_ifs <;> norm_num

open Classical in
/-- Vertices with more than `s` free moves. -/
noncomputable def heavy (s : ℕ) (C : Finset V) : Finset V := univ.filter fun p => s < #(free A ℓ C p)

lemma free_mono {C C' : Finset V} (h : C ⊆ C') (p : V) : free A ℓ C' p ⊆ free A ℓ C p := fun v hv => by
  simp only [free, mem_filter, mem_univ, true_and] at hv ⊢
  exact ⟨hv.1, fun c hc => hv.2 c (h hc)⟩

lemma heavy_mono (s : ℕ) {C C' : Finset V} (h : C ⊆ C') : heavy A ℓ s C' ⊆ heavy A ℓ s C := fun p hp => by
  simp only [heavy, mem_filter, mem_univ, true_and] at hp ⊢
  exact hp.trans_le (card_le_card (free_mono A ℓ h p))

/-- Free moves, counted at the heavy vertices. -/
noncomputable def load (s : ℕ) (C : Finset V) : ℝ := ∑ p ∈ heavy A ℓ s C, (#(free A ℓ C p) : ℝ)

open Classical in
/-- One more guard lowers the count by the factor `1 - s / 2n`. -/
lemma add_guard (s : ℕ) (C : Finset V) : ∃ C' : Finset V, #C' ≤ #C + 1 ∧
    load A ℓ s C' ≤ (1 - s / (2 * Fintype.card V)) * load A ℓ s C := by
  set S := heavy A ℓ s C with hS
  rcases S.eq_empty_or_nonempty with h0 | hne
  · exact ⟨C, Nat.le_succ _, by simp [load, ← hS, h0]⟩
  have hn : (0 : ℝ) < Fintype.card V := by
    obtain ⟨p, _⟩ := hne; exact_mod_cast Fintype.card_pos_iff.2 ⟨p⟩
  -- heavy vertices from which the move to `v` is free
  let T : V → Finset V := fun v => S.filter fun p => v ∈ free A ℓ C p
  have hB : load A ℓ s C = ∑ v, (#(T v) : ℝ) := by
    simp only [load, ← hS, T, card_filter, Nat.cast_sum]
    rw [sum_comm]
    refine sum_congr rfl fun p _ => ?_
    rw [← Nat.cast_sum]; simp
  have hBs : (#S : ℝ) * s ≤ load A ℓ s C := by
    rw [load, ← hS, ← nsmul_eq_mul]
    refine card_nsmul_le_sum _ _ _ fun p hp => ?_
    simp only [hS, heavy, mem_filter, mem_univ, true_and] at hp
    exact_mod_cast hp.le
  have hB0 : 0 ≤ load A ℓ s C := by rw [load]; positivity
  -- moves that the new guard `c` takes away
  let D : V → ℝ := fun c => ∑ v, if c ∈ T v then (#{p ∈ T v | ℓ c v ≤ ℓ p v} : ℝ) else 0
  have hD : load A ℓ s C ^ 2 ≤ 2 * Fintype.card V * ∑ c ∈ S, D c := by
    have h1 : ∑ c ∈ S, D c = ∑ v, ∑ c ∈ T v, (#{p ∈ T v | ℓ c v ≤ ℓ p v} : ℝ) := by
      simp only [D]
      rw [sum_comm]
      refine sum_congr rfl fun v _ => ?_
      rw [← sum_filter]
      exact sum_congr (by ext c; simp only [T, mem_filter]; tauto) fun _ _ => rfl
    have h2 : load A ℓ s C ^ 2 ≤ Fintype.card V * ∑ v, (#(T v) : ℝ) ^ 2 := by
      rw [hB]; exact sq_sum_le_card_mul_sum_sq
    have h3 : ∑ v, (#(T v) : ℝ) ^ 2 ≤ 2 * ∑ c ∈ S, D c := by
      rw [h1, mul_sum]; exact sum_le_sum fun v _ => half_pairs (T v) fun p => ℓ p v
    nlinarith
  have hload : ∀ c ∈ S, load A ℓ s (insert c C) ≤ load A ℓ s C - D c := fun c hc => by
    have h1 : load A ℓ s (insert c C) ≤ ∑ p ∈ S, (#(free A ℓ (insert c C) p) : ℝ) :=
      sum_le_sum_of_subset_of_nonneg (heavy_mono A ℓ s (subset_insert _ _)) fun _ _ _ => by positivity
    have h2 : ∑ p ∈ S, (#(free A ℓ (insert c C) p) : ℝ) =
        ∑ v, (#{p ∈ S | v ∈ free A ℓ (insert c C) p} : ℝ) := by
      simp only [card_filter, Nat.cast_sum]
      rw [sum_comm]
      refine sum_congr rfl fun p _ => ?_
      rw [← Nat.cast_sum]; simp
    refine h1.trans ?_
    rw [h2, hB, ← sum_sub_distrib]
    refine sum_le_sum fun v _ => ?_
    split_ifs with hcv
    · have hA : A c v := by
        simp only [T, free, mem_filter, mem_univ, true_and] at hcv; exact hcv.2.1
      have h3 : ({p ∈ S | v ∈ free A ℓ (insert c C) p} : Finset V) ⊆
          T v \ {p ∈ T v | ℓ c v ≤ ℓ p v} := fun p hp => by
        rw [mem_filter] at hp
        have h4 := free_mono A ℓ (subset_insert c C) p hp.2
        simp only [mem_sdiff, mem_filter, T, not_and]
        refine ⟨⟨hp.1, h4⟩, fun _ h5 => ?_⟩
        have h6 := hp.2
        simp only [free, mem_filter, mem_univ, true_and] at h6
        exact h6.2 c (mem_insert_self _ _) ⟨hA, h5⟩
      have h4 := card_le_card h3
      rw [card_sdiff_of_subset (filter_subset _ _)] at h4
      have h5 : #{p ∈ T v | ℓ c v ≤ ℓ p v} ≤ #(T v) := card_filter_le _ _
      have h6 : #{p ∈ S | v ∈ free A ℓ (insert c C) p} + #{p ∈ T v | ℓ c v ≤ ℓ p v} ≤ #(T v) := by omega
      have h7 : (#{p ∈ S | v ∈ free A ℓ (insert c C) p} : ℝ) + #{p ∈ T v | ℓ c v ≤ ℓ p v} ≤ #(T v) := by
        exact_mod_cast h6
      linarith
    · rw [sub_zero]
      exact_mod_cast card_le_card fun p hp => by
        rw [mem_filter] at hp ⊢
        exact ⟨hp.1, free_mono A ℓ (subset_insert c C) p hp.2⟩
  -- the best guard is at least as good as the average
  obtain ⟨c, hc, hcD⟩ : ∃ c ∈ S, s * load A ℓ s C / (2 * Fintype.card V) ≤ D c := by
    by_contra! h
    have h1 := sum_lt_sum_of_nonempty hne h
    rw [sum_const, nsmul_eq_mul] at h1
    have h2 : 2 * Fintype.card V * ∑ c ∈ S, D c < #S * s * load A ℓ s C := by
      calc _ < 2 * Fintype.card V * (#S * (s * load A ℓ s C / (2 * Fintype.card V))) :=
            mul_lt_mul_of_pos_left h1 (by positivity)
        _ = _ := by field_simp
    nlinarith
  refine ⟨insert c C, card_insert_le _ _, (hload c hc).trans ?_⟩
  have : (1 - s / (2 * (Fintype.card V : ℝ))) * load A ℓ s C =
      load A ℓ s C - s * load A ℓ s C / (2 * Fintype.card V) := by ring
  linarith

/-- **Standing guards.** With `m > (4n / s) ln n` guards, every vertex has at most `s` free moves. -/
theorem exists_guards [Nonempty V] (s m : ℕ) (hs : 0 < s)
    (hm : 4 * Fintype.card V / s * Real.log (Fintype.card V) < m) :
    ∃ C : Finset V, #C ≤ m ∧ ∀ p, #(free A ℓ C p) ≤ s := by
  classical
  obtain ⟨n, hn⟩ : ∃ n : ℝ, n = Fintype.card V := ⟨_, rfl⟩
  rw [← hn] at hm
  have hn0 : 0 < n := by rw [hn]; exact_mod_cast Fintype.card_pos
  have hs0 : (0 : ℝ) < s := by exact_mod_cast hs
  rcases lt_or_ge (Fintype.card V) s with hlt | hle
  · exact ⟨∅, by simp, fun p => (card_le_univ _).trans hlt.le⟩
  have hle' : (s : ℝ) ≤ n := by rw [hn]; exact_mod_cast hle
  have hq : 0 ≤ 1 - s / (2 * n) := by
    rw [sub_nonneg, div_le_one (by positivity)]; linarith
  have key : ∀ m : ℕ, ∃ C : Finset V, #C ≤ m ∧ load A ℓ s C ≤ (1 - s / (2 * n)) ^ m * (n * n) := by
    intro m
    induction m with
    | zero =>
      refine ⟨∅, by simp, ?_⟩
      rw [pow_zero, one_mul, load]
      calc _ ≤ ∑ _p ∈ heavy A ℓ s ∅, n := sum_le_sum fun p _ => by
            rw [hn]; exact_mod_cast card_le_univ _
        _ ≤ n * n := by
            rw [sum_const, nsmul_eq_mul]
            refine mul_le_mul_of_nonneg_right ?_ hn0.le
            rw [hn]; exact_mod_cast card_le_univ _
    | succ m ih =>
      obtain ⟨C, h1, h2⟩ := ih
      obtain ⟨C', h3, h4⟩ := add_guard A ℓ s C
      exact ⟨C', by omega, h4.trans (by rw [← hn, pow_succ']; rw [mul_assoc]; exact mul_le_mul_of_nonneg_left h2 hq)⟩
  obtain ⟨C, h1, h2⟩ := key m
  refine ⟨C, h1, fun p => ?_⟩
  by_contra! hp
  have h3 : (1 : ℝ) ≤ load A ℓ s C := by
    have hmem : p ∈ heavy A ℓ s C := by simpa [heavy] using hp
    have h4 := single_le_sum (f := fun p => (#(free A ℓ C p) : ℝ)) (fun _ _ => by positivity) hmem
    have : (1 : ℝ) ≤ #(free A ℓ C p) := by exact_mod_cast (Nat.zero_le s).trans_lt hp
    exact this.trans h4
  have h5 : (1 - s / (2 * n)) ^ m ≤ Real.exp (-(s / (2 * n) * m)) := by
    have := Real.add_one_le_exp (-(s / (2 * n)))
    calc _ ≤ Real.exp (-(s / (2 * n))) ^ m := pow_le_pow_left₀ hq (by linarith) _
      _ = _ := by rw [← Real.exp_nat_mul]; congr 1; ring
  have h6 : 2 * Real.log n < s / (2 * n) * m := by
    have := mul_lt_mul_of_pos_left hm (show 0 < s / (2 * n) by positivity)
    calc 2 * Real.log n = s / (2 * n) * (4 * n / s * Real.log n) := by field_simp; ring
      _ < _ := this
  have h7 : Real.exp (-(s / (2 * n) * m)) * (n * n) < 1 := by
    have h8 : n * n = Real.exp (2 * Real.log n) := by rw [two_mul, Real.exp_add, Real.exp_log hn0]
    rw [h8, ← Real.exp_add, Real.exp_lt_one_iff]; linarith
  have h9 := mul_le_mul_of_nonneg_right h5 (show 0 ≤ n * n by positivity)
  linarith

end Chase

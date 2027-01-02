import MetricDimension.ArcStep

/-! The strategy in a quotient of prime order `p ≥ 5`, `p ≠ 7`, in three or four rounds. -/

open Finset

set_option linter.unusedSectionVars false

namespace MetricDimension

section
variable {I : Type} [Fintype I] [DecidableEq I] {L : I → I → I} {p : ℕ} {M : ℕ} {q : Fin 3 → I → ZMod p} {H : ℤ} {m : ℕ}

/-- A round after which the target is found. -/
theorem arc_end [NeZero p] (g : Game L M q H) (hp : (p : ℤ) = H + 1 + m) (H0 : 0 ≤ H) {S : ℤ} {P : (Fin 3 → ℤ) → Prop} (hh : Hits p H S P) (c : Fin 3 → ZMod p)
    (hc : c 0 + c 1 + c 2 + S = 0) (K N : Fin 3 → ZMod p → Prop)
    (h1 : ∀ d r, K d r → ∀ j : ℤ, 0 ≤ j → j ≤ m → r ≠ c d - j)
    (h2 : ∀ d r, N d r ∨ K d r → ∀ j k : ℤ, 0 ≤ j → j ≤ m → 0 ≤ k → k ≤ m → r + (c (d + 1) - j) + (c (d + 2) - k) ≠ 0) : WinK L M q (mkK K N) :=
  arc_step g hp H0 hh c hc K N h1 (fun d r nk => ⟨_, win_none, fun j k a b a' b' e => absurd e (h2 d r nk j k a b a' b')⟩)
    fun r _ _ _ _ d _ _ kd _ ⟨j, k, a, b, a', b', e⟩ _ => h2 d _ (.inr kd) j k a b a' b' e

/-- To check a claim on `TK` and `TN`, take the directions one by one. -/
lemma tk_cases {d : Fin 3} {x a : ZMod p} {n : ℤ} {Q : Fin 3 → ZMod p → Prop}
    (h0 : Q d x) (h1 : ∀ i : ℤ, 0 ≤ i → i < n → Q (d + 1) (a + i)) (h2 : ∀ i : ℤ, 0 ≤ i → i < n → Q (d + 2) (-x - a - i)) :
    ∀ e r, TN d x e r ∨ TK d x a n e r → Q e r := fun e r h => by
  rcases three_cov d e with rfl | rfl | rfl
  · rw [TN, TK, at3_0, at3_0] at h
    rcases h with rfl | h <;> [exact h0; exact h.elim]
  · rw [TN, TK, at3_1, at3_1] at h
    obtain h | ⟨i, a, b, rfl⟩ := h <;> [exact h.elim; exact h1 i a b]
  · rw [TN, TK, at3_2, at3_2] at h
    obtain h | ⟨i, a, b, rfl⟩ := h <;> [exact h.elim; exact h2 i a b]

lemma tk_cases' {d : Fin 3} {x a : ZMod p} {n : ℤ} {Q : Fin 3 → ZMod p → Prop}
    (h1 : ∀ i : ℤ, 0 ≤ i → i < n → Q (d + 1) (a + i)) (h2 : ∀ i : ℤ, 0 ≤ i → i < n → Q (d + 2) (-x - a - i)) :
    ∀ e r, TK d x a n e r → Q e r := fun e r h => by
  rcases three_cov d e with rfl | rfl | rfl
  · rw [TK, at3_0] at h; exact h.elim
  · rw [TK, at3_1] at h
    obtain ⟨i, a, b, rfl⟩ := h; exact h1 i a b
  · rw [TK, at3_2] at h
    obtain ⟨i, a, b, rfl⟩ := h; exact h2 i a b

/-- One class left on a named line. -/
theorem tk_one [NeZero p] (hp : p = 3 * m + 1) (m2 : 2 ≤ m) (g : Game L M q (2 * m)) (d : Fin 3) (x a : ZMod p) :
    WinK L M q (mkK (TK d x a 1) (TN d x)) := by
  have pc : (p : ℤ) = 3 * m + 1 := by rw [hp]; push_cast; ring
  have pz : ((3 * m + 1 : ℤ) : ZMod p) = 0 := by rw [← pc]; simp
  obtain ⟨P, hh⟩ : ∃ P, Hits (3 * m + 1) (2 * m) (3 * m) P := by
    have := hits_one_odd m (m - 1) (by omega)
    rw [show 3 * ((m - 1 : ℕ) : ℤ) + 3 = 3 * m by omega] at this
    exact ⟨_, this⟩
  rw [← pc] at hh
  refine arc_end (m := m) g (by rw [pc]; ring) (by positivity) hh (at3 d (x + (m : ℤ)) (a + (m + 1 : ℤ)) (-x - a + (m + 1 : ℤ))) ?_ _ _
    (tk_cases' (fun i i0 i1 j j0 j1 e => ?_) fun i i0 i1 j j0 j1 e => ?_) (tk_cases (fun j k' j0 j1 k0 k1 e => ?_) (fun i i0 i1 j k' j0 j1 k0 k1 e => ?_) fun i i0 i1 j k' j0 j1 k0 k1 e => ?_)
  · rw [sum3 _ d, at3_0, at3_1, at3_2]; push_cast at pz ⊢; linear_combination 2 * pz
  · rw [at3_1] at e
    exact cast_ne (p := p) (-1) (i + j - (m + 1)) (by omega) (by omega) (by push_cast at *; linear_combination e)
  · rw [at3_2] at e
    exact cast_ne (p := p) (-1) (j - i - (m + 1)) (by omega) (by omega) (by push_cast at *; linear_combination e)
  · rw [at3_1, at3_2] at e
    exact cast_ne (p := p) 0 (2 * m + 2 - j - k') (by omega) (by omega) (by push_cast at *; linear_combination e)
  · rw [f11, f12, at3_0, at3_2] at e
    exact cast_ne (p := p) 0 (i + 2 * m + 1 - j - k') (by omega) (by omega) (by push_cast at *; linear_combination e)
  · rw [f21, f22, at3_0, at3_1] at e
    exact cast_ne (p := p) 0 (2 * m + 1 - i - j - k') (by omega) (by omega) (by push_cast at *; linear_combination e)

/-- The sums that occur in the next round, `p = 3m+1`. -/
lemma sums_one (m2 : 2 ≤ m) : ∃ (S : ℤ) (P : _), Hits (3 * m + 1) (2 * m) S P ∧ (3 * (m : ℤ) + 1) ∣ 4 * m + 1 + S := by
  obtain ⟨a, h | h | h⟩ : ∃ a, m = 3 * a ∨ m = 3 * a + 1 ∨ m = 3 * a + 2 := ⟨m / 3, by omega⟩
  · exact ⟨_, _, hits_one_even m (2 * a) (by omega) (by omega), 2, by push_cast [h]; ring⟩
  · exact ⟨_, _, hits_one_odd m (2 * a) (by omega), 2, by push_cast [h]; ring⟩
  · exact ⟨_, _, (hits_one_odd m a (by omega)).reflect, 3, by push_cast [h]; ring⟩

lemma sums_two (m1 : 1 ≤ m) : ∃ (δ S : ℤ) (P : _), 0 ≤ δ ∧ δ ≤ 1 ∧ Hits (3 * m + 2) (2 * m + 1) S P ∧ (3 * (m : ℤ) + 2) ∣ 4 * m + 1 + δ + S := by
  obtain ⟨a, h | h | h⟩ : ∃ a, m = 3 * a ∨ m = 3 * a + 1 ∨ m = 3 * a + 2 := ⟨m / 3, by omega⟩
  · exact ⟨0, _, _, le_rfl, by norm_num, hits_two m (2 * a) (by omega), 2, by push_cast [h]; ring⟩
  · exact ⟨1, _, _, by norm_num, le_rfl, (hits_two m a (by omega)).reflect, 3, by push_cast [h]; ring⟩
  · exact ⟨0, _, _, le_rfl, by norm_num, (hits_two m a (by omega)).reflect, 3, by push_cast [h]; ring⟩

/-- At most `m` classes in a row left on a named line, `p = 3m+1`. -/
theorem tk_win_one [NeZero p] (hp : p = 3 * m + 1) (m2 : 2 ≤ m) (g : Game L M q (2 * m)) (d : Fin 3) (x a : ZMod p) :
    WinK L M q (mkK (TK d x a m) (TN d x)) := by
  have pc : (p : ℤ) = 3 * m + 1 := by rw [hp]; push_cast; ring
  have pz : ((3 * m + 1 : ℤ) : ZMod p) = 0 := by rw [← pc]; simp
  obtain ⟨S, P, hh, u, hu⟩ := sums_one m2
  have hu : (4 * m + 1 + S : ZMod p) = 0 := by exact_mod_cast (congrArg (Int.cast : ℤ → ZMod p) hu).trans (by rw [Int.cast_mul, pz, zero_mul])
  rw [← pc] at hh
  have b1 : ∀ i : ℤ, 0 ≤ i → i < m → ∀ j k : ℤ, 0 ≤ j → j ≤ m → 0 ≤ k → k ≤ m →
      a + i + (at3 d (x + (m : ℤ)) (a + (2 * m : ℤ)) (-x - a + (m + 1 : ℤ)) (d + 1 + 1) - j) + (at3 d (x + (m : ℤ)) (a + (2 * m : ℤ)) (-x - a + (m + 1 : ℤ)) (d + 1 + 2) - k) ≠ 0 :=
    fun i i0 i1 j k j0 j1 k0 k1 e => by
      rw [f11, f12, at3_0, at3_2] at e
      exact cast_ne (p := p) 0 (i + 2 * m + 1 - j - k) (by omega) (by omega) (by push_cast at *; linear_combination e)
  have b2 : ∀ i : ℤ, 0 ≤ i → i < m → ∀ j k : ℤ, 0 ≤ j → j ≤ m → 0 ≤ k → k ≤ m →
      -x - a - i + (at3 d (x + (m : ℤ)) (a + (2 * m : ℤ)) (-x - a + (m + 1 : ℤ)) (d + 2 + 1) - j) + (at3 d (x + (m : ℤ)) (a + (2 * m : ℤ)) (-x - a + (m + 1 : ℤ)) (d + 2 + 2) - k) ≠ 0 :=
    fun i i0 i1 j k j0 j1 k0 k1 e => by
      rw [f21, f22, at3_0, at3_1] at e
      exact cast_ne (p := p) 0 (3 * m - i - j - k) (by omega) (by omega) (by push_cast at *; linear_combination e)
  have b3 : ∀ e r, TK d x a m e r → ∀ j k : ℤ, 0 ≤ j → j ≤ m → 0 ≤ k → k ≤ m →
      r + (at3 d (x + (m : ℤ)) (a + (2 * m : ℤ)) (-x - a + (m + 1 : ℤ)) (e + 1) - j) + (at3 d (x + (m : ℤ)) (a + (2 * m : ℤ)) (-x - a + (m + 1 : ℤ)) (e + 2) - k) ≠ 0 :=
    tk_cases' b1 b2
  refine arc_step (m := m) g (by rw [pc]; ring) (by positivity) hh (at3 d (x + (m : ℤ)) (a + (2 * m : ℤ)) (-x - a + (m + 1 : ℤ))) ?_ _ _
    (tk_cases' (fun i i0 i1 j j0 j1 e => ?_) fun i i0 i1 j j0 j1 e => ?_) (tk_cases ?_ (fun i i0 i1 => ?_) fun i i0 i1 => ?_)
    fun r _ _ _ _ e _ _ ke _ ⟨j, k, a, b, a', b', z⟩ _ => b3 e _ ke j k a b a' b' z
  · rw [sum3 _ d, at3_0, at3_1, at3_2]; push_cast; linear_combination hu
  · rw [at3_1] at e
    exact cast_ne (p := p) (-1) (i + j - 2 * m) (by omega) (by omega) (by push_cast at *; linear_combination e)
  · rw [at3_2] at e
    exact cast_ne (p := p) (-1) (j - i - (m + 1)) (by omega) (by omega) (by push_cast at *; linear_combination e)
  · refine ⟨_, tk_one hp m2 g d x (a + (2 * m : ℤ)), fun j k j0 j1 k0 k1 e => ?_⟩
    rw [at3_1, at3_2] at e ⊢
    have jk : j = 0 ∧ k = 0 := by
      by_contra n
      exact cast_ne (p := p) 0 (3 * m + 1 - j - k) (by omega) (by omega) (by push_cast at *; linear_combination e)
    obtain ⟨rfl, rfl⟩ := jk
    refine ⟨mkK_N.mpr ?_, mkK_K.mpr ?_, mkK_K.mpr ?_⟩
    · rw [TN, at3_0]
    · rw [TK, at3_1]; exact ⟨0, le_rfl, by norm_num, by push_cast; ring⟩
    · rw [TK, at3_2]; exact ⟨0, le_rfl, by norm_num, by push_cast at *; linear_combination pz⟩
  · exact ⟨_, win_none, fun j k j0 j1 k0 k1 e => absurd e (b1 i i0 i1 j k j0 j1 k0 k1)⟩
  · exact ⟨_, win_none, fun j k j0 j1 k0 k1 e => absurd e (b2 i i0 i1 j k j0 j1 k0 k1)⟩

/-- At most `m` classes in a row left on a named line, `p = 3m+2`. -/
theorem tk_win_two [NeZero p] (hp : p = 3 * m + 2) (m1 : 1 ≤ m) (g : Game L M q (2 * m + 1)) (d : Fin 3) (x a : ZMod p) :
    WinK L M q (mkK (TK d x a m) (TN d x)) := by
  have pc : (p : ℤ) = 3 * m + 2 := by rw [hp]; push_cast; ring
  have pz : ((3 * m + 2 : ℤ) : ZMod p) = 0 := by rw [← pc]; simp
  obtain ⟨δ, S, P, δ0, δ1, hh, u, hu⟩ := sums_two m1
  have hu : (4 * m + 1 + δ + S : ZMod p) = 0 := by exact_mod_cast (congrArg (Int.cast : ℤ → ZMod p) hu).trans (by rw [Int.cast_mul, pz, zero_mul])
  rw [← pc] at hh
  refine arc_end (m := m) g (by rw [pc]; ring) (by positivity) hh (at3 d (x + (m + δ : ℤ)) (a + (2 * m : ℤ)) (-x - a + (m + 1 : ℤ))) ?_ _ _
    (tk_cases' (fun i i0 i1 j j0 j1 e => ?_) fun i i0 i1 j j0 j1 e => ?_) (tk_cases (fun j k' j0 j1 k0 k1 e => ?_) (fun i i0 i1 j k' j0 j1 k0 k1 e => ?_) fun i i0 i1 j k' j0 j1 k0 k1 e => ?_)
  · rw [sum3 _ d, at3_0, at3_1, at3_2]; push_cast; linear_combination hu
  · rw [at3_1] at e
    exact cast_ne (p := p) (-1) (i + j - 2 * m) (by omega) (by omega) (by push_cast at *; linear_combination e)
  · rw [at3_2] at e
    exact cast_ne (p := p) (-1) (j - i - (m + 1)) (by omega) (by omega) (by push_cast at *; linear_combination e)
  · rw [at3_1, at3_2] at e
    exact cast_ne (p := p) 0 (3 * m + 1 - j - k') (by omega) (by omega) (by push_cast at *; linear_combination e)
  · rw [f11, f12, at3_0, at3_2] at e
    exact cast_ne (p := p) 0 (i + 2 * m + 1 + δ - j - k') (by omega) (by omega) (by push_cast at *; linear_combination e)
  · rw [f21, f22, at3_0, at3_1] at e
    exact cast_ne (p := p) 0 (3 * m + δ - i - j - k') (by omega) (by omega) (by push_cast at *; linear_combination e)

end

end MetricDimension

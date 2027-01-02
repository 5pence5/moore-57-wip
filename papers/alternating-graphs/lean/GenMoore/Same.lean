import GenMoore.Transitive

/-! # The same number of triangles at every vertex, in any degree -/

namespace GenMoore

open Matrix Finset

/-- The finite search behind `same_triangles`; the degree is `k = E (E + 1) + 1`, so that
`4 k - 3 = (2 E + 1)²`. -/
theorem search_aux : ∀ i : Fin 20, ∀ a : Fin 48, ∀ b : Fin 50, 1 ≤ 50 * a.1 + b.1 →
    (25 * (39 + 8 * i.1)) % (2 * (50 * a.1 + b.1) + 1) = 0 →
    (i.1 * (4 * ((50 * a.1 + b.1) * (50 * a.1 + b.1 + 1)) - 3)) % 65 = 0 →
    2 * (i.1 * (4 * ((50 * a.1 + b.1) * (50 * a.1 + b.1 + 1)) - 3)) ≤
      65 * ((50 * a.1 + b.1) * (50 * a.1 + b.1 + 1) + 1) → i.1 = 0 ∨ i.1 = 3 ∧ 50 * a.1 + b.1 = 31 := by
  decide +kernel

theorem search (E : ℕ) (hE : E < 2400) (i : ℕ) (hi : i < 20) (h1 : 1 ≤ E)
    (h2 : (25 * (39 + 8 * i)) % (2 * E + 1) = 0) (h3 : (i * (4 * (E * (E + 1)) - 3)) % 65 = 0)
    (h4 : 2 * (i * (4 * (E * (E + 1)) - 3)) ≤ 65 * (E * (E + 1) + 1)) : i = 0 ∨ i = 3 ∧ E = 31 := by
  have := search_aux ⟨i, hi⟩ ⟨E / 50, by omega⟩ ⟨E % 50, Nat.mod_lt _ (by norm_num)⟩
  simp only [Nat.div_add_mod] at this
  exact this h1 h2 h3 h4

theorem search0 : ∀ E < 8, 1 ≤ E → 15 % (2 * E + 1) = 0 → E = 1 ∨ E = 2 ∨ E = 7 := by decide

variable {V : Type*} [Fintype V] [DecidableEq V] {k : ℤ} {A B : Matrix V V ℤ}

theorem trace_DD_const (h : Pair k A B) {c : ℕ} (hc : ∀ x, tri (graph A) x = c) :
    trace ((A - B) * (A - B)) = 4 * ((k ^ 2 + 1) * c) ∧ (k ^ 2 + 1) * (2 * c) ≤ (k ^ 2 + 1) * k := by
  have h1 : trace ((A - B) * (A - B)) = trace (A * A) + trace (B * B) - 2 * trace (A * B) := by
    rw [sub_mul, mul_sub, mul_sub, trace_sub, trace_sub, trace_sub, trace_mul_comm B A]; ring
  have h2 := trace_AAA h.toHalf
  have h3 := trace_AB h
  have h4 := sum_tri (graph A)
  simp only [hc, sum_const, card_univ, smul_eq_mul] at h4
  have h5 : (k ^ 2 + 1) * c = 3 * (((graph A).cliqueFinset 3).card : ℤ) := by
    rw [← h.card]; exact_mod_cast h4
  rw [h1, trace_AA h.toHalf, trace_AA h.swap.toHalf]
  have h6 : (0 : ℤ) ≤ ((graph A ⊓ graph B).edgeFinset.card : ℤ) := by positivity
  constructor <;> linarith

theorem eq_of_trace_DD (h : Pair k A B) (h0 : trace ((A - B) * (A - B)) = 0) : A = B := by
  have h1 : ∑ x, ∑ y, (A x y - B x y) ^ 2 = 0 := by
    rw [← h0]; simp only [trace, diag_apply, Matrix.mul_apply, sub_apply]
    refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => ?_
    have h1 := h.symA x y
    have h2 := h.symB x y
    change _ = (A x y - B x y) * (A y x - B y x)
    rw [h1, h2]; ring
  ext x y
  have h2 := (sum_eq_zero_iff_of_nonneg fun x _ => sum_nonneg fun y _ => sq_nonneg _).1 h1 x (mem_univ x)
  have h3 := (sum_eq_zero_iff_of_nonneg fun y _ => sq_nonneg _).1 h2 y (mem_univ y)
  exact sub_eq_zero.1 (pow_eq_zero_iff (two_ne_zero)|>.1 h3)

/-- **If every vertex lies in the same number `c` of triangles, then either the two graphs are equal (so
they are a Moore graph) and the degree is 2, 3, 7 or 57, or the degree is 993 and `c = 183`.** -/
theorem same_triangles (h : Pair k A B) (hk : 2 ≤ k) {c : ℕ} (hc : ∀ x, tri (graph A) x = c) :
    (A = B ∧ c = 0 ∧ (k = 2 ∨ k = 3 ∨ k = 7 ∨ k = 57)) ∨ (k = 993 ∧ c = 183) := by
  obtain ⟨ht, hb⟩ := trace_DD_const h hc
  have hb' : 2 * (c : ℤ) ≤ k := le_of_mul_le_mul_left hb (by positivity)
  have hk' : (2 : ℝ) ≤ k := by exact_mod_cast hk
  have hq : 4 * (k : ℝ) - 7 ≠ 0 := by intro h; linarith
  by_cases hs : IsSquare (4 * k - 3)
  · -- the multiplicity of the second kind
    obtain ⟨w, hw⟩ : ∃ w : ℕ, (w : ℤ) * (4 * k - 7) = 2 * ((k ^ 2 + 1) * c) := by
      have hr : √(4 * (k : ℝ) - 7) ^ 2 = 4 * k - 7 := Real.sq_sqrt (by linarith)
      have h1 := second_kind h hk (θ := (1 + √(4 * (k : ℝ) - 7)) / 2) (by linear_combination hr / 4)
      generalize Module.finrank ℝ (Module.End.eigenspace (toLin' (re A)) _) = w at h1
      refine ⟨w, ?_⟩
      rw [ht] at h1
      have h2 : (w : ℝ) * (4 * k - 7) = 2 * ((k ^ 2 + 1) * c) := by
        push_cast at h1; field_simp at h1; linarith
      exact_mod_cast h2
    obtain ⟨r, hr⟩ := hs
    obtain ⟨E, hE1, rfl⟩ : ∃ E : ℕ, 1 ≤ E ∧ k = E * (E + 1) + 1 := by
      have h1 : ((r.natAbs : ℤ)) * r.natAbs = 4 * k - 3 := by rw [← Int.natAbs_mul_self' r] at hr; exact hr.symm
      generalize r.natAbs = s at h1
      rcases Nat.even_or_odd' s with ⟨E, rfl | rfl⟩
      · push_cast at h1; ring_nf at h1; omega
      · refine ⟨E, ?_, by push_cast at h1; linarith⟩
        by_contra h0
        obtain rfl : E = 0 := by omega
        norm_num at h1; omega
    obtain ⟨m, hm⟩ : ∃ m : ℕ, (2 * (m : ℤ) - ((E : ℤ) * (E + 1) + 1) ^ 2 + 2 * w) * (2 * E + 1) =
        ((E : ℤ) * (E + 1) + 1) ^ 2 - 2 * (E * (E + 1) + 1) - 4 * w := by
      have h1 := first_kind h hk (θ := (E : ℝ)) (by push_cast; ring)
      generalize Module.finrank ℝ (Module.End.eigenspace (toLin' (re A)) _) = m at h1
      refine ⟨m, ?_⟩
      have h2 : (4 * ((((E:ℤ) * (E + 1) + 1 : ℤ)) : ℝ) - 7)⁻¹ * ((trace ((A - B) * (A - B)) : ℤ) : ℝ) = 2 * w := by
        rw [inv_mul_eq_iff_eq_mul₀ hq, ht]
        have := congrArg (Int.cast : ℤ → ℝ) hw
        push_cast at this ⊢; linarith
      rw [(trace_aQ h hk).2, trace_Q h, h2] at h1
      have hE : (2 * (E : ℝ) + 1) ≠ 0 := by positivity
      have h3 : (2 * (m : ℝ) - ((E : ℝ) * (E + 1) + 1) ^ 2 + 2 * w) * (2 * E + 1) =
          ((E : ℝ) * (E + 1) + 1) ^ 2 - 2 * (E * (E + 1) + 1) - 4 * w := by
        push_cast at h1; field_simp at h1; linear_combination h1
      exact_mod_cast h3
    have hqpos : (0 : ℤ) < 4 * (E * (E + 1) + 1) - 7 := by omega
    -- `4 k - 7` divides `65 c`
    obtain ⟨i, hi⟩ : ∃ i : ℤ, 65 * (c : ℤ) = (4 * (E * (E + 1) + 1) - 7) * i := by
      have h1 : (4 * ((E : ℤ) * (E + 1) + 1) - 7) ∣ 2 * (65 * c) :=
        ⟨16 * w - 2 * c * (4 * (E * (E + 1) + 1) + 7), by linear_combination -16 * hw⟩
      have h2 : IsCoprime (4 * ((E : ℤ) * (E + 1) + 1) - 7) 2 :=
        ⟨1, -(2 * ((E : ℤ) * (E + 1) + 1) - 4), by ring⟩
      exact h2.dvd_of_dvd_mul_left h1
    have hi0 : 0 ≤ i := by
      by_contra h0
      nlinarith [mul_pos hqpos (by omega : 0 < -i)]
    lift i to ℕ using hi0
    have h65 : 65 * (w : ℤ) = 2 * ((E * (E + 1) + 1) ^ 2 + 1) * i := by
      refine mul_right_cancel₀ hqpos.ne' ?_
      linear_combination 65 * hw + 2 * ((E * (E + 1) + 1) ^ 2 + 1) * hi
    have hdvd : ((2 * E + 1 : ℕ) : ℤ) ∣ ((25 * (39 + 8 * i) : ℕ) : ℤ) := by
      have h1 : (2 * (E : ℤ) + 1) ∣ 15 + 64 * w := by
        refine ⟨-16 * (2 * (m : ℤ) - ((E : ℤ) * (E + 1) + 1) ^ 2 + 2 * w) +
          (2 * E + 1) * ((2 * E + 1) ^ 2 + 6 - 8), ?_⟩
        linear_combination 16 * hm
      obtain ⟨z, hz⟩ := h1
      refine ⟨65 * z - 8 * i * (2 * E + 1) * ((2 * E + 1) ^ 2 + 6), ?_⟩
      push_cast
      linear_combination 65 * hz - 64 * h65
    have hdvd' : 2 * E + 1 ∣ 25 * (39 + 8 * i) := by exact_mod_cast hdvd
    have hX : 2 ≤ E * (E + 1) := by nlinarith
    have hi' : 65 * c = (4 * (E * (E + 1)) - 3) * i := by
      zify [show 3 ≤ 4 * (E * (E + 1)) by omega]; linear_combination hi
    have hb2 : 2 * c ≤ E * (E + 1) + 1 := by exact_mod_cast hb'
    have hi20 : i < 20 := by
      by_contra h0
      push Not at h0
      have h1 := Nat.mul_le_mul_left (4 * (E * (E + 1)) - 3) h0
      omega
    have hE24 : E < 2400 := by
      have := Nat.le_of_dvd (by positivity) hdvd'
      omega
    rcases search E hE24 i hi20 hE1 (Nat.mod_eq_zero_of_dvd hdvd')
      (by rw [mul_comm, ← hi']; simp) (by rw [mul_comm i, ← hi']; omega) with h1 | ⟨h1, h2⟩
    · left
      obtain rfl : i = 0 := h1
      have hc0 : c = 0 := by omega
      have hw0 : w = 0 := by
        have : 65 * (w : ℤ) = 0 := by rw [h65]; simp
        omega
      subst hc0 hw0
      refine ⟨eq_of_trace_DD h (by rw [ht]; simp), rfl, ?_⟩
      have h1 : 2 * E + 1 ∣ 15 := by
        have : ((2 * E + 1 : ℕ) : ℤ) ∣ ((15 : ℕ) : ℤ) := by
          refine ⟨-16 * (2 * (m : ℤ) - ((E : ℤ) * (E + 1) + 1) ^ 2) +
            (2 * E + 1) * ((2 * E + 1) ^ 2 + 6 - 8), ?_⟩
          push_cast at hm ⊢
          linear_combination 16 * hm
        exact_mod_cast this
      have h2 := Nat.le_of_dvd (by norm_num) h1
      rcases search0 E (by omega) hE1 (Nat.mod_eq_zero_of_dvd h1) with rfl | rfl | rfl <;> norm_num
    · right
      obtain rfl : i = 3 := h1
      obtain rfl : E = 31 := h2
      refine ⟨by norm_num, by omega⟩
  · -- `4 k - 3` is not a square
    left
    have h1 := trace_DD h hk hs
    rw [ht] at h1
    have h2 : k ^ 2 + 1 ∣ 10 * k + 15 :=
      ⟨8 * c - (4 * k - 15), by linear_combination -h1⟩
    have h3 := Int.le_of_dvd (by omega) h2
    have h4 : k ≤ 11 := by nlinarith
    have h5 : k = 2 := by
      interval_cases k <;> first | rfl | (revert h2; decide) | (exact absurd ⟨3, by norm_num⟩ hs)
    subst h5
    have hc0 : c = 0 := by omega
    subst hc0
    exact ⟨eq_of_trace_DD h (by rw [ht]; simp), rfl, Or.inl rfl⟩

/-- **A pair with a vertex-transitive symmetry group is a Moore graph of degree 2, 3, 7 or 57 taken twice,
or has degree 993.** -/
theorem transitive (h : Pair k A B) (hk : 2 ≤ k) {G : Type*} [Group G] [MulAction G V]
    [MulAction.IsPretransitive G V] (hG : ∀ (g : G) x y, A (g • x) (g • y) = A x y) :
    (A = B ∧ (k = 2 ∨ k = 3 ∨ k = 7 ∨ k = 57)) ∨ k = 993 := by
  have hV : Nonempty V := by
    rw [← Fintype.card_pos_iff]
    have := h.card
    have h1 : (0 : ℤ) < Fintype.card V := by rw [this]; positivity
    exact_mod_cast h1
  obtain ⟨x₀⟩ := hV
  have hc : ∀ x, tri (graph A) x = tri (graph A) x₀ := fun x => by
    obtain ⟨g, rfl⟩ := MulAction.exists_smul_eq G x₀ x
    exact tri_smul hG g x₀
  rcases same_triangles h hk hc with ⟨h1, _, h2⟩ | ⟨h1, _⟩
  exacts [Or.inl ⟨h1, h2⟩, Or.inr h1]

end GenMoore






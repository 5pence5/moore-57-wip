import Covers.Small
import Covers.Spec

/-!
# The cutting theorem for covers with fibres of at least three vertices
-/

open Finset

set_option linter.unusedSectionVars false

namespace Covers

/-- The small cases, found by divisibility. -/
lemma small {H T r μ : ℕ} (hr : 3 ≤ r) (hT : T < H) (e : r * μ + H + 1 = (H + 1) * T)
    (hd : H + T ∣ T * ((H * T + 1) * (r - 1))) (hμ : 0 < μ)
    (hs : T = 2 ∨ (T = 3 ∧ r ≤ 5) ∨ (T = 4 ∧ r = 3)) :
    ∃ m₀, (m₀ = 3 ∨ (m₀ = 4 ∧ 1 ≤ μ ∧ H * T + μ < 2 * (μ + H - T) + 3 ∧ (μ + H - T) + μ + 1 ≤ H * T)) ∧
      Test (H * T) (μ + H - T) μ m₀ H := by
  obtain ⟨q, rfl⟩ : ∃ q, r = q + 1 := ⟨r - 1, by omega⟩
  simp only [Nat.add_sub_cancel] at hd
  rcases hs with rfl | ⟨rfl, h5⟩ | ⟨rfl, h5⟩
  · have hd2 : H + 2 ∣ 6 * q := by
      have h1 : H + 2 ∣ 4 * q * (H + 2) := Dvd.intro_left _ rfl
      have h2 : 2 * ((H * 2 + 1) * q) + 6 * q = 4 * q * (H + 2) := by ring
      exact (Nat.dvd_add_right hd).mp (h2 ▸ h1)
    obtain ⟨c, hc⟩ := hd2
    have hH : H = (q + 1) * μ - 1 := by omega
    have e' : H + 1 = (q + 1) * μ := by omega
    have hc' : 6 * q = ((q + 1) * μ + 1) * c := by
      rw [hc, show H + 2 = (q + 1) * μ + 1 by omega]
    have c0 : 0 < c := by
      rcases Nat.eq_zero_or_pos c with rfl | h
      · omega
      · exact h
    have hcm : c * μ ≤ 5 := by
      by_contra h
      have : 6 * (q + 1) ≤ (c * μ) * (q + 1) := Nat.mul_le_mul_right _ (by omega)
      nlinarith
    have c1 : c ≤ 5 := by nlinarith
    have m1 : μ ≤ 5 := by nlinarith
    clear hd hc hH
    interval_cases c <;> interval_cases μ <;> first
      | omega
      | (have hh : H = 4 := by omega
         subst hh
         exact ⟨3, Or.inl rfl, t_8_3_1⟩)
      | (have hh : H = 7 := by omega
         subst hh
         exact ⟨4, Or.inr ⟨rfl, by norm_num, by norm_num, by norm_num⟩, t_14_7_2⟩)
      | (have hh : H = 10 := by omega
         subst hh
         exact ⟨3, Or.inl rfl, t_20_9_1⟩)
      | (have hh : H = 34 := by omega
         subst hh
         exact ⟨4, Or.inr ⟨rfl, by norm_num, by norm_num, by norm_num⟩, t_68_37_5⟩)
  · have hd2 : H + 3 ∣ 24 * q := by
      have h1 : H + 3 ∣ 9 * q * (H + 3) := Dvd.intro_left _ rfl
      have h2 : 3 * ((H * 3 + 1) * q) + 24 * q = 9 * q * (H + 3) := by ring
      exact (Nat.dvd_add_right hd).mp (h2 ▸ h1)
    have hq : q = 2 ∨ q = 3 ∨ q = 4 := by omega
    have hb : H ≤ 93 := by have := Nat.le_of_dvd (show 0 < 24 * q by omega) hd2; omega
    clear hd
    rcases hq with rfl | rfl | rfl <;> interval_cases H <;> first
      | omega
      | (exfalso; revert hd2; decide)
      | (have hh : μ = 4 := by omega
         subst hh
         exact ⟨3, Or.inl rfl, t_15_6_4⟩)
      | (have hh : μ = 3 := by omega
         subst hh
         exact ⟨3, Or.inl rfl, t_15_5_3⟩)
      | (have hh : μ = 5 := by omega
         subst hh
         exact ⟨3, Or.inl rfl, t_27_11_5⟩)
      | (have hh : μ = 4 := by omega
         subst hh
         exact ⟨3, Or.inl rfl, t_27_10_4⟩)
      | (have hh : μ = 8 := by omega
         subst hh
         exact ⟨3, Or.inl rfl, t_45_20_8⟩)
      | (have hh : μ = 11 := by omega
         subst hh
         exact ⟨3, Or.inl rfl, t_63_29_11⟩)
      | (have hh : μ = 12 := by omega
         subst hh
         exact ⟨3, Or.inl rfl, t_87_38_12⟩)
      | (have hh : μ = 17 := by omega
         subst hh
         exact ⟨3, Or.inl rfl, t_99_47_17⟩)
      | (have hh : μ = 35 := by omega
         subst hh
         exact ⟨3, Or.inl rfl, t_207_101_35⟩)
  · have hd2 : H + 4 ∣ 60 * q := by
      have h1 : H + 4 ∣ 16 * q * (H + 4) := Dvd.intro_left _ rfl
      have h2 : 4 * ((H * 4 + 1) * q) + 60 * q = 16 * q * (H + 4) := by ring
      exact (Nat.dvd_add_right hd).mp (h2 ▸ h1)
    obtain rfl : q = 2 := by omega
    have hb : H ≤ 116 := by have := Nat.le_of_dvd (show 0 < 60 * 2 by omega) hd2; omega
    clear hd
    interval_cases H <;> first
      | omega
      | (exfalso; revert hd2; decide)
      | (have hh : μ = 7 := by omega
         subst hh
         exact ⟨3, Or.inl rfl, t_24_9_7⟩)
      | (have hh : μ = 9 := by omega
         subst hh
         exact ⟨3, Or.inl rfl, t_32_13_9⟩)
      | (have hh : μ = 12 := by omega
         subst hh
         exact ⟨3, Or.inl rfl, t_44_19_12⟩)
      | (have hh : μ = 17 := by omega
         subst hh
         exact ⟨3, Or.inl rfl, t_64_29_17⟩)
      | (have hh : μ = 21 := by omega
         subst hh
         exact ⟨3, Or.inl rfl, t_80_37_21⟩)
      | (have hh : μ = 27 := by omega
         subst hh
         exact ⟨3, Or.inl rfl, t_104_49_27⟩)
      | (have hh : μ = 37 := by omega
         subst hh
         exact ⟨3, Or.inl rfl, t_144_69_37⟩)
      | (have hh : μ = 57 := by omega
         subst hh
         exact ⟨3, Or.inl rfl, t_224_109_57⟩)
      | (have hh : μ = 117 := by omega
         subst hh
         exact ⟨3, Or.inl rfl, t_464_229_117⟩)

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {rel : V → V → Prop} [DecidableRel rel] {k a μ : ℕ}

/-- **Cuts, large fibres.** -/
theorem Cover.cut_large (h : Cover G rel k a μ) (x₀ : V) (hr : 3 ≤ (fib rel x₀).card) (hk : 0 < k)
    {S : Finset V} (hS : IsEdgeCut G S) : 2 * k - 2 - a ≤ S.card := by
  have two : ∀ x y, x ≠ y → ¬ G.Adj x y → (nb G x ∩ nb G y).card ≤ μ := by
    intro x y h1 h2
    by_cases q : rel x y
    · have : nb G x ∩ nb G y = ∅ := by
        rw [eq_empty_iff_forall_notMem]; intro z hz
        simp only [mem_inter, mem_nb] at hz
        exact h1 (h.uniq hz.1.symm hz.2.symm q)
      simp [this]
    · exact (h.two x y q h2).le
  obtain ⟨θ, τ, hθ, hτ, h1, h2, h3, h4⟩ := h.eigenvalues x₀ hk (by omega)
  obtain ⟨y, hy⟩ : (nb G x₀).Nonempty := by rw [← card_pos, h.reg]; exact hk
  have hc := h.count (by simpa using hy : G.Adj x₀ y)
  rw [h.fib_card_eq y x₀] at hc
  have hμ := h.pos
  generalize (fib rel x₀).card = r at hr hc h4
  have hcR : (k : ℝ) = 1 + a + (r - 1) * μ := by
    have h4 : (k : ℝ) = ((1 + a + (r - 1) * μ : ℕ) : ℝ) := by exact_mod_cast hc
    rw [h4]; push_cast [Nat.cast_sub (by omega : 1 ≤ r)]; rfl
  have hW : (r : ℝ) * μ = (θ + 1) * (τ - 1) := by linear_combination h2 - hcR - h1
  have ha : (a : ℝ) = μ + θ - τ := by linarith
  have hμR : (0 : ℝ) < μ := by exact_mod_cast hμ
  have hrR : (3 : ℝ) ≤ r := by exact_mod_cast hr
  have h3μ : 3 * (μ : ℝ) ≤ (θ + 1) * (τ - 1) := by rw [← hW]; nlinarith
  have hka : a + 3 ≤ k := by
    have : 2 * 1 ≤ (r - 1) * μ := Nat.mul_le_mul (by omega) hμ
    omega
  -- the main inequality as a test
  have main : 2 ≤ θ → (θ ≤ τ ∨ (5 ≤ τ ∧ τ ≤ θ) ∨ (τ = 4 ∧ 4 ≤ θ ∧ 4 * (μ : ℝ) ≤ 3 * (θ + 1)) ∨
      (τ = 3 ∧ 3 ≤ θ ∧ 6 * (μ : ℝ) ≤ 2 * (θ + 1))) → Test k a μ 3 θ := by
    intro t1 t2 m _ m2 δ _ d2 _
    have hsc : ((2 * k - 3 - a : ℕ) : ℝ) = 2 * k - 3 - a := by
      rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]; push_cast; ring
    have hm : 3 + θ * τ - (μ + θ - τ) - max (μ + θ - τ) μ ≤ (m : ℝ) := by
      have : (3 * k : ℝ) ≤ m + (2 * k - 3 - a) + 2 * a + max (a : ℝ) μ := by
        rw [← hsc]; exact_mod_cast m2
      rw [← ha, h1]; linarith
    have := test_main (m := m) (δ := δ) hμR.le (by rw [← ha]; positivity) h3μ t1 t2 hm d2
    rw [← ha, h1] at this
    rw [hsc]; exact this
  have fin : ∀ m₀, (m₀ = 3 ∨ (m₀ = 4 ∧ 1 ≤ μ ∧ k + μ < 2 * a + 3 ∧ a + μ + 1 ≤ k)) → Test k a μ m₀ θ →
      2 * k - 2 - a ≤ S.card := fun m₀ hm t => edge_cut' h.reg h.adj two h3 hm t hS
  rcases h4 with h4 | ⟨H, T, rfl, rfl, hd⟩
  · have e : θ = τ := by rw [h4] at h2; linarith
    refine fin 3 (Or.inl rfl) (main ?_ (Or.inl e.le))
    have : (4 : ℝ) ≤ k := by
      have : 2 * 1 ≤ (r - 1) * μ := Nat.mul_le_mul (by omega) hμ
      have : 4 ≤ k := by omega
      exact_mod_cast this
    rw [← h1, ← e] at this
    nlinarith
  have hkN : H * T = k := by exact_mod_cast h1
  have haN : a + T = μ + H := by
    have : (a : ℝ) + T = μ + H := by linarith
    exact_mod_cast this
  have hWN : r * μ + H + 1 = (H + 1) * T := by
    have : (r : ℝ) * μ + H + 1 = (H + 1) * T := by linarith
    exact_mod_cast this
  have hH0 : 0 < H := by exact_mod_cast hθ
  have hT0 : 0 < T := by exact_mod_cast hτ
  have hH2 : 2 ≤ H := by
    by_contra q
    obtain rfl : H = 1 := by omega
    have : 3 * μ ≤ r * μ := Nat.mul_le_mul_right _ hr
    omega
  have hH2' : (2 : ℝ) ≤ H := by exact_mod_cast hH2
  rcases le_or_gt H T with c | c
  · exact fin 3 (Or.inl rfl) (main hH2' (Or.inl (by exact_mod_cast c)))
  by_cases c5 : 5 ≤ T
  · exact fin 3 (Or.inl rfl) (main hH2' (Or.inr (Or.inl ⟨by exact_mod_cast c5, by exact_mod_cast c.le⟩)))
  by_cases c4 : T = 4 ∧ 4 ≤ r
  · obtain ⟨rfl, c4⟩ := c4
    refine fin 3 (Or.inl rfl) (main hH2' (Or.inr (Or.inr (Or.inl ⟨by norm_num, by exact_mod_cast c.le, ?_⟩))))
    have : 4 * μ ≤ r * μ := Nat.mul_le_mul_right _ c4
    have : 4 * μ ≤ 3 * (H + 1) := by omega
    exact_mod_cast this
  by_cases c3 : T = 3 ∧ 6 ≤ r
  · obtain ⟨rfl, c3⟩ := c3
    refine fin 3 (Or.inl rfl) (main hH2' (Or.inr (Or.inr (Or.inr ⟨by norm_num, by exact_mod_cast c.le, ?_⟩))))
    have : 6 * μ ≤ r * μ := Nat.mul_le_mul_right _ c3
    have : 6 * μ ≤ 2 * (H + 1) := by omega
    exact_mod_cast this
  have hT1 : T ≠ 1 := by
    rintro rfl
    have : 1 ≤ r * μ := Nat.mul_pos (by omega) hμ
    omega
  obtain rfl : a = μ + H - T := by omega
  subst hkN
  obtain ⟨m₀, q1, q2⟩ := small hr c hWN hd hμ (by omega)
  exact fin m₀ q1 q2

end Covers

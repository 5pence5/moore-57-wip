import MetricDimension.SevenWin
import MetricDimension.FourGroup

/-! **Every large abelian group**: with a share `2/3 + ε` of the cells as probes the target is found in the addition table. -/

open Finset

namespace MetricDimension

/-- A quotient of prime order `p ≥ 5`. -/
theorem abelian_prime {ε : ℝ} (hε : 0 < ε) (q0 : ℕ) : ∃ N : ℕ, ∀ (G : Type) [AddCommGroup G] [Fintype G] [DecidableEq G],
    N ≤ Fintype.card G → ∀ p : ℕ, p.Prime → 5 ≤ p → p ≤ q0 → ∀ π : G →+ ZMod p, Function.Surjective π →
      ⌊(2 / 3 + ε) * (Fintype.card G : ℝ)⌋₊ ∈ probeNumbers (latinGraph (table G)) := by
  obtain ⟨n1, h1⟩ := last_abelian hε
  obtain ⟨n2, h2⟩ := hits_round (half_pos hε) q0
  refine ⟨max n1 n2, fun G _ _ _ hn p pp p5 pq π hπ => ?_⟩
  haveI : NeZero p := ⟨pp.ne_zero⟩
  have gm : ∀ H : ℤ, Game (table G) ⌊(2 / 3 + ε) * (Fintype.card G : ℝ)⌋₊ (clas π) H := fun H =>
    ⟨table_latin, win_six fun K cK => by
      obtain ⟨P, cP, hP⟩ := h1 G ((le_max_left _ _).trans hn) K cK
      exact ⟨P, Nat.le_floor cP, hP⟩, fun x => by
      have := clas_sum π x 0
      have e : clas π 1 (lab (table G) 1 x) + clas π 2 (lab (table G) 2 x) = -clas π 0 (lab (table G) 0 x) := this
      rw [add_assoc, e, add_neg_cancel], fun S P hh c hc => by
      have := h2 G p ((le_max_right _ _).trans hn) pq π hπ H S P hh c hc
      rwa [show 2 * (ε / 2) = ε by ring] at this⟩
  have w : WinK (table G) ⌊(2 / 3 + ε) * (Fintype.card G : ℝ)⌋₊ (clas π) (mkK (fun _ _ => True) fun _ _ => False) := by
    have p2 : p % 2 = 1 := by rcases pp.eq_two_or_odd with h | h <;> omega
    have p3 : p % 3 ≠ 0 := fun h => by
      have := (Nat.prime_dvd_prime_iff_eq Nat.prime_three pp).mp (Nat.dvd_of_mod_eq_zero h); omega
    by_cases p1 : p % 3 = 1
    · by_cases p7 : p = 7
      · subst p7; exact win_seven (gm 4)
      · obtain ⟨u, rfl⟩ : ∃ u, p = 3 * (2 * u) + 1 := ⟨p / 6, by omega⟩
        exact win_arc_one (m := 2 * u) rfl (by omega) rfl (gm _)
    · obtain ⟨u, rfl⟩ : ∃ u, p = 3 * (2 * u + 1) + 2 := ⟨p / 6, by omega⟩
      exact win_arc_two (m := 2 * u + 1) rfl rfl (gm _)
  exact w univ ⟨fun _ => ∅, by simp, by simp, fun x _ => ⟨0, .inl (mkK_K.mpr trivial)⟩⟩

/-- **The theorem for all large abelian groups.** -/
theorem all_abelian {ε : ℝ} (hε : 0 < ε) : ∃ N : ℕ, ∀ (G : Type) [AddCommGroup G] [Fintype G] [DecidableEq G],
    N ≤ Fintype.card G → ⌊(2 / 3 + ε) * (Fintype.card G : ℝ)⌋₊ ∈ probeNumbers (latinGraph (table G)) := by
  obtain ⟨n1, h1⟩ := large_cyclic hε
  obtain ⟨n2, h2⟩ := abelian_two hε
  obtain ⟨n3, h3⟩ := abelian_three hε
  obtain ⟨n4, h4⟩ := abelian_prime hε n1
  refine ⟨max (max n3 n4) ((n1 + 2) ^ n2), fun G _ _ _ hn => ?_⟩
  obtain ⟨ι, _, n, n_gt, ⟨f⟩⟩ := AddCommGroup.equiv_directSum_zmod_of_finite' G
  classical
  let F : G ≃+ ((i : ι) → ZMod (n i)) := f.trans (DirectSum.addEquivProd _)
  have proj : ∀ i m, m ∣ n i → ∃ π : G →+ ZMod m, Function.Surjective π := fun i m hm =>
    ⟨((ZMod.castHom hm (ZMod m)).toAddMonoidHom.comp (Pi.evalAddMonoidHom _ i)).comp F.toAddMonoidHom,
      ((ZMod.castHom_surjective hm).comp (Function.surjective_eval i)).comp F.surjective⟩
  by_cases c3 : ∃ i, 3 ∣ n i
  · obtain ⟨i, hi⟩ := c3
    obtain ⟨π, hπ⟩ := proj i 3 hi
    exact h3 G ((le_max_left _ _).trans ((le_max_left _ _).trans hn)) π hπ
  by_cases cl : ∃ i, n1 ≤ n i
  · obtain ⟨i, hi⟩ := cl
    obtain ⟨π, hπ⟩ := proj i (n i) dvd_rfl
    haveI : NeZero (n i) := ⟨by have := n_gt i; omega⟩
    exact h1 G (n i) hi (fun h => c3 ⟨i, Nat.dvd_of_mod_eq_zero h⟩) π hπ
  by_cases cp : ∃ i p, p.Prime ∧ 5 ≤ p ∧ p ∣ n i
  · obtain ⟨i, p, pp, p5, hp⟩ := cp
    obtain ⟨π, hπ⟩ := proj i p hp
    refine h4 G ((le_max_right _ _).trans ((le_max_left _ _).trans hn)) p pp p5 ?_ π hπ
    have := Nat.le_of_dvd (by have := n_gt i; omega) hp
    have : ¬ n1 ≤ n i := fun h => cl ⟨i, h⟩
    omega
  have even : ∀ i, 2 ∣ n i := fun i => by
    obtain ⟨p, pp, hp⟩ := Nat.exists_prime_and_dvd (show n i ≠ 1 by have := n_gt i; omega)
    have a : ¬ 5 ≤ p := fun h => cp ⟨i, p, pp, h, hp⟩
    have b : p ≠ 3 := fun h => c3 ⟨i, h ▸ hp⟩
    have c := pp.two_le
    have d : p ≠ 4 := fun h => by rw [h] at pp; exact absurd pp (by norm_num)
    have : p = 2 := by omega
    exact this ▸ hp
  have size : n2 ≤ Fintype.card ι := by
    by_contra h
    have e : Fintype.card G = ∏ i, n i := by
      haveI : ∀ i, NeZero (n i) := fun i => ⟨by have := n_gt i; omega⟩
      rw [Fintype.card_congr F.toEquiv, Fintype.card_pi]; simp only [ZMod.card]
    have a : ∏ i, n i ≤ (n1 + 2) ^ Fintype.card ι := by
      refine (prod_le_pow_card univ n (n1 + 2) fun i _ => ?_).trans_eq (by rw [card_univ])
      have : ¬ n1 ≤ n i := fun h => cl ⟨i, h⟩
      omega
    have b : (n1 + 2) ^ Fintype.card ι < (n1 + 2) ^ n2 := Nat.pow_lt_pow_right (by omega) (by omega)
    have := (le_max_right _ _).trans hn
    omega
  refine h2 G (ι → ZMod 2) (fun x => by funext i; exact CharTwo.add_self_eq_zero (x i)) ?_
    ((AddMonoidHom.pi fun i => (ZMod.castHom (even i) (ZMod 2)).toAddMonoidHom.comp (Pi.evalAddMonoidHom _ i)).comp F.toAddMonoidHom) ?_
  · rw [Fintype.card_fun, ZMod.card]
    exact size.trans (Nat.lt_two_pow_self).le
  · intro y
    choose z hz using fun i => ZMod.castHom_surjective (even i) (y i)
    obtain ⟨g, hg⟩ := F.surjective z
    refine ⟨g, ?_⟩
    funext i
    show ZMod.castHom (even i) (ZMod 2) (F g i) = y i
    rw [hg]; exact hz i

/-- **The localization number of the addition table of a large abelian group is `(2/3 + o(1)) n`.** -/
theorem abelian_number {ε : ℝ} (hε : 0 < ε) : ∃ N : ℕ, ∀ (G : Type) [AddCommGroup G] [Fintype G] [DecidableEq G],
    N ≤ Fintype.card G → ⌊(2 / 3 + ε) * (Fintype.card G : ℝ)⌋₊ ∈ probeNumbers (latinGraph (table G)) ∧
      ∀ m ∈ probeNumbers (latinGraph (table G)), 2 * Fintype.card G ≤ 3 * m + 2 := by
  obtain ⟨N, h⟩ := all_abelian hε
  exact ⟨N, fun G _ _ _ hn => ⟨h G hn, fun m hm => latin_two_thirds table_latin hm⟩⟩

end MetricDimension

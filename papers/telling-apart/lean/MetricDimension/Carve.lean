import Mathlib

/-! Cutting a finite set into bounded parts such that few pairs `x, σ x` are separated, for finitely many
permutations `σ` under which balls grow slowly. -/

open Finset

namespace MetricDimension

/-- Balls around each point that grow at most like `Ψ`. -/
def Grows {V J : Type} (σ : J → V → V) (Ψ : ℕ → ℕ) : Prop :=
  ∀ x0 : V, ∃ B : ℕ → Finset V, x0 ∈ B 0 ∧ (∀ r, ∀ x ∈ B r, x ∈ B (r + 1) ∧ ∀ j, σ j x ∈ B (r + 1)) ∧
    ∀ r, (B r).card ≤ Ψ r

theorem carve (J : Type) [Fintype J] (Ψ : ℕ → ℕ) (hΨ : ∀ c : ℝ, 1 < c → ∃ R, (Ψ R : ℝ) < c ^ R) {δ : ℝ}
    (hδ : 0 < δ) : ∃ N : ℕ, ∀ (V : Type) [Fintype V] [DecidableEq V] (σ : J → V → V),
      (∀ j, ∃ j', ∀ x, σ j' (σ j x) = x) → Grows σ Ψ →
      ∃ part : V → V, (∀ v, (univ.filter fun x => part x = v).card ≤ N) ∧
        ∑ j, ((univ.filter fun x => part (σ j x) ≠ part x).card : ℝ) ≤ δ * Fintype.card V := by
  classical
  set η : ℝ := δ / (2 * (Fintype.card J + 1)) with hη
  have h0 : 0 < η := by positivity
  obtain ⟨R, hR⟩ := hΨ (1 + η) (by linarith)
  refine ⟨∑ r ∈ range (R + 1), Ψ r, fun V _ _ σ inv gr => ?_⟩
  have inj : ∀ j, Function.Injective (σ j) := fun j x y e => by
    obtain ⟨j', h⟩ := inv j
    rw [← h x, ← h y, e]
  -- the statement for a subset
  have main : ∀ k, ∀ U : Finset V, U.card = k → ∃ part : V → V, (∀ x ∈ U, part x ∈ U) ∧
      (∀ v, (U.filter fun x => part x = v).card ≤ ∑ r ∈ range (R + 1), Ψ r) ∧
      ∑ j, ((U.filter fun x => σ j x ∈ U ∧ part (σ j x) ≠ part x).card : ℝ) ≤ δ * U.card := by
    intro k
    induction k using Nat.strong_induction_on with
    | _ k ih =>
      intro U hU
      rcases U.eq_empty_or_nonempty with rfl | ⟨x0, hx0⟩
      · exact ⟨id, by simp, by simp, by simp⟩
      obtain ⟨B, b0, bs, bc⟩ := gr x0
      -- balls inside `U`
      let D : ℕ → Finset V := fun r => Nat.rec (motive := fun _ => Finset V) {x0} (fun _ S => S ∪ U.filter fun y => ∃ x ∈ S, ∃ j, σ j x = y) r
      have D1 : ∀ r, D (r + 1) = D r ∪ U.filter fun y => ∃ x ∈ D r, ∃ j, σ j x = y := fun r => rfl
      have DB : ∀ r, D r ⊆ B r := fun r => by
        induction r with
        | zero => exact singleton_subset_iff.mpr b0
        | succ r i =>
          rw [D1]
          refine union_subset (fun x hx => (bs r x (i hx)).1) fun y hy => ?_
          obtain ⟨-, x, hx, j, rfl⟩ := mem_filter.mp hy
          exact (bs r x (i hx)).2 j
      have DU : ∀ r, D r ⊆ U := fun r => by
        induction r with
        | zero => exact singleton_subset_iff.mpr hx0
        | succ r i => rw [D1]; exact union_subset i (filter_subset _ _)
      have Dx : ∀ r, x0 ∈ D r := fun r => by
        induction r with
        | zero => exact mem_singleton_self _
        | succ r i => rw [D1]; exact mem_union_left _ i
      have slow : ∃ r, r ≤ R ∧ ((D (r + 1)).card : ℝ) ≤ (1 + η) * (D r).card := by
        by_contra q
        push Not at q
        have : ∀ r, r ≤ R → (1 + η) ^ r ≤ ((D r).card : ℝ) := fun r => by
          induction r with
          | zero => intro _; simp [D]
          | succ r i =>
            intro hr
            have a := i (by omega)
            have b := q r (by omega)
            rw [pow_succ]; nlinarith
        have a := this R le_rfl
        have b : ((D R).card : ℝ) ≤ Ψ R := by exact_mod_cast (card_le_card (DB R)).trans (bc R)
        linarith
      obtain ⟨r, hr, sl⟩ := slow
      have lt : (U \ D r).card < k := by
        rw [← hU]
        exact card_lt_card ⟨sdiff_subset, fun h => (mem_sdiff.mp (h hx0)).2 (Dx r)⟩
      obtain ⟨p, p1, p2, p3⟩ := ih _ lt _ rfl
      let part : V → V := fun x => if x ∈ D r then x0 else p x
      have pD : ∀ x ∈ D r, part x = x0 := fun x hx => if_pos hx
      have pN : ∀ x, x ∉ D r → part x = p x := fun x hx => if_neg hx
      refine ⟨part, fun x hx => ?_, fun v => ?_, ?_⟩
      · by_cases h : x ∈ D r
        · rw [pD x h]; exact hx0
        · rw [pN x h]; exact (mem_sdiff.mp (p1 x (mem_sdiff.mpr ⟨hx, h⟩))).1
      · by_cases h : v = x0
        · subst h
          have : (U.filter fun x => part x = v) ⊆ D r := fun x hx => by
            by_contra c
            obtain ⟨a, b⟩ := mem_filter.mp hx
            rw [pN x c] at b
            exact (mem_sdiff.mp (p1 x (mem_sdiff.mpr ⟨a, c⟩))).2 (b ▸ Dx r)
          exact (card_le_card (this.trans (DB r))).trans ((bc r).trans
            (single_le_sum (f := Ψ) (fun _ _ => Nat.zero_le _) (mem_range.mpr (by omega))))
        · refine (card_le_card fun x hx => ?_).trans (p2 v)
          obtain ⟨a, b⟩ := mem_filter.mp hx
          have c : x ∉ D r := fun (c : x ∈ D r) => h (by rw [← b, pD x c])
          exact mem_filter.mpr ⟨mem_sdiff.mpr ⟨a, c⟩, by rw [← pN x c]; exact b⟩
      · have ring : ((D (r + 1) \ D r).card : ℝ) ≤ η * (D r).card := by
          have s : D r ⊆ D (r + 1) := by rw [D1]; exact subset_union_left
          have := card_sdiff_add_card_eq_card s
          have t : ((D (r + 1) \ D r).card : ℝ) + (D r).card = (D (r + 1)).card := by exact_mod_cast this
          linarith
        have one : ∀ j, ((U.filter fun x => σ j x ∈ U ∧ part (σ j x) ≠ part x).card : ℝ) ≤
            2 * (η * (D r).card) + (((U \ D r).filter fun x => σ j x ∈ U \ D r ∧ p (σ j x) ≠ p x).card : ℝ) := fun j => by
          obtain ⟨j', hj'⟩ := inv j
          have sub : (U.filter fun x => σ j x ∈ U ∧ part (σ j x) ≠ part x) ⊆
              ((univ.filter fun x => σ j x ∈ D (r + 1) \ D r) ∪ (D (r + 1) \ D r)) ∪
                ((U \ D r).filter fun x => σ j x ∈ U \ D r ∧ p (σ j x) ≠ p x) := fun x hx => by
            obtain ⟨a, b, c⟩ := mem_filter.mp hx
            by_cases h1 : x ∈ D r
            · have h2 : σ j x ∉ D r := fun h2 => c (by rw [pD _ h1, pD _ h2])
              refine mem_union_left _ (mem_union_left _ (mem_filter.mpr ⟨mem_univ _, mem_sdiff.mpr ⟨?_, h2⟩⟩))
              rw [D1]; exact mem_union_right _ (mem_filter.mpr ⟨b, x, h1, j, rfl⟩)
            · by_cases h2 : σ j x ∈ D r
              · refine mem_union_left _ (mem_union_right _ (mem_sdiff.mpr ⟨?_, h1⟩))
                rw [D1]; exact mem_union_right _ (mem_filter.mpr ⟨a, _, h2, j', hj' x⟩)
              · refine mem_union_right _ (mem_filter.mpr ⟨mem_sdiff.mpr ⟨a, h1⟩, mem_sdiff.mpr ⟨b, h2⟩, ?_⟩)
                rw [← pN _ h1, ← pN _ h2]; exact c
          have c1 : (univ.filter fun x => σ j x ∈ D (r + 1) \ D r).card ≤ (D (r + 1) \ D r).card :=
            card_le_card_of_injOn (σ j) (fun x hx => (mem_filter.mp hx).2) fun x _ y _ e => inj j e
          have c2 := (card_le_card sub).trans ((card_union_le _ _).trans (Nat.add_le_add_right (card_union_le _ _) _))
          have c3 : ((U.filter fun x => σ j x ∈ U ∧ part (σ j x) ≠ part x).card : ℝ) ≤
              (univ.filter fun x => σ j x ∈ D (r + 1) \ D r).card + (D (r + 1) \ D r).card +
                ((U \ D r).filter fun x => σ j x ∈ U \ D r ∧ p (σ j x) ≠ p x).card := by exact_mod_cast c2
          have c4 : ((univ.filter fun x => σ j x ∈ D (r + 1) \ D r).card : ℝ) ≤ (D (r + 1) \ D r).card := by
            exact_mod_cast c1
          linarith
        refine (sum_le_sum fun j _ => one j).trans ?_
        rw [sum_add_distrib, sum_const, card_univ, nsmul_eq_mul]
        have t : ((U \ D r).card : ℝ) + (D r).card = U.card := by exact_mod_cast card_sdiff_add_card_eq_card (DU r)
        have t2 : (Fintype.card J : ℝ) * (2 * (η * (D r).card)) ≤ δ * (D r).card := by
          have : (Fintype.card J : ℝ) * (2 * η) ≤ δ := by
            rw [hη, ← mul_div_assoc, ← mul_div_assoc, div_le_iff₀ (by positivity)]; nlinarith
          have q := mul_le_mul_of_nonneg_right this (show (0 : ℝ) ≤ (D r).card by positivity)
          linarith
        rw [← t]; linarith
  obtain ⟨part, -, h2, h3⟩ := main _ univ rfl
  refine ⟨part, h2, ?_⟩
  simpa using h3

end MetricDimension

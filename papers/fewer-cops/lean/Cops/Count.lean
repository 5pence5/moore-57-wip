import Cops.Game

/-!
# Choosing plans so that few robber walks survive
-/

open Finset Real
open scoped Classical

namespace Cops

variable {V : Type*} {G : SimpleGraph V}

/-! ## Two kinds of plan -/

/-- Stay at `x`. -/
def still (x : V) : Plan G where
  pos _ _ := x
  adapted _ _ _ _ := rfl
  legal _ _ := .inl rfl

/-- Halfway from `x` to `z`, when there is a path of length two. -/
noncomputable def mid (G : SimpleGraph V) (x z : V) : V :=
  if h : ∃ w, G.Adj x w ∧ G.Adj w z then h.choose else x

/-- The end of that path. -/
noncomputable def fin (G : SimpleGraph V) (x z : V) : V :=
  if ∃ w, G.Adj x w ∧ G.Adj w z then z else x

/-- Wait at `x`; when the robber is at its `i`-th position `v`, go to `f v` in two moves. -/
noncomputable def go (i : ℕ) (x : V) (f : V → V) : Plan G where
  pos t r := if t ≤ i then x else if t = i + 1 then mid G x (f (r i)) else fin G x (f (r i))
  adapted t r r' h := by
    by_cases ht : t ≤ i
    · simp [ht]
    · simp only [ht, ite_false, h i (by omega)]
  legal t r := by
    rcases lt_trichotomy t i with h | rfl | h
    · rw [ite_eq_left h.le, ite_eq_left (by omega)]; exact .inl rfl
    · rw [ite_eq_left le_rfl, ite_eq_right (by omega), ite_eq_left rfl, mid]
      split_ifs with h
      · exact .inr h.choose_spec.1
      · exact .inl rfl
    · rw [ite_eq_right (show ¬ t ≤ i by omega), ite_eq_right (show ¬ t + 1 ≤ i by omega),
        ite_eq_right (show ¬ t + 1 = i + 1 by omega)]
      split_ifs with h1
      · rw [mid, fin]
        split_ifs with h
        · exact .inr h.choose_spec.2
        · exact .inl rfl
      · exact .inl rfl

/-! ## Unions of nearly disjoint sets -/

lemma sum_card_le_union (s : ℕ → Finset V) (κ : ℝ) (T : ℕ)
    (h : ∀ i j, i < j → j < T → (#(s i ∩ s j) : ℝ) ≤ κ) (hκ : 0 ≤ κ) :
    ∑ t ∈ range T, (#(s t) : ℝ) ≤ #((range T).biUnion s) + T ^ 2 * κ := by
  induction T with
  | zero => simp
  | succ n ih =>
    have ih := ih fun i j h1 h2 => h i j h1 (by omega)
    have h1 : #((range (n + 1)).biUnion s) + #((range n).biUnion s ∩ s n) =
        #((range n).biUnion s) + #(s n) := by
      rw [range_add_one, biUnion_insert, union_comm, card_union_add_card_inter]
    have h2 : (#((range n).biUnion s ∩ s n) : ℝ) ≤ n * κ := by
      calc (#((range n).biUnion s ∩ s n) : ℝ) ≤ ∑ i ∈ range n, (#(s i ∩ s n) : ℝ) := by
            rw [biUnion_inter]; exact_mod_cast card_biUnion_le
        _ ≤ ∑ i ∈ range n, κ := sum_le_sum fun i hi => h i n (mem_range.1 hi) (by omega)
        _ = n * κ := by simp
    have h1' : (#((range (n + 1)).biUnion s) : ℝ) + #((range n).biUnion s ∩ s n) =
        #((range n).biUnion s) + #(s n) := by exact_mod_cast h1
    rw [sum_range_succ]
    push_cast
    nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) n) hκ]

variable [Fintype V]

lemma fib {β : Type*} (s : Finset β) (g : β → V) (h : β → ℝ) :
    ∑ v, ∑ w ∈ s.filter (fun w => g w = v), h w = ∑ w ∈ s, h w := by
  simp_rw [sum_filter]
  rw [sum_comm]
  simp

omit [Fintype V] in
lemma sum_biUnion_le_sum_sum' {α β : Type*} [DecidableEq β] {s : Finset α} {t : α → Finset β} {f : β → ℝ}
    (hf : ∀ b, 0 ≤ f b) : ∑ b ∈ s.biUnion t, f b ≤ ∑ a ∈ s, ∑ b ∈ t a, f b := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [biUnion_insert, sum_insert ha]
    have := sum_union_inter (s₁ := t a) (s₂ := s.biUnion t) (f := f)
    have h : 0 ≤ ∑ b ∈ t a ∩ s.biUnion t, f b := sum_nonneg fun b _ => hf b
    linarith

/-- Neighbours of `v`. -/
noncomputable def nb (G : SimpleGraph V) (v : V) : Finset V := univ.filter (G.Adj v)

lemma mem_nb {u v : V} : u ∈ nb G v ↔ G.Adj v u := by simp [nb]

/-- Walks of length `T` through vertices of degree at most `D`. -/
noncomputable def wk (G : SimpleGraph V) (T : ℕ) (D : ℝ) : Finset (Fin (T + 1) → V) :=
  univ.filter fun w => (∀ t < T, G.Adj (ext w t) (ext w (t + 1))) ∧
    ∀ t ≤ T, (#(nb G (ext w t)) : ℝ) ≤ D

/-- Expected share of the plans that catch `w`, up to the loss `T² κ`. -/
noncomputable def q (G : SimpleGraph V) (T : ℕ) (κ : ℝ) (w : Fin (T + 1) → V) : ℝ :=
  (∑ t ∈ range T, (#(nb G (ext w t)) : ℝ) - T ^ 2 * κ) / Fintype.card V

section claim

variable (col : V → Bool) (hcol : ∀ u v, G.Adj u v → col u ≠ col v)
  (hcom : ∀ u v, col u = col v → u ≠ v → ∃ w, G.Adj u w ∧ G.Adj w v)
  {T : ℕ} {D κ θ : ℝ}

/-- `w` comes back to a neighbourhood it has met. -/
def Over (G : SimpleGraph V) (col : V → Bool) (κ : ℝ) {T : ℕ} (p : (ℕ × ℕ) × Bool)
    (w : Fin (T + 1) → V) : Prop :=
  p.1.1 < p.1.2 ∧ p.1.2 < T ∧ col (ext w p.1.1) = p.2 ∧ col (ext w p.1.2) = p.2 ∧
    κ ≤ #(nb G (ext w p.1.1) ∩ nb G (ext w p.1.2))

include hcol hcom in
lemma over_plan (hD : 0 < D) (W : Finset (Fin (T + 1) → V)) (hW : W ⊆ wk G T D)
    (a : (Fin (T + 1) → V) → ℝ) (ha : ∀ w, 0 ≤ a w) (p : (ℕ × ℕ) × Bool)
    (hne : (W.filter (Over G col κ p)).Nonempty) :
    ∃ P : Plan G, κ / D * ∑ w ∈ W.filter (Over G col κ p), a w ≤
      ∑ w ∈ W.filter (fun w => P.Catches (ext w) T), a w := by
  obtain ⟨⟨i, j⟩, c⟩ := p
  set O := W.filter (Over G col κ ((i, j), c)) with hO
  obtain ⟨w₀, hw₀⟩ := hne
  have hO' : ∀ w ∈ O, (∀ t < T, G.Adj (ext w t) (ext w (t + 1))) ∧
      (∀ t ≤ T, (#(nb G (ext w t)) : ℝ) ≤ D) ∧ i < j ∧ j < T ∧ col (ext w i) = c ∧
      col (ext w j) = c ∧ κ ≤ #(nb G (ext w i) ∩ nb G (ext w j)) := by
    intro w hw
    obtain ⟨h1, h2⟩ := mem_filter.1 hw
    obtain ⟨_, h3, h4⟩ := mem_filter.1 (hW h1)
    exact ⟨h3, h4, h2⟩
  have hx := hO' w₀ hw₀
  -- best target for each position `v`
  have key : ∀ v, ∃ z, (∃ w ∈ O, ext w i = v) → G.Adj v z ∧
      κ / D * ∑ w ∈ O.filter (fun w => ext w i = v), a w ≤
        ∑ w ∈ O.filter (fun w => ext w i = v), if G.Adj (ext w j) z then a w else 0 := by
    intro v
    by_cases hv : ∃ w ∈ O, ext w i = v
    swap
    · exact ⟨v, fun h => absurd h hv⟩
    obtain ⟨w₁, hw₁, rfl⟩ := hv
    have h1 := hO' w₁ hw₁
    set v := ext w₁ i
    have hnon : (nb G v).Nonempty := ⟨ext w₁ (i + 1), mem_nb.2 (h1.1 i (by omega))⟩
    have hdeg : (#(nb G v) : ℝ) ≤ D := h1.2.1 i (by omega)
    set S := ∑ w ∈ O.filter (fun w => ext w i = v), a w
    have hS : 0 ≤ S := sum_nonneg fun w _ => ha w
    have hsum : κ * S ≤ ∑ z ∈ nb G v, ∑ w ∈ O.filter (fun w => ext w i = v),
        if G.Adj (ext w j) z then a w else 0 := by
      rw [sum_comm, mul_sum]
      refine sum_le_sum fun w hw => ?_
      obtain ⟨hw, hwv⟩ := mem_filter.1 hw
      have h2 := (hO' w hw).2.2.2.2.2.2
      rw [hwv] at h2
      rw [← sum_filter, sum_const, nsmul_eq_mul]
      refine mul_le_mul_of_nonneg_right (h2.trans ?_) (ha w)
      exact_mod_cast card_le_card fun z hz => by
        rw [mem_inter, mem_nb, mem_nb] at hz
        exact mem_filter.2 ⟨mem_nb.2 hz.1, hz.2⟩
    obtain ⟨z, hz, hz'⟩ := exists_max_image (nb G v)
      (fun z => ∑ w ∈ O.filter (fun w => ext w i = v),
        if G.Adj (ext w j) z then a w else 0) hnon
    refine ⟨z, fun _ => ⟨mem_nb.1 hz, ?_⟩⟩
    set A := ∑ w ∈ O.filter (fun w => ext w i = v), if G.Adj (ext w j) z then a w else 0
    have hA : 0 ≤ A := sum_nonneg fun w _ => by split_ifs <;> simp [ha]
    have h3 : κ * S ≤ #(nb G v) * A := by
      refine hsum.trans ((sum_le_sum hz').trans ?_)
      rw [sum_const, nsmul_eq_mul]
    rw [div_mul_eq_mul_div, div_le_iff₀ hD]
    nlinarith
  choose f hf using key
  refine ⟨go i (ext w₀ (i + 1)) f, ?_⟩
  have hcaught : ∀ w ∈ O, G.Adj (ext w j) (f (ext w i)) →
      (go (G := G) i (ext w₀ (i + 1)) f).Catches (ext w) T := by
    intro w hw hadj
    have h1 := hO' w hw
    have hj : j ≠ i + 1 := by
      rintro rfl
      exact hcol _ _ (h1.1 i (by omega)) (h1.2.2.2.2.1.trans h1.2.2.2.2.2.1.symm)
    refine ⟨j, by omega, .inr ?_⟩
    have e : (go (G := G) i (ext w₀ (i + 1)) f).pos j (ext w) = f (ext w i) := by
      have h2 := h1.2.2.1
      simp only [go, ite_eq_right (show ¬ j ≤ i by omega), ite_eq_right hj, fin]
      split_ifs with h
      · rfl
      · by_contra hne
        refine h (hcom _ _ ?_ hne)
        have b1 := hcol _ _ (hx.1 i (by omega))
        have b2 := hcol _ _ (hf _ ⟨w, hw, rfl⟩).1
        rw [hx.2.2.2.2.1] at b1
        rw [h1.2.2.2.2.1] at b2
        revert b1 b2
        cases c <;> cases col (ext w₀ (i + 1)) <;> cases col (f (ext w i)) <;> simp
    rw [e]; exact hadj.symm
  calc κ / D * ∑ w ∈ O, a w
      = ∑ v, κ / D * ∑ w ∈ O.filter (fun w => ext w i = v), a w := by
        rw [← mul_sum, fib]
    _ ≤ ∑ v, ∑ w ∈ O.filter (fun w => ext w i = v),
          if G.Adj (ext w j) (f v) then a w else 0 := by
        refine sum_le_sum fun v _ => ?_
        by_cases hv : ∃ w ∈ O, ext w i = v
        · exact (hf v hv).2
        · have : O.filter (fun w => ext w i = v) = ∅ :=
            filter_eq_empty_iff.2 fun w hw h => hv ⟨w, hw, h⟩
          simp [this]
    _ = ∑ v, ∑ w ∈ O.filter (fun w => ext w i = v),
          if G.Adj (ext w j) (f (ext w i)) then a w else 0 := by
        refine sum_congr rfl fun v _ => sum_congr rfl fun w hw => ?_
        rw [(mem_filter.1 hw).2]
    _ = ∑ w ∈ O.filter (fun w => G.Adj (ext w j) (f (ext w i))), a w := by
        rw [fib]; exact (sum_filter _ _).symm
    _ ≤ _ := by
        refine sum_le_sum_of_subset_of_nonneg (fun w hw => ?_) fun w _ _ => ha w
        obtain ⟨h1, h2⟩ := mem_filter.1 hw
        exact mem_filter.2 ⟨(mem_filter.1 h1).1, hcaught w h1 h2⟩

include hcol in
/-- A walk without returns is caught by many of the still cops. -/
lemma still_count (hκ : 0 ≤ κ) (w : Fin (T + 1) → V)
    (hw : ∀ t < T, G.Adj (ext w t) (ext w (t + 1)))
    (hno : ∀ p, ¬ Over G col κ p w) [Nonempty V] :
    Fintype.card V * q G T κ w ≤
      #(univ.filter fun x => (still (G := G) x).Catches (ext w) T) := by
  have hN : (0 : ℝ) < Fintype.card V := by exact_mod_cast Fintype.card_pos
  rw [q, mul_div_cancel₀ _ hN.ne', sub_le_iff_le_add]
  refine (sum_card_le_union (fun t => nb G (ext w t)) κ T ?_ hκ).trans ?_
  · intro i j hij hj
    by_cases hc : col (ext w i) = col (ext w j)
    · by_contra h
      exact hno ((i, j), col (ext w i)) ⟨hij, hj, rfl, hc.symm, (not_le.1 h).le⟩
    · have : nb G (ext w i) ∩ nb G (ext w j) = ∅ := by
        rw [← disjoint_iff_inter_eq_empty, disjoint_left]
        intro z h1 h2
        have a := hcol _ _ (mem_nb.1 h1)
        have b := hcol _ _ (mem_nb.1 h2)
        revert a b hc
        cases col (ext w i) <;> cases col (ext w j) <;> cases col z <;> simp
      simp [this, hκ]
  · gcongr
    intro x hx
    obtain ⟨t, ht, hx⟩ := mem_biUnion.1 hx
    exact mem_filter.2 ⟨mem_univ _, t, (mem_range.1 ht).le, .inr (mem_nb.1 hx).symm⟩

include hcol hcom in
/-- **The claim.** Some plan catches at least the expected share of any weighting. -/
lemma claim [Nonempty V] (hT : 0 < T) (hD : 0 < D) (hκ : 0 < κ) (hθ : 0 ≤ θ)
    (hθ' : T * D / Fintype.card V ≤ κ / D * (θ / (2 * T ^ 2)))
    (W : Finset (Fin (T + 1) → V)) (hW : W ⊆ wk G T D)
    (a : (Fin (T + 1) → V) → ℝ) (ha : ∀ w, 0 ≤ a w) :
    ∃ P : Plan G, ∑ w ∈ W, a w * (q G T κ w - θ * (T * D / Fintype.card V)) ≤
      ∑ w ∈ W.filter (fun w => P.Catches (ext w) T), a w := by
  have hN : (0 : ℝ) < Fintype.card V := by exact_mod_cast Fintype.card_pos
  have hT' : (0 : ℝ) < T := by exact_mod_cast hT
  set N : ℝ := (Fintype.card V : ℝ)
  set A := ∑ w ∈ W, a w
  have hA : 0 ≤ A := sum_nonneg fun w _ => ha w
  have hq : ∀ w ∈ W, N * q G T κ w ≤ T * D := by
    intro w hw
    have h := (mem_filter.1 (hW hw)).2.2
    rw [q, mul_div_cancel₀ _ hN.ne']
    have : ∑ t ∈ range T, (#(nb G (ext w t)) : ℝ) ≤ ∑ t ∈ range T, D :=
      sum_le_sum fun t ht => h t (mem_range.1 ht).le
    rw [sum_const, card_range, nsmul_eq_mul] at this
    nlinarith [mul_pos (pow_pos hT' 2) hκ]
  have hq' : ∀ w ∈ W, q G T κ w ≤ T * D / N := fun w hw => by
    rw [le_div_iff₀ hN, mul_comm]; exact hq w hw
  have hup : ∑ w ∈ W, a w * (q G T κ w - θ * (T * D / N)) ≤ T * D / N * A := by
    rw [mul_sum]
    refine sum_le_sum fun w hw => ?_
    have h1 := hq' w hw
    have h2 : 0 ≤ θ * (T * D / N) := by positivity
    nlinarith [ha w]
  rcases hA.eq_or_lt with hA0 | hApos
  · refine ⟨still (Classical.arbitrary V), hup.trans ?_⟩
    rw [← hA0, mul_zero]; exact sum_nonneg fun w _ => ha w
  set I : Finset ((ℕ × ℕ) × Bool) := (range T ×ˢ range T) ×ˢ univ
  have hI : (#I : ℝ) = 2 * T ^ 2 := by simp [I]; ring
  by_cases hbig : ∃ p ∈ I, θ / (2 * T ^ 2) * A ≤ ∑ w ∈ W.filter (Over G col κ p), a w
  · obtain ⟨p, _, hp⟩ := hbig
    by_cases hne : (W.filter (Over G col κ p)).Nonempty
    · obtain ⟨P, hP⟩ := over_plan col hcol hcom hD W hW a ha p hne
      refine ⟨P, hup.trans (le_trans ?_ hP)⟩
      calc T * D / N * A ≤ κ / D * (θ / (2 * T ^ 2)) * A := by gcongr
        _ = κ / D * (θ / (2 * T ^ 2) * A) := by ring
        _ ≤ _ := by gcongr
    · rw [not_nonempty_iff_eq_empty.1 hne, sum_empty] at hp
      refine ⟨still (Classical.arbitrary V), hup.trans (le_trans ?_ (sum_nonneg fun w _ => ha w))⟩
      calc T * D / N * A ≤ κ / D * (θ / (2 * T ^ 2)) * A := by gcongr
        _ = κ / D * (θ / (2 * T ^ 2) * A) := by ring
        _ ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by positivity) hp
  push Not at hbig
  set O := W.filter fun w => ∃ p, Over G col κ p w
  have hO : ∑ w ∈ O, a w ≤ θ * A := by
    calc ∑ w ∈ O, a w ≤ ∑ w ∈ I.biUnion (fun p => W.filter (Over G col κ p)), a w := by
          refine sum_le_sum_of_subset_of_nonneg (fun w hw => ?_) fun w _ _ => ha w
          obtain ⟨h1, p, hp⟩ := mem_filter.1 hw
          refine mem_biUnion.2 ⟨p, ?_, mem_filter.2 ⟨h1, hp⟩⟩
          have := hp.1; have := hp.2.1
          simp only [I, mem_product, mem_range, mem_univ, and_true]; omega
      _ ≤ ∑ p ∈ I, ∑ w ∈ W.filter (Over G col κ p), a w :=
          sum_biUnion_le_sum_sum' ha
      _ ≤ ∑ p ∈ I, θ / (2 * T ^ 2) * A := sum_le_sum fun p hp => (hbig p hp).le
      _ = θ * A := by rw [sum_const, nsmul_eq_mul, hI]; field_simp
  have havg : ∑ x : V, (∑ w ∈ W, a w * (q G T κ w - θ * (T * D / N))) ≤
      ∑ x : V, ∑ w ∈ W.filter (fun w => (still (G := G) x).Catches (ext w) T), a w := by
    rw [sum_const, card_univ, nsmul_eq_mul]
    have h1 : ∑ x : V, ∑ w ∈ W.filter (fun w => (still (G := G) x).Catches (ext w) T), a w =
        ∑ w ∈ W, a w * #(univ.filter fun x => (still (G := G) x).Catches (ext w) T) := by
      simp_rw [sum_filter]
      rw [sum_comm]
      refine sum_congr rfl fun w _ => ?_
      rw [← sum_filter, sum_const, nsmul_eq_mul, mul_comm]
    rw [h1]
    have h2 : ∑ w ∈ W, a w * (N * q G T κ w) - ∑ w ∈ O, a w * (T * D) ≤
        ∑ w ∈ W, a w * #(univ.filter fun x => (still (G := G) x).Catches (ext w) T) := by
      rw [sub_le_iff_le_add, sum_filter, ← sum_add_distrib]
      refine sum_le_sum fun w hw => ?_
      split_ifs with h
      · have := hq w hw
        have : (0 : ℝ) ≤ a w * #(univ.filter fun x => (still (G := G) x).Catches (ext w) T) :=
          mul_nonneg (ha w) (Nat.cast_nonneg _)
        nlinarith [ha w]
      · push Not at h
        rw [add_zero]
        exact mul_le_mul_of_nonneg_left
          (still_count col hcol hκ.le w (mem_filter.1 (hW hw)).2.1 h) (ha w)
    refine le_trans ?_ h2
    rw [← sum_mul]
    have h3 : (∑ w ∈ O, a w) * (T * D) ≤ θ * A * (T * D) := by gcongr
    have h4 : N * ∑ w ∈ W, a w * (q G T κ w - θ * (T * D / N)) =
        ∑ w ∈ W, a w * (N * q G T κ w) - θ * A * (T * D) := by
      have : θ * A * (T * D) = ∑ w ∈ W, a w * (θ * (T * D)) := by rw [← sum_mul]; ring
      rw [this, mul_sum, ← sum_sub_distrib]
      refine sum_congr rfl fun w _ => ?_
      field_simp
    linarith
  obtain ⟨x, _, hx⟩ := exists_le_of_sum_le univ_nonempty havg
  exact ⟨still x, hx⟩

include hcol hcom in
/-- `s` plans chosen one after the other. -/
lemma plans [Nonempty V] (hT : 0 < T) (hD : 0 < D) (hκ : 0 < κ) (hθ : 0 ≤ θ)
    (hθ' : T * D / Fintype.card V ≤ κ / D * (θ / (2 * T ^ 2))) (s : ℕ) :
    ∀ W ⊆ wk G T D, ∃ P : Fin s → Plan G,
      (#(W.filter fun w => ∀ i, ¬ (P i).Catches (ext w) T) : ℝ) ≤
        exp (s * (θ * (T * D / Fintype.card V))) * ∑ w ∈ W, exp (-(s * q G T κ w)) := by
  set ε := θ * (T * D / Fintype.card V)
  induction s with
  | zero => intro W _; exact ⟨Fin.elim0, by simp⟩
  | succ s ih =>
    intro W hW
    obtain ⟨P₀, h₀⟩ := claim col hcol hcom hT hD hκ hθ hθ' W hW
      (fun w => exp (-(s * q G T κ w))) fun w => (exp_pos _).le
    obtain ⟨P, hP⟩ := ih (W.filter fun w => ¬ P₀.Catches (ext w) T)
      ((filter_subset _ _).trans hW)
    refine ⟨Fin.cons P₀ P, ?_⟩
    have e : (W.filter fun w => ∀ i, ¬ ((Fin.cons P₀ P : Fin (s + 1) → Plan G) i).Catches
        (ext w) T) = (W.filter fun w => ¬ P₀.Catches (ext w) T).filter
          fun w => ∀ i, ¬ (P i).Catches (ext w) T := by
      ext w; simp [Fin.forall_fin_succ, and_assoc]
    rw [e]
    refine hP.trans ?_
    have h1 := sum_filter_add_sum_filter_not W (fun w => P₀.Catches (ext w) T)
      fun w => exp (-(s * q G T κ w))
    have h2 : ∑ w ∈ W.filter (fun w => ¬ P₀.Catches (ext w) T), exp (-(s * q G T κ w)) ≤
        exp ε * ∑ w ∈ W, exp (-((s + 1 : ℕ) * q G T κ w)) := by
      calc _ ≤ ∑ w ∈ W, exp (-(s * q G T κ w)) -
              ∑ w ∈ W, exp (-(s * q G T κ w)) * (q G T κ w - ε) := by linarith
        _ = ∑ w ∈ W, exp (-(s * q G T κ w)) * (-(q G T κ w - ε) + 1) := by
            rw [← sum_sub_distrib]; exact sum_congr rfl fun w _ => by ring
        _ ≤ ∑ w ∈ W, exp (-(s * q G T κ w)) * exp (-(q G T κ w - ε)) := by
            gcongr with w _; exact add_one_le_exp _
        _ = _ := by
            rw [mul_sum]
            refine sum_congr rfl fun w _ => ?_
            rw [← exp_add, ← exp_add]; congr 1; push_cast; ring
    calc _ ≤ exp (s * ε) * (exp ε * ∑ w ∈ W, exp (-((s + 1 : ℕ) * q G T κ w))) := by gcongr
      _ = _ := by rw [← mul_assoc, ← exp_add]; congr 2; push_cast; ring

end claim

/-! ## The sum over all walks -/

lemma walk_sum_from (l M : ℝ) (hM : ∀ d : ℕ, d * exp (-(l * d)) ≤ M) (T : ℕ) :
    ∀ v, ∑ w ∈ univ.filter (fun w : Fin (T + 1) → V =>
        (∀ i : Fin T, G.Adj (w i.castSucc) (w i.succ)) ∧ w 0 = v),
      exp (-(l * ∑ i : Fin T, (#(nb G (w i.castSucc)) : ℝ))) ≤ M ^ T := by
  have hM0 : 0 ≤ M := by simpa using hM 0
  induction T with
  | zero =>
    intro v
    have : (univ.filter fun w : Fin 1 → V =>
        (∀ i : Fin 0, G.Adj (w i.castSucc) (w i.succ)) ∧ w 0 = v) ⊆ {fun _ => v} := by
      intro w hw
      rw [mem_singleton]; funext i
      rw [Subsingleton.elim i 0]; exact (mem_filter.1 hw).2.2
    simpa using card_le_card this
  | succ T ih =>
    intro v
    set F : V → Finset (Fin (T + 1) → V) := fun u => univ.filter (fun w : Fin (T + 1) → V =>
        (∀ i : Fin T, G.Adj (w i.castSucc) (w i.succ)) ∧ w 0 = u)
    calc _ ≤ ∑ w ∈ ((nb G v).biUnion F).image (fun w' => (Fin.cons v w' : Fin (T + 2) → V)),
          exp (-(l * ∑ i : Fin (T + 1), (#(nb G (w i.castSucc)) : ℝ))) := by
          refine sum_le_sum_of_subset_of_nonneg (fun w hw => ?_) fun _ _ _ => (exp_pos _).le
          obtain ⟨_, h1, rfl⟩ := mem_filter.1 hw
          refine mem_image.2 ⟨Fin.tail w, mem_biUnion.2 ⟨w 1, ?_, ?_⟩, ?_⟩
          · rw [mem_nb]; exact h1 0
          · refine mem_filter.2 ⟨mem_univ _, fun i => ?_, rfl⟩
            have := h1 i.succ
            rwa [Fin.castSucc_succ] at this
          · exact Fin.cons_self_tail w
      _ = ∑ w ∈ (nb G v).biUnion F, exp (-(l * #(nb G v))) *
            exp (-(l * ∑ i : Fin T, (#(nb G (w i.castSucc)) : ℝ))) := by
          rw [sum_image fun a _ b _ h => Fin.cons_right_injective (α := fun _ => V) v h]
          refine sum_congr rfl fun w _ => ?_
          rw [Fin.sum_univ_succ, ← exp_add]
          congr 1
          simp only [Fin.castSucc_zero, Fin.cons_zero, ← Fin.succ_castSucc, Fin.cons_succ]
          ring
      _ ≤ ∑ u ∈ nb G v, ∑ w ∈ F u, exp (-(l * #(nb G v))) *
            exp (-(l * ∑ i : Fin T, (#(nb G (w i.castSucc)) : ℝ))) :=
          sum_biUnion_le_sum_sum' fun _ => by positivity
      _ ≤ ∑ u ∈ nb G v, exp (-(l * #(nb G v))) * M ^ T := by
          refine sum_le_sum fun u _ => ?_
          rw [← mul_sum]; gcongr; exact ih u
      _ = (#(nb G v) * exp (-(l * #(nb G v)))) * M ^ T := by
          rw [sum_const, nsmul_eq_mul]; ring
      _ ≤ M * M ^ T := by gcongr; exact hM _
      _ = M ^ (T + 1) := by ring

lemma walk_sum (l M : ℝ) (hM : ∀ d : ℕ, d * exp (-(l * d)) ≤ M) (T : ℕ) (D : ℝ) :
    ∑ w ∈ wk G T D, exp (-(l * ∑ t ∈ range T, (#(nb G (ext w t)) : ℝ))) ≤
      Fintype.card V * M ^ T := by
  have e : ∀ (w : Fin (T + 1) → V) (i : Fin T), ext w i = w i.castSucc := fun w i => by
    simp only [ext]; congr 1; ext; simp [i.2.le]
  have e' : ∀ (w : Fin (T + 1) → V) (i : Fin T), ext w (i + 1) = w i.succ := fun w i => by
    simp only [ext]; congr 1; ext; simp [Nat.succ_le_iff.2 i.2]
  calc _ ≤ ∑ w ∈ univ.filter (fun w : Fin (T + 1) → V =>
          ∀ i : Fin T, G.Adj (w i.castSucc) (w i.succ)),
        exp (-(l * ∑ i : Fin T, (#(nb G (w i.castSucc)) : ℝ))) := by
        simp_rw [Finset.sum_range, e]
        refine sum_le_sum_of_subset_of_nonneg (fun w hw => ?_) fun _ _ _ => (exp_pos _).le
        refine mem_filter.2 ⟨mem_univ _, fun i => ?_⟩
        rw [← e w i, ← e' w i]; exact (mem_filter.1 hw).2.1 i i.2
    _ = ∑ v, ∑ w ∈ univ.filter (fun w : Fin (T + 1) → V =>
          (∀ i : Fin T, G.Adj (w i.castSucc) (w i.succ)) ∧ w 0 = v),
        exp (-(l * ∑ i : Fin T, (#(nb G (w i.castSucc)) : ℝ))) := by
        rw [← fib _ fun w : Fin (T + 1) → V => w 0]
        simp_rw [filter_filter]
    _ ≤ ∑ _v : V, M ^ T := sum_le_sum fun v _ => walk_sum_from l M hM T v
    _ = _ := by rw [sum_const, card_univ, nsmul_eq_mul]

/-! ## Vertices of large degree -/

lemma cover [Nonempty V] (D : ℝ) (s : ℕ) :
    ∀ B : Finset V, (∀ v ∈ B, D ≤ #(nb G v)) → ∃ S : Fin s → V,
      (#(B.filter fun v => ∀ i, ¬ G.Adj (S i) v) : ℝ) ≤
        #B * exp (-(s * (D / Fintype.card V))) := by
  have hN : (0 : ℝ) < Fintype.card V := by exact_mod_cast Fintype.card_pos
  induction s with
  | zero => intro B _; exact ⟨Fin.elim0, by simp⟩
  | succ s ih =>
    intro B hB
    have h1 : ∑ _x : V, (#B * (D / Fintype.card V) : ℝ) ≤
        ∑ x : V, (#(B.filter fun v => G.Adj x v) : ℝ) := by
      have : ∑ x : V, (#(B.filter fun v => G.Adj x v) : ℝ) = ∑ v ∈ B, (#(nb G v) : ℝ) := by
        simp_rw [card_filter, Nat.cast_sum]
        rw [sum_comm]
        refine sum_congr rfl fun v _ => ?_
        rw [nb, card_filter, Nat.cast_sum]
        exact sum_congr rfl fun x _ => by simp [G.adj_comm]
      rw [this, sum_const, card_univ, nsmul_eq_mul]
      calc _ = ∑ _v ∈ B, D := by rw [sum_const, nsmul_eq_mul]; field_simp
        _ ≤ _ := sum_le_sum hB
    obtain ⟨x, _, hx⟩ := exists_le_of_sum_le univ_nonempty h1
    obtain ⟨S, hS⟩ := ih (B.filter fun v => ¬ G.Adj x v) fun v hv => hB v (mem_filter.1 hv).1
    refine ⟨Fin.cons x S, ?_⟩
    have e : (B.filter fun v => ∀ i, ¬ G.Adj ((Fin.cons x S : Fin (s + 1) → V) i) v) =
        (B.filter fun v => ¬ G.Adj x v).filter fun v => ∀ i, ¬ G.Adj (S i) v := by
      ext w; simp [Fin.forall_fin_succ, and_assoc]
    rw [e]
    refine hS.trans ?_
    have h2 : (#(B.filter fun v => G.Adj x v) : ℝ) + #(B.filter fun v => ¬ G.Adj x v) = #B := by
      exact_mod_cast card_filter_add_card_filter_not (s := B) fun v => G.Adj x v
    have h3 : (#(B.filter fun v => ¬ G.Adj x v) : ℝ) ≤ #B * exp (-(D / Fintype.card V)) := by
      have := mul_le_mul_of_nonneg_left (add_one_le_exp (-(D / Fintype.card V : ℝ)))
        (Nat.cast_nonneg (α := ℝ) #B)
      linarith
    calc _ ≤ #B * exp (-(D / Fintype.card V)) * exp (-(s * (D / Fintype.card V))) := by gcongr
      _ = _ := by rw [mul_assoc, ← exp_add]; congr 2; push_cast; ring

/-! ## The finite theorem -/

theorem copsWin_finite (hG : G.Connected) (col : V → Bool)
    (hcol : ∀ u v, G.Adj u v → col u ≠ col v)
    (hcom : ∀ u v, col u = col v → u ≠ v → ∃ w, G.Adj u w ∧ G.Adj w v)
    {T s₀ s m k : ℕ} {D κ θ M : ℝ} (hT : 0 < T) (hD : 0 < D) (hκ : 0 < κ) (hθ : 0 ≤ θ)
    (hθ' : T * D / Fintype.card V ≤ κ / D * (θ / (2 * T ^ 2)))
    (h₀ : Fintype.card V * exp (-(s₀ * (D / Fintype.card V))) < 1)
    (hM : ∀ d : ℕ, d * exp (-(s / Fintype.card V * d)) ≤ M)
    (h : exp (s * (θ * (T * D / Fintype.card V)) + s * (T ^ 2 * κ / Fintype.card V)) *
      (Fintype.card V * M ^ T) < (m + 1) ^ T)
    (hk : s₀ + s + m + 1 ≤ k) : CopsWin G k := by
  have := hG.nonempty
  have hN : (0 : ℝ) < Fintype.card V := by exact_mod_cast Fintype.card_pos
  obtain ⟨S, hS⟩ := cover (G := G) D s₀ (univ.filter fun v => D ≤ #(nb G v))
    fun v hv => (mem_filter.1 hv).2
  have hS' : ∀ v, D ≤ #(nb G v) → ∃ i, G.Adj (S i) v := by
    have h1 : (#((univ.filter fun v => D ≤ #(nb G v)).filter fun v => ∀ i, ¬ G.Adj (S i) v) : ℝ)
        < 1 := by
      refine hS.trans_lt (lt_of_le_of_lt ?_ h₀)
      gcongr
      exact card_le_univ _
    have h2 := card_eq_zero.1 (Nat.lt_one_iff.1 (by exact_mod_cast h1))
    intro v hv
    by_contra hne
    push Not at hne
    exact filter_eq_empty_iff.1 h2 (mem_filter.2 ⟨mem_univ v, hv⟩) hne
  obtain ⟨P, hP⟩ := plans col hcol hcom hT hD hκ hθ hθ' s (wk G T D) subset_rfl
  refine copsWin_of_surv hG col hcol hcom (Sum.elim (fun i => still (S i)) P) T m k ?_
    (by simpa using hk)
  have h1 : surv G (Sum.elim (fun i => still (S i)) P) T ⊆
      (wk G T D).filter fun w => ∀ i, ¬ (P i).Catches (ext w) T := by
    intro w hw
    obtain ⟨h1, h2⟩ : _ ∧ _ := by
      simpa only [surv, mem_filter, mem_univ, true_and] using hw
    refine mem_filter.2 ⟨mem_filter.2 ⟨mem_univ _, h1, fun t ht => ?_⟩, fun i => h2 (.inr i)⟩
    by_contra hd
    obtain ⟨i, hi⟩ := hS' _ (not_le.1 hd).le
    exact h2 (.inl i) ⟨t, ht, .inr hi⟩
  have h2 : ∑ w ∈ wk G T D, exp (-(s * q G T κ w)) ≤
      exp (s * (T ^ 2 * κ / Fintype.card V)) * (Fintype.card V * M ^ T) := by
    calc _ = exp (s * (T ^ 2 * κ / Fintype.card V)) * ∑ w ∈ wk G T D,
          exp (-(s / Fintype.card V * ∑ t ∈ range T, (#(nb G (ext w t)) : ℝ))) := by
          rw [mul_sum]
          refine sum_congr rfl fun w _ => ?_
          rw [← exp_add, q]; congr 1; field_simp; ring
      _ ≤ _ := by gcongr; exact walk_sum _ M hM T D
  have h3 : (#(surv G (Sum.elim (fun i => still (S i)) P) T) : ℝ) < ((m + 1) ^ T : ℕ) := by
    calc _ ≤ _ := by exact_mod_cast card_le_card h1
      _ ≤ _ := hP
      _ ≤ exp (s * (θ * (T * D / Fintype.card V))) *
          (exp (s * (T ^ 2 * κ / Fintype.card V)) * (Fintype.card V * M ^ T)) := by gcongr
      _ < _ := by rw [← mul_assoc, ← exp_add]; exact_mod_cast h
  exact_mod_cast h3

end Cops

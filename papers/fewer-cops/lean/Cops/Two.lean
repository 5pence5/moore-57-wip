import Cops.Count

/-!
# Graphs of diameter two

No condition on triangles. Two chasers make a pass fatal, and also every move to a vertex in the
closed neighbourhood of the position before last. So only walks that avoid such moves count, and
for these each position offers at most as many continuations as it brings new vertices to the union
of the closed neighbourhoods.
-/

open Finset Real
open scoped Classical

namespace Cops.Two

variable {V : Type*} {G : SimpleGraph V}

/-- All cops together: plans, guards, two chasers. -/
def mk {ι : Type*} {m : ℕ} (a : ι → V) (g : Fin m → V) (x y : V) : ι ⊕ Fin m ⊕ Bool → V :=
  Sum.elim a (Sum.elim g fun b => if b then x else y)

lemma swap {ι : Type*} {m : ℕ} {a : ι → V} {g : Fin m → V} {x y r : V}
    (h : Win G (mk a g x y) r) : Win G (mk a g y x) r := by
  have := h.reindex (Sum.map id (Sum.map id not)) (by
    intro i
    rcases i with i | i | b
    · exact ⟨.inl i, rfl⟩
    · exact ⟨.inr (.inl i), rfl⟩
    · exact ⟨.inr (.inr !b), by simp⟩)
  convert this using 1
  funext i
  rcases i with i | i | b
  · rfl
  · rfl
  · cases b <;> rfl

variable [Fintype V]

/-- The walks that count. -/
def Good (G : SimpleGraph V) {T : ℕ} (w : Fin (T + 1) → V) : Prop :=
  (∀ t < T, G.Adj (ext w t) (ext w (t + 1))) ∧
    ∀ t, t + 2 ≤ T → ¬ Step G (ext w t) (ext w (t + 2))

/-- Walks that count and that no plan catches. -/
noncomputable def surv (G : SimpleGraph V) {ι : Type*} (P : ι → Plan G) (T : ℕ) :
    Finset (Fin (T + 1) → V) :=
  univ.filter fun w => Good G w ∧ ∀ i, ¬ (P i).Catches (ext w) T

theorem main_win {ι : Type*} (hcom : ∀ u v, ∃ w, Step G u w ∧ Step G w v)
    (P : ι → Plan G) (T m : ℕ) :
    ∀ n t, t + n = T → ∀ (r : ℕ → V) (g : Fin m → V) (x y : V),
      (∀ x < t, G.Adj (r x) (r (x + 1))) →
      (∀ x, x + 2 ≤ t → ¬ Step G (r x) (r (x + 2))) →
      (∀ x < t, ∀ i, ¬ Step G ((P i).pos x r) (r x)) →
      (1 ≤ t → Step G y (r (t - 1))) →
      cnt (surv G P T) t r < (m + 1) ^ n →
      Win G (mk (fun i => (P i).pos t r) g x y) (r t) := by
  intro n
  induction n with
  | zero =>
    intro t ht r g x y hw hw2 hnc hy hc
    obtain rfl : t = T := by omega
    by_cases hcap : ∃ i, Step G ((P i).pos t r) (r t)
    · obtain ⟨i, hi⟩ := hcap
      exact .capture _ _ (.inl i) hi
    exfalso
    push Not at hcap
    rw [pow_zero, Nat.lt_one_iff, cnt, card_eq_zero, filter_eq_empty_iff] at hc
    refine hc (x := fun i : Fin (t + 1) => r i) ?_ fun s hs => ext_restrict r (by
      rw [mem_range] at hs; omega)
    refine mem_filter.2 ⟨mem_univ _, ⟨fun x hx => ?_, fun x hx => ?_⟩, ?_⟩
    · rw [ext_restrict r hx.le, ext_restrict r hx]; exact hw x hx
    · rw [ext_restrict r (by omega), ext_restrict r hx]; exact hw2 x hx
    · rintro i ⟨x, hx, hst⟩
      rw [ext_restrict r hx, (P i).adapted x _ r fun s hs => ext_restrict r (by omega)] at hst
      rcases hx.lt_or_eq with h | rfl
      · exact hnc x h i hst
      · exact hcap i hst
  | succ n ih =>
    intro t ht r g x y hw hw2 hnc hy hc
    by_cases hcap : ∃ i, Step G ((P i).pos t r) (r t)
    · obtain ⟨i, hi⟩ := hcap
      exact .capture _ _ (.inl i) hi
    push Not at hcap
    obtain ⟨B, hBN, hBm, hB⟩ :=
      exists_guard_set (surv G P T) t m r (univ.filter fun u => G.Adj (r t) u)
    obtain ⟨g', hg', hguard⟩ : ∃ g' : Fin m → V, (∀ l, Step G (g l) (g' l)) ∧
        ∀ u ∈ B, ∃ l, Step G (g' l) u := by
      obtain ⟨f, hfB⟩ : ∃ f : Fin m → V, ∀ u ∈ B, ∃ l, f l = u := by
        refine ⟨fun l => if h : l.1 < #B then (B.equivFin.symm ⟨l.1, h⟩ : V) else r t, ?_⟩
        intro u hu
        have := (B.equivFin ⟨u, hu⟩).2
        exact ⟨⟨(B.equivFin ⟨u, hu⟩).1, by omega⟩, by simp⟩
      choose g' h1 h2 using fun l => hcom (g l) (f l)
      refine ⟨g', h1, fun u hu => ?_⟩
      obtain ⟨l, rfl⟩ := hfB u hu
      exact ⟨l, h2 l⟩
    obtain ⟨x', hx1, hx2⟩ := hcom x (r t)
    obtain ⟨y', hy1, hy2⟩ : ∃ y', Step G y y' ∧ (1 ≤ t → y' = r (t - 1)) := by
      by_cases h : 1 ≤ t
      · exact ⟨_, hy h, fun _ => rfl⟩
      · exact ⟨y, .inl rfl, fun h' => absurd h' h⟩
    refine .step _ (mk (fun i => (P i).pos (t + 1) r) g' x' y') _ ?_ ?_
    · rintro (i | i | b)
      · exact (P i).legal t r
      · exact hg' i
      · cases b
        · exact hy1
        · exact hx1
    rintro u (rfl | hu)
    · exact .capture _ _ (.inr (.inr true)) hx2
    by_cases huB : u ∈ B
    · obtain ⟨l, hl⟩ := hguard u huB
      exact .capture _ _ (.inr (.inl l)) hl
    by_cases hback : 1 ≤ t ∧ Step G (r (t - 1)) u
    · refine .capture _ _ (.inr (.inr false)) ?_
      have := hback.2
      rw [← hy2 hback.1] at this
      exact this
    have hup : ∀ x ≤ t, Function.update r (t + 1) u x = r x := fun x hx =>
      Function.update_of_ne (by omega) _ _
    have key := ih (t + 1) (by omega) (Function.update r (t + 1) u) g' y' x' ?_ ?_ ?_ ?_ ?_
    · have e : (fun i => (P i).pos (t + 1) (Function.update r (t + 1) u)) =
          fun i => (P i).pos (t + 1) r := by
        funext i
        exact (P i).adapted _ _ _ fun x hx => hup x (by omega)
      rw [e, Function.update_self] at key
      exact swap key
    · intro x hx
      rw [hup x (by omega)]
      rcases Nat.lt_succ_iff_lt_or_eq.1 hx with h | rfl
      · rw [hup _ h]; exact hw x h
      · rw [Function.update_self]; exact hu
    · intro x hx
      rw [hup x (by omega)]
      rcases Nat.lt_or_ge (x + 1) t with h | h
      · rw [hup _ h]; exact hw2 x h
      · obtain rfl : t = x + 1 := by omega
        rw [Function.update_self]
        intro h'
        exact hback ⟨by omega, h'⟩
    · intro x hx i
      rw [hup x (by omega), (P i).adapted x _ r fun y hy => hup y (by omega)]
      rcases Nat.lt_succ_iff_lt_or_eq.1 hx with h | rfl
      · exact hnc x h i
      · exact hcap i
    · intro _
      rw [Nat.add_sub_cancel, hup t le_rfl]; exact hx2
    · have h1 := hB u (mem_filter.2 ⟨mem_univ _, hu⟩) huB
      rw [pow_succ] at hc
      have : (m + 1) * cnt (surv G P T) (t + 1) (Function.update r (t + 1) u) <
          (m + 1) * (m + 1) ^ n := by rw [mul_comm (m + 1) ((m + 1) ^ n)]; omega
      exact Nat.lt_of_mul_lt_mul_left this

theorem copsWin_of_surv {ι : Type*} [Fintype ι] [Nonempty V]
    (hcom : ∀ u v, ∃ w, Step G u w ∧ Step G w v)
    (P : ι → Plan G) (T m k : ℕ) (h : #(surv G P T) < (m + 1) ^ T)
    (hk : Fintype.card ι + m + 2 ≤ k) : CopsWin G k := by
  obtain ⟨x₀⟩ := ‹Nonempty V›
  refine copsWin_of_fintype (ι := ι ⊕ Fin m ⊕ Bool) (by simp; omega)
    (mk (fun i => (P i).pos 0 fun _ => x₀) (fun _ => x₀) x₀ x₀) fun r => ?_
  have := main_win hcom P T m T 0 (by simp) (fun _ => r) (fun _ => x₀) x₀ x₀
    (by simp) (by intro x hx; omega) (by simp) (by intro h; omega)
    (lt_of_le_of_lt (card_le_card (filter_subset _ _)) h)
  have e : (fun i => (P i).pos 0 fun _ => r) = fun i => (P i).pos 0 fun _ => x₀ := by
    funext i; exact (P i).adapted _ _ _ (by simp)
  rwa [e] at this

/-! ## Plans -/

/-- Wait at `x`; when the robber is at its `i`-th position `v`, go to `f v` in two moves. -/
noncomputable def go (hcom : ∀ u v, ∃ w, Step G u w ∧ Step G w v) (i : ℕ) (x : V) (f : V → V) :
    Plan G where
  pos t r := if t ≤ i then x else if t = i + 1 then (hcom x (f (r i))).choose else f (r i)
  adapted t r r' h := by
    by_cases ht : t ≤ i
    · simp [ht]
    · simp only [ht, ite_false, h i (by omega)]
  legal t r := by
    have := (hcom x (f (r i))).choose_spec
    rcases lt_trichotomy t i with h | rfl | h
    · rw [ite_eq_left h.le, ite_eq_left (by omega)]; exact .inl rfl
    · rw [ite_eq_left le_rfl, ite_eq_right (by omega), ite_eq_left rfl]
      exact this.1
    · rw [ite_eq_right (show ¬ t ≤ i by omega), ite_eq_right (show ¬ t + 1 ≤ i by omega),
        ite_eq_right (show ¬ t + 1 = i + 1 by omega)]
      split_ifs with h1
      · exact this.2
      · exact .inl rfl

/-- Closed neighbourhood. -/
noncomputable def cl (G : SimpleGraph V) (v : V) : Finset V := univ.filter (Step G v)

lemma mem_cl {u v : V} : u ∈ cl G v ↔ Step G v u := by simp [cl]

lemma step_comm {u v : V} : Step G u v ↔ Step G v u := by
  simp [Step, eq_comm, G.adj_comm]

/-- The set before position `t`: `A` at the start, then the last closed neighbourhood. -/
noncomputable def pre (G : SimpleGraph V) (A : Finset V) (w : ℕ → V) : ℕ → Finset V
  | 0 => A
  | t + 1 => cl G (w t)

/-- New vertices brought by position `t`. -/
noncomputable def nw (G : SimpleGraph V) (A : Finset V) (w : ℕ → V) (t : ℕ) : ℝ :=
  #(cl G (w t) \ pre G A w t)

lemma sum_nw_le (w : ℕ → V) (κ : ℝ) (T : ℕ) (hκ : 0 ≤ κ)
    (h : ∀ i j, i + 2 ≤ j → j < T → (#(cl G (w i) ∩ cl G (w j)) : ℝ) ≤ κ) :
    ∑ t ∈ range T, nw G ∅ w t ≤ #((range T).biUnion fun t => cl G (w t)) + T ^ 2 * κ := by
  induction T with
  | zero => simp
  | succ n ih =>
    have ih := ih fun i j h1 h2 => h i j h1 (by omega)
    set U := (range n).biUnion fun t => cl G (w t) with hU
    have h1 : #((range (n + 1)).biUnion fun t => cl G (w t)) = #(cl G (w n) \ U) + #U := by
      rw [range_add_one, biUnion_insert, ← card_sdiff_add_card]
    have h2 : nw G ∅ w n ≤ #(cl G (w n) \ U) + n * κ := by
      have hsub : cl G (w n) \ pre G ∅ w n ⊆ (cl G (w n) \ U) ∪
          (range (n - 1)).biUnion fun i => cl G (w i) ∩ cl G (w n) := by
        intro z hz
        obtain ⟨hz1, hz2⟩ := mem_sdiff.1 hz
        by_cases hzU : z ∈ U
        · obtain ⟨i, hi, hzi⟩ := mem_biUnion.1 hzU
          rw [mem_range] at hi
          refine mem_union_right _ (mem_biUnion.2 ⟨i, ?_, mem_inter.2 ⟨hzi, hz1⟩⟩)
          rw [mem_range]
          by_contra hne
          obtain rfl : n = i + 1 := by omega
          exact hz2 hzi
        · exact mem_union_left _ (mem_sdiff.2 ⟨hz1, hzU⟩)
      have h3 : (#(cl G (w n) \ pre G ∅ w n) : ℝ) ≤ #(cl G (w n) \ U) +
          #((range (n - 1)).biUnion fun i => cl G (w i) ∩ cl G (w n)) := by
        exact_mod_cast (card_le_card hsub).trans (card_union_le _ _)
      have h4 : (#((range (n - 1)).biUnion fun i => cl G (w i) ∩ cl G (w n)) : ℝ) ≤ n * κ := by
        calc _ ≤ ∑ i ∈ range (n - 1), (#(cl G (w i) ∩ cl G (w n)) : ℝ) := by
              exact_mod_cast card_biUnion_le
          _ ≤ ∑ i ∈ range (n - 1), κ := sum_le_sum fun i hi => by
              rw [mem_range] at hi; exact h i n (by omega) (by omega)
          _ = (n - 1 : ℕ) * κ := by simp
          _ ≤ n * κ := by gcongr; omega
      rw [nw]; linarith
    rw [sum_range_succ, h1]
    push_cast
    nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) n) hκ]

/-- Walks that count, through vertices with closed neighbourhoods of size at most `D`. -/
noncomputable def wk (G : SimpleGraph V) (T : ℕ) (D : ℝ) : Finset (Fin (T + 1) → V) :=
  univ.filter fun w => Good G w ∧ ∀ t ≤ T, (#(cl G (ext w t)) : ℝ) ≤ D

/-- Expected share of the plans that catch `w`, up to the loss `T² κ`. -/
noncomputable def q (G : SimpleGraph V) (T : ℕ) (κ : ℝ) (w : Fin (T + 1) → V) : ℝ :=
  (∑ t ∈ range T, nw G ∅ (ext w) t - T ^ 2 * κ) / Fintype.card V

section claim

variable (hcom : ∀ u v, ∃ w, Step G u w ∧ Step G w v) {T : ℕ} {D κ θ : ℝ}

/-- `w` comes back to a neighbourhood it has met. -/
def Over (G : SimpleGraph V) (κ : ℝ) {T : ℕ} (p : ℕ × ℕ) (w : Fin (T + 1) → V) : Prop :=
  p.1 + 2 ≤ p.2 ∧ p.2 < T ∧ κ ≤ #(cl G (ext w p.1) ∩ cl G (ext w p.2))

include hcom in
lemma over_plan [Nonempty V] (hD : 0 < D) (W : Finset (Fin (T + 1) → V)) (hW : W ⊆ wk G T D)
    (a : (Fin (T + 1) → V) → ℝ) (ha : ∀ w, 0 ≤ a w) (p : ℕ × ℕ) :
    ∃ P : Plan G, κ / D * ∑ w ∈ W.filter (Over G κ p), a w ≤
      ∑ w ∈ W.filter (fun w => P.Catches (ext w) T), a w := by
  obtain ⟨i, j⟩ := p
  set O := W.filter (Over G κ (i, j)) with hO
  have hO' : ∀ w ∈ O, (∀ t ≤ T, (#(cl G (ext w t)) : ℝ) ≤ D) ∧ i + 2 ≤ j ∧ j < T ∧
      κ ≤ #(cl G (ext w i) ∩ cl G (ext w j)) := by
    intro w hw
    obtain ⟨h1, h2⟩ := mem_filter.1 hw
    obtain ⟨_, _, h4⟩ := mem_filter.1 (hW h1)
    exact ⟨h4, h2⟩
  have key : ∀ v, ∃ z, (∃ w ∈ O, ext w i = v) →
      κ / D * ∑ w ∈ O.filter (fun w => ext w i = v), a w ≤
        ∑ w ∈ O.filter (fun w => ext w i = v), if Step G (ext w j) z then a w else 0 := by
    intro v
    by_cases hv : ∃ w ∈ O, ext w i = v
    swap
    · exact ⟨v, fun h => absurd h hv⟩
    obtain ⟨w₁, hw₁, rfl⟩ := hv
    have h1 := hO' w₁ hw₁
    set v := ext w₁ i
    have hnon : (cl G v).Nonempty := ⟨v, mem_cl.2 (.inl rfl)⟩
    have hdeg : (#(cl G v) : ℝ) ≤ D := h1.1 i (by omega)
    set S := ∑ w ∈ O.filter (fun w => ext w i = v), a w
    have hsum : κ * S ≤ ∑ z ∈ cl G v, ∑ w ∈ O.filter (fun w => ext w i = v),
        if Step G (ext w j) z then a w else 0 := by
      rw [sum_comm, mul_sum]
      refine sum_le_sum fun w hw => ?_
      obtain ⟨hw, hwv⟩ := mem_filter.1 hw
      have h2 := (hO' w hw).2.2.2
      rw [hwv] at h2
      rw [← sum_filter, sum_const, nsmul_eq_mul]
      refine mul_le_mul_of_nonneg_right (h2.trans ?_) (ha w)
      exact_mod_cast card_le_card fun z hz => by
        rw [mem_inter, mem_cl, mem_cl] at hz
        exact mem_filter.2 ⟨mem_cl.2 hz.1, hz.2⟩
    obtain ⟨z, hz, hz'⟩ := exists_max_image (cl G v)
      (fun z => ∑ w ∈ O.filter (fun w => ext w i = v),
        if Step G (ext w j) z then a w else 0) hnon
    refine ⟨z, fun _ => ?_⟩
    set A := ∑ w ∈ O.filter (fun w => ext w i = v), if Step G (ext w j) z then a w else 0
    have hA : 0 ≤ A := sum_nonneg fun w _ => by split_ifs <;> simp [ha]
    have h3 : κ * S ≤ #(cl G v) * A := by
      refine hsum.trans ((sum_le_sum hz').trans ?_)
      rw [sum_const, nsmul_eq_mul]
    rw [div_mul_eq_mul_div, div_le_iff₀ hD]
    nlinarith
  choose f hf using key
  refine ⟨go hcom i (Classical.arbitrary V) f, ?_⟩
  have hcaught : ∀ w ∈ O, Step G (ext w j) (f (ext w i)) →
      (go hcom i (Classical.arbitrary V) f).Catches (ext w) T := by
    intro w hw hadj
    have h1 := hO' w hw
    refine ⟨j, by omega, ?_⟩
    have e : (go hcom i (Classical.arbitrary V) f).pos j (ext w) = f (ext w i) := by
      simp only [go, ite_eq_right (show ¬ j ≤ i by omega), ite_eq_right (show ¬ j = i + 1 by omega)]
    rw [e]; exact step_comm.1 hadj
  calc κ / D * ∑ w ∈ O, a w
      = ∑ v, κ / D * ∑ w ∈ O.filter (fun w => ext w i = v), a w := by
        rw [← mul_sum, fib]
    _ ≤ ∑ v, ∑ w ∈ O.filter (fun w => ext w i = v),
          if Step G (ext w j) (f v) then a w else 0 := by
        refine sum_le_sum fun v _ => ?_
        by_cases hv : ∃ w ∈ O, ext w i = v
        · exact hf v hv
        · have : O.filter (fun w => ext w i = v) = ∅ :=
            filter_eq_empty_iff.2 fun w hw h => hv ⟨w, hw, h⟩
          simp [this]
    _ = ∑ v, ∑ w ∈ O.filter (fun w => ext w i = v),
          if Step G (ext w j) (f (ext w i)) then a w else 0 := by
        refine sum_congr rfl fun v _ => sum_congr rfl fun w hw => ?_
        rw [(mem_filter.1 hw).2]
    _ = ∑ w ∈ O.filter (fun w => Step G (ext w j) (f (ext w i))), a w := by
        rw [fib]; exact (sum_filter _ _).symm
    _ ≤ _ := by
        refine sum_le_sum_of_subset_of_nonneg (fun w hw => ?_) fun w _ _ => ha w
        obtain ⟨h1, h2⟩ := mem_filter.1 hw
        exact mem_filter.2 ⟨(mem_filter.1 h1).1, hcaught w h1 h2⟩

lemma still_count (hκ : 0 ≤ κ) (w : Fin (T + 1) → V)
    (hno : ∀ p, ¬ Over G κ p w) [Nonempty V] :
    Fintype.card V * q G T κ w ≤
      #(univ.filter fun x => (still (G := G) x).Catches (ext w) T) := by
  have hN : (0 : ℝ) < Fintype.card V := by exact_mod_cast Fintype.card_pos
  rw [q, mul_div_cancel₀ _ hN.ne', sub_le_iff_le_add]
  refine (sum_nw_le (ext w) κ T hκ ?_).trans ?_
  · intro i j hij hj
    by_contra h
    exact hno (i, j) ⟨hij, hj, (not_le.1 h).le⟩
  · gcongr
    intro x hx
    obtain ⟨t, ht, hx⟩ := mem_biUnion.1 hx
    exact mem_filter.2 ⟨mem_univ _, t, (mem_range.1 ht).le, step_comm.1 (mem_cl.1 hx)⟩

include hcom in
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
    have : ∑ t ∈ range T, nw G ∅ (ext w) t ≤ ∑ t ∈ range T, D :=
      sum_le_sum fun t ht => le_trans (by
        rw [nw]; exact_mod_cast card_le_card sdiff_subset) (h t (mem_range.1 ht).le)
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
  set I : Finset (ℕ × ℕ) := range T ×ˢ range T
  have hI : (#I : ℝ) = T ^ 2 := by simp [I]; ring
  by_cases hbig : ∃ p ∈ I, θ / (2 * T ^ 2) * A ≤ ∑ w ∈ W.filter (Over G κ p), a w
  · obtain ⟨p, _, hp⟩ := hbig
    obtain ⟨P, hP⟩ := over_plan hcom (κ := κ) hD W hW a ha p
    refine ⟨P, hup.trans (le_trans ?_ hP)⟩
    calc T * D / N * A ≤ κ / D * (θ / (2 * T ^ 2)) * A := by gcongr
      _ = κ / D * (θ / (2 * T ^ 2) * A) := by ring
      _ ≤ _ := by gcongr
  push Not at hbig
  set O := W.filter fun w => ∃ p, Over G κ p w
  have hO : ∑ w ∈ O, a w ≤ θ * A := by
    calc ∑ w ∈ O, a w ≤ ∑ w ∈ I.biUnion (fun p => W.filter (Over G κ p)), a w := by
          refine sum_le_sum_of_subset_of_nonneg (fun w hw => ?_) fun w _ _ => ha w
          obtain ⟨h1, p, hp⟩ := mem_filter.1 hw
          refine mem_biUnion.2 ⟨p, ?_, mem_filter.2 ⟨h1, hp⟩⟩
          have := hp.1; have := hp.2.1
          simp only [I, mem_product, mem_range]; omega
      _ ≤ ∑ p ∈ I, ∑ w ∈ W.filter (Over G κ p), a w := sum_biUnion_le_sum_sum' ha
      _ ≤ ∑ p ∈ I, θ / (2 * T ^ 2) * A := sum_le_sum fun p hp => (hbig p hp).le
      _ = θ * A / 2 := by rw [sum_const, nsmul_eq_mul, hI]; field_simp
      _ ≤ θ * A := by linarith [mul_nonneg hθ hA]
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
        exact mul_le_mul_of_nonneg_left (still_count hκ.le w h) (ha w)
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

include hcom in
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
    obtain ⟨P₀, h₀⟩ := claim hcom hT hD hκ hθ hθ' W hW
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

/-! ## The sum over all walks that count -/

omit [Fintype V] in
lemma ext_cons {T : ℕ} (v : V) (w : Fin (T + 1) → V) (t : ℕ) :
    ext (Fin.cons v w : Fin (T + 2) → V) (t + 1) = ext w t := by
  have : (⟨min (t + 1) (T + 1), by omega⟩ : Fin (T + 2)) =
      Fin.succ ⟨min t T, by omega⟩ := by ext; simp
  rw [ext, this, Fin.cons_succ]; rfl

omit [Fintype V] in
lemma ext_cons_zero {T : ℕ} (v : V) (w : Fin (T + 1) → V) :
    ext (Fin.cons v w : Fin (T + 2) → V) 0 = v := rfl

/-- Walks that count, starting at `v`, with second vertex outside `A`. -/
noncomputable def from' (G : SimpleGraph V) (T : ℕ) (A : Finset V) (v : V) :
    Finset (Fin (T + 1) → V) :=
  univ.filter fun w => Good G w ∧ ext w 0 = v ∧ (1 ≤ T → ext w 1 ∉ A)

lemma walk_sum_from (l M : ℝ) (hM : ∀ d : ℕ, d * exp (-(l * d)) ≤ M) (T : ℕ) :
    ∀ (A : Finset V) (v : V), ∑ w ∈ from' G T A v,
      exp (-(l * ∑ t ∈ range T, nw G A (ext w) t)) ≤ M ^ T := by
  have hM0 : 0 ≤ M := by simpa using hM 0
  induction T with
  | zero =>
    intro A v
    have : from' G 0 A v ⊆ {fun _ => v} := by
      intro w hw
      rw [mem_singleton]; funext i
      rw [Subsingleton.elim (α := Fin 1) i 0]; exact (mem_filter.1 hw).2.2.1
    simpa using card_le_card this
  | succ T ih =>
    intro A v
    have hnw : ∀ w : Fin (T + 1) → V,
        ∑ t ∈ range (T + 1), nw G A (ext (Fin.cons v w : Fin (T + 2) → V)) t =
          #(cl G v \ A) + ∑ t ∈ range T, nw G (cl G v) (ext w) t := by
      intro w
      rw [sum_range_succ', add_comm]
      congr 1
      refine sum_congr rfl fun t _ => ?_
      rw [nw, nw, ext_cons]
      cases t with
      | zero => rfl
      | succ t => simp only [pre, ext_cons]
    calc _ ≤ ∑ w ∈ ((cl G v \ A).biUnion (from' G T (cl G v))).image
            (fun w' => (Fin.cons v w' : Fin (T + 2) → V)),
          exp (-(l * ∑ t ∈ range (T + 1), nw G A (ext w) t)) := by
          refine sum_le_sum_of_subset_of_nonneg (fun w hw => ?_) fun _ _ _ => (exp_pos _).le
          obtain ⟨_, ⟨h1, h2⟩, h3, h4⟩ := mem_filter.1 hw
          have hc : (Fin.cons v (Fin.tail w) : Fin (T + 2) → V) = w := by
            rw [← h3]; exact Fin.cons_self_tail w
          have ht : ∀ t, ext (Fin.tail w) t = ext w (t + 1) := fun t => by
            conv_rhs => rw [← hc]
            rw [ext_cons]
          refine mem_image.2 ⟨Fin.tail w, mem_biUnion.2 ⟨ext w 1, ?_, ?_⟩, hc⟩
          · rw [mem_sdiff, mem_cl]
            refine ⟨.inr ?_, h4 (by omega)⟩
            rw [← h3]; exact h1 0 (by omega)
          · refine mem_filter.2 ⟨mem_univ _, ⟨fun t h => ?_, fun t h => ?_⟩, ht 0, fun h => ?_⟩
            · rw [ht, ht]; exact h1 _ (by omega)
            · rw [ht, ht]; exact h2 _ (by omega)
            · rw [ht, mem_cl, ← h3]; exact h2 0 (by omega)
      _ = ∑ w ∈ (cl G v \ A).biUnion (from' G T (cl G v)), exp (-(l * #(cl G v \ A))) *
            exp (-(l * ∑ t ∈ range T, nw G (cl G v) (ext w) t)) := by
          rw [sum_image fun a _ b _ h => Fin.cons_right_injective (α := fun _ => V) v h]
          refine sum_congr rfl fun w _ => ?_
          rw [hnw, ← exp_add]; congr 1; ring
      _ ≤ ∑ u ∈ cl G v \ A, ∑ w ∈ from' G T (cl G v) u, exp (-(l * #(cl G v \ A))) *
            exp (-(l * ∑ t ∈ range T, nw G (cl G v) (ext w) t)) :=
          sum_biUnion_le_sum_sum' fun _ => by positivity
      _ ≤ ∑ u ∈ cl G v \ A, exp (-(l * #(cl G v \ A))) * M ^ T := by
          refine sum_le_sum fun u _ => ?_
          rw [← mul_sum]; gcongr; exact ih _ u
      _ = (#(cl G v \ A) * exp (-(l * #(cl G v \ A)))) * M ^ T := by
          rw [sum_const, nsmul_eq_mul]; ring
      _ ≤ M * M ^ T := by gcongr; exact hM _
      _ = M ^ (T + 1) := by ring

lemma walk_sum (l M : ℝ) (hM : ∀ d : ℕ, d * exp (-(l * d)) ≤ M) (T : ℕ) (D : ℝ) :
    ∑ w ∈ wk G T D, exp (-(l * ∑ t ∈ range T, nw G ∅ (ext w) t)) ≤ Fintype.card V * M ^ T := by
  calc _ ≤ ∑ w ∈ univ.biUnion (from' G T ∅), exp (-(l * ∑ t ∈ range T, nw G ∅ (ext w) t)) := by
        refine sum_le_sum_of_subset_of_nonneg (fun w hw => ?_) fun _ _ _ => (exp_pos _).le
        exact mem_biUnion.2 ⟨ext w 0, mem_univ _,
          mem_filter.2 ⟨mem_univ _, (mem_filter.1 hw).2.1, rfl, fun _ => notMem_empty _⟩⟩
    _ ≤ ∑ v, ∑ w ∈ from' G T ∅ v, exp (-(l * ∑ t ∈ range T, nw G ∅ (ext w) t)) :=
        sum_biUnion_le_sum_sum' fun _ => (exp_pos _).le
    _ ≤ ∑ _v : V, M ^ T := sum_le_sum fun v _ => walk_sum_from l M hM T ∅ v
    _ = _ := by rw [sum_const, card_univ, nsmul_eq_mul]

/-! ## Vertices of large degree, and the finite theorem -/

lemma cover [Nonempty V] (D : ℝ) (s : ℕ) :
    ∀ B : Finset V, (∀ v ∈ B, D ≤ #(cl G v)) → ∃ S : Fin s → V,
      (#(B.filter fun v => ∀ i, ¬ Step G (S i) v) : ℝ) ≤
        #B * exp (-(s * (D / Fintype.card V))) := by
  have hN : (0 : ℝ) < Fintype.card V := by exact_mod_cast Fintype.card_pos
  induction s with
  | zero => intro B _; exact ⟨Fin.elim0, by simp⟩
  | succ s ih =>
    intro B hB
    have h1 : ∑ _x : V, (#B * (D / Fintype.card V) : ℝ) ≤
        ∑ x : V, (#(B.filter fun v => Step G x v) : ℝ) := by
      have : ∑ x : V, (#(B.filter fun v => Step G x v) : ℝ) = ∑ v ∈ B, (#(cl G v) : ℝ) := by
        simp_rw [card_filter, Nat.cast_sum]
        rw [sum_comm]
        refine sum_congr rfl fun v _ => ?_
        rw [cl, card_filter, Nat.cast_sum]
        exact sum_congr rfl fun x _ => by simp [step_comm (u := x)]
      rw [this, sum_const, card_univ, nsmul_eq_mul]
      calc _ = ∑ _v ∈ B, D := by rw [sum_const, nsmul_eq_mul]; field_simp
        _ ≤ _ := sum_le_sum hB
    obtain ⟨x, _, hx⟩ := exists_le_of_sum_le univ_nonempty h1
    obtain ⟨S, hS⟩ := ih (B.filter fun v => ¬ Step G x v) fun v hv => hB v (mem_filter.1 hv).1
    refine ⟨Fin.cons x S, ?_⟩
    have e : (B.filter fun v => ∀ i, ¬ Step G ((Fin.cons x S : Fin (s + 1) → V) i) v) =
        (B.filter fun v => ¬ Step G x v).filter fun v => ∀ i, ¬ Step G (S i) v := by
      ext w; simp [Fin.forall_fin_succ, and_assoc]
    rw [e]
    refine hS.trans ?_
    have h2 : (#(B.filter fun v => Step G x v) : ℝ) + #(B.filter fun v => ¬ Step G x v) = #B := by
      exact_mod_cast card_filter_add_card_filter_not (s := B) fun v => Step G x v
    have h3 : (#(B.filter fun v => ¬ Step G x v) : ℝ) ≤ #B * exp (-(D / Fintype.card V)) := by
      have := mul_le_mul_of_nonneg_left (add_one_le_exp (-(D / Fintype.card V : ℝ)))
        (Nat.cast_nonneg (α := ℝ) #B)
      linarith
    calc _ ≤ #B * exp (-(D / Fintype.card V)) * exp (-(s * (D / Fintype.card V))) := by gcongr
      _ = _ := by rw [mul_assoc, ← exp_add]; congr 2; push_cast; ring

theorem copsWin_finite [Nonempty V] (hcom : ∀ u v, ∃ w, Step G u w ∧ Step G w v)
    {T s₀ s m k : ℕ} {D κ θ M : ℝ} (hT : 0 < T) (hD : 0 < D) (hκ : 0 < κ) (hθ : 0 ≤ θ)
    (hθ' : T * D / Fintype.card V ≤ κ / D * (θ / (2 * T ^ 2)))
    (h₀ : Fintype.card V * exp (-(s₀ * (D / Fintype.card V))) < 1)
    (hM : ∀ d : ℕ, d * exp (-(s / Fintype.card V * d)) ≤ M)
    (h : exp (s * (θ * (T * D / Fintype.card V)) + s * (T ^ 2 * κ / Fintype.card V)) *
      (Fintype.card V * M ^ T) < (m + 1) ^ T)
    (hk : s₀ + s + m + 2 ≤ k) : CopsWin G k := by
  have hN : (0 : ℝ) < Fintype.card V := by exact_mod_cast Fintype.card_pos
  obtain ⟨S, hS⟩ := cover (G := G) D s₀ (univ.filter fun v => D ≤ #(cl G v))
    fun v hv => (mem_filter.1 hv).2
  have hS' : ∀ v, D ≤ #(cl G v) → ∃ i, Step G (S i) v := by
    have h1 : (#((univ.filter fun v => D ≤ #(cl G v)).filter fun v => ∀ i, ¬ Step G (S i) v) : ℝ)
        < 1 := by
      refine hS.trans_lt (lt_of_le_of_lt ?_ h₀)
      gcongr
      exact card_le_univ _
    have h2 := card_eq_zero.1 (Nat.lt_one_iff.1 (by exact_mod_cast h1))
    intro v hv
    by_contra hne
    push Not at hne
    exact filter_eq_empty_iff.1 h2 (mem_filter.2 ⟨mem_univ v, hv⟩) hne
  obtain ⟨P, hP⟩ := plans hcom hT hD hκ hθ hθ' s (wk G T D) subset_rfl
  refine copsWin_of_surv hcom (Sum.elim (fun i => still (S i)) P) T m k ?_ (by simpa using hk)
  have h1 : surv G (Sum.elim (fun i => still (S i)) P) T ⊆
      (wk G T D).filter fun w => ∀ i, ¬ (P i).Catches (ext w) T := by
    intro w hw
    obtain ⟨h1, h2⟩ : _ ∧ _ := by
      simpa only [surv, mem_filter, mem_univ, true_and] using hw
    refine mem_filter.2 ⟨mem_filter.2 ⟨mem_univ _, h1, fun t ht => ?_⟩, fun i => h2 (.inr i)⟩
    by_contra hd
    obtain ⟨i, hi⟩ := hS' _ (not_le.1 hd).le
    exact h2 (.inl i) ⟨t, ht, hi⟩
  have h2 : ∑ w ∈ wk G T D, exp (-(s * q G T κ w)) ≤
      exp (s * (T ^ 2 * κ / Fintype.card V)) * (Fintype.card V * M ^ T) := by
    calc _ = exp (s * (T ^ 2 * κ / Fintype.card V)) * ∑ w ∈ wk G T D,
          exp (-(s / Fintype.card V * ∑ t ∈ range T, nw G ∅ (ext w) t)) := by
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

end Cops.Two

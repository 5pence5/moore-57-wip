import VT.Parts

/-!
# Every cut between the parts is large (Lemma 2)

`w x y` is the weight of the arc from `(x, false)` to `(y, true)`. It is a stage weight `st` plus `θ`
on the edges of `H`. Three statements about a set `Y` of nodes: its cut is empty or has weight at
least `μ`; the cut has weight at least `μ` for each removed vertex whose block contains a divided
part; and the weights out of `Y` and into `Y` differ by at most `B` for each such removed vertex.
-/

open Finset Classical

namespace VT

open UniformPaths

variable {V ι : Type} [Fintype V] [Fintype ι]

/-- The weight of the arcs from `X` out, without removed vertices. -/
noncomputable def cp (p : V → Option ι) (w : V → V → ℝ) (X : Finset (V × Bool)) : ℝ :=
  ∑ e : V × V, if p e.1 ≠ none ∧ p e.2 ≠ none ∧ (e.1, false) ∈ X ∧ (e.2, true) ∉ X then w e.1 e.2 else 0

/-- The weight of the arcs into `X`, without removed vertices. -/
noncomputable def cm (p : V → Option ι) (w : V → V → ℝ) (X : Finset (V × Bool)) : ℝ :=
  ∑ e : V × V, if p e.1 ≠ none ∧ p e.2 ≠ none ∧ (e.1, false) ∉ X ∧ (e.2, true) ∈ X then w e.1 e.2 else 0

/-- The weight of all arcs across the cut, without removed vertices. -/
noncomputable def ct (p : V → Option ι) (w : V → V → ℝ) (X : Finset (V × Bool)) : ℝ :=
  ∑ e : V × V, if p e.1 ≠ none ∧ p e.2 ≠ none ∧ ¬ ((e.1, false) ∈ X ↔ (e.2, true) ∈ X)
    then w e.1 e.2 else 0

/-- Exactly one node of part `i` is in `Y`. -/
def Split (Y : Finset (ι × Bool)) (i : ι) : Prop := ¬ ((i, true) ∈ Y ↔ (i, false) ∈ Y)

/-- The removed vertices whose block contains a divided part. -/
noncomputable def qs (H : SimpleGraph V) (p : V → Option ι) (C : ι → V → Prop)
    (Y : Finset (ι × Bool)) : Finset V :=
  {v | p v = none ∧ ∃ i, Split Y i ∧ ∃ y, C i y ∧ H.Reachable v y}

variable {G H : SimpleGraph V} {p : V → Option ι} {C : ι → V → Prop} {c : ι → V → Bool}
  {F : ι → SimpleGraph V} {r : ℕ}

lemma ct_eq (w : V → V → ℝ) (X : Finset (V × Bool)) : ct p w X = cp p w X + cm p w X := by
  unfold ct cp cm
  rw [← sum_add_distrib]
  refine sum_congr rfl fun e _ => ?_
  by_cases h1 : p e.1 = none <;> by_cases h2 : p e.2 = none <;>
    by_cases h3 : (e.1, false) ∈ X <;> by_cases h4 : (e.2, true) ∈ X <;> simp [h1, h2, h3, h4]

lemma ct_congr {w : V → V → ℝ} {X Z : Finset (V × Bool)}
    (h : ∀ b : V × Bool, p b.1 ≠ none → (b ∈ X ↔ b ∈ Z)) : ct p w X = ct p w Z := by
  unfold ct
  refine sum_congr rfl fun e _ => ?_
  by_cases h1 : p e.1 = none
  · simp [h1]
  by_cases h2 : p e.2 = none
  · simp [h2]
  simp only [h (e.1, false) h1, h (e.2, true) h2]

lemma ct_mono {w w' : V → V → ℝ} (h : ∀ x y, w x y ≤ w' x y) (X : Finset (V × Bool)) :
    ct p w X ≤ ct p w' X :=
  sum_le_sum fun e _ => by split_ifs <;> simp [h]

/-- The weights of the arcs and what we know about them. -/
structure Weights (G H : SimpleGraph V) (p : V → Option ι) (w st : V → V → ℝ) (θ k g B : ℝ) :
    Prop where
  st0 : ∀ x y, 0 ≤ st x y
  adj : ∀ x y, st x y ≠ 0 → G.Adj x y
  sub : H ≤ G
  eq : ∀ x y, w x y = st x y + if H.Adj x y then θ else 0
  θ0 : 0 ≤ θ
  symm : ∀ x y, w x y = w y x
  deg : ∀ x, ∑ y, w x y = k
  /-- Every union of blocks that is not closed in `G` has a large cut, also without removed vertices. -/
  stage : ∀ Z : Finset (V × Bool), Closed (dbl H) Z → ¬ Closed (dbl G) Z → g ≤ ct p st Z
  one : ∀ v v', p v = none → p v' = none → H.Reachable v v' → v = v'
  all : ∀ v x, p v = none → ∃ v', p v' = none ∧ H.Reachable v' x
  odd : ∀ v x, p v = none → H.Reachable v x → (dbl H).Reachable (x, false) (x, true)
  /-- The weight between a block and the removed vertices. -/
  rem : ∀ v, p v = none → ∑ x with H.Reachable v x, ∑ u with p u = none, w x u ≤ B

variable {w st : V → V → ℝ} {θ k g B : ℝ} {κ h : ℕ}

lemma Weights.w0 (hW : Weights G H p w st θ k g B) (x y : V) : 0 ≤ w x y := by
  rw [hW.eq]; have := hW.st0 x y; have := hW.θ0; split_ifs <;> linarith

/-- The crossing edges of `H` from a union of blocks give weight. -/
lemma crossing_weight (hP : Parts H p C c F r) (hW : Weights G H p w st θ k g B)
    (Y : Finset (ι × Bool)) (Q : V → Prop) :
    θ * #(crossing H p c Y Q) ≤ ∑ e : V × V, if p e.1 ≠ none ∧ p e.2 ≠ none ∧
      ¬ ((e.1, false) ∈ XY p c Y ↔ (e.2, true) ∈ XY p c Y) ∧ Q e.1 then w e.1 e.2 else 0 := by
  rw [mul_comm, ← nsmul_eq_mul, ← sum_const, crossing, sum_filter]
  refine sum_le_sum fun e _ => ?_
  have h0 := hW.w0 e.1 e.2
  by_cases ha : H.Adj e.1 e.2
  · have : θ ≤ w e.1 e.2 := by rw [hW.eq]; have := hW.st0 e.1 e.2; simp [ha]; exact this
    by_cases h1 : p e.1 = none <;> by_cases h2 : p e.2 = none <;> by_cases h3 : Q e.1 <;>
      by_cases h4 : ((e.1, false) ∈ XY p c Y ↔ (e.2, true) ∈ XY p c Y) <;>
      simp [ha, h1, h2, h3, h4, this]
  · simp only [ha, false_and, if_false]; split_ifs <;> simp [h0]

/-- Many bad vertices give a large cut. -/
lemma bad_weight (hP : Parts H p C c F r) (hW : Weights G H p w st θ k g B)
    (Y : Finset (ι × Bool)) (Q : V → Prop) (hQ : ∀ x y, H.Adj x y → Q x → Q y)
    (hb : h ≤ #{b ∈ Bad p C c Y | Q b.1}) : θ * r * h / 2 ≤
      ∑ e : V × V, if p e.1 ≠ none ∧ p e.2 ≠ none ∧
      ¬ ((e.1, false) ∈ XY p c Y ↔ (e.2, true) ∈ XY p c Y) ∧ Q e.1 then w e.1 e.2 else 0 := by
  refine le_trans ?_ (crossing_weight hP hW Y Q)
  have h1 : (r * h : ℝ) ≤ 2 * #(crossing H p c Y Q) := by
    exact_mod_cast (Nat.mul_le_mul_left r hb).trans (bad_edges hP Q hQ)
  have := mul_le_mul_of_nonneg_left h1 hW.θ0
  linarith

/-- In a node there is a vertex that is not bad. -/
lemma exists_good (hP : Parts H p C c F r) {Y : Finset (ι × Bool)} {Q : V → Prop}
    (hQ : ∀ x y, H.Adj x y → Q x → Q y) (few : #{b ∈ Bad p C c Y | Q b.1} < r) {i : ι} {v : V}
    (hv : C i v) (hQv : Q v) (ε : Bool) :
    ∃ b : V × Bool, p b.1 = some i ∧ xor (c i b.1) b.2 = ε ∧ b ∉ Bad p C c Y := by
  by_contra hc
  push_neg at hc
  have hQ' : ∀ x y, H.Reachable x y → Q x → Q y := by
    rintro x y ⟨q⟩
    induction q with
    | nil => exact id
    | cons e _ ih => exact fun hx => ih (hQ _ _ e hx)
  have := (node_large hP hv ε).trans (card_le_card
    (t := {b ∈ Bad p C c Y | Q b.1}) fun b hb => by
      obtain ⟨h1, h2⟩ := (mem_filter.1 hb).2
      exact mem_filter.2 ⟨hc b h1 h2, hQ' _ _ ((hP.conn i _ _ hv (hP.mem _ _ h1)).mono
        fun x y h => hP.le i x y h) hQv⟩)
  omega

/-- No condition. -/
def Any : V → Prop := fun _ => True

/-- Each block of the double cover has at most two removed vertices. -/
lemma removed_few (hW : Weights G H p w st θ k g B) (a : V × Bool) :
    #{d : V × Bool | (dbl H).Reachable a d ∧ p d.1 = none} ≤ 2 := by
  by_cases hv : ∃ v, p v = none ∧ H.Reachable a.1 v
  · obtain ⟨v, h1, h2⟩ := hv
    refine (card_le_card (t := {(v, false), (v, true)}) ?_).trans card_le_two
    rintro ⟨u, i⟩ hu
    obtain ⟨h3, h4⟩ := (mem_filter.1 hu).2
    have : u = v := hW.one _ _ h4 h1 ((dbl_down h3).symm.trans h2)
    subst this; cases i <;> simp
  · rw [card_eq_zero.2]; · omega
    rw [filter_eq_empty_iff]
    rintro d - ⟨h3, h4⟩
    exact hv ⟨d.1, h4, dbl_down h3⟩

lemma few_add (hW : Weights G H p w st θ k g B) {Y : Finset (ι × Bool)} {Q : V → Prop}
    (few : #{b ∈ Bad p C c Y | Q b.1} < h) (hκ : h + 2 ≤ κ) {a : V × Bool}
    (hQ : ∀ d, (dbl H).Reachable a d → Q d.1) :
    #{d | (dbl H).Reachable a d ∧ (p d.1 = none ∨ d ∈ Bad p C c Y)} < κ := by
  have h1 := card_le_card (s := {d | (dbl H).Reachable a d ∧ (p d.1 = none ∨ d ∈ Bad p C c Y)})
    (t := ({d : V × Bool | (dbl H).Reachable a d ∧ p d.1 = none} : Finset _) ∪
      ({b ∈ Bad p C c Y | Q b.1} : Finset _)) (by
      intro d hd
      obtain ⟨h1, h2⟩ := (mem_filter.1 hd).2
      rcases h2 with h2 | h2
      · exact mem_union_left _ (mem_filter.2 ⟨mem_univ _, h1, h2⟩)
      · exact mem_union_right _ (mem_filter.2 ⟨h2, hQ d h1⟩))
  have h2 := card_union_le {d : V × Bool | (dbl H).Reachable a d ∧ p d.1 = none}
    {b ∈ Bad p C c Y | Q b.1}
  have := removed_few hW a
  omega

/-- **Lemma 2, first part.** A cut is large, or nothing crosses it. -/
theorem cut_or (hP : Parts H p C c F r) (hW : Weights G H p w st θ k g B) (hR : Robust H κ)
    (hr : h ≤ r) (hκ : h + 2 ≤ κ) (Y : Finset (ι × Bool)) :
    min (θ * r * h / 2) g ≤ ct p w (XY p c Y) ∨ (ct p w (XY p c Y) = 0 ∧
      ∃ Z, Closed (dbl G) Z ∧ ∀ b : V × Bool, p b.1 ≠ none → (b ∈ XY p c Y ↔ b ∈ Z)) := by
  by_cases hb : h ≤ #{b ∈ Bad p C c Y | Any b.1}
  · refine Or.inl ((min_le_left _ _).trans ((bad_weight hP hW Y Any
      (fun _ _ _ h => h) hb).trans (le_of_eq ?_)))
    unfold ct
    exact sum_congr rfl fun e _ => by simp [Any]
  have few : #{b ∈ Bad p C c Y | Any b.1} < h := lt_of_not_ge hb
  let Z : Finset (V × Bool) := {a | ∃ b : V × Bool, (dbl H).Reachable a b ∧ p b.1 ≠ none ∧
    b ∉ Bad p C c Y ∧ b ∈ XY p c Y}
  have hZ : Closed (dbl H) Z := by
    intro x hx y hxy
    obtain ⟨b, h1, h2⟩ := (mem_filter.1 hx).2
    exact mem_filter.2 ⟨mem_univ _, b, hxy.reachable.symm.trans h1, h2⟩
  have good : ∀ a : V × Bool, p a.1 ≠ none → a ∉ Bad p C c Y → (a ∈ XY p c Y ↔ a ∈ Z) := by
    intro a h1 h2
    constructor
    · intro h; exact mem_filter.2 ⟨mem_univ _, a, .rfl, h1, h2, h⟩
    · intro h
      obtain ⟨b, h3, h4, h5, h6⟩ := (mem_filter.1 h).2
      exact one_side hP hR h3.symm h4 h1 h5 h2
        (few_add hW few hκ (Q := Any) fun _ _ => trivial) h6
  have agree : ∀ a : V × Bool, p a.1 ≠ none → (a ∈ XY p c Y ↔ a ∈ Z) := by
    intro a h1
    obtain ⟨i, hi⟩ := Option.ne_none_iff_exists'.1 h1
    obtain ⟨b, h2, h3, h4⟩ := exists_good hP (Q := Any) (fun _ _ _ h => h)
      (lt_of_lt_of_le few hr) (hP.mem _ _ hi) trivial (xor (c i a.1) a.2)
    have hab : (dbl H).Reachable a b := lift_conn hP (hP.mem _ _ hi) (hP.mem _ _ h2) h3.symm
    rw [mem_XY hi, ← h3, ← mem_XY h2, good b (by simp [h2]) h4]
    exact ⟨fun h => closed_reach hZ h hab.symm, fun h => closed_reach hZ h hab⟩
  rw [ct_congr agree]
  by_cases hc : Closed (dbl G) Z
  · refine Or.inr ⟨sum_eq_zero fun e _ => ?_, Z, hc, agree⟩
    split_ifs with h1
    · by_contra h2
      have hadj : G.Adj e.1 e.2 := by
        rw [hW.eq] at h2
        by_cases h3 : H.Adj e.1 e.2
        · exact hW.sub h3
        · exact hW.adj _ _ (by simpa [h3] using h2)
      have e' : (dbl G).Adj (e.1, false) (e.2, true) := ⟨hadj, by simp⟩
      exact h1.2.2 ⟨fun h => hc _ h _ e', fun h => hc _ h _ e'.symm⟩
    · rfl
  · refine Or.inl ((min_le_right _ _).trans ((hW.stage Z hZ hc).trans (ct_mono (fun x y => ?_) Z)))
    rw [hW.eq]; have := hW.θ0; split_ifs <;> linarith

/-- **Lemma 2, second part.** -/
theorem cut_q (hP : Parts H p C c F r) (hW : Weights G H p w st θ k g B) (hR : Robust H κ)
    (hr : h ≤ r) (hκ : h + 2 ≤ κ) (Y : Finset (ι × Bool)) :
    #(qs H p C Y) * (θ * r * h / 2) ≤ ct p w (XY p c Y) := by
  have key : ∀ v ∈ qs H p C Y, θ * r * h / 2 ≤ ∑ e : V × V, if p e.1 ≠ none ∧ p e.2 ≠ none ∧
      ¬ ((e.1, false) ∈ XY p c Y ↔ (e.2, true) ∈ XY p c Y) ∧ H.Reachable v e.1
      then w e.1 e.2 else 0 := by
    intro v hv
    obtain ⟨hv0, i, hi, y, hy, hvy⟩ := (mem_filter.1 hv).2
    have hQ : ∀ x y, H.Adj x y → H.Reachable v x → H.Reachable v y :=
      fun x y h h' => h'.trans h.reachable
    refine (bad_weight hP hW Y _ hQ ?_).trans (le_of_eq (sum_congr rfl fun e _ => by congr))
    by_contra hb
    have few := lt_of_not_ge hb
    have gd := fun ε => exists_good hP hQ (lt_of_lt_of_le few hr) hy hvy ε
    have dy : ∀ x, H.Reachable v x → ∀ j j', (dbl H).Reachable (x, j) (x, j') := by
      intro x hx j j'
      have := hW.odd v x hv0 hx
      cases j <;> cases j'
      · rfl
      · exact this
      · exact this.symm
      · rfl
    have main : ∀ ε, (i, ε) ∈ Y → (i, !ε) ∈ Y := by
      intro ε hε
      obtain ⟨b, h1, h2, h3⟩ := gd ε
      obtain ⟨b', h1', h2', h3'⟩ := gd (!ε)
      have r1 : ∀ d : V × Bool, p d.1 = some i → H.Reachable v d.1 := fun d hd =>
        hvy.trans ((hP.conn i _ _ hy (hP.mem _ _ hd)).mono fun x y h => hP.le i x y h)
      have hbb : (dbl H).Reachable b b' := by
        have := lift_conn hP (a := b) (b := (b'.1, !b'.2)) (hP.mem _ _ h1) (hP.mem _ _ h1') (by
          rw [h2]; revert h2'
          cases c i b'.1 <;> cases b'.2 <;> cases ε <;> simp)
        exact this.trans (dy _ (r1 _ h1') _ _)
      have := one_side hP hR hbb (by simp [h1]) (by simp [h1']) h3 h3'
        (few_add hW few hκ fun d hd => (r1 _ h1).trans (dbl_down hd)) (by rwa [mem_XY h1, h2])
      rwa [mem_XY h1', h2'] at this
    exact hi ⟨main true, main false⟩
  rw [← nsmul_eq_mul]
  refine (card_nsmul_le_sum _ _ _ key).trans ?_
  rw [sum_comm]
  refine sum_le_sum fun e _ => ?_
  have h0 := hW.w0 e.1 e.2
  by_cases he : p e.1 ≠ none ∧ p e.2 ≠ none ∧ ¬ ((e.1, false) ∈ XY p c Y ↔ (e.2, true) ∈ XY p c Y)
  · rw [if_pos he]
    by_cases hv : ∃ v ∈ qs H p C Y, H.Reachable v e.1
    · obtain ⟨v, h1, h2⟩ := hv
      rw [sum_eq_single_of_mem v h1]
      · split_ifs <;> simp [h0]
      · intro v' h3 h4
        rw [if_neg]
        rintro ⟨-, -, -, h5⟩
        exact h4 (hW.one _ _ (mem_filter.1 h3).2.1 (mem_filter.1 h1).2.1 (h5.trans h2.symm))
    · rw [sum_eq_zero]; · exact h0
      intro v h1
      rw [if_neg]; rintro ⟨-, -, -, h5⟩; exact hv ⟨v, h1, h5⟩
  · rw [if_neg he, sum_eq_zero]
    intro v _
    rw [if_neg]; rintro ⟨h1, h2, h3, -⟩; exact he ⟨h1, h2, h3⟩

/-- A union of nodes has as many vertices on both levels. -/
lemma level (hbal : Equal p c) (Y : Finset (ι × Bool)) :
    #{x | (x, false) ∈ XY p c Y} = #{x | (x, true) ∈ XY p c Y} := by
  have key : ∀ j, #{x | (x, j) ∈ XY p c Y} = ∑ i, #{x | p x = some i ∧ (i, xor (c i x) j) ∈ Y} := by
    intro j
    rw [← card_sigma]
    refine (card_bij (fun (e : Σ _ : ι, V) _ => e.2) ?_ ?_ ?_).symm
    · rintro ⟨i, x⟩ h
      obtain ⟨h1, h2⟩ := (mem_filter.1 (mem_sigma.1 h).2).2
      exact mem_filter.2 ⟨mem_univ _, (mem_XY h1).2 h2⟩
    · rintro ⟨i, x⟩ h ⟨i', x'⟩ h' e
      simp only at e; subst e
      have h1 := (mem_filter.1 (mem_sigma.1 h).2).2.1
      have h2 := (mem_filter.1 (mem_sigma.1 h').2).2.1
      have : i = i' := Option.some_injective _ (h1.symm.trans h2)
      subst this; rfl
    · intro x hx
      have hx := (mem_filter.1 hx).2
      have h1 : p x ≠ none := fun h => not_mem_XY (b := (x, j)) h hx
      obtain ⟨i, hi⟩ := Option.ne_none_iff_exists'.1 h1
      exact ⟨⟨i, x⟩, mem_sigma.2 ⟨mem_univ _, mem_filter.2 ⟨mem_univ _, hi, (mem_XY hi).1 hx⟩⟩, rfl⟩
  rw [key, key]
  refine sum_congr rfl fun i _ => ?_
  have e : ∀ j, #{x | p x = some i ∧ (i, xor (c i x) j) ∈ Y} =
      (if (i, xor true j) ∈ Y then #{x | p x = some i ∧ c i x = true} else 0) +
      if (i, xor false j) ∈ Y then #{x | p x = some i ∧ c i x = false} else 0 := by
    intro j
    have : ({x | p x = some i ∧ (i, xor (c i x) j) ∈ Y} : Finset V) =
        (if (i, xor true j) ∈ Y then ({x | p x = some i ∧ c i x = true} : Finset V) else ∅) ∪
        if (i, xor false j) ∈ Y then ({x | p x = some i ∧ c i x = false} : Finset V) else ∅ := by
      ext x
      rw [mem_union]
      cases h : c i x <;> split_ifs with h1 h2 h2 <;> simp [h] <;> simp_all
    rw [this, card_union_of_disjoint]
    · split_ifs <;> simp
    · split_ifs <;> simp [disjoint_left]
      intro x _ h1 _; simp [h1]
  rw [e, e, hbal i]
  simp only [Bool.xor_false, Bool.xor_true, Bool.not_true, Bool.not_false]
  omega

/-- **Lemma 2, third part.** The weights out of `Y` and into `Y` are close. -/
theorem cut_diff (hP : Parts H p C c F r) (hbal : Equal p c) (hW : Weights G H p w st θ k g B) (Y : Finset (ι × Bool)) :
    |cp p w (XY p c Y) - cm p w (XY p c Y)| ≤ #(qs H p C Y) * B := by
  set X := XY p c Y with hX
  let W' : V → ℝ := fun x => ∑ u with p u = none, w x u
  have W0 : ∀ x, 0 ≤ W' x := fun x => sum_nonneg fun _ _ => hW.w0 _ _
  let I : V × Bool → ℝ := fun b => if b ∈ X then 1 else 0
  have nX : ∀ b : V × Bool, p b.1 = none → b ∉ X := fun b h => not_mem_XY h
  -- the difference as a sum over vertices
  have d1 : cp p w X - cm p w X = ∑ x, (I (x, true) - I (x, false)) * W' x := by
    have s1 : ∑ e : V × V, I (e.1, false) * w e.1 e.2 = k * #{x | (x, false) ∈ X} := by
      rw [Fintype.sum_prod_type]
      simp only [← mul_sum, hW.deg, I]
      rw [← sum_mul, sum_boole, mul_comm]
    have s2 : ∑ e : V × V, I (e.2, true) * w e.1 e.2 = k * #{x | (x, true) ∈ X} := by
      rw [Fintype.sum_prod_type, sum_comm]
      simp only [← mul_sum, I]
      have : ∀ y, ∑ x, w x y = k := fun y => by rw [← hW.deg y]; exact sum_congr rfl fun x _ => hW.symm _ _
      simp only [this]
      rw [← sum_mul, sum_boole, mul_comm]
    have s3 : ∑ e : V × V, I (e.1, false) * (if p e.2 = none then w e.1 e.2 else 0) =
        ∑ x, I (x, false) * W' x := by
      rw [Fintype.sum_prod_type]
      refine sum_congr rfl fun x _ => ?_
      simp only
      rw [← mul_sum, ← sum_filter]
    have s4 : ∑ e : V × V, I (e.2, true) * (if p e.1 = none then w e.1 e.2 else 0) =
        ∑ x, I (x, true) * W' x := by
      rw [Fintype.sum_prod_type, sum_comm]
      refine sum_congr rfl fun x _ => ?_
      simp only
      rw [← mul_sum, ← sum_filter]
      congr 1; exact sum_congr rfl fun u _ => hW.symm _ _
    have lev := level hbal Y
    rw [← hX] at lev
    rw [← lev] at s2
    have pt : ∀ e : V × V, (if p e.1 ≠ none ∧ p e.2 ≠ none ∧ (e.1, false) ∈ X ∧ (e.2, true) ∉ X
        then w e.1 e.2 else 0) - (if p e.1 ≠ none ∧ p e.2 ≠ none ∧ (e.1, false) ∉ X ∧ (e.2, true) ∈ X
        then w e.1 e.2 else 0) = I (e.1, false) * w e.1 e.2 - I (e.2, true) * w e.1 e.2 -
          I (e.1, false) * (if p e.2 = none then w e.1 e.2 else 0) +
          I (e.2, true) * (if p e.1 = none then w e.1 e.2 else 0) := by
      intro e
      have a1 := nX (e.1, false)
      have a2 := nX (e.2, true)
      simp only at a1 a2
      by_cases h1 : p e.1 = none <;> by_cases h2 : p e.2 = none <;>
        by_cases h3 : (e.1, false) ∈ X <;> by_cases h4 : (e.2, true) ∈ X <;>
        simp_all [I]
    have : cp p w X - cm p w X = ∑ x, I (x, true) * W' x - ∑ x, I (x, false) * W' x := by
      unfold cp cm
      rw [← sum_sub_distrib, sum_congr rfl fun e _ => pt e, sum_add_distrib, sum_sub_distrib,
        sum_sub_distrib, s1, s2, s3, s4]
      ring
    rw [this, ← sum_sub_distrib]
    exact sum_congr rfl fun x _ => by ring
  rw [d1]
  let Sp : V → Prop := fun x => ∃ i, p x = some i ∧ Split Y i
  have pt : ∀ x, |(I (x, true) - I (x, false)) * W' x| ≤ if Sp x then W' x else 0 := by
    intro x
    rw [abs_mul, abs_of_nonneg (W0 x)]
    by_cases hx : ((x, true) ∈ X ↔ (x, false) ∈ X)
    · have : I (x, true) - I (x, false) = 0 := by simp only [I]; simp [hx]
      rw [this]; split_ifs <;> simp [W0]
    · have hp : p x ≠ none := fun h => hx ⟨fun h' => absurd h' (nX _ h), fun h' => absurd h' (nX _ h)⟩
      obtain ⟨i, hi⟩ := Option.ne_none_iff_exists'.1 hp
      have : Sp x := by
        refine ⟨i, hi, fun h => hx ?_⟩
        rw [hX, mem_XY (b := (x, true)) hi, mem_XY (b := (x, false)) hi]
        cases c i x
        · simpa using h
        · simpa using h.symm
      rw [if_pos this]
      have : |I (x, true) - I (x, false)| ≤ 1 := by
        simp only [I]; split_ifs <;> simp
      exact mul_le_of_le_one_left (W0 x) this
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum fun x _ => pt x).trans ?_)
  have cov : ∀ x, (if Sp x then W' x else 0) ≤
      ∑ v ∈ qs H p C Y, if H.Reachable v x then W' x else 0 := by
    intro x
    have n0 : 0 ≤ ∑ v ∈ qs H p C Y, if H.Reachable v x then W' x else 0 :=
      sum_nonneg fun _ _ => by split_ifs <;> simp [W0]
    split_ifs with hx
    · obtain ⟨i, hi, hs⟩ := hx
      by_cases hv : ∃ v, p v = none
      · obtain ⟨v, hv⟩ := hv
        obtain ⟨v', h1, h2⟩ := hW.all v x hv
        have := single_le_sum (f := fun v => if H.Reachable v x then W' x else 0)
          (fun v _ => by split_ifs <;> simp [W0])
          (show v' ∈ qs H p C Y from mem_filter.2 ⟨mem_univ _, h1, i, hs, x, hP.mem _ _ hi, h2⟩)
        simpa [h2] using this
      · have : W' x = 0 := by
          simp only [W']
          rw [filter_eq_empty_iff.2, sum_empty]
          intro u _ hu; exact hv ⟨u, hu⟩
        rw [this] at n0 ⊢; exact n0
    · exact n0
  refine (sum_le_sum fun x _ => cov x).trans ?_
  rw [sum_comm, ← nsmul_eq_mul]
  refine sum_le_card_nsmul _ _ _ fun v hv => ?_
  rw [← sum_filter]
  exact hW.rem v (mem_filter.1 hv).2.1

/-- Without removed vertices the difference is `k` times the difference of the two levels of `Y`. -/
theorem cut_diff' (hp : ∀ v, p v ≠ none) (hW : Weights G H p w st θ k g B) (Y : Finset (ι × Bool)) :
    cp p w (XY p c Y) - cm p w (XY p c Y) =
      k * ((#{x | (x, false) ∈ XY p c Y} : ℝ) - #{x | (x, true) ∈ XY p c Y}) := by
  set X := XY p c Y with hX
  let I : V × Bool → ℝ := fun b => if b ∈ X then 1 else 0
  have s1 : ∑ e : V × V, I (e.1, false) * w e.1 e.2 = k * #{x | (x, false) ∈ X} := by
    rw [Fintype.sum_prod_type]
    simp only [← mul_sum, hW.deg, I]
    rw [← sum_mul, sum_boole, mul_comm]
  have s2 : ∑ e : V × V, I (e.2, true) * w e.1 e.2 = k * #{x | (x, true) ∈ X} := by
    rw [Fintype.sum_prod_type, sum_comm]
    simp only [← mul_sum, I]
    have : ∀ y, ∑ x, w x y = k := fun y => by rw [← hW.deg y]; exact sum_congr rfl fun x _ => hW.symm _ _
    simp only [this]
    rw [← sum_mul, sum_boole, mul_comm]
  rw [mul_sub, ← s1, ← s2, cp, cm, ← sum_sub_distrib, ← sum_sub_distrib]
  refine sum_congr rfl fun e _ => ?_
  by_cases h1 : (e.1, false) ∈ X <;> by_cases h2 : (e.2, true) ∈ X <;> simp [I, h1, h2, hp]

end VT

import Digraph.Coarse

/-! # Cops against the clock

The cop throttling number of a graph is the least value of (number of cops) + (number of rounds to capture).
It is at most a constant times `n^(2/3) ln n` on every connected graph with `n` vertices.

Cut the graph into cells of radius `R` by blocking few vertices with standing cops. Put teams at places that are `R`-dense,
each team large enough for every cell it serves. The robber is shut in his cell, and one team walks there and wins. -/

namespace Chase
open Finset

variable {V : Type} {G : SimpleGraph V}

lemma Steps.symm' {M : V → V → Prop} (hM : ∀ a b, M a b → M b a) : ∀ (e : ℕ) (a b : V), Steps M e a b → Steps M e b a
  | 0, _, _, h => Eq.symm h
  | e + 1, a, b, ⟨z, h, hz⟩ => by
    have h1 : Steps M (e + 1) b a := (Steps.symm' hM e z b hz).add e (Steps.single (hM _ _ h))
    exact h1

/-- Moves inside a set. -/
def Rin (G : SimpleGraph V) (C : Finset V) : V → V → Prop := fun a b => a ∈ C ∧ b ∈ C ∧ Lz G a b

lemma Rin.mono {C D : Finset V} (h : C ⊆ D) : ∀ (e : ℕ) (a b : V), Steps (Rin G C) e a b → Steps (Rin G D) e a b
  | 0, _, _, h1 => h1
  | e + 1, _, b, ⟨z, ⟨h1, h2, h3⟩, h4⟩ => ⟨z, ⟨h h1, h h2, h3⟩, Rin.mono h e z b h4⟩

section Ball
variable [DecidableEq V] [DecidableRel G.Adj]

/-- Balls inside a set. -/
def bl (G : SimpleGraph V) [DecidableRel G.Adj] (W : Finset V) (v : V) : ℕ → Finset V
  | 0 => {v}
  | i + 1 => bl G W v i ∪ W.filter fun y => ∃ z ∈ bl G W v i, G.Adj z y

lemma bl_sub {W : Finset V} {v : V} (hv : v ∈ W) : ∀ i, bl G W v i ⊆ W
  | 0 => by simpa [bl] using hv
  | i + 1 => union_subset (bl_sub hv i) (filter_subset _ _)

lemma bl_self (W : Finset V) (v : V) : ∀ i, v ∈ bl G W v i
  | 0 => by simp [bl]
  | i + 1 => mem_union_left _ (bl_self W v i)

lemma bl_steps {W : Finset V} {v : V} : ∀ i, ∀ y ∈ bl G W v i, Steps (Rin G (bl G W v i)) i v y
  | 0, y, h => by simp only [bl, mem_singleton] at h; exact h.symm
  | i + 1, y, h => by
    have hsub : bl G W v i ⊆ bl G W v (i + 1) := subset_union_left
    have key : ∃ z ∈ bl G W v i, Lz G z y := by
      rcases mem_union.1 h with h | h
      · exact ⟨y, h, Or.inl rfl⟩
      · obtain ⟨z, hz, h2⟩ := (mem_filter.1 h).2
        exact ⟨z, hz, Or.inr h2⟩
    obtain ⟨z, hz, h2⟩ := key
    exact (Rin.mono hsub i v z (bl_steps i z hz)).add i (Steps.single ⟨hsub hz, h, h2⟩)

end Ball

/-- **Cutting.** If `(1+β)^R > n`, then blocking at most `β |W|` vertices leaves cells of radius at most `R`. -/
lemma cut [Fintype V] {β : ℝ} {R : ℕ} (hβ : 0 ≤ β) (hR : (Fintype.card V : ℝ) < (1 + β) ^ R) : ∀ (w : ℕ) (W : Finset V),
    W.card = w → ∃ B ⊆ W, ∃ (cell : V → Finset V) (cen : V → V), (B.card : ℝ) ≤ β * W.card ∧ ∀ x ∈ W, x ∉ B →
      x ∈ cell x ∧ cen x ∈ cell x ∧ (∀ y ∈ cell x, y ∈ W ∧ y ∉ B ∧ cen y = cen x ∧ Steps (Rin G (cell x)) R (cen x) y) ∧
        ∀ y ∈ cell x, ∀ z ∈ W, z ∉ B → G.Adj y z → z ∈ cell x := by
  classical
  intro w
  induction w using Nat.strong_induction_on with
  | _ w ih =>
  intro W hW
  rcases W.eq_empty_or_nonempty with rfl | ⟨v, hv⟩
  · exact ⟨∅, by simp, fun _ => ∅, id, by simp, by simp⟩
  have hgrow : ∃ i < R, ((bl G W v (i + 1)).card : ℝ) ≤ (1 + β) * (bl G W v i).card := by
    by_contra hcon
    push Not at hcon
    have : ∀ i ≤ R, (1 + β) ^ i ≤ ((bl G W v i).card : ℝ) := by
      intro i
      induction i with
      | zero => intro _; simp [bl]
      | succ i ihi =>
        intro h
        have h1 := ihi (by omega)
        have h2 := hcon i (by omega)
        calc (1 + β) ^ (i + 1) = (1 + β) * (1 + β) ^ i := by ring
          _ ≤ (1 + β) * (bl G W v i).card := by gcongr
          _ ≤ _ := h2.le
    have h1 := this R le_rfl
    have h2 : ((bl G W v R).card : ℝ) ≤ Fintype.card V := by exact_mod_cast card_le_univ _
    linarith
  obtain ⟨i, hi, hgr⟩ := hgrow
  set A := bl G W v i with hA
  set A' := bl G W v (i + 1) with hA'
  have hAA : A ⊆ A' := subset_union_left
  have hA'W : A' ⊆ W := bl_sub hv _
  have hadj : ∀ y ∈ A, ∀ z ∈ W, G.Adj y z → z ∈ A' := fun y hy z hz h =>
    mem_union_right _ (mem_filter.2 ⟨hz, y, hy, h⟩)
  have hvA : v ∈ A := bl_self _ _ _
  have hlt : (W \ A').card < w := by
    rw [← hW]
    exact card_lt_card ⟨sdiff_subset, fun h => (mem_sdiff.1 (h hv)).2 (hAA hvA)⟩
  obtain ⟨B, hB, cell, cen, hBc, h⟩ := ih _ hlt (W \ A') rfl
  refine ⟨B ∪ (A' \ A), union_subset (hB.trans sdiff_subset) (sdiff_subset.trans hA'W),
    fun x => if x ∈ A then A else cell x, fun x => if x ∈ A then v else cen x, ?_, ?_⟩
  · have h1 : ((B ∪ (A' \ A)).card : ℝ) ≤ B.card + (A' \ A).card := by exact_mod_cast card_union_le _ _
    have h2 : ((A' \ A).card : ℝ) + A.card = A'.card := by exact_mod_cast card_sdiff_add_card_eq_card hAA
    have h3 : ((W \ A').card : ℝ) + A'.card = W.card := by exact_mod_cast card_sdiff_add_card_eq_card hA'W
    have h4 : (A.card : ℝ) ≤ A'.card := by exact_mod_cast card_le_card hAA
    nlinarith
  intro x hx hxB
  rw [mem_union, mem_sdiff] at hxB
  push Not at hxB
  by_cases hxA : x ∈ A
  · beta_reduce
    rw [show (if x ∈ A then A else cell x) = A from if_pos hxA, show (if x ∈ A then v else cen x) = v from if_pos hxA]
    refine ⟨hxA, hvA, fun y hy => ⟨hA'W (hAA hy), ?_, if_pos hy, ?_⟩, fun y hy z hz hzB ha => ?_⟩
    · rw [mem_union, mem_sdiff]
      rintro (h1 | h1)
      · exact (mem_sdiff.1 (hB h1)).2 (hAA hy)
      · exact h1.2 hy
    · obtain ⟨e, rfl⟩ := Nat.exists_eq_add_of_le hi.le
      refine (bl_steps i y hy).add i ?_
      clear * - hy
      induction e with
      | zero => rfl
      | succ e ih => exact ⟨y, ⟨hy, hy, Or.inl rfl⟩, ih⟩
    · rw [mem_union, mem_sdiff] at hzB
      push Not at hzB
      exact hzB.2 (hadj y hy z hz ha)
  · have hxA' : x ∉ A' := fun h => hxA (hxB.2 h)
    obtain ⟨h1, h2, h3, h4⟩ := h x (mem_sdiff.2 ⟨hx, hxA'⟩) hxB.1
    have hnot : ∀ y ∈ cell x, y ∉ A := fun y hy hyA => (mem_sdiff.1 (h3 y hy).1).2 (hAA hyA)
    beta_reduce
    rw [show (if x ∈ A then A else cell x) = cell x from if_neg hxA, show (if x ∈ A then v else cen x) = cen x from if_neg hxA]
    refine ⟨h1, h2, fun y hy => ?_, fun y hy z hz hzB ha => ?_⟩
    · obtain ⟨a1, a2, a3, a4⟩ := h3 y hy
      rw [mem_sdiff] at a1
      refine ⟨a1.1, ?_, (if_neg (hnot y hy)).trans a3, a4⟩
      rw [mem_union, mem_sdiff]
      rintro (b1 | b1)
      · exact a2 b1
      · exact a1.2 b1.1
    · rw [mem_union, mem_sdiff] at hzB
      push Not at hzB
      have hy' := (mem_sdiff.1 (h3 y hy).1)
      have hzA : z ∉ A' := fun hz' => hy'.2 (hadj z (hzB.2 hz') y hy'.1 ha.symm)
      exact h4 y hy z (mem_sdiff.2 ⟨hz, hzA⟩) hzB.1 ha

section Play
variable {I J : Type}

lemma winK_now {M K : V → V → Prop} {c : I → V} {x : V} (h : ∃ i, K (c i) x) : ∀ t, WinK M K t c x
  | 0 => h
  | _ + 1 => Or.inl h

lemma winK_mono {M K : V → V → Prop} (hM : ∀ a, M a a) {t : ℕ} (e : ℕ) : ∀ {c : I → V} {x : V}, WinK M K t c x →
    WinK M K (t + e) c x := by
  induction t with
  | zero => exact fun h => winK_now h _
  | succ t ih =>
    intro c x h
    rw [show t + 1 + e = (t + e) + 1 by omega]
    rcases h with h | ⟨c', h1, h2⟩
    · exact Or.inl h
    · exact Or.inr ⟨c', h1, h2.imp id fun h y hy => ih (h y hy)⟩

/-- A team that wins inside a cell wins on the whole graph when standing cops block all ways out. -/
lemma win_of_cell {B C : Finset V} (hC : ∀ y ∈ C, ∀ z, z ∉ B → G.Adj y z → z ∈ C) (e : J → I) (he : Function.Injective e) :
    ∀ (t : ℕ) (p : J → {v // v ∈ C}) (x : {v // v ∈ C}) (c : I → V), (∀ b ∈ B, ∃ i, c i = b ∧ i ∉ Set.range e) →
      (∀ j, c (e j) = p j) → WinK (fun a b : {v // v ∈ C} => Lz G a b) Eq t p x → WinK (Lz G) Eq t c x
  | 0, p, x, c, _, h2, ⟨j, h⟩ => ⟨e j, by rw [h2, h]⟩
  | t + 1, p, x, c, h1, h2, h => by
    classical
    rcases h with ⟨j, h⟩ | ⟨p', h3, h4⟩
    · exact Or.inl ⟨e j, by rw [h2, h]⟩
    let c' : I → V := fun i => if h : ∃ j, e j = i then p' h.choose else c i
    have hc1 : ∀ j, c' (e j) = p' j := fun j => by
      have h : ∃ j', e j' = e j := ⟨j, rfl⟩
      simp only [c', h, dif_pos, he h.choose_spec]
    have hc2 : ∀ i, i ∉ Set.range e → c' i = c i := fun i hi => dif_neg hi
    refine Or.inr ⟨c', fun i => ?_, ?_⟩
    · by_cases hi : i ∈ Set.range e
      · obtain ⟨j, rfl⟩ := hi
        rw [hc1, h2]; exact h3 j
      · rw [hc2 i hi]; exact Or.inl rfl
    have hst : ∀ b ∈ B, ∃ i, c' i = b ∧ i ∉ Set.range e := fun b hb => by
      obtain ⟨i, h5, h6⟩ := h1 b hb
      exact ⟨i, by rw [hc2 i h6, h5], h6⟩
    rcases h4 with ⟨j, h4⟩ | h4
    · exact Or.inl ⟨e j, by rw [hc1, h4]⟩
    refine Or.inr fun y hy => ?_
    by_cases hyB : y ∈ B
    · obtain ⟨i, h5, _⟩ := hst y hyB
      exact winK_now ⟨i, h5⟩ t
    · have hyC : y ∈ C := by
        rcases hy with rfl | hy
        · exact x.2
        · exact hC x x.2 y hyB hy
      exact win_of_cell hC e he t p' ⟨y, hyC⟩ c' hst hc1 (h4 ⟨y, hyC⟩ hy)

/-- The team walks to `v` while the standing cops keep the robber in his cell. -/
lemma travel (hG : G.Connected) {B C : Finset V} (hC : ∀ y ∈ C, ∀ z, z ∉ B → G.Adj y z → z ∈ C) (e : J → I) (v : V)
    (u : ℕ) (H : ∀ (c : I → V) (x : V), x ∈ C → (∀ b ∈ B, ∃ i, c i = b ∧ i ∉ Set.range e) → (∀ j, c (e j) = v) →
      WinK (Lz G) Eq u c x) :
    ∀ (t : ℕ) (c : I → V) (x : V), x ∈ C → (∀ b ∈ B, ∃ i, c i = b ∧ i ∉ Set.range e) → (∀ j, G.dist (c (e j)) v ≤ t) →
      WinK (Lz G) Eq (u + t) c x
  | 0, c, x, hx, h1, h2 => H c x hx h1 fun j => by
      have := h2 j
      exact (hG.dist_eq_zero_iff).1 (by omega)
  | t + 1, c, x, hx, h1, h2 => by
    classical
    choose n hn hn' using fun a => toward hG a v
    let c' : I → V := fun i => if i ∈ Set.range e then n (c i) else c i
    have hst : ∀ b ∈ B, ∃ i, c' i = b ∧ i ∉ Set.range e := fun b hb => by
      obtain ⟨i, h5, h6⟩ := h1 b hb
      exact ⟨i, by simp only [c', h6, if_false, h5], h6⟩
    refine Or.inr ⟨c', fun i => ?_, Or.inr fun y hy => ?_⟩
    · by_cases hi : i ∈ Set.range e
      · simp only [c', hi, if_true]; exact hn _
      · simp only [c', hi, if_false]; exact Or.inl rfl
    by_cases hyB : y ∈ B
    · obtain ⟨i, h5, _⟩ := hst y hyB
      exact winK_now ⟨i, h5⟩ _
    · have hyC : y ∈ C := by
        rcases hy with rfl | hy
        · exact hx
        · exact hC x hx y hyB hy
      refine travel hG hC e v u H t c' y hyC hst fun j => ?_
      have h3 := hn' (c (e j))
      have h4 := h2 j
      have h5 : c' (e j) = n (c (e j)) := if_pos ⟨j, rfl⟩
      rw [h5]; omega

end Play

lemma steps_sub {C : Finset V} : ∀ (e : ℕ) (a b : {v // v ∈ C}), Steps (Rin G C) e a b →
    Steps (fun a b : {v // v ∈ C} => Lz G a b) e a b
  | 0, _, _, h => Subtype.ext h
  | e + 1, _, b, ⟨z, ⟨_, h2, h3⟩, h4⟩ => ⟨⟨z, h2⟩, h3, steps_sub e ⟨z, h2⟩ b h4⟩

/-- The engine with a bound on the number of rounds, inside one cell. -/
lemma cell_win {C : Finset V} {R N : ℕ} (hR : 1 ≤ R) {v : V} (hv : v ∈ C) (hC : ∀ y ∈ C, Steps (Rin G C) R v y)
    (hN : C.card ≤ N) {J : Type} [Fintype J]
    (hJ : √C.card * Real.log C.card + 544 * (1 + Real.log N) ^ 2 ≤ Fintype.card J) :
    ∃ m : ℕ, (m : ℝ) ≤ (2 * R + 1) * (34 * Real.log N + 2) ∧
      ∀ x : {v // v ∈ C}, WinK (fun a b : {v // v ∈ C} => Lz G a b) Eq m (fun _ : J => ⟨v, hv⟩) x := by
  have hsymm : ∀ a b, Rin G C a b → Rin G C b a := fun a b ⟨h1, h2, h3⟩ =>
    ⟨h2, h1, h3.imp Eq.symm fun h => h.symm⟩
  have : Nonempty {v // v ∈ C} := ⟨⟨v, hv⟩⟩
  have hc : Fintype.card {v // v ∈ C} = C.card := Fintype.card_coe C
  obtain ⟨m, hm, h⟩ := winE_classes (M := fun a b : {v // v ∈ C} => Lz G a b) (f := id) Function.surjective_id
    (d := R + R) (by omega)
    (fun a b => steps_sub _ a b ((Steps.symm' hsymm R v a (hC a a.2)).add R (hC b b.2))) (I := J) N (by rw [hc]; exact hN)
    (by rw [hc]; exact hJ)
  refine ⟨m, ?_, fun x => ?_⟩
  · push_cast at hm
    calc (m : ℝ) ≤ m + 1 := by linarith
      _ ≤ _ := hm
      _ = _ := by ring
  · rcases near_of_win (K := Eq) (fun _ _ h => h) m _ x (h (fun _ => ⟨v, hv⟩) x) with h1 | h1
    · exact winK_now h1 m
    · exact h1 x (Or.inl rfl)

/-- **The trade-off.** Cells of radius `R`, at most `β n` standing cops, and teams at the places of an `R`-dense set. -/
theorem tradeoff [Fintype V] (hG : G.Connected) {R : ℕ} (hR : 1 ≤ R) {β : ℝ} (hβ : 0 ≤ β)
    (hβR : (Fintype.card V : ℝ) < (1 + β) ^ R) :
    ∃ k t : ℕ, (k : ℝ) ≤ β * Fintype.card V +
        √((Fintype.card V / (R + 1) + 1) * Fintype.card V) * Real.log (Fintype.card V) +
        (Fintype.card V / (R + 1) + 1) * (544 * (1 + Real.log (Fintype.card V)) ^ 2 + 1) ∧
      (t : ℝ) ≤ R + (2 * R + 1) * (34 * Real.log (Fintype.card V) + 2) ∧
      ∃ c : Fin k → V, ∀ x, Win (Lz G) t c x := by
  classical
  have := hG.nonempty
  set n := Fintype.card V with hn
  set l := Real.log n with hl
  have hl0 : 0 ≤ l := Real.log_natCast_nonneg n
  obtain ⟨B, -, cell, cen, hB, hcell⟩ := cut (G := G) hβ hβR n univ (card_univ)
  obtain ⟨S, s, hS, hs⟩ := classes_two hG R
  -- the largest cell served from each place
  have hD : ∀ a : S, ∃ D : Finset V, (∀ y ∈ D, s (cen y) = a) ∧ ∀ x ∉ B, s (cen x) = a → (cell x).card ≤ D.card := by
    intro a
    rcases (univ.filter fun x => x ∉ B ∧ s (cen x) = a).eq_empty_or_nonempty with h | h
    · refine ⟨∅, by simp, fun x h1 h2 => ?_⟩
      have : x ∈ univ.filter fun x => x ∉ B ∧ s (cen x) = a := by simp [h1, h2]
      rw [h] at this; simp at this
    · obtain ⟨w, hw, hmax⟩ := exists_max_image _ (fun x => (cell x).card) h
      obtain ⟨-, hw1, hw2⟩ := mem_filter.1 hw
      refine ⟨cell w, fun y hy => ?_, fun x h1 h2 => hmax x (by simp [h1, h2])⟩
      rw [((hcell w (mem_univ _) hw1).2.2.1 y hy).2.2.1, hw2]
  choose D hD1 hD2 using hD
  have hsum : ∑ a : S, (D a).card ≤ n := by
    rw [← card_biUnion]
    · exact card_le_univ _
    · intro a _ b _ hab
      exact disjoint_left.2 fun y h1 h2 => hab ((hD1 a y h1).symm.trans (hD1 b y h2))
  let q : S → ℕ := fun a => ⌈√(D a).card * l + 544 * (1 + l) ^ 2⌉₊
  let I := {b // b ∈ B} ⊕ (Σ a : S, Fin (q a))
  let c : I → V := Sum.elim (fun b => b) (fun j => j.1)
  have hcI : (Fintype.card I : ℝ) ≤ β * n + √((n / (R + 1) + 1) * n) * l +
      (n / (R + 1) + 1) * (544 * (1 + l) ^ 2 + 1) := by
    have h1 : Fintype.card I = B.card + ∑ a : S, q a := by
      simp [I, Fintype.card_sum, Fintype.card_sigma]
    have h2 : ∀ a : S, (q a : ℝ) ≤ √(D a).card * l + (544 * (1 + l) ^ 2 + 1) := fun a => by
      have := Nat.ceil_lt_add_one (show 0 ≤ √(D a).card * l + 544 * (1 + l) ^ 2 by positivity)
      linarith
    have hSc : (Fintype.card S : ℝ) ≤ n / (R + 1) + 1 := by rw [Fintype.card_coe]; exact hS
    have h3 : ∑ a : S, √(D a).card ≤ √((n / (R + 1) + 1) * n) := by
      refine Real.le_sqrt_of_sq_le ?_
      have h4 := sq_sum_le_card_mul_sum_sq (s := (univ : Finset S)) (f := fun a => √((D a).card : ℝ))
      simp only [Real.sq_sqrt (Nat.cast_nonneg _), card_univ] at h4
      refine h4.trans ?_
      have h5 : ∑ a : S, ((D a).card : ℝ) ≤ n := by exact_mod_cast hsum
      gcongr
    have hB' : (B.card : ℝ) ≤ β * n := by rw [card_univ] at hB; exact hB
    rw [h1]
    push_cast
    calc (B.card : ℝ) + ∑ a : S, (q a : ℝ)
        ≤ β * n + ∑ a : S, (√(D a).card * l + (544 * (1 + l) ^ 2 + 1)) := by
          gcongr with a; exact h2 a
      _ = β * n + (∑ a : S, √(D a).card) * l + Fintype.card S * (544 * (1 + l) ^ 2 + 1) := by
          rw [sum_add_distrib, ← sum_mul, sum_const, card_univ, nsmul_eq_mul]; ring
      _ ≤ _ := by gcongr
  set t := ⌊(2 * (R : ℝ) + 1) * (34 * l + 2)⌋₊ + R with ht
  have hwin : ∀ x, WinK (Lz G) Eq t c x := by
    intro x
    by_cases hx : x ∈ B
    · exact winK_now (show ∃ i, c i = x from ⟨Sum.inl ⟨x, hx⟩, rfl⟩) t
    obtain ⟨h1, h2, h3, h4⟩ := hcell x (mem_univ _) hx
    set a := s (cen x) with ha
    have hle : (cell x).card ≤ (D a).card := hD2 a x hx rfl
    have hc0 : 0 < (cell x).card := card_pos.2 ⟨x, h1⟩
    have hcn : (cell x).card ≤ n := card_le_univ _
    have hlog : Real.log (cell x).card ≤ l := Real.log_le_log (by exact_mod_cast hc0) (by exact_mod_cast hcn)
    obtain ⟨m, hm, hw⟩ := cell_win (G := G) hR h2 (fun y hy => (h3 y hy).2.2.2) hcn (J := Fin (q a)) (by
      rw [Fintype.card_fin]
      refine le_trans ?_ (Nat.le_ceil _)
      gcongr)
    have hmf : m ≤ ⌊(2 * (R : ℝ) + 1) * (34 * l + 2)⌋₊ := Nat.le_floor hm
    obtain ⟨e', he'⟩ := Nat.exists_eq_add_of_le hmf
    let e : Fin (q a) → I := fun j => Sum.inr ⟨a, j⟩
    have he : Function.Injective e := fun i j h => by
      have := Sum.inr_injective h
      simpa using this
    have hclosed : ∀ y ∈ cell x, ∀ z, z ∉ B → G.Adj y z → z ∈ cell x := fun y hy z hz hyz => h4 y hy z (mem_univ _) hz hyz
    rw [ht, he']
    refine travel hG hclosed e (cen x) (m + e') ?_ R c x h1 (fun b hb => ⟨Sum.inl ⟨b, hb⟩, rfl, by rintro ⟨j, hj⟩; cases hj⟩)
      (fun j => hs (cen x))
    intro c' x' hx' hst hc'
    exact winK_mono (M := Lz G) (fun _ => Or.inl rfl) e' (win_of_cell hclosed e he m _ ⟨x', hx'⟩ c' hst hc' (hw ⟨x', hx'⟩))
  refine ⟨Fintype.card I, t, hcI, ?_, c ∘ (Fintype.equivFin I).symm, fun x => ?_⟩
  · rw [ht]; push_cast
    have := Nat.floor_le (show 0 ≤ (2 * (R : ℝ) + 1) * (34 * l + 2) by positivity)
    linarith
  · exact ((winK_eq _ _ _ _).1 (hwin x)).reindex (Fintype.equivFin I).symm.surjective t

/-- **Cop throttling.** On every connected graph with `n` vertices some number `k` of cops can win within `t` rounds
where `k + t ≤ 10000 n^(2/3) (1 + ln n)`. -/
theorem throttling [Fintype V] (hG : G.Connected) :
    ∃ k t : ℕ, (k : ℝ) + t ≤ 10000 * (Fintype.card V : ℝ) ^ (2 / 3 : ℝ) * (1 + Real.log (Fintype.card V)) ∧
      ∃ c : Fin k → V, ∀ x, Win (Lz G) t c x := by
  have := hG.nonempty
  set n := Fintype.card V with hn
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast Fintype.card_pos
  obtain ⟨u, hu⟩ : ∃ u : ℝ, u = (n : ℝ) ^ (1 / 3 : ℝ) := ⟨_, rfl⟩
  have hu1 : 1 ≤ u := by rw [hu]; exact Real.one_le_rpow hn1 (by norm_num)
  have hu3 : u ^ 3 = n := by
    rw [hu, ← Real.rpow_natCast, ← Real.rpow_mul (by linarith)]; norm_num
  have hu2 : (n : ℝ) ^ (2 / 3 : ℝ) = u ^ 2 := by
    rw [hu, ← Real.rpow_natCast, ← Real.rpow_mul (by linarith)]; norm_num
  rw [hu2]
  set l := Real.log n with hl
  have hl0 : 0 ≤ l := Real.log_nonneg hn1
  have hlu : 1 + l ≤ 4 * u := by
    have h1 : l = 3 * Real.log u := by rw [hl, ← hu3, Real.log_pow]; norm_num
    have h2 := Real.log_le_sub_one_of_pos (show 0 < u by linarith)
    linarith
  rcases le_or_gt u 10000 with hs | hs
  · refine ⟨n, 0, ?_, (Fintype.equivFin V).symm, fun x => ⟨Fintype.equivFin V x, by simp⟩⟩
    have h1 : u ^ 3 ≤ 10000 * u ^ 2 := by
      calc u ^ 3 = u * u ^ 2 := by ring
        _ ≤ _ := by gcongr
    have h2 : 0 ≤ 10000 * u ^ 2 * l := by positivity
    rw [← hu3]; push_cast; linarith
  set R := ⌈u ^ 2⌉₊ with hR
  have hR1 : u ^ 2 ≤ R := Nat.le_ceil _
  have hR2 : (R : ℝ) ≤ u ^ 2 + 1 := (Nat.ceil_lt_add_one (by positivity)).le
  have huu : 10000 * u ≤ u ^ 2 := by nlinarith
  have hRpos : (0 : ℝ) < R := by nlinarith
  have hRn : 1 ≤ R := by exact_mod_cast hRpos
  obtain ⟨y, hy⟩ : ∃ y : ℝ, y = (1 + l) / R := ⟨_, rfl⟩
  have hyR : y * R = 1 + l := by rw [hy]; field_simp
  have hy0 : 0 ≤ y := by rw [hy]; positivity
  have hyh : y ≤ 1 / 2 := by
    rw [hy, div_le_iff₀ hRpos]; linarith
  have hexp : Real.exp y ≤ 1 + 2 * y := by
    have h1 := Real.add_one_le_exp (-y)
    have h2 : Real.exp y * Real.exp (-y) = 1 := by rw [← Real.exp_add]; simp
    have h3 := Real.exp_pos y
    nlinarith
  have hβR : (n : ℝ) < (1 + 2 * y) ^ R := by
    calc (n : ℝ) = Real.exp l := (Real.exp_log (by linarith)).symm
      _ < Real.exp (1 + l) := Real.exp_lt_exp.2 (by linarith)
      _ = Real.exp y ^ R := by rw [← Real.exp_natCast_mul, mul_comm, hyR]
      _ ≤ _ := by gcongr
  obtain ⟨k, t, hk, ht, hc⟩ := tradeoff hG hRn (by positivity) hβR
  refine ⟨k, t, ?_, hc⟩
  rw [← hn, ← hl] at hk ht
  have hP : 0 ≤ u ^ 2 * (1 + l) := by positivity
  have hP1 : u ^ 2 ≤ u ^ 2 * (1 + l) := by nlinarith
  have hK : (n : ℝ) / (R + 1) + 1 ≤ 2 * u := by
    have : (n : ℝ) / (R + 1) ≤ u := by
      rw [div_le_iff₀ (by positivity), ← hu3]; nlinarith
    linarith
  have a1 : 2 * y * n ≤ 2 * (u ^ 2 * (1 + l)) := by
    have h1 : y * u ^ 2 ≤ 1 + l := by rw [← hyR]; gcongr
    have h2 : 2 * y * n = 2 * (u * (y * u ^ 2)) := by rw [← hu3]; ring
    have h3 : u * (y * u ^ 2) ≤ u ^ 2 * (1 + l) :=
      mul_le_mul (by nlinarith) h1 (by positivity) (by positivity)
    linarith
  have a2 : √(((n : ℝ) / (R + 1) + 1) * n) * l ≤ 2 * (u ^ 2 * (1 + l)) := by
    have h1 : √(((n : ℝ) / (R + 1) + 1) * n) ≤ 2 * u ^ 2 := by
      rw [Real.sqrt_le_left (by positivity)]
      calc ((n : ℝ) / (R + 1) + 1) * n ≤ (2 * u) * u ^ 3 := by rw [hu3]; gcongr
        _ ≤ (2 * u ^ 2) ^ 2 := by nlinarith [show 0 ≤ u ^ 4 by positivity]
    calc _ ≤ (2 * u ^ 2) * (1 + l) := by gcongr; linarith
      _ = _ := by ring
  have a3 : ((n : ℝ) / (R + 1) + 1) * (544 * (1 + l) ^ 2 + 1) ≤ 4400 * (u ^ 2 * (1 + l)) := by
    have h1 : 544 * (1 + l) ^ 2 + 1 ≤ 545 * ((1 + l) * (4 * u)) := by
      have h2 : (1 + l) ^ 2 ≤ (1 + l) * (4 * u) := by rw [sq]; gcongr
      have h3 : 1 ≤ (1 + l) * (4 * u) := by nlinarith
      linarith
    calc _ ≤ (2 * u) * (545 * ((1 + l) * (4 * u))) := by gcongr
      _ = 4360 * (u ^ 2 * (1 + l)) := by ring
      _ ≤ _ := by gcongr; norm_num
  have a4 : (R : ℝ) + (2 * R + 1) * (34 * l + 2) ≤ 200 * (u ^ 2 * (1 + l)) := by
    have h1 : 2 * (R : ℝ) + 1 ≤ 5 * u ^ 2 := by nlinarith
    have h2 : (2 * (R : ℝ) + 1) * (34 * l + 2) ≤ (5 * u ^ 2) * (34 * (1 + l)) := by gcongr; linarith
    have h3 : (R : ℝ) ≤ 2 * u ^ 2 := by nlinarith
    nlinarith
  linarith

end Chase

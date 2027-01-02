import MetricDimension.Cover

/-! The last round: all places next to at most six cells get different answers from a fixed share less than
`n` of probes. This uses `MatchingTheorem` for a `21`-uniform hypergraph. -/

open Finset

set_option linter.unusedSectionVars false

namespace MetricDimension

variable {I : Type} [Fintype I] [DecidableEq I] {L : I → I → I}

/-- The cells of the line `(d, i)` that are on another line of `p`. -/
def nearOn (L : I → I → I) (d : Fin 3) (i : I) (p : I × I) : Finset (I × I) :=
  univ.filter fun x => lab L d x = i ∧ ∃ e, e ≠ d ∧ lab L e x = lab L e p

lemma mem_near {d : Fin 3} {i : I} {p x : I × I} :
    x ∈ nearOn L d i p ↔ lab L d x = i ∧ ∃ e, e ≠ d ∧ lab L e x = lab L e p := by simp [nearOn]

lemma others : ∀ d : Fin 3, ∃ e f, e ≠ d ∧ f ≠ d ∧ e ≠ f ∧ ∀ g, g ≠ d → g = e ∨ g = f := by decide

lemma near_card (h : IsLatin L) (d : Fin 3) (i : I) (p : I × I) : (nearOn L d i p).card ≤ 2 := by
  obtain ⟨e, f, ed, fd, _, hg⟩ := others d
  have : nearOn L d i p ⊆ (univ.filter fun x => lab L d x = i ∧ lab L e x = lab L e p) ∪
      univ.filter fun x => lab L d x = i ∧ lab L f x = lab L f p := fun x hx => by
    obtain ⟨a, g, gd, b⟩ := mem_near.mp hx
    rcases hg g gd with rfl | rfl
    · exact mem_union_left _ (by simp [a, b])
    · exact mem_union_right _ (by simp [a, b])
  exact (card_le_card this).trans ((card_union_le _ _).trans
    (add_le_add (one_meet h ed.symm _ _) (one_meet h fd.symm _ _)))

lemma near_nonempty (h : IsLatin L) (d : Fin 3) (i : I) (p : I × I) : (nearOn L d i p).Nonempty := by
  obtain ⟨e, f, ed, _⟩ := others d
  obtain ⟨x, a, b⟩ := h.meet ed.symm i (lab L e p)
  exact ⟨x, mem_near.mpr ⟨a, e, ed, b⟩⟩

/-- At most two cells see the same pair of cells of a line. -/
lemma near_fibre (h : IsLatin L) (d : Fin 3) (i : I) (T : Finset (I × I)) :
    (univ.filter fun p => nearOn L d i p = T).card ≤ 2 := by
  classical
  rcases (univ.filter fun p => nearOn L d i p = T).eq_empty_or_nonempty with q | ⟨p0, hp0⟩
  · rw [q]; simp
  have h0 : nearOn L d i p0 = T := (mem_filter.mp hp0).2
  obtain ⟨e, f, ed, fd, ef, hg⟩ := others d
  obtain ⟨x, x1, x2⟩ := h.meet ed.symm i (lab L e p0)
  obtain ⟨y, y1, y2⟩ := h.meet fd.symm i (lab L f p0)
  have xT : x ∈ T := h0 ▸ mem_near.mpr ⟨x1, e, ed, x2⟩
  have yT : y ∈ T := h0 ▸ mem_near.mpr ⟨y1, f, fd, y2⟩
  have only : ∀ z ∈ T, z = x ∨ z = y := fun z hz => by
    rw [← h0] at hz
    obtain ⟨a, g, gd, b⟩ := mem_near.mp hz
    rcases hg g gd with rfl | rfl
    · exact .inl (h.lab_inj ed.symm (a.trans x1.symm) (b.trans x2.symm))
    · exact .inr (h.lab_inj fd.symm (a.trans y1.symm) (b.trans y2.symm))
  have : (univ.filter fun p => nearOn L d i p = T) ⊆
      (univ.filter fun p => lab L e p = lab L e x ∧ lab L f p = lab L f y) ∪
      univ.filter fun p => lab L e p = lab L e y ∧ lab L f p = lab L f x := fun p hp => by
    have hp : nearOn L d i p = T := (mem_filter.mp hp).2
    obtain ⟨u, u1, u2⟩ := h.meet ed.symm i (lab L e p)
    obtain ⟨v, v1, v2⟩ := h.meet fd.symm i (lab L f p)
    have uT := only u (hp ▸ mem_near.mpr ⟨u1, e, ed, u2⟩)
    have vT := only v (hp ▸ mem_near.mpr ⟨v1, f, fd, v2⟩)
    -- if both cells are equal, then `p` is on the line
    have same : u = v → x = y := fun c => by
      have pu : p = u := h.lab_inj ef u2.symm (c ▸ v2.symm)
      have one : ∀ z ∈ T, z = u := fun z hz => by
        rw [← hp] at hz
        obtain ⟨a, g, gd, b⟩ := mem_near.mp hz
        exact h.lab_inj gd.symm (a.trans u1.symm) (by rw [b, pu])
      exact (one x xT).trans (one y yT).symm
    rw [mem_union, mem_filter, mem_filter, ← u2, ← v2]
    rcases uT with a | a <;> rcases vT with b | b
    · have := same (a.trans b.symm); left; rw [a, b, ← this]; simp
    · left; simp [a, b]
    · right; simp [a, b]
    · have := same (a.trans b.symm); left; rw [a, b, ← this]; simp
  exact (card_le_card this).trans ((card_union_le _ _).trans
    (add_le_add (one_meet h ef _ _) (one_meet h ef _ _)))

/-- A set of pairwise far elements that is not too small. -/
lemma sparse {α : Type} [DecidableEq α] (M : Finset α) (nb : α → Finset α) (c : ℕ)
    (hc : ∀ p, (nb p).card ≤ c) (rf : ∀ p, p ∈ M → p ∈ nb p) (sy : ∀ p ∈ M, ∀ q ∈ M, p ∈ nb q → q ∈ nb p) :
    ∃ Q ⊆ M, (∀ p ∈ Q, ∀ q ∈ Q, p ≠ q → q ∉ nb p) ∧ M.card ≤ c * Q.card := by
  let S := M.powerset.filter fun Q => ∀ p ∈ Q, ∀ q ∈ Q, p ≠ q → q ∉ nb p
  obtain ⟨Q, hQ, mx⟩ := S.exists_max_image card ⟨∅, by simp [S]⟩
  obtain ⟨QM, fr⟩ := mem_filter.mp hQ
  rw [mem_powerset] at QM
  refine ⟨Q, QM, fr, ?_⟩
  have : M ⊆ Q.biUnion nb := fun p hp => by
    by_contra c1
    have far : ∀ q ∈ Q, p ∉ nb q := fun q hq a => c1 (mem_biUnion.mpr ⟨q, hq, a⟩)
    have pQ : p ∉ Q := fun a => far p a (rf p hp)
    have := mx (insert p Q) (mem_filter.mpr ⟨mem_powerset.mpr (insert_subset hp QM), fun a ha b hb ab => by
      rcases mem_insert.mp ha with rfl | ha'
      · rcases mem_insert.mp hb with rfl | hb
        · exact absurd rfl ab
        · exact fun k => far b hb (sy b (QM hb) a hp k)
      · rcases mem_insert.mp hb with rfl | hb
        · exact far a ha'
        · exact fr a ha' b hb ab⟩)
    rw [card_insert_of_notMem pQ] at this
    omega
  calc M.card ≤ _ := card_le_card this
    _ ≤ ∑ q ∈ Q, (nb q).card := card_biUnion_le
    _ ≤ ∑ q ∈ Q, c := sum_le_sum fun q _ => hc q
    _ = c * Q.card := by rw [sum_const, smul_eq_mul, mul_comm]

/-- On few lines, a partial transversal has few cells near a given cell. -/
lemma few_link (h : IsLatin L) {M : Finset (I × I)} (pM : Partial L M) (d : Fin 3) (i : I) (p : I × I) :
    (M.filter fun r => ¬ Disjoint (nearOn L d i p) (nearOn L d i r)).card ≤ 6 := by
  have : (M.filter fun r => ¬ Disjoint (nearOn L d i p) (nearOn L d i r)) ⊆
      ((nearOn L d i p) ×ˢ (univ : Finset (Fin 3))).biUnion fun z => M.filter fun r => lab L z.2 r = lab L z.2 z.1 := by
    intro r hr
    obtain ⟨rM, hr⟩ := mem_filter.mp hr
    obtain ⟨x, x1, x2⟩ := not_disjoint_iff.mp hr
    obtain ⟨_, e, _, b⟩ := mem_near.mp x2
    exact mem_biUnion.mpr ⟨(x, e), by simp [x1], mem_filter.mpr ⟨rM, b.symm⟩⟩
  refine (card_le_card this).trans (card_biUnion_le.trans ((sum_le_sum fun z _ => (show _ ≤ 1 from
    card_le_one.mpr fun a ha b hb => ?_)).trans ?_))
  · obtain ⟨a1, a2⟩ := mem_filter.mp ha
    obtain ⟨b1, b2⟩ := mem_filter.mp hb
    exact pM _ a a1 b b1 (a2.trans b2.symm)
  · simp only [sum_const, smul_eq_mul, mul_one, card_product, card_univ, Fintype.card_fin]
    have := near_card h d i p; omega

/-- The cells of `M` that share a neighbour on the line `(d, i)` with `p`. -/
def link (L : I → I → I) (M : Finset (I × I)) (d : Fin 3) (i : I) (p : I × I) : Finset (I × I) :=
  M.filter fun r => ¬ Disjoint (nearOn L d i p) (nearOn L d i r)

/-- **Lemma 5.2 of the paper**, with the constant `1 / 700`. -/
theorem last_round (T : MatchingTheorem) :
    ∃ n0 : ℕ, ∀ (I : Type) [Fintype I] [DecidableEq I] (L : I → I → I), IsLatin L → n0 ≤ Fintype.card I →
      ∀ K : Finset (I × I), K.card ≤ 6 → ∃ P : Finset (I × I),
        (P.card : ℝ) ≤ (1 - 1 / 700) * Fintype.card I ∧
        ∀ x ∈ cl (latinGraph L) K, ∀ y ∈ cl (latinGraph L) K,
          (∀ p ∈ P, (latinGraph L).dist x p = (latinGraph L).dist y p) → x = y := by
  classical
  obtain ⟨n0, H⟩ := nibble T 21 (by norm_num) (show (0 : ℝ) < 1 by norm_num) (show (0 : ℝ) < 1 / 10 ^ 7 by norm_num)
  refine ⟨max n0 (10 ^ 7), fun I _ _ L h hn K cK => ?_⟩
  set n := Fintype.card I with hnd
  have n1 : 10 ^ 7 ≤ n := (le_max_right _ _).trans hn
  have n1' : (10 : ℝ) ^ 7 ≤ n := by exact_mod_cast n1
  rcases K.eq_empty_or_nonempty with rfl | neK
  · refine ⟨∅, by rw [card_empty, Nat.cast_zero]; positivity, fun x hx => ?_⟩
    simp [mem_cl] at hx
  -- the special lines
  have : ∃ k : Fin 6 → I × I, ∀ x ∈ K, ∃ j, k j = x := by
    haveI : Nonempty K := neK.to_subtype
    have e : Fintype.card K ≤ Fintype.card (Fin 6) := by simpa using cK
    obtain ⟨g⟩ := Function.Embedding.nonempty_of_card_le e
    exact ⟨fun j => (Function.invFun g j : K), fun x hx =>
      ⟨g ⟨x, hx⟩, by show ((Function.invFun g (g ⟨x, hx⟩) : K) : I × I) = x; rw [Function.leftInverse_invFun g.injective]⟩⟩
  obtain ⟨k, hk⟩ := this
  let D := Fin 6 × Fin 3
  let s : D → I := fun l => lab L l.2 (k l.1)
  let N : D → I × I → Finset (I × I) := fun l p => nearOn L l.2 (s l) p
  let φ : I × I → (Fin 3 ⊕ D) → (Fin 3 × I) ⊕ (D × Finset (I × I)) := fun p =>
    Sum.elim (fun d => .inl (d, lab L d p)) fun l => .inr (l, N l p)
  have φi : ∀ p, Function.Injective (φ p) := fun p a b e => by
    rcases a with a | a <;> rcases b with b | b <;> simp [φ] at e ⊢
    · exact e.1
    · exact e.1
  let g : I × I → Finset ((Fin 3 × I) ⊕ (D × Finset (I × I))) := fun p => univ.image (φ p)
  have mg1 : ∀ p d i, Sum.inl (d, i) ∈ g p ↔ lab L d p = i := fun p d i => by simp [g, φ]
  have mg2 : ∀ p l S, Sum.inr (l, S) ∈ g p ↔ N l p = S := fun p l S => by simp [g, φ]
  have two : ∀ l S, (univ.filter fun p => Sum.inr (l, S) ∈ g p).card ≤ 2 := fun l S => by
    simp only [mg2]; exact near_fibre h l.2 (s l) S
  obtain ⟨M, dis, hM⟩ := H n ((le_max_left _ _).trans hn) (I × I) _ g
    (fun x y e => h.lab_inj (d := 0) (e := 1) (by decide)
      ((mg1 x 0 _).mp (by rw [e]; exact (mg1 y 0 _).mpr rfl)) ((mg1 x 1 _).mp (by rw [e]; exact (mg1 y 1 _).mpr rfl)))
    (fun x => by rw [card_image_of_injective _ (φi x)]; simp [D])
    (fun v => by
      rcases v with ⟨d, i⟩ | ⟨l, S⟩
      · simp only [mg1]; exact line_card h d i
      · exact (two l S).trans (by omega))
    (fun u v uv => by
      rcases u with ⟨d, i⟩ | ⟨l, S⟩
      · rcases v with ⟨e, j⟩ | ⟨l, S⟩
        · simp only [mg1]
          by_cases de : d = e
          · subst de
            rw [filter_eq_empty_iff.mpr fun x _ q => uv (by rw [← q.1, ← q.2])]; simp
          · exact (one_meet h de i j).trans (by norm_num)
        · exact (card_le_card fun p hp => by simp only [mem_filter] at hp ⊢; exact ⟨hp.1, hp.2.2⟩).trans (two l S)
      · exact (card_le_card fun p hp => by simp only [mem_filter] at hp ⊢; exact ⟨hp.1, hp.2.1⟩).trans (two l S))
    (by rw [Fintype.card_prod, sq]) (fun _ => univ)
    (fun _ => by rw [card_univ, Fintype.card_prod, ← hnd]; push_cast; linarith [sq (n : ℝ)])
  have cMl : (1 - 1 / 10 ^ 7) * (n : ℝ) ≤ M.card := by
    have := hM 0
    rw [inter_univ, card_univ, Fintype.card_prod, ← hnd, Nat.cast_mul, mul_div_assoc,
      div_self (by positivity), mul_one] at this
    exact this
  have pM : Partial L M := fun d p hp q hq e => by
    by_contra c
    exact Finset.disjoint_left.mp (dis p hp q hq c) ((mg1 p d _).mpr rfl) ((mg1 q d _).mpr e.symm)
  have nM : ∀ l, ∀ p ∈ M, ∀ q ∈ M, N l p = N l q → p = q := fun l p hp q hq e => by
    by_contra c
    exact Finset.disjoint_left.mp (dis p hp q hq c) ((mg2 p l _).mpr rfl) ((mg2 q l _).mpr e.symm)
  have cM : M.card ≤ n := by have := missed pM 0; omega
  -- cells that are far from each other
  let nb : I × I → Finset (I × I) := fun p =>
    (univ : Finset D).biUnion fun l => (link L M l.2 (s l) p).biUnion fun r => link L M l.2 (s l) r
  have mlink : ∀ l : D, ∀ p r, r ∈ link L M l.2 (s l) p ↔ r ∈ M ∧ ∃ x, x ∈ N l p ∧ x ∈ N l r := fun l p r => by
    simp only [link, mem_filter, not_disjoint_iff]; rfl
  obtain ⟨Q, QM, far, cQ⟩ := sparse M nb 648 (fun p => by
      refine card_biUnion_le.trans ((sum_le_sum fun l _ => (show _ ≤ 36 from ?_)).trans (by simp [D]))
      refine card_biUnion_le.trans ((sum_le_sum fun r _ => few_link h pM l.2 (s l) r).trans ?_)
      rw [sum_const, smul_eq_mul]
      have : (link L M l.2 (s l) p).card ≤ 6 := few_link h pM l.2 (s l) p
      omega)
    (fun p hp => by
      obtain ⟨x, hx⟩ := near_nonempty h (0 : Fin 3) (s (0, 0)) p
      have : p ∈ link L M 0 (s (0, 0)) p := (mlink (0, 0) p p).mpr ⟨hp, x, hx, hx⟩
      exact mem_biUnion.mpr ⟨(0, 0), mem_univ _, mem_biUnion.mpr ⟨p, this, this⟩⟩)
    (fun p hp q hq a => by
      obtain ⟨l, _, a⟩ := mem_biUnion.mp a
      obtain ⟨r, a1, a2⟩ := mem_biUnion.mp a
      obtain ⟨rM, x, x1, x2⟩ := (mlink l q r).mp a1
      obtain ⟨_, y, y1, y2⟩ := (mlink l r p).mp a2
      exact mem_biUnion.mpr ⟨l, mem_univ _, mem_biUnion.mpr
        ⟨r, (mlink l p r).mpr ⟨rM, y, y2, y1⟩, (mlink l r q).mpr ⟨hq, x, x2, x1⟩⟩⟩)
  -- cells of a special line that get their own probe
  let bad : D → Finset (I × I) := fun l => univ.filter fun y => lab L l.2 y = s l ∧
    ¬ ∀ e, e ≠ l.2 → ∃ p ∈ M, lab L l.2 p ≠ s l ∧ lab L e p = lab L e y
  have cbad : ∀ l, (bad l).card ≤ 1 + 3 * (n - M.card) := fun l => by
    have : bad l ⊆ (M.filter fun p => lab L l.2 p = s l) ∪ (univ : Finset (Fin 3)).biUnion fun e =>
        univ.filter fun y => lab L l.2 y = s l ∧ e ≠ l.2 ∧ lab L e y ∈ univ \ M.image (lab L e) := fun y hy => by
      obtain ⟨y1, y2⟩ := (mem_filter.mp hy).2
      push Not at y2
      obtain ⟨e, ed, he⟩ := y2
      by_cases c : lab L e y ∈ M.image (lab L e)
      · obtain ⟨p, pM', hp⟩ := mem_image.mp c
        have pl : lab L l.2 p = s l := by by_contra q; exact he p pM' q hp
        have : p = y := h.lab_inj ed.symm (pl.trans y1.symm) hp
        subst this
        exact mem_union_left _ (mem_filter.mpr ⟨pM', y1⟩)
      · exact mem_union_right _ (mem_biUnion.mpr ⟨e, mem_univ _, mem_filter.mpr
          ⟨mem_univ _, y1, ed, mem_sdiff.mpr ⟨mem_univ _, c⟩⟩⟩)
    refine (card_le_card this).trans ((card_union_le _ _).trans (add_le_add ?_ ?_))
    · refine card_le_one.mpr fun a ha b hb => ?_
      obtain ⟨a1, a2⟩ := mem_filter.mp ha
      obtain ⟨b1, b2⟩ := mem_filter.mp hb
      exact pM _ a a1 b b1 (a2.trans b2.symm)
    · refine card_biUnion_le.trans ((sum_le_sum fun e _ => (show _ ≤ n - M.card from ?_)).trans (by simp))
      have e1 := missed pM e
      refine le_trans (card_le_card_of_injOn (lab L e) (fun y hy => (mem_filter.mp hy).2.2.2)
        fun x hx y hy q => ?_) (by omega : (univ \ M.image (lab L e)).card ≤ n - M.card)
      obtain ⟨_, x1, x2, _⟩ := mem_filter.mp hx
      obtain ⟨_, y1, _⟩ := mem_filter.mp hy
      exact h.lab_inj x2.symm (x1.trans y1.symm) q
  have three : ∀ l : D, ∃ S : Finset (I × I), S.card = 3 ∧ ∀ x ∈ S, lab L l.2 x = s l := fun l => by
    have e1 : Fintype.card I ≤ (univ.filter fun x => lab L l.2 x = s l).card := by
      have := box_card h (succ_ne l.2) {s l} univ
      simpa [card_univ] using this
    obtain ⟨S, S1, S2⟩ := exists_subset_card_eq (show 3 ≤ (univ.filter fun x => lab L l.2 x = s l).card by omega)
    exact ⟨S, S2, fun x hx => (mem_filter.mp (S1 hx)).2⟩
  choose S cS hS using three
  let P := (M \ Q) ∪ (univ : Finset D).biUnion bad ∪ (univ : Finset D).biUnion S
  have cP : P.card + Q.card ≤ M.card + 18 * (1 + 3 * (n - M.card)) + 54 := by
    have e1 : ((univ : Finset D).biUnion bad).card ≤ 18 * (1 + 3 * (n - M.card)) :=
      card_biUnion_le.trans ((sum_le_sum fun l _ => cbad l).trans (by simp [D]))
    have e2 : ((univ : Finset D).biUnion S).card ≤ 54 :=
      card_biUnion_le.trans ((sum_le_sum fun l _ => (cS l).le).trans (by simp [D]))
    have e3 : (M \ Q).card + Q.card = M.card := card_sdiff_add_card_eq_card QM
    have e4 : P.card ≤ _ := (card_union_le _ _).trans (Nat.add_le_add_right (card_union_le _ _) _)
    omega
  refine ⟨P, ?_, fun x hx y hy same => ?_⟩
  · have e : ((n - M.card : ℕ) : ℝ) = n - M.card := Nat.cast_sub cM
    have cP' : (P.card : ℝ) + Q.card ≤ M.card + 18 * (1 + 3 * (n - M.card)) + 54 := by
      rw [← e]; exact_mod_cast cP
    have cQ' : (M.card : ℝ) ≤ 648 * Q.card := by exact_mod_cast cQ
    have cM' : (M.card : ℝ) ≤ n := by exact_mod_cast cM
    linarith
  by_contra xy
  have rel : ∀ p ∈ P, x ≠ p ∧ y ≠ p ∧ ((∃ d, lab L d x = lab L d p) ↔ ∃ d, lab L d y = lab L d p) := fun p hp => by
    have a := latin_dist h (same p hp)
    have b := latin_dist h (same p hp).symm
    exact ⟨fun q => xy (q.trans (a.1 q).symm), fun q => xy ((b.1 q).trans q.symm), a.2, b.2⟩
  obtain ⟨z, zK, hz⟩ := mem_cl.mp hx
  obtain ⟨j, rfl⟩ := hk z zK
  have : ∃ d, lab L d x = lab L d (k j) := by
    rcases hz with rfl | q
    · exact ⟨0, rfl⟩
    · exact (latin_adj.mp q).2
  obtain ⟨d, xl⟩ := this
  let l : D := (j, d)
  have xl : lab L l.2 x = s l := xl
  -- `y` is on the same line
  have yl : lab L l.2 y = s l := by
    by_contra c
    have : ∀ z ∈ S l, ∃ e, e ≠ l.2 ∧ lab L e y = lab L e z := fun z hz => by
      obtain ⟨e, he⟩ := (rel z (mem_union_right _ (mem_biUnion.mpr ⟨l, mem_univ _, hz⟩))).2.2.mp
        ⟨l.2, xl.trans (hS l z hz).symm⟩
      exact ⟨e, fun q => c (by rw [q] at he; exact he.trans (hS l z hz)), he⟩
    have sub : S l ⊆ nearOn L l.2 (s l) y := fun z hz => by
      obtain ⟨e, e1, e2⟩ := this z hz
      exact mem_near.mpr ⟨hS l z hz, e, e1, e2.symm⟩
    have := card_le_card sub
    have := near_card h l.2 (s l) y
    have := cS l
    omega
  have inN : ∀ {u p}, lab L l.2 u = s l → (u ∈ N l p ↔ ∃ e, e ≠ l.2 ∧ lab L e u = lab L e p) := fun {u p} hu => by
    show u ∈ nearOn L l.2 (s l) p ↔ _
    rw [mem_near]; exact ⟨fun a => a.2, fun a => ⟨hu, a⟩⟩
  have agree : ∀ p ∈ M, p ∉ Q → lab L l.2 p ≠ s l → (x ∈ N l p ↔ y ∈ N l p) := fun p hp pQ off => by
    have r := (rel p (mem_union_left _ (mem_union_left _ (mem_sdiff.mpr ⟨hp, pQ⟩)))).2.2
    have drop : ∀ {u}, lab L l.2 u = s l → ((∃ e, e ≠ l.2 ∧ lab L e u = lab L e p) ↔ ∃ e, lab L e u = lab L e p) :=
      fun {u} hu => ⟨fun ⟨e, _, b⟩ => ⟨e, b⟩, fun ⟨e, b⟩ =>
        ⟨e, fun q => off (by subst q; exact b.symm.trans hu), b⟩⟩
    rw [inN xl, inN yl, drop xl, drop yl]; exact r
  obtain ⟨e, f, ed, fd, ef, _⟩ := others l.2
  have pair : ∀ u, lab L l.2 u = s l → u ∉ P → ∃ p ∈ M, ∃ q ∈ M, p ≠ q ∧ lab L l.2 p ≠ s l ∧ lab L l.2 q ≠ s l ∧
      u ∈ N l p ∧ u ∈ N l q := fun u hu uP => by
    have good : ∀ e, e ≠ l.2 → ∃ p ∈ M, lab L l.2 p ≠ s l ∧ lab L e p = lab L e u := by
      by_contra c
      exact uP (mem_union_left _ (mem_union_right _ (mem_biUnion.mpr ⟨l, mem_univ _, mem_filter.mpr ⟨mem_univ _, hu, c⟩⟩)))
    obtain ⟨p, p1, p2, p3⟩ := good e ed
    obtain ⟨q, q1, q2, q3⟩ := good f fd
    refine ⟨p, p1, q, q1, fun c => p2 ?_, p2, q2, (inN hu).mpr ⟨e, ed, p3.symm⟩, (inN hu).mpr ⟨f, fd, q3.symm⟩⟩
    subst c
    rw [h.lab_inj ef p3 q3]; exact hu
  have near2 : ∀ l p q u, p ∈ M → q ∈ M → u ∈ N l p → u ∈ N l q → p ∈ Q → q ∈ Q → p = q := fun l p q u hp hq a b pQ qQ => by
    by_contra c
    exact far p pQ q qQ c (mem_biUnion.mpr ⟨l, mem_univ _, mem_biUnion.mpr
      ⟨p, (mlink l p p).mpr ⟨hp, u, a, a⟩, (mlink l p q).mpr ⟨hq, u, a, b⟩⟩⟩)
  have full : ∀ p, x ∈ N l p → y ∈ N l p → N l p = {x, y} := fun p a b =>
    (eq_of_subset_of_card_le (insert_subset a (singleton_subset_iff.mpr b))
      (by rw [card_pair xy]; exact near_card h l.2 (s l) p)).symm
  have xP : x ∉ P := fun a => (rel x a).1 rfl
  have yP : y ∉ P := fun a => (rel y a).2.1 rfl
  -- a probe `p` next to both, and one more cell `q` of `M` next to `x`
  have h1 : ∃ p ∈ M, ∃ q ∈ M, p ≠ q ∧ p ∉ Q ∧ x ∈ N l p ∧ y ∈ N l p ∧ x ∈ N l q ∧ lab L l.2 q ≠ s l := by
    obtain ⟨p, pM', q, qM', pq, p1, q1, xp, xq⟩ := pair x xl xP
    by_cases pQ : p ∈ Q
    · have qQ : q ∉ Q := fun a => pq (near2 l p q x pM' qM' xp xq pQ a)
      exact ⟨q, qM', p, pM', pq.symm, qQ, xq, (agree q qM' qQ q1).mp xq, xp, p1⟩
    · exact ⟨p, pM', q, qM', pq, pQ, xp, (agree p pM' pQ p1).mp xp, xq, q1⟩
  obtain ⟨p, pM', q, qM', pq, pQ, xp, yp, xq, q1⟩ := h1
  have yq : y ∉ N l q := fun a => pq (nM l p pM' q qM' ((full p xp yp).trans (full q xq a).symm))
  have qQ : q ∈ Q := by by_contra c; exact yq ((agree q qM' c q1).mp xq)
  have h2 : ∃ r ∈ M, r ≠ p ∧ y ∈ N l r ∧ lab L l.2 r ≠ s l := by
    obtain ⟨a, aM, b, bM, ab, a1, b1, ya, yb⟩ := pair y yl yP
    by_cases c : a = p
    · exact ⟨b, bM, fun q => ab (c.trans q.symm), yb, b1⟩
    · exact ⟨a, aM, c, ya, a1⟩
  obtain ⟨r, rM, rp, yr, r1⟩ := h2
  have xr : x ∉ N l r := fun a => rp (nM l r rM p pM' ((full r a yr).trans (full p xp yp).symm))
  have rQ : r ∈ Q := by by_contra c; exact xr ((agree r rM c r1).mpr yr)
  exact far q qQ r rQ (fun c => yq (c ▸ yr)) (mem_biUnion.mpr ⟨l, mem_univ _, mem_biUnion.mpr
    ⟨p, (mlink l q p).mpr ⟨pM', x, xq, xp⟩, (mlink l p r).mpr ⟨rM, y, yp, yr⟩⟩⟩)

/-- **Theorem 1.5 of the paper.** For every `β > 0`, every large Latin square with an empty box whose sides
are at least `β n` has localization number at most `(1 - β² / 1000) n`. -/
theorem empty_box (T : MatchingTheorem) {β : ℝ} (hb : 0 < β) :
    ∃ n0 : ℕ, ∀ (I : Type) [Fintype I] [DecidableEq I] (L : I → I → I), IsLatin L → n0 ≤ Fintype.card I →
      ∀ U : Fin 3 → Finset I, (∀ d, β * Fintype.card I ≤ (U d).card) → (∀ x, ¬ ∀ d, lab L d x ∈ U d) →
        ⌊(1 - β ^ 2 / 1000) * (Fintype.card I : ℝ)⌋₊ ∈ probeNumbers (latinGraph L) := by
  obtain ⟨n1, H1⟩ := cover T (show 0 < β / 31 by positivity) (show 0 < β ^ 2 / 10 ^ 5 by positivity)
  obtain ⟨n2, H2⟩ := last_round T
  obtain ⟨n3, h3⟩ := exists_nat_ge (2000 / β)
  refine ⟨max (max n1 n2) (max n3 1), fun I _ _ L h hn U cU hU => ?_⟩
  simp only [max_le_iff] at hn
  obtain ⟨⟨a1, a2⟩, a3, a4⟩ := hn
  set n := Fintype.card I with hnd
  have p4 : (1 : ℝ) ≤ n := by exact_mod_cast a4
  have b1 : β ≤ 1 := by
    have h1 := cU 0
    have h2 : ((U 0).card : ℝ) ≤ n := by exact_mod_cast card_le_univ _
    by_contra q; push Not at q; nlinarith
  have big : 2000 ≤ β * n := by
    have : 2000 / β ≤ (n : ℝ) := h3.trans (by exact_mod_cast a3)
    rw [div_le_iff₀ hb] at this; linarith
  have up := Nat.ceil_lt_add_one (show 0 ≤ β / 31 * n by positivity)
  have b2 : β ^ 2 ≤ 1 := by nlinarith
  have nn : (0 : ℝ) ≤ (1 - β ^ 2 / 1000) * n := mul_nonneg (by linarith) (by linarith)
  refine empty_box_win h (a := ⌈β / 31 * n⌉₊) U (fun d => ?_) hU (fun F hF => ?_) fun K cK => ?_
  · have h1 := cU d
    have : ((30 * ⌈β / 31 * n⌉₊ + 14 : ℕ) : ℝ) ≤ (U d).card := by push_cast; nlinarith
    exact_mod_cast this
  · obtain ⟨P, cP, hP⟩ := H1 I L h a1 F fun d => (Nat.le_ceil _).trans (by exact_mod_cast hF d)
    refine ⟨P, Nat.le_floor (cP.trans (mul_le_mul_of_nonneg_right ?_ (by linarith))), hP⟩
    nlinarith [sq_nonneg β]
  · obtain ⟨P, cP, hP⟩ := H2 I L h a2 K cK
    refine ⟨P, Nat.le_floor (cP.trans (mul_le_mul_of_nonneg_right ?_ (by linarith))), hP⟩
    linarith

end MetricDimension

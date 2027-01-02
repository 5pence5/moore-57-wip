import MetricDimension.LatinLower

/-! A Latin square with a large empty box. Two facts about matchings are hypotheses here: `H1` says that
a few lines can be left without a probe, and `H2` is the last round. From them the target is found within
three rounds. -/

open Finset

set_option linter.unusedSectionVars false

namespace MetricDimension

variable {I : Type*} [Fintype I] [DecidableEq I] {L : I → I → I}

lemma latin_dist (h : IsLatin L) {x y p : I × I}
    (e : (latinGraph L).dist x p = (latinGraph L).dist y p) :
    (x = p → y = p) ∧ ((∃ d, lab L d x = lab L d p) → ∃ d, lab L d y = lab L d p) := by
  have val : ∀ z, (z = p ∧ (latinGraph L).dist z p = 0) ∨
      (z ≠ p ∧ (∃ d, lab L d z = lab L d p) ∧ (latinGraph L).dist z p = 1) ∨
      (z ≠ p ∧ (¬ ∃ d, lab L d z = lab L d p) ∧ (latinGraph L).dist z p = 2) := fun z => by
    by_cases a : z = p
    · exact .inl ⟨a, by rw [a, SimpleGraph.dist_self]⟩
    · by_cases b : ∃ d, lab L d z = lab L d p
      · exact .inr (.inl ⟨a, b, SimpleGraph.dist_eq_one_iff_adj.mpr (latin_adj.mpr ⟨a, b⟩)⟩)
      · exact .inr (.inr ⟨a, b, dist_eq_two h.diamTwo a fun c => b (latin_adj.mp c).2⟩)
  constructor
  · intro a
    rcases val x with q | q | q <;> rcases val y with r | r | r <;>
      first | exact r.1 | exact absurd a q.1 | omega
  · intro a
    rcases val x with q | q | q
    · rcases val y with r | r | r
      · exact ⟨0, by rw [r.1]⟩
      · exact r.2.1
      · omega
    · rcases val y with r | r | r
      · exact ⟨0, by rw [r.1]⟩
      · exact r.2.1
      · omega
    · exact absurd a q.2.1

/-- The line with label `i` in direction `d` contains a probe. -/
def Seen (L : I → I → I) (P : Finset (I × I)) (d : Fin 3) (i : I) : Prop := ∃ p ∈ P, lab L d p = i

/-- After a round the places left are at most six cells, and cells with only one line that contains a
probe, all of these through one probe `p`. -/
lemma six (h : IsLatin L) (Y P : Finset (I × I)) (v : I × I) (hv : ∃ d, Seen L P d (lab L d v)) :
    ∃ K : Finset (I × I), K.card ≤ 6 ∧ ∃ p, ∀ x ∈ cls (latinGraph L) Y P v,
      x ∈ K ∨ ∃ d, lab L d x = lab L d p ∧ ∀ e, e ≠ d → ¬ Seen L P e (lab L e x) := by
  classical
  obtain ⟨d0, p, hp, hd0⟩ := hv
  have tr : ∀ x ∈ cls (latinGraph L) Y P v, ∀ q ∈ P,
      (x = q → v = q) ∧ (v = q → x = q) ∧
      ((∃ d, lab L d x = lab L d q) ↔ ∃ d, lab L d v = lab L d q) := fun x hx q hq => by
    have e := (mem_filter.mp hx).2 q hq
    exact ⟨(latin_dist h e).1, (latin_dist h e.symm).1, (latin_dist h e).2, (latin_dist h e.symm).2⟩
  by_cases hvP : v ∈ P
  · exact ⟨{v}, by simp, v, fun x hx => .inl (mem_singleton.mpr ((tr x hx v hvP).2.1 rfl))⟩
  let D := P.filter fun q => ∃ d, lab L d v = lab L d q
  let K : Fin 3 → Finset (I × I) := fun d =>
    if c : ∃ q ∈ D, lab L d q ≠ lab L d p then
      univ.filter fun x => lab L d x = lab L d p ∧ ∃ e, e ≠ d ∧ lab L e x = lab L e c.choose
    else ∅
  have cK : ∀ d, (K d).card ≤ 2 := fun d => by
    simp only [K]
    split_ifs with c
    · have c2 : ((univ : Finset (Fin 3)).erase d).card = 2 := by simp
      rw [← c2]
      let f : I × I → Fin 3 := fun x =>
        if q : ∃ e, e ≠ d ∧ lab L e x = lab L e c.choose then q.choose else d
      have hf : ∀ x, (∃ e, e ≠ d ∧ lab L e x = lab L e c.choose) →
          f x ≠ d ∧ lab L (f x) x = lab L (f x) c.choose := fun x q => by
        simp only [f, dif_pos q]; exact q.choose_spec
      refine Finset.card_le_card_of_injOn f
        (fun x hx => mem_erase.mpr ⟨(hf x (mem_filter.mp hx).2.2).1, mem_univ _⟩) fun x hx y hy e => ?_
      have hx := (mem_filter.mp hx).2
      have hy := (mem_filter.mp hy).2
      have a := hf x hx.2
      have b := hf y hy.2
      rw [← e] at b
      exact h.lab_inj a.1.symm (hx.1.trans hy.1.symm) (a.2.trans b.2.symm)
    · simp
  refine ⟨univ.biUnion K, ?_, p, fun x hx => ?_⟩
  · refine card_biUnion_le.trans ((Finset.sum_le_sum fun d _ => cK d).trans (by simp))
  have xP : ∀ q ∈ P, x ≠ q := fun q hq e => hvP (((tr x hx q hq).1 e) ▸ hq)
  obtain ⟨d, hd⟩ := (tr x hx p hp).2.2.mpr ⟨d0, hd0.symm⟩
  by_cases c : ∃ q ∈ D, lab L d q ≠ lab L d p
  · left
    refine mem_biUnion.mpr ⟨d, mem_univ _, ?_⟩
    simp only [K, dif_pos c]
    refine mem_filter.mpr ⟨mem_univ _, hd, ?_⟩
    obtain ⟨hq, hne⟩ := c.choose_spec
    obtain ⟨qP, q2⟩ := mem_filter.mp hq
    obtain ⟨e, he⟩ := (tr x hx _ qP).2.2.mpr q2
    exact ⟨e, fun ed => hne (by subst ed; exact he.symm.trans hd), he⟩
  · right
    push Not at c
    refine ⟨d, hd, fun e ed ⟨q, hq, hqe⟩ => ?_⟩
    have := c q (mem_filter.mpr ⟨hq, (tr x hx q hq).2.2.mp ⟨e, hqe.symm⟩⟩)
    exact xP q hq (h.lab_inj ed.symm (hd.trans this.symm) hqe.symm)

/-- Few labels of direction `f` occur on cells with labels in two given sets. -/
lemma avoid (h : IsLatin L) {d e : Fin 3} (de : d ≠ e) (f : Fin 3) (A B : Finset I) :
    ((univ.filter fun x => lab L d x ∈ A ∧ lab L e x ∈ B).image (lab L f)).card ≤ A.card * B.card := by
  refine card_image_le.trans ?_
  rw [← card_product]
  refine Finset.card_le_card_of_injOn (fun x => (lab L d x, lab L e x))
    (fun x hx => mem_product.mpr (mem_filter.mp hx).2) fun x _ y _ q => ?_
  exact h.lab_inj de (Prod.mk.inj q).1 (Prod.mk.inj q).2

/-- **An empty box helps.** If a Latin square has an empty box with sides at least `30 a + 14`, and the
two facts about matchings hold for `m` probes, then `m` probes in each round find the target. -/
theorem empty_box_win (h : IsLatin L) {m a : ℕ} (U : Fin 3 → Finset I)
    (cU : ∀ d, 30 * a + 14 ≤ (U d).card) (hU : ∀ x, ¬ ∀ d, lab L d x ∈ U d)
    (H1 : ∀ F : Fin 3 → Finset I, (∀ d, a ≤ (F d).card) →
      ∃ P : Finset (I × I), P.card ≤ m ∧ ∀ d i, i ∉ F d → Seen L P d i)
    (H2 : ∀ K : Finset (I × I), K.card ≤ 6 → ∃ P : Finset (I × I), P.card ≤ m ∧
      ∀ x ∈ cl (latinGraph L) K, ∀ y ∈ cl (latinGraph L) K,
        (∀ p ∈ P, (latinGraph L).dist x p = (latinGraph L).dist y p) → x = y) :
    m ∈ probeNumbers (latinGraph L) := by
  classical
  have last : ∀ (K A : Finset (I × I)), K.card ≤ 6 → A ⊆ K → Win (latinGraph L) m (cl (latinGraph L) A) := by
    intro K A cK hA
    obtain ⟨P, cP, hP⟩ := H2 K cK
    refine .probe _ P cP fun v hv hc => absurd hc (not_lt.mpr (Finset.card_le_one.mpr fun x hx y hy => ?_))
    obtain ⟨x1, x2⟩ := mem_filter.mp hx
    obtain ⟨y1, y2⟩ := mem_filter.mp hy
    exact hP x (cl_mono hA x1) y (cl_mono hA y1) fun p hp => (x2 p hp).trans (y2 p hp).symm
  -- split the box
  have sp : ∀ d, ∃ V ⊆ U d, V.card = 15 * a + 7 := fun d =>
    Finset.exists_subset_card_eq (by have := cU d; omega)
  choose V VU cV using sp
  have cW : ∀ d, 15 * a + 7 ≤ (U d \ V d).card := fun d => by
    rw [card_sdiff_of_subset (VU d), cV]; have := cU d; omega
  obtain ⟨P, cP, hP⟩ := H1 V fun d => by rw [cV]; omega
  refine .probe univ P cP fun v _ _ => ?_
  have sv : ∃ d, Seen L P d (lab L d v) := by
    by_contra q
    push Not at q
    exact hU v fun d => VU d (by by_contra r; exact q d (hP d _ r))
  obtain ⟨K, cK, p, hK⟩ := six h univ P v sv
  let E : Fin 3 → Finset I := fun d => (insert p K).image (lab L d)
  have cE : ∀ d, (E d).card ≤ 7 := fun d => card_image_le.trans ((card_insert_le _ _).trans (by omega))
  -- after the move the target is on one of these lines
  have moved : ∀ x ∈ cl (latinGraph L) (cls (latinGraph L) univ P v), ∃ d, lab L d x ∈ V d ∨ lab L d x ∈ E d := by
    intro x hx
    obtain ⟨b, hb, q⟩ := mem_cl.mp hx
    have inE : ∀ c ∈ insert p K, ∀ d, lab L d c ∈ E d := fun c hc d => mem_image_of_mem _ hc
    have on : ∀ d, lab L d b ∈ V d ∨ lab L d b ∈ E d := fun d => by
      rcases hK b hb with k | ⟨d', e1, e2⟩
      · exact .inr (inE b (mem_insert_of_mem k) d)
      · by_cases c : d = d'
        · subst c; right; rw [e1]; exact inE p (mem_insert_self _ _) d
        · left; by_contra r; exact e2 d c (hP d _ r)
    rcases q with rfl | q
    · exact ⟨0, on 0⟩
    · obtain ⟨_, d, hd⟩ := latin_adj.mp q
      exact ⟨d, by rw [hd]; exact on d⟩
  -- the lines left out in the second round
  let bad : Fin 3 → Fin 3 → Fin 3 → Finset I → Finset I → Finset I := fun d e f A B =>
    (univ.filter fun x => lab L d x ∈ A ∧ lab L e x ∈ B).image (lab L f)
  have inbad : ∀ d e f A B x, lab L d x ∈ A → lab L e x ∈ B → lab L f x ∈ bad d e f A B :=
    fun d e f A B x h1 h2 => mem_image_of_mem _ (mem_filter.mpr ⟨mem_univ _, h1, h2⟩)
  have pick : ∀ (d : Fin 3) (X : Finset I), X.card ≤ 14 * a →
      ∃ F ⊆ ((U d \ V d) \ E d) \ X, F.card = a := fun d X hX => by
    refine Finset.exists_subset_card_eq ?_
    have h1 := Finset.le_card_sdiff (E d) (U d \ V d)
    have h2 := Finset.le_card_sdiff X ((U d \ V d) \ E d)
    have := cW d; have := cE d
    omega
  obtain ⟨F1, s1, c1⟩ := pick 1 ∅ (by simp)
  have b2 : (bad 0 1 2 (E 0) F1).card ≤ 7 * a :=
    (avoid h (by decide) 2 (E 0) F1).trans (by rw [c1]; exact Nat.mul_le_mul_right _ (cE 0))
  obtain ⟨F2, s2, c2⟩ := pick 2 (bad 0 1 2 (E 0) F1) (by omega)
  have b0 : (bad 1 2 0 (E 1) F2).card ≤ 7 * a :=
    (avoid h (by decide) 0 (E 1) F2).trans (by rw [c2]; exact Nat.mul_le_mul_right _ (cE 1))
  have b0' : (bad 2 1 0 (E 2) F1).card ≤ 7 * a :=
    (avoid h (by decide) 0 (E 2) F1).trans (by rw [c1]; exact Nat.mul_le_mul_right _ (cE 2))
  obtain ⟨F0, s0, c0⟩ := pick 0 (bad 1 2 0 (E 1) F2 ∪ bad 2 1 0 (E 2) F1)
    ((card_union_le _ _).trans (by omega))
  let F : Fin 3 → Finset I := ![F0, F1, F2]
  have FU : ∀ d, ∀ i ∈ F d, i ∈ U d ∧ i ∉ V d ∧ i ∉ E d := by
    intro d i hi
    fin_cases d
    · have := s0 hi; simp only [mem_sdiff] at this; tauto
    · have := s1 hi; simp only [mem_sdiff] at this; tauto
    · have := s2 hi; simp only [mem_sdiff] at this; tauto
  have n2 : ∀ i ∈ F2, i ∉ bad 0 1 2 (E 0) F1 := fun i hi => (mem_sdiff.mp (s2 hi)).2
  have n0 : ∀ i ∈ F0, i ∉ bad 1 2 0 (E 1) F2 ∧ i ∉ bad 2 1 0 (E 2) F1 := fun i hi => by
    have := (mem_sdiff.mp (s0 hi)).2
    simpa only [mem_union, not_or] using this
  obtain ⟨Q, cQ, hQ⟩ := H1 F fun d => by
    fin_cases d
    · exact c0.ge
    · exact c1.ge
    · exact c2.ge
  -- two lines of the target contain probes
  have two : ∀ x ∈ cl (latinGraph L) (cls (latinGraph L) univ P v), ∃ d, lab L d x ∉ F d ∧
      ∃ e, e ≠ d ∧ lab L e x ∉ F e := by
    intro x hx
    obtain ⟨d, hd⟩ := moved x hx
    refine ⟨d, fun q => by have := FU d _ q; tauto, ?_⟩
    by_contra k
    push Not at k
    rcases hd with hd | hd
    · refine hU x fun e => ?_
      by_cases c : e = d
      · subst c; exact VU e hd
      · exact (FU e _ (k e c)).1
    · fin_cases d
      · exact n2 _ (k 2 (by decide)) (inbad 0 1 2 _ _ x hd (k 1 (by decide)))
      · exact (n0 _ (k 0 (by decide))).1 (inbad 1 2 0 _ _ x hd (k 2 (by decide)))
      · exact (n0 _ (k 0 (by decide))).2 (inbad 2 1 0 _ _ x hd (k 1 (by decide)))
  refine .probe _ Q cQ fun w hw _ => ?_
  obtain ⟨d, hd, _⟩ := two w hw
  obtain ⟨K', cK', p', hK'⟩ := six h (cl (latinGraph L) (cls (latinGraph L) univ P v)) Q w ⟨d, hQ d _ hd⟩
  refine last K' _ cK' fun x hx => (hK' x hx).resolve_right ?_
  rintro ⟨d', _, e2⟩
  obtain ⟨e, he, f, ef, hf⟩ := two x (mem_filter.mp hx).1
  by_cases c : e = d'
  · exact e2 f (c ▸ ef) (hQ f _ hf)
  · exact e2 e c (hQ e _ he)

end MetricDimension

import MetricDimension.SignStep
import MetricDimension.LastGroup

/-! **The strategy for two classes of lines**, from its rounds: what the answers of each round tell. -/

open Finset

set_option linter.unusedSectionVars false
set_option linter.deprecated false

namespace MetricDimension

variable {I : Type} [Fintype I] [DecidableEq I] {L : I → I → I} {κ : Fin 3 → I → Bool} {m : ℕ}

/-- What the strategy needs: three kinds of final positions, and the two rounds. -/
structure Ends (L : I → I → I) (κ : Fin 3 → I → Bool) (m : ℕ) (τ : ℝ) : Prop where
  sg : Signed L κ
  two : ∀ k k' : I × I, (∃ d, lab L d k = lab L d k') → Win (latinGraph L) m (cl (latinGraph L) {k, k'})
  mono : ∀ (K : Finset (I × I)) (p : Fin 3 → Bool), (∀ x ∈ K, ∀ e, κ e (lab L e x) = p e) → (∀ e, (K.image (lab L e)).card ≤ 3) →
    Win (latinGraph L) m (cl (latinGraph L) K)
  three : ∀ (K : Finset (I × I)) (k : I × I), K.card ≤ 3 → (∀ e, κ e (lab L e k) = false) →
    (∀ x ∈ K, ∀ e, κ e (lab L e x) = false → lab L e x = lab L e k) → Win (latinGraph L) m (cl (latinGraph L) K)
  fair : ∀ N : Fin 3 → Finset I, (∀ d, (N d).card ≤ 6) → ∃ (F : Fin 3 → I → Co) (P : Finset (I × I)) (H : Fin 3 → Finset I),
    P.card ≤ m ∧ (∀ d, N d ⊆ H d) ∧ Answers L F ty2 (fun _ c => c.1 = true ∨ c.2 = true) P H ∧ (∀ e i, (F e i).1 = κ e i) ∧
    ∀ d, Nice L κ τ d (univ.filter fun i => F (d + 1) i = (false, false)) (univ.filter fun i => F (d + 2) i = (false, false))
  known : ∀ (d : Fin 3) (i0 : I) (U U' : Finset I), κ d i0 = false → Nice L κ τ d U U' →
      ∃ (F : Fin 3 → I → Co) (P : Finset (I × I)) (H : Fin 3 → Finset I),
        P.card ≤ m ∧ i0 ∈ H d ∧ Answers L F (ty3 d) (hit3 d) P H ∧
        (∀ e i, (F e i).1 = κ e i) ∧ (∀ i, κ (d + 1) i = false → ((F (d + 1) i).2 = true ↔ i ∈ U)) ∧
        (∀ i, κ (d + 2) i = false → ((F (d + 2) i).2 = true ↔ i ∈ U')) ∧
        ∀ x, lab L d x = i0 → κ (d + 1) (lab L (d + 1) x) = true →
          (F (d + 1) (lab L (d + 1) x)).2 = true ∨ (F (d + 2) (lab L (d + 2) x)).2 = true

  start : ∃ (P : Finset (I × I)) (H : Fin 3 → Finset I), P.card ≤ m ∧
    Answers L κ (fun t => ∀ e, t e = false) (fun _ c => c = false) P H

variable {τ : ℝ}

/-- The last round for two cells on a common line. -/
def PairWins (L : I → I → I) (m : ℕ) : Prop :=
  ∀ k k' : I × I, (∃ d, lab L d k = lab L d k') → Win (latinGraph L) m (cl (latinGraph L) {k, k'})

lemma pair_of (h : IsLatin L) (E2 : PairWins L m) {K : Finset (I × I)} {e : Fin 3} {i : I} {q : I × I} (on : ∀ u ∈ K, lab L e u = i)
    (ad : ∀ u ∈ K, ∃ f, lab L f u = lab L f q) (off : lab L e q ≠ i) : Win (latinGraph L) m (cl (latinGraph L) K) := by
  obtain ⟨k, k1, k2⟩ := h.meet (three_one e).symm i (lab L (e + 1) q)
  obtain ⟨k', k1', k2'⟩ := h.meet (three_two e).symm i (lab L (e + 2) q)
  refine (E2 k k' ⟨e, k1.trans k1'.symm⟩).mono _ (cl_mono fun u hu => ?_)
  obtain ⟨f, hf⟩ := ad u hu
  rw [mem_insert, mem_singleton]
  rcases three_cov e f with rfl | rfl | rfl
  · exact absurd (hf.symm.trans (on u hu)) off
  · exact .inl (h.lab_inj (three_one e).symm ((on u hu).trans k1.symm) (hf.trans k2.symm))
  · exact .inr (h.lab_inj (three_two e).symm ((on u hu).trans k1'.symm) (hf.trans k2'.symm))

/-- Sets of cells that see the same probes. -/
lemma same_of {Y P : Finset (I × I)} {v u : I × I} (hu : u ∈ cls (latinGraph L) Y P v) : Same L P v u :=
  fun q hq => ((mem_cls.mp hu).2 q hq).symm

/-- A heavy line and one more answer. -/
lemma heavy_of (h : IsLatin L) (E2 : PairWins L m) {Y P : Finset (I × I)} {v : I × I} {d e : Fin 3} (ed : e ≠ d)
    (hv : 3 ≤ (P.filter fun x => lab L d x = lab L d v).card) (se : Seen L P e (lab L e v)) :
    Win (latinGraph L) m (cl (latinGraph L) (cls (latinGraph L) Y P v)) := by
  obtain ⟨q, hq, qe⟩ := se
  by_cases c : lab L d q = lab L d v
  · have : q = v := h.lab_inj ed qe c
    subst this
    refine (E2 q q ⟨0, rfl⟩).mono _ (cl_mono fun u hu => ?_)
    rw [(same_of hu).eq h (x := q) hq]; simp
  · exact pair_of h E2 (e := d) (i := lab L d v) (q := q) (fun u hu => (same_of hu).heavy h hv) (fun u hu => (same_of hu).sees h hq ⟨e, qe.symm⟩) c

lemma Ends.pair (E : Ends L κ m τ) {K : Finset (I × I)} {e : Fin 3} {i : I} {q : I × I} (on : ∀ u ∈ K, lab L e u = i)
    (ad : ∀ u ∈ K, ∃ f, lab L f u = lab L f q) (off : lab L e q ≠ i) : Win (latinGraph L) m (cl (latinGraph L) K) :=
  pair_of E.sg.lat E.two on ad off

lemma Ends.heavy (E : Ends L κ m τ) {Y P : Finset (I × I)} {v : I × I} {d e : Fin 3} (ed : e ≠ d)
    (hv : 3 ≤ (P.filter fun x => lab L d x = lab L d v).card) (se : Seen L P e (lab L e v)) :
    Win (latinGraph L) m (cl (latinGraph L) (cls (latinGraph L) Y P v)) := heavy_of E.sg.lat E.two ed hv se

/-- At most three lines in each direction. -/
lemma img3 (h : IsLatin L) {K T : Finset (I × I)} (cT : T.card ≤ 3) (ad : ∀ u ∈ K, ∀ q ∈ T, ∃ e, lab L e u = lab L e q)
    (li : ∀ u ∈ K, ∀ q ∈ T, ∀ q' ∈ T, ∀ e, lab L e u = lab L e q → lab L e u = lab L e q' → q = q') (d : Fin 3)
    (se : ∀ u ∈ K, ∀ e, e ≠ d → ∃ q ∈ T, lab L e u = lab L e q) (e : Fin 3) : (K.image (lab L e)).card ≤ 3 := by
  have gen : ∀ e, (∀ u ∈ K, ∃ q ∈ T, lab L e u = lab L e q) → (K.image (lab L e)).card ≤ 3 := fun e q => by
    refine (card_le_card (t := T.image (lab L e)) fun i hi => ?_).trans (card_image_le.trans cT)
    obtain ⟨u, hu, rfl⟩ := mem_image.mp hi
    obtain ⟨q, hq, e⟩ := q u hu
    exact mem_image.mpr ⟨q, hq, e.symm⟩
  by_cases ed : e = d
  swap
  · exact gen e fun u hu => se u hu e ed
  subst ed
  by_cases all : ∀ u ∈ K, ∃ q ∈ T, lab L e u = lab L e q
  · exact gen e all
  push Not at all
  obtain ⟨u, hu, un⟩ := all
  obtain ⟨q1, h1, e1⟩ := se u hu (e + 1) (three_one e)
  obtain ⟨q2, h2, e2⟩ := se u hu (e + 2) (three_two e)
  have T2 : ∀ q ∈ T, q = q1 ∨ q = q2 := fun q hq => by
    obtain ⟨f, hf⟩ := ad u hu q hq
    rcases three_cov e f with rfl | rfl | rfl
    · exact absurd hf (un q hq)
    · exact .inl (li u hu q hq q1 h1 _ hf e1)
    · exact .inr (li u hu q hq q2 h2 _ hf e2)
  have ne : q1 ≠ q2 := fun q => by
    subst q
    exact un q1 h1 (by rw [h.lab_inj (d := e + 1) (e := e + 2) (by clear * -; revert e; decide) e1 e2])
  obtain ⟨k, k1, k2⟩ := h.meet (d := e + 1) (e := e + 2) (by clear * -; revert e; decide) (lab L (e + 1) q1) (lab L (e + 2) q2)
  obtain ⟨k', k1', k2'⟩ := h.meet (d := e + 1) (e := e + 2) (by clear * -; revert e; decide) (lab L (e + 1) q2) (lab L (e + 2) q1)
  have sub : K ⊆ {k, k'} := fun w hw => by
    obtain ⟨p1, g1, f1⟩ := se w hw (e + 1) (three_one e)
    obtain ⟨p2, g2, f2⟩ := se w hw (e + 2) (three_two e)
    have pp : p1 ≠ p2 := fun q => by
      subst q
      have wp : w = p1 := h.lab_inj (d := e + 1) (e := e + 2) (by clear * -; revert e; decide) f1 f2
      subst wp
      have all : ∀ q ∈ T, q = w := fun q hq => by
        obtain ⟨f, hf⟩ := ad w hw q hq
        exact li w hw q hq w g1 f hf rfl
      exact ne ((all _ h1).trans (all _ h2).symm)
    rw [mem_insert, mem_singleton]
    rcases T2 p1 g1 with rfl | rfl <;> rcases T2 p2 g2 with rfl | rfl
    · exact absurd rfl pp
    · exact .inl (h.lab_inj (d := e + 1) (e := e + 2) (by clear * -; revert e; decide) (f1.trans k1.symm) (f2.trans k2.symm))
    · exact .inr (h.lab_inj (d := e + 1) (e := e + 2) (by clear * -; revert e; decide) (f1.trans k1'.symm) (f2.trans k2'.symm))
    · exact absurd rfl pp
  exact (card_image_le.trans (card_le_card sub)).trans (card_le_two.trans (by norm_num))

/-- What a class of positions without heavy lines sees: the probes in `T`, at most one on each line. -/
structure Lit {C : Type} (L : I → I → I) (F : Fin 3 → I → C) (ty : (Fin 3 → C) → Prop) (hit : Fin 3 → C → Prop)
    (K T : Finset (I × I)) : Prop where
  ad : ∀ u ∈ K, ∀ q ∈ T, ∃ e, lab L e u = lab L e q
  li : ∀ u ∈ K, ∀ q ∈ T, ∀ q' ∈ T, ∀ e, lab L e u = lab L e q → lab L e u = lab L e q' → q = q'
  po : ∀ q ∈ T, ty fun e => F e (lab L e q)
  hi : ∀ u ∈ K, ∀ e, hit e (F e (lab L e u)) → ∃ q ∈ T, lab L e u = lab L e q
  c3 : T.card ≤ 3

lemma lit {C : Type} (h : IsLatin L) {F : Fin 3 → I → C} {ty : (Fin 3 → C) → Prop} {hit : Fin 3 → C → Prop} {P : Finset (I × I)}
    {H : Fin 3 → Finset I} (R : Answers L F ty hit P H) {Y : Finset (I × I)} {v : I × I} (no : ∀ e, lab L e v ∉ H e) :
    ∃ T, Lit L F ty hit (cls (latinGraph L) Y P v) T ∧ (∀ u ∈ cls (latinGraph L) Y P v, ∀ e, lab L e u ∉ H e) ∧ T ⊆ P := by
  have noK : ∀ u ∈ cls (latinGraph L) Y P v, ∀ e, lab L e u ∉ H e := fun u hu e q => by
    have := (same_of hu).symm.heavy h (R.hv e _ q)
    exact no e (by rwa [this])
  let T := P.filter fun q => ∃ e, lab L e v = lab L e q
  have vT : ∀ u ∈ cls (latinGraph L) Y P v, ∀ q ∈ P, ∀ e, lab L e u = lab L e q → q ∈ T := fun u hu q hq e q' =>
    mem_filter.mpr ⟨hq, (same_of hu).symm.sees h hq ⟨e, q'⟩⟩
  refine ⟨T, ⟨fun u hu q hq => ?_, fun u hu q hq q' hq' e e1 e2 => ?_, fun q hq => ?_, fun u hu e hh => ?_, ?_⟩, noK, filter_subset _ _⟩
  · exact (same_of hu).sees h (mem_filter.mp hq).1 (mem_filter.mp hq).2
  · exact R.li e _ (noK u hu e) q (mem_filter.mp hq).1 q' (mem_filter.mp hq').1 e1.symm e2.symm
  · obtain ⟨hq, e, he⟩ := mem_filter.mp hq
    exact R.po e _ (no e) q hq he.symm
  · obtain ⟨q, hq, qe⟩ := R.hi e _ (noK u hu e) hh
    exact ⟨q, vT u hu q hq e qe.symm, qe.symm⟩
  · have : T ⊆ (univ : Finset (Fin 3)).biUnion fun e => P.filter fun q => lab L e q = lab L e v := fun q hq => by
      obtain ⟨hq, e, he⟩ := mem_filter.mp hq
      exact mem_biUnion.mpr ⟨e, mem_univ _, mem_filter.mpr ⟨hq, he.symm⟩⟩
    refine (card_le_card this).trans (card_biUnion_le.trans ((sum_le_card_nsmul _ _ 1 fun e _ => ?_).trans (by simp)))
    exact card_le_one.mpr fun x hx y hy => R.li e _ (no e) x (mem_filter.mp hx).1 y (mem_filter.mp hy).1 (mem_filter.mp hx).2 (mem_filter.mp hy).2

lemma seen_hit {C : Type} {F : Fin 3 → I → C} {ty : (Fin 3 → C) → Prop} {hit : Fin 3 → C → Prop} {P : Finset (I × I)}
    {H : Fin 3 → Finset I} (R : Answers L F ty hit P H) {e : Fin 3} {i : I} (q : i ∈ H e ∨ hit e (F e i)) : Seen L P e i := by
  by_cases c : i ∈ H e
  · obtain ⟨x, hx⟩ := card_pos.mp (lt_of_lt_of_le (by norm_num) (R.hv e i c))
    exact ⟨x, (mem_filter.mp hx).1, (mem_filter.mp hx).2⟩
  · exact R.hi e i c (q.resolve_left c)

/-- All lines of the cells in `K` are heavy, and on each of them every cell has one more line that is hit. Then the round wins. -/
lemma finish {C : Type} (h : IsLatin L) (E2 : PairWins L m) {F : Fin 3 → I → C} {ty : (Fin 3 → C) → Prop} {hit : Fin 3 → C → Prop} {P : Finset (I × I)}
    {H : Fin 3 → Finset I} (R : Answers L F ty hit P H) (cP : P.card ≤ m) {K : Finset (I × I)} (KH : ∀ q ∈ K, ∀ d, lab L d q ∈ H d)
    (ok : ∀ q ∈ K, ∀ d x, lab L d x = lab L d q → ∃ e, e ≠ d ∧ (lab L e x ∈ H e ∨ hit e (F e (lab L e x)))) :
    Win (latinGraph L) m (cl (latinGraph L) K) := by
  refine .probe _ P cP fun v hv _ => ?_
  have : ∃ a ∈ K, ∃ e, lab L e v = lab L e a := by
    obtain ⟨a, ha, q⟩ := mem_cl.mp hv
    rcases q with rfl | q
    · exact ⟨v, ha, 0, rfl⟩
    · exact ⟨a, ha, (latin_adj.mp q).2⟩
  obtain ⟨a, ha, d, hd⟩ := this
  obtain ⟨e, ed, s⟩ := ok a ha d v hd
  exact heavy_of h E2 ed (R.hv d _ (by rw [hd]; exact KH a ha d)) (seen_hit R s)

/-- **The target was on a known line.** -/
theorem Ends.line (E : Ends L κ m τ) (d : Fin 3) (i0 : I) (U U' : Finset I) (k0 : κ d i0 = false) (N : Nice L κ τ d U U')
    (A : Finset (I × I)) (hA : ∀ x ∈ A, lab L d x = i0 ∧ lab L (d + 1) x ∈ U ∧ lab L (d + 2) x ∈ U') :
    Win (latinGraph L) m (cl (latinGraph L) A) := by
  have h := E.sg.lat
  obtain ⟨F, P, H, cP, iH, R, Fk, fU, fU', pa⟩ := E.known d i0 U U' k0 N
  refine .probe _ P cP fun v hv _ => ?_
  -- colours of the lines of a possible position
  have col : ∀ u ∈ cl (latinGraph L) A, (lab L d u = i0 ∧ (F d (lab L d u)).1 = false ∧ ((F (d + 1) (lab L (d + 1) u)).1 = true →
      (F (d + 1) (lab L (d + 1) u)).2 = true ∨ (F (d + 2) (lab L (d + 2) u)).2 = true)) ∨ F (d + 1) (lab L (d + 1) u) = (false, true) ∨
      F (d + 2) (lab L (d + 2) u) = (false, true) := fun u hu => by
    obtain ⟨a, ha, q⟩ := mem_cl.mp hu
    obtain ⟨a1, a2, a3⟩ := hA a ha
    have : ∃ e, lab L e u = lab L e a := by
      rcases q with rfl | q
      · exact ⟨0, rfl⟩
      · exact (latin_adj.mp q).2
    obtain ⟨e, he⟩ := this
    rcases three_cov d e with rfl | rfl | rfl
    · refine .inl ⟨he.trans a1, by rw [he, a1, Fk, k0], fun q => pa u (he.trans a1) (by rw [← Fk]; exact q)⟩
    · refine .inr (.inl (Prod.ext ?_ ?_))
      · rw [Fk, he]; exact N.c1 _ a2
      · rw [he]; exact (fU _ (N.c1 _ a2)).mpr a2
    · refine .inr (.inr (Prod.ext ?_ ?_))
      · rw [Fk, he]; exact N.c2 _ a3
      · rw [he]; exact (fU' _ (N.c2 _ a3)).mpr a3
  have par : ∀ u : I × I, (F d (lab L d u)).1 = ((F (d + 1) (lab L (d + 1) u)).1 ^^ (F (d + 2) (lab L (d + 2) u)).1) := fun u => by
    rw [Fk, Fk, Fk]; exact E.sg.par d u
  have two : ∀ u ∈ cl (latinGraph L) A, ∃ e f, e ≠ f ∧ (lab L e u ∈ H e ∨ hit3 d e (F e (lab L e u))) ∧
      (lab L f u ∈ H f ∨ hit3 d f (F f (lab L f u))) := fun u hu => by
    have p := par u
    have h1 : ∀ c, hit3 d (d + 1) c ↔ c.1 = false ∨ c.2 = true := fun c => by unfold hit3; rw [if_neg (three_one d)]
    have h2 : ∀ c, hit3 d (d + 2) c ↔ c.1 = false ∨ c.2 = true := fun c => by unfold hit3; rw [if_neg (three_two d)]
    have h0 : ∀ c, hit3 d d c ↔ c.1 = true ∨ c.2 = true := fun c => by unfold hit3; rw [if_pos rfl]
    have d12 : d + 1 ≠ d + 2 := by clear * -; revert d; decide
    rcases col u hu with ⟨q1, q2, q3⟩ | q | q
    · by_cases c : hit3 d (d + 1) (F (d + 1) (lab L (d + 1) u))
      · exact ⟨d, d + 1, (three_one d).symm, .inl (q1 ▸ iH), .inr c⟩
      · refine ⟨d, d + 2, (three_two d).symm, .inl (q1 ▸ iH), .inr ((h2 _).mpr (.inr ?_))⟩
        rw [h1] at c; push Not at c
        exact (q3 (by simpa using c.1)).resolve_left c.2
    · by_cases c : hit3 d d (F d (lab L d u))
      · exact ⟨d + 1, d, three_one d, .inr ((h1 _).mpr (.inl (by rw [q]))), .inr c⟩
      · refine ⟨d + 1, d + 2, d12, .inr ((h1 _).mpr (.inl (by rw [q]))), .inr ((h2 _).mpr (.inl ?_))⟩
        rw [h0] at c; push Not at c
        rw [q] at p
        simpa using p.symm.trans (by simpa using c.1)
    · by_cases c : hit3 d d (F d (lab L d u))
      · exact ⟨d + 2, d, three_two d, .inr ((h2 _).mpr (.inl (by rw [q]))), .inr c⟩
      · refine ⟨d + 2, d + 1, d12.symm, .inr ((h2 _).mpr (.inl (by rw [q]))), .inr ((h1 _).mpr (.inl ?_))⟩
        rw [h0] at c; push Not at c
        rw [q] at p
        simpa using p.symm.trans (by simpa using c.1)
  by_cases hh : ∃ e, lab L e v ∈ H e
  · obtain ⟨e, he⟩ := hh
    obtain ⟨f, g, fg, s1, s2⟩ := two v hv
    by_cases c : f = e
    · exact E.heavy (e := g) (fun q => fg (c.trans q.symm)) (R.hv e _ he) (seen_hit R s2)
    · exact E.heavy c (R.hv e _ he) (seen_hit R s1)
  push Not at hh
  obtain ⟨T, T1, noK, -⟩ := lit h R (Y := cl (latinGraph L) A) hh
  set K := cls (latinGraph L) (cl (latinGraph L) A) P v with hK
  have KA : ∀ u ∈ K, u ∈ cl (latinGraph L) A := fun u hu => (mem_cls.mp hu).1
  have vK : v ∈ K := mem_cls.mpr ⟨hv, fun _ _ => rfl⟩
  have col : ∀ u ∈ K, F (d + 1) (lab L (d + 1) u) = (false, true) ∨ F (d + 2) (lab L (d + 2) u) = (false, true) := fun u hu =>
    (col u (KA u hu)).resolve_left fun q => noK u hu d (q.1 ▸ iH)
  have two : ∀ u ∈ K, ∃ e f, e ≠ f ∧ (∃ q ∈ T, lab L e u = lab L e q) ∧ ∃ q ∈ T, lab L f u = lab L f q := fun u hu => by
    obtain ⟨e, f, ef, s1, s2⟩ := two u (KA u hu)
    exact ⟨e, f, ef, T1.hi u hu e (s1.resolve_left (noK u hu e)), T1.hi u hu f (s2.resolve_left (noK u hu f))⟩
  have par : ∀ u : I × I, ∀ a b c : Bool, (F d (lab L d u)).1 = a → (F (d + 1) (lab L (d + 1) u)).1 = b →
      (F (d + 2) (lab L (d + 2) u)).1 = c → a = (b ^^ c) := fun u a b c ha hb hc => by rw [← ha, ← hb, ← hc]; exact par u
  have h1 : ∀ c : Co, c.1 = false → hit3 d (d + 1) c := fun c hc => by unfold hit3; rw [if_neg (three_one d)]; exact .inl hc
  have h2 : ∀ c : Co, c.1 = false → hit3 d (d + 2) c := fun c hc => by unfold hit3; rw [if_neg (three_two d)]; exact .inl hc
  have h0 : ∀ c : Co, c.1 = true → hit3 d d c := fun c hc => by unfold hit3; rw [if_pos rfl]; exact .inl hc
  have d12 : d + 1 ≠ d + 2 := by clear * -; revert d; decide
  have cg : ∀ {u q : I × I} {e : Fin 3}, lab L e u = lab L e q → F e (lab L e u) = F e (lab L e q) := fun q => by rw [q]
  have po := T1.po
  by_cases oo : ∃ q0 ∈ T, F d (lab L d q0) = (false, true)
  · obtain ⟨q0, t0, o0⟩ := oo
    obtain ⟨o1, o2⟩ : F (d + 1) (lab L (d + 1) q0) = (false, false) ∧ F (d + 2) (lab L (d + 2) q0) = (false, false) := by
      rcases po q0 t0 with q | q | q
      · exact absurd (o0.symm.trans q.1) (by decide)
      · exact absurd (o0.symm.trans q.1) (by decide)
      · exact q.2
    have c0 : ∀ u ∈ K, (F d (lab L d u)).1 = false := fun u hu => by
      obtain ⟨e, he⟩ := T1.ad u hu q0 t0
      rcases three_cov d e with rfl | rfl | rfl
      · rw [he, o0]
      · have x1 := (cg he).trans o1
        have x2 := (col u hu).resolve_left fun q => absurd (x1.symm.trans q) (by decide)
        exact par u _ _ _ rfl (by rw [x1]) (by rw [x2])
      · have x1 := (cg he).trans o2
        have x2 := (col u hu).resolve_right fun q => absurd (x1.symm.trans q) (by decide)
        exact par u _ _ _ rfl (by rw [x2]) (by rw [x1])
    rcases col v vK with q | q
    · obtain ⟨qa, ta, ha⟩ := T1.hi v vK (d + 1) (h1 _ (by rw [q]))
      have a1 := (cg ha).symm.trans q
      obtain ⟨a0, a2⟩ : F d (lab L d qa) = (true, true) ∧ F (d + 2) (lab L (d + 2) qa) = (true, true) := by
        rcases po qa ta with q | q | q
        · exact ⟨q.1, q.2.2⟩
        · exact absurd (a1.symm.trans q.2.1) (by decide)
        · exact absurd (a1.symm.trans q.2.1) (by decide)
      refine E.pair (e := d + 1) (i := lab L (d + 1) qa) (q := q0) (fun u hu => ?_) (fun u hu => T1.ad u hu q0 t0) fun q => absurd ((o1.symm.trans (cg q)).trans a1) (by decide)
      obtain ⟨e, he⟩ := T1.ad u hu qa ta
      rcases three_cov d e with rfl | rfl | rfl
      · have := c0 u hu; rw [cg he, a0] at this; exact absurd this (by decide)
      · exact he
      · have x1 := (cg he).trans a2
        have x2 := (col u hu).resolve_right fun q => absurd (x1.symm.trans q) (by decide)
        exact absurd (par u _ _ _ (c0 u hu) (by rw [x2]) (by rw [x1])) (by decide)
    · obtain ⟨qb, tb, hb⟩ := T1.hi v vK (d + 2) (h2 _ (by rw [q]))
      have b2 := (cg hb).symm.trans q
      obtain ⟨b0, b1⟩ : F d (lab L d qb) = (true, false) ∧ F (d + 1) (lab L (d + 1) qb) = (true, true) := by
        rcases po qb tb with q | q | q
        · exact absurd (b2.symm.trans q.2.2) (by decide)
        · exact ⟨q.1, q.2.1⟩
        · exact absurd (b2.symm.trans q.2.2) (by decide)
      refine E.pair (e := d + 2) (i := lab L (d + 2) qb) (q := q0) (fun u hu => ?_) (fun u hu => T1.ad u hu q0 t0) fun q => absurd ((o2.symm.trans (cg q)).trans b2) (by decide)
      obtain ⟨e, he⟩ := T1.ad u hu qb tb
      rcases three_cov d e with rfl | rfl | rfl
      · have := c0 u hu; rw [cg he, b0] at this; exact absurd this (by decide)
      · have x1 := (cg he).trans b1
        have x2 := (col u hu).resolve_left fun q => absurd (x1.symm.trans q) (by decide)
        exact absurd (par u _ _ _ (c0 u hu) (by rw [x1]) (by rw [x2])) (by decide)
      · exact he
  -- only the types `a` and `b`
  let tA : I × I → Prop := fun q => F d (lab L d q) = (true, true) ∧ F (d + 1) (lab L (d + 1) q) = (false, true) ∧ F (d + 2) (lab L (d + 2) q) = (true, true)
  let tB : I × I → Prop := fun q => F d (lab L d q) = (true, false) ∧ F (d + 1) (lab L (d + 1) q) = (true, true) ∧ F (d + 2) (lab L (d + 2) q) = (false, true)
  have po : ∀ q ∈ T, tA q ∨ tB q := fun q hq => by
    rcases po q hq with r | r | r
    · exact .inl r
    · exact .inr r
    · exact absurd ⟨q, hq, r.1⟩ oo
  by_cases aa : ∃ qa ∈ T, tA qa
  swap
  · have po : ∀ q ∈ T, tB q := fun q hq => (po q hq).resolve_left fun r => aa ⟨q, hq, r⟩
    have c2 : ∀ u ∈ K, F (d + 2) (lab L (d + 2) u) = (false, true) := fun u hu => (col u hu).resolve_left fun q => by
      obtain ⟨r, hr, e⟩ := T1.hi u hu (d + 1) (h1 _ (by rw [q]))
      exact absurd ((q.symm.trans (cg e)).trans (po r hr).2.1) (by decide)
    have c0 : ∀ u ∈ K, (F d (lab L d u)).1 = true ∧ (F (d + 1) (lab L (d + 1) u)).1 = true := fun u hu => by
      have : (∃ q ∈ T, lab L d u = lab L d q) ∨ ∃ q ∈ T, lab L (d + 1) u = lab L (d + 1) q := by
        obtain ⟨e, f, ef, s1, s2⟩ := two u hu
        rcases three_cov d e with rfl | rfl | rfl
        · exact .inl s1
        · exact .inr s1
        · rcases three_cov d f with rfl | rfl | rfl
          · exact .inl s2
          · exact .inr s2
          · exact absurd rfl ef
      rcases this with ⟨q, hq, e⟩ | ⟨q, hq, e⟩
      · have x : (F d (lab L d u)).1 = true := by rw [e, (po q hq).1]
        have := par u _ _ _ x rfl (by rw [c2 u hu])
        exact ⟨x, by simpa using this.symm⟩
      · have x : (F (d + 1) (lab L (d + 1) u)).1 = true := by rw [e, (po q hq).2.1]
        exact ⟨par u _ true false rfl x (by rw [c2 u hu]), x⟩
    refine E.mono K (fun e => if e = d + 2 then false else true) (fun x hx e => ?_) (img3 h T1.c3 T1.ad T1.li (d + 1) fun u hu e ed => ?_)
    · rw [← Fk]
      rcases three_cov d e with rfl | rfl | rfl
      · rw [if_neg (three_two e).symm]; exact (c0 x hx).1
      · rw [if_neg d12]; exact (c0 x hx).2
      · rw [if_pos rfl, c2 x hx]
    · rcases three_cov d e with rfl | rfl | rfl
      · exact T1.hi u hu _ (h0 _ (c0 u hu).1)
      · exact absurd rfl ed
      · exact T1.hi u hu _ (h2 _ (by rw [c2 u hu]))
  by_cases bb : ∃ qb ∈ T, tB qb
  swap
  · have po : ∀ q ∈ T, tA q := fun q hq => (po q hq).resolve_right fun r => bb ⟨q, hq, r⟩
    have c1 : ∀ u ∈ K, F (d + 1) (lab L (d + 1) u) = (false, true) := fun u hu => (col u hu).resolve_right fun q => by
      obtain ⟨r, hr, e⟩ := T1.hi u hu (d + 2) (h2 _ (by rw [q]))
      exact absurd ((q.symm.trans (cg e)).trans (po r hr).2.2) (by decide)
    have c0 : ∀ u ∈ K, (F d (lab L d u)).1 = true ∧ (F (d + 2) (lab L (d + 2) u)).1 = true := fun u hu => by
      have : (∃ q ∈ T, lab L d u = lab L d q) ∨ ∃ q ∈ T, lab L (d + 2) u = lab L (d + 2) q := by
        obtain ⟨e, f, ef, s1, s2⟩ := two u hu
        rcases three_cov d e with rfl | rfl | rfl
        · exact .inl s1
        · rcases three_cov d f with rfl | rfl | rfl
          · exact .inl s2
          · exact absurd rfl ef
          · exact .inr s2
        · exact .inr s1
      rcases this with ⟨q, hq, e⟩ | ⟨q, hq, e⟩
      · have x : (F d (lab L d u)).1 = true := by rw [e, (po q hq).1]
        have := par u _ _ _ x (by rw [c1 u hu]) rfl
        exact ⟨x, by simpa using this.symm⟩
      · have x : (F (d + 2) (lab L (d + 2) u)).1 = true := by rw [e, (po q hq).2.2]
        exact ⟨par u _ false true rfl (by rw [c1 u hu]) x, x⟩
    refine E.mono K (fun e => if e = d + 1 then false else true) (fun x hx e => ?_) (img3 h T1.c3 T1.ad T1.li (d + 2) fun u hu e ed => ?_)
    · rw [← Fk]
      rcases three_cov d e with rfl | rfl | rfl
      · rw [if_neg (three_one e).symm]; exact (c0 x hx).1
      · rw [if_pos rfl, c1 x hx]
      · rw [if_neg d12.symm]; exact (c0 x hx).2
    · rcases three_cov d e with rfl | rfl | rfl
      · exact T1.hi u hu _ (h0 _ (c0 u hu).1)
      · exact T1.hi u hu _ (h1 _ (by rw [c1 u hu]))
      · exact absurd rfl ed
  obtain ⟨qa, ta, a0, a1, a2⟩ := aa
  obtain ⟨qb, tb, b0, b1, b2⟩ := bb
  have b_d1 : ∀ u ∈ K, lab L (d + 1) u = lab L (d + 1) qb → F (d + 2) (lab L (d + 2) u) = (false, true) := fun u hu q =>
    (col u hu).resolve_left fun r => absurd ((r.symm.trans (cg q)).trans b1) (by decide)
  have a_d2 : ∀ u ∈ K, lab L (d + 2) u = lab L (d + 2) qa → F (d + 1) (lab L (d + 1) u) = (false, true) := fun u hu q =>
    (col u hu).resolve_right fun r => absurd ((r.symm.trans (cg q)).trans a2) (by decide)
  by_cases s1 : ∃ qa' ∈ T, tA qa' ∧ qa' ≠ qa
  · obtain ⟨qa', ta', ⟨a0', a1', a2'⟩, ne⟩ := s1
    refine E.pair (e := d) (i := lab L d qb) (q := qa) (fun u hu => ?_) (fun u hu => T1.ad u hu qa ta) fun q => absurd ((a0.symm.trans (cg q)).trans b0) (by decide)
    obtain ⟨f, hf⟩ := T1.ad u hu qb tb
    obtain ⟨e, he⟩ := T1.ad u hu qa ta
    obtain ⟨e', he'⟩ := T1.ad u hu qa' ta'
    have ee : e ≠ e' := fun q => ne (T1.li u hu qa' ta' qa ta e' he' (q ▸ he))
    rcases three_cov d f with rfl | rfl | rfl
    · exact hf
    · exfalso
      have x2 := b_d1 u hu hf
      have k : ∀ q e, tA q → lab L e u = lab L e q → e = d := fun q e tq r => by
        rcases three_cov d e with rfl | rfl | rfl
        · rfl
        · exact absurd (((cg hf).trans b1).symm.trans ((cg r).trans tq.2.1)) (by decide)
        · exact absurd (x2.symm.trans ((cg r).trans tq.2.2)) (by decide)
      exact ee ((k qa e ⟨a0, a1, a2⟩ he).trans (k qa' e' ⟨a0', a1', a2'⟩ he').symm)
    · exfalso
      have x2 := (cg hf).trans b2
      have k : ∀ q e, tA q → lab L e u = lab L e q → (e = d ∧ F d (lab L d u) = (true, true)) ∨ (e = d + 1 ∧ F (d + 1) (lab L (d + 1) u) = (false, true)) := fun q e tq r => by
        rcases three_cov d e with rfl | rfl | rfl
        · exact .inl ⟨rfl, (cg r).trans tq.1⟩
        · exact .inr ⟨rfl, (cg r).trans tq.2.1⟩
        · exact absurd (x2.symm.trans ((cg r).trans tq.2.2)) (by decide)
      rcases k qa e ⟨a0, a1, a2⟩ he with ⟨r, y⟩ | ⟨r, y⟩ <;> rcases k qa' e' ⟨a0', a1', a2'⟩ he' with ⟨r', y'⟩ | ⟨r', y'⟩
      · exact ee (r.trans r'.symm)
      · exact absurd (par u _ _ _ (by rw [y]) (by rw [y']) (by rw [x2])) (by decide)
      · exact absurd (par u _ _ _ (by rw [y']) (by rw [y]) (by rw [x2])) (by decide)
      · exact ee (r.trans r'.symm)
  by_cases s2 : ∃ qb' ∈ T, tB qb' ∧ qb' ≠ qb
  · obtain ⟨qb', tb', ⟨b0', b1', b2'⟩, ne⟩ := s2
    refine E.pair (e := d) (i := lab L d qa) (q := qb) (fun u hu => ?_) (fun u hu => T1.ad u hu qb tb) fun q => absurd ((b0.symm.trans (cg q)).trans a0) (by decide)
    obtain ⟨f, hf⟩ := T1.ad u hu qa ta
    obtain ⟨e, he⟩ := T1.ad u hu qb tb
    obtain ⟨e', he'⟩ := T1.ad u hu qb' tb'
    have ee : e ≠ e' := fun q => ne (T1.li u hu qb' tb' qb tb e' he' (q ▸ he))
    rcases three_cov d f with rfl | rfl | rfl
    · exact hf
    · exfalso
      have x2 := (cg hf).trans a1
      have k : ∀ q e, tB q → lab L e u = lab L e q → (e = d ∧ F d (lab L d u) = (true, false)) ∨ (e = d + 2 ∧ F (d + 2) (lab L (d + 2) u) = (false, true)) := fun q e tq r => by
        rcases three_cov d e with rfl | rfl | rfl
        · exact .inl ⟨rfl, (cg r).trans tq.1⟩
        · exact absurd (x2.symm.trans ((cg r).trans tq.2.1)) (by decide)
        · exact .inr ⟨rfl, (cg r).trans tq.2.2⟩
      rcases k qb e ⟨b0, b1, b2⟩ he with ⟨r, y⟩ | ⟨r, y⟩ <;> rcases k qb' e' ⟨b0', b1', b2'⟩ he' with ⟨r', y'⟩ | ⟨r', y'⟩
      · exact ee (r.trans r'.symm)
      · exact absurd (par u _ _ _ (by rw [y]) (by rw [x2]) (by rw [y'])) (by decide)
      · exact absurd (par u _ _ _ (by rw [y']) (by rw [x2]) (by rw [y])) (by decide)
      · exact ee (r.trans r'.symm)
    · exfalso
      have x2 := a_d2 u hu hf
      have k : ∀ q e, tB q → lab L e u = lab L e q → e = d := fun q e tq r => by
        rcases three_cov d e with rfl | rfl | rfl
        · rfl
        · exact absurd (x2.symm.trans ((cg r).trans tq.2.1)) (by decide)
        · exact absurd (((cg hf).trans a2).symm.trans ((cg r).trans tq.2.2)) (by decide)
      exact ee ((k qb e ⟨b0, b1, b2⟩ he).trans (k qb' e' ⟨b0', b1', b2'⟩ he').symm)
  -- exactly two probes
  have T2 : ∀ q ∈ T, q = qa ∨ q = qb := fun q hq => by
    rcases po q hq with r | r
    · exact .inl (by by_contra c; exact s1 ⟨q, hq, r, c⟩)
    · exact .inr (by by_contra c; exact s2 ⟨q, hq, r, c⟩)
  have uab : ∀ u ∈ K, u ≠ qa ∧ u ≠ qb := fun u hu => by
    constructor
    · rintro rfl
      obtain ⟨e, he⟩ := T1.ad u hu qb tb
      rcases three_cov d e with rfl | rfl | rfl
      · exact absurd (a0.symm.trans ((cg he).trans b0)) (by decide)
      · exact absurd (a1.symm.trans ((cg he).trans b1)) (by decide)
      · exact absurd (a2.symm.trans ((cg he).trans b2)) (by decide)
    · rintro rfl
      obtain ⟨e, he⟩ := T1.ad u hu qa ta
      rcases three_cov d e with rfl | rfl | rfl
      · exact absurd (b0.symm.trans ((cg he).trans a0)) (by decide)
      · exact absurd (b1.symm.trans ((cg he).trans a1)) (by decide)
      · exact absurd (b2.symm.trans ((cg he).trans a2)) (by decide)
  have one : ∀ u ∈ K, (lab L (d + 1) u = lab L (d + 1) qa ∧ lab L d u = lab L d qb) ∨
      (lab L (d + 1) u = lab L (d + 1) qa ∧ lab L (d + 2) u = lab L (d + 2) qb) ∨
      (lab L d u = lab L d qa ∧ lab L (d + 2) u = lab L (d + 2) qb) := fun u hu => by
    obtain ⟨e, he⟩ := T1.ad u hu qa ta
    obtain ⟨f, hf⟩ := T1.ad u hu qb tb
    have two2 : ∀ q, ∀ e e', e ≠ e' → lab L e u = lab L e q → lab L e' u = lab L e' q → u = q := fun q e e' ee => h.lab_inj ee
    rcases three_cov d e with rfl | rfl | rfl
    · rcases three_cov e f with rfl | rfl | rfl
      · exact absurd (((cg he).trans a0).symm.trans ((cg hf).trans b0)) (by decide)
      · have x2 := b_d1 u hu hf
        obtain ⟨q, hq, r⟩ := T1.hi u hu (e + 2) (h2 _ (by rw [x2]))
        rcases T2 q hq with rfl | rfl
        · exact absurd (two2 _ _ _ (three_two e).symm he r) (uab u hu).1
        · exact absurd (two2 _ _ _ d12 hf r) (uab u hu).2
      · exact .inr (.inr ⟨he, hf⟩)
    · rcases three_cov d f with rfl | rfl | rfl
      · exact .inl ⟨he, hf⟩
      · exact absurd (((cg he).trans a1).symm.trans ((cg hf).trans b1)) (by decide)
      · exact .inr (.inl ⟨he, hf⟩)
    · have x2 := a_d2 u hu he
      obtain ⟨q, hq, r⟩ := T1.hi u hu (d + 1) (h1 _ (by rw [x2]))
      rcases T2 q hq with rfl | rfl
      · exact absurd (two2 _ _ _ d12 r he) (uab u hu).1
      · exact absurd (x2.symm.trans ((cg r).trans b1)) (by decide)
  obtain ⟨k1, k11, k12⟩ := h.meet (three_one d) (lab L (d + 1) qa) (lab L d qb)
  obtain ⟨k2, k21, k22⟩ := h.meet d12 (lab L (d + 1) qa) (lab L (d + 2) qb)
  obtain ⟨k3, k31, k32⟩ := h.meet (three_two d).symm (lab L d qa) (lab L (d + 2) qb)
  refine E.three K k2 ((card_le_card (t := {k1, k2, k3}) fun u hu => ?_).trans card_le_three) (fun e => ?_) fun u hu e ke => ?_
  · simp only [mem_insert, mem_singleton]
    rcases one u hu with ⟨r, r'⟩ | ⟨r, r'⟩ | ⟨r, r'⟩
    · exact .inl (h.lab_inj (three_one d) (r.trans k11.symm) (r'.trans k12.symm))
    · exact .inr (.inl (h.lab_inj d12 (r.trans k21.symm) (r'.trans k22.symm)))
    · exact .inr (.inr (h.lab_inj (three_two d).symm (r.trans k31.symm) (r'.trans k32.symm)))
  · rw [← Fk]
    have y1 : (F (d + 1) (lab L (d + 1) k2)).1 = false := by rw [k21, a1]
    have y2 : (F (d + 2) (lab L (d + 2) k2)).1 = false := by rw [k22, b2]
    rcases three_cov d e with rfl | rfl | rfl
    · exact par k2 _ _ _ rfl y1 y2
    · exact y1
    · exact y2
  · rw [← Fk] at ke
    rcases one u hu with ⟨r, r'⟩ | ⟨r, r'⟩ | ⟨r, r'⟩
    · have z1 : (F (d + 1) (lab L (d + 1) u)).1 = false := by rw [r, a1]
      have z0 : (F d (lab L d u)).1 = true := by rw [r', b0]
      rcases three_cov d e with rfl | rfl | rfl
      · exact absurd (z0.symm.trans ke) (by decide)
      · rw [r, k21]
      · exact absurd (par u _ _ _ z0 z1 ke) (by decide)
    · have : u = k2 := h.lab_inj d12 (r.trans k21.symm) (r'.trans k22.symm)
      rw [this]
    · have z2 : (F (d + 2) (lab L (d + 2) u)).1 = false := by rw [r', b2]
      have z0 : (F d (lab L d u)).1 = true := by rw [r, a0]
      rcases three_cov d e with rfl | rfl | rfl
      · exact absurd (z0.symm.trans ke) (by decide)
      · exact absurd (par u _ _ _ z0 ke z2) (by decide)
      · rw [r', k22]

end MetricDimension

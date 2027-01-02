import MetricDimension.EmptyBox
import MetricDimension.TernaryGame

/-! A strategy for Latin squares whose lines have three colours `0, 1, 2` such that every cell has exactly
two colours. The colour `3` is for a few lines without a colour. The tables of groups with a large cyclic
quotient have such colourings. Each round leaves out one colour in each direction. The facts about
matchings are hypotheses. -/

open Finset

set_option linter.unusedSectionVars false
set_option synthInstance.maxHeartbeats 400000
set_option synthInstance.maxSize 4096
set_option maxRecDepth 8000

namespace MetricDimension

variable {I : Type*} [Fintype I] [DecidableEq I] {L : I → I → I}

/-- If every line that can be the only seen line of a target contains one probe, then after a round at
most six cells are left, or all places left have just one seen line, which passes through one probe. -/
lemma pure_class (h : IsLatin L) (Y P : Finset (I × I)) (v : I × I) (hv : ∃ d, Seen L P d (lab L d v))
    (act : ∀ d, ∀ p ∈ P, ∀ q ∈ P, lab L d p = lab L d q →
      (∃ x ∈ Y, lab L d x = lab L d p ∧ ∀ e, e ≠ d → ¬ Seen L P e (lab L e x)) → p = q) :
    (∃ K : Finset (I × I), K.card ≤ 6 ∧ cls (latinGraph L) Y P v ⊆ K) ∨
    ∃ p ∈ P, ∀ x ∈ cls (latinGraph L) Y P v,
      ∃ d, lab L d x = lab L d p ∧ ∀ e, e ≠ d → ¬ Seen L P e (lab L e x) := by
  classical
  obtain ⟨d0, p, hp, hd0⟩ := hv
  have rel : ∀ x ∈ cls (latinGraph L) Y P v, ∀ q ∈ P,
      (x = q → v = q) ∧ (v = q → x = q) ∧
      ((∃ d, lab L d x = lab L d q) → ∃ d, lab L d v = lab L d q) ∧
      ((∃ d, lab L d v = lab L d q) → ∃ d, lab L d x = lab L d q) := fun x hx q hq => by
    have e := (mem_cls.mp hx).2 q hq
    exact ⟨(latin_dist h e).1, (latin_dist h e.symm).1, (latin_dist h e).2, (latin_dist h e.symm).2⟩
  by_cases one : ∀ q ∈ P, (∃ d, lab L d v = lab L d q) → q = p
  · by_cases vp : v = p
    · refine .inl ⟨{p}, by simp, fun x hx => mem_singleton.mpr ((rel x hx p hp).2.1 vp)⟩
    · refine .inr ⟨p, hp, fun x hx => ?_⟩
      obtain ⟨d, hd⟩ := (rel x hx p hp).2.2.2 ⟨d0, hd0.symm⟩
      refine ⟨d, hd, fun e ed ⟨q, hq, he⟩ => vp ((rel x hx p hp).1 ?_)⟩
      have := one q hq ((rel x hx q hq).2.2.1 ⟨e, he.symm⟩)
      subst this
      exact h.lab_inj ed.symm hd he.symm
  · push Not at one
    obtain ⟨q, hq, hvq, qp⟩ := one
    obtain ⟨K, cK, p', hK⟩ := six h Y P v ⟨d0, p, hp, hd0⟩
    refine .inl ⟨K, cK, fun x hx => (hK x hx).resolve_right ?_⟩
    rintro ⟨d, _, hs⟩
    have on : ∀ r ∈ P, (∃ d, lab L d v = lab L d r) → lab L d x = lab L d r := fun r hr a => by
      obtain ⟨e, he⟩ := (rel x hx r hr).2.2.2 a
      by_cases c : e = d
      · exact c ▸ he
      · exact absurd ⟨r, hr, he.symm⟩ (hs e c)
    have a1 := on p hp ⟨d0, hd0.symm⟩
    have a2 := on q hq hvq
    exact qp (act d q hq p hp (a2.symm.trans a1) ⟨x, (mem_cls.mp hx).1, a2, hs⟩)

/-- The colours that the three lines of a cell can have. -/
def okType (t : Fin 3 → Fin 4) : Bool :=
  ((∀ d, t d ≠ 3) && (∃ d e, t d ≠ t e) && (∃ d e, d ≠ e ∧ t d = t e)) ||
  ((∃ d, t d = 3 ∧ ∀ e, e ≠ d → t e = 1) || (∃ d e f, t d = 3 ∧ t e = 0 ∧ t f = 2)) || (∀ d, t d = 3)

/-- The colours left out in the second round: `b` in direction `o` and `a` in the other two. -/
def pat (o : Fin 3) (a b : Fin 4) (d : Fin 3) : Fin 4 := if d = o then b else a

/-- The colours left out in the third round, when the target was on a line of direction `e`. -/
def pat3 (o e : Fin 3) (a b : Fin 4) (d : Fin 3) : Fin 4 :=
  if d = o then (if e = o then b else a) else if e = o then 1 else if d = e then a else 1

/-- The two choices for `a` and `b`. -/
def Two (a b : Fin 4) : Prop := (a = 0 ∧ b = 2) ∨ (a = 2 ∧ b = 0)

instance (a b : Fin 4) : Decidable (Two a b) := by unfold Two; infer_instance

lemma type_second : ∀ t : Fin 3 → Fin 4, okType t → ∃ o a b, Two a b ∧ ∀ d, t d ≠ pat o a b d := by decide

lemma type_one : ∀ t : Fin 3 → Fin 4, okType t → ¬ ∀ d, t d = 1 := by decide

lemma pat_one : ∀ o a b, Two a b → ∀ d, pat o a b d ≠ 1 ∧ pat o a b d ≠ 3 := by decide

lemma type_odd : ∀ t : Fin 3 → Fin 4, okType t → ∀ o a b, Two a b → t o ≠ b →
    (∀ d, d ≠ o → t d = pat o a b d) → t o = 1 := by decide

lemma type_pair : ∀ t : Fin 3 → Fin 4, okType t → ∀ o a b, Two a b → ∀ e, e ≠ o →
    (∀ d, d ≠ e → t d = pat o a b d) → t e ≠ 1 := by decide

lemma type_third : ∀ s : Fin 3 → Fin 4, okType s → ∀ o a b, Two a b → ∀ e,
    (((e = o → s e = 1) ∧ (e ≠ o → s e ≠ a ∧ s e ≠ 1)) ∨ ∃ f, f ≠ e ∧ s f = pat o a b f) →
    ¬ ∃ d, ∀ f, f ≠ d → s f = pat3 o e a b f := by decide

lemma pat3_ok : ∀ o e a b, Two a b → (∀ d, pat3 o e a b d ≠ 3) := by decide

/-- **Three colours give a strategy.** The square has coloured lines with at most the cell types of
`okType`. With `m` probes one can, by hypothesis, reach all lines without colour `1` once (`H1`), reach all
lines outside a second pattern with a few lines reached once (`H2`), reach all lines outside any pattern
(`H3`), and tell apart the places next to six cells (`H4`). Then `m` probes find the target. -/
theorem colour_win (h : IsLatin L) {m : ℕ} (c : Fin 3 → I → Fin 4)
    (hc : ∀ x, okType fun d => c d (lab L d x))
    (H1 : ∃ P : Finset (I × I), P.card ≤ m ∧ (∀ d i, c d i ≠ 1 → Seen L P d i) ∧
      ∀ d, ∀ p ∈ P, ∀ q ∈ P, c d (lab L d p) ≠ 1 → lab L d p = lab L d q → p = q)
    (H2 : ∀ o a b, Two a b → ∀ p, (∀ d, c d (lab L d p) ≠ pat o a b d) →
      ∃ P : Finset (I × I), P.card ≤ m ∧ (∀ d i, c d i ≠ pat o a b d → Seen L P d i) ∧
        (∀ q ∈ P, ∀ r ∈ P, c o (lab L o q) = 1 → lab L o q = lab L o r → q = r) ∧
        (∀ d, d ≠ o → ∀ q ∈ P, ∀ r ∈ P, lab L d q = lab L d p → lab L d r = lab L d p → q = r) ∧
        (∀ q ∈ P, ∀ d, d ≠ o → lab L d q = lab L d p → c o (lab L o q) ≠ 1 ∧
          ∀ e, e ≠ o → lab L e q = lab L e p → e = d))
    (H3 : ∀ W : Fin 3 → Fin 4, (∀ d, W d ≠ 3) →
      ∃ P : Finset (I × I), P.card ≤ m ∧ ∀ d i, c d i ≠ W d → Seen L P d i)
    (H4 : ∀ K : Finset (I × I), K.card ≤ 6 → ∃ P : Finset (I × I), P.card ≤ m ∧
      ∀ x ∈ cl (latinGraph L) K, ∀ y ∈ cl (latinGraph L) K,
        (∀ p ∈ P, (latinGraph L).dist x p = (latinGraph L).dist y p) → x = y) :
    m ∈ probeNumbers (latinGraph L) := by
  classical
  have last : ∀ (K A : Finset (I × I)), K.card ≤ 6 → A ⊆ K → Win (latinGraph L) m (cl (latinGraph L) A) := by
    intro K A cK hA
    obtain ⟨P, cP, hP⟩ := H4 K cK
    refine .probe _ P cP fun v hv hc => absurd hc (not_lt.mpr (Finset.card_le_one.mpr fun x hx y hy => ?_))
    obtain ⟨x1, x2⟩ := mem_cls.mp hx
    obtain ⟨y1, y2⟩ := mem_cls.mp hy
    exact hP x (cl_mono hA x1) y (cl_mono hA y1) fun p hp => (x2 p hp).trans (y2 p hp).symm
  have uns : ∀ {P : Finset (I × I)} {W : Fin 3 → Fin 4}, (∀ d i, c d i ≠ W d → Seen L P d i) →
      ∀ {d i}, ¬ Seen L P d i → c d i = W d := fun a d i b => by
    by_contra q; exact b (a d i q)
  have step : ∀ {A : Finset (I × I)} {x}, x ∈ cl (latinGraph L) A → ∃ y ∈ A, ∃ d, lab L d x = lab L d y := by
    intro A x hx
    obtain ⟨y, hy, rfl | q⟩ := mem_cl.mp hx
    · exact ⟨x, hy, 0, rfl⟩
    · obtain ⟨_, d, hd⟩ := latin_adj.mp q
      exact ⟨y, hy, d, hd⟩
  -- first round
  obtain ⟨P, cP, sP, oP⟩ := H1
  refine .probe univ P cP fun v _ _ => ?_
  have sv : ∃ d, Seen L P d (lab L d v) := by
    by_contra q; push Not at q
    exact type_one _ (hc v) fun d => uns (W := fun _ => 1) sP (q d)
  rcases pure_class h univ P v sv (fun d p hp q hq e ⟨x, _, x1, x2⟩ => oP d p hp q hq (fun g => by
      refine type_one _ (hc x) fun f => ?_
      by_cases k : f = d
      · subst k; show c f (lab L f x) = 1; rw [x1, g]
      · exact uns (W := fun _ => 1) sP (x2 f k)) e) with ⟨K, cK, hK⟩ | ⟨p, hp, hK⟩
  · exact last K _ cK hK
  -- second round
  obtain ⟨o, a, b, ab, hpat⟩ := type_second _ (hc p)
  obtain ⟨Q, cQ, sQ, q1, q2, q3⟩ := H2 o a b ab p hpat
  set Y := cl (latinGraph L) (cls (latinGraph L) univ P v) with hY
  have inY : ∀ x ∈ Y, ∃ d, lab L d x = lab L d p ∨ c d (lab L d x) = 1 := fun x hx => by
    obtain ⟨y, hy, d, hd⟩ := step hx
    obtain ⟨e, e1, e2⟩ := hK y hy
    by_cases k : d = e
    · subst k; exact ⟨d, .inl (hd.trans e1)⟩
    · exact ⟨d, .inr (by rw [hd]; exact uns (W := fun _ => 1) sP (e2 d k))⟩
  have offp : ∀ x d, c d (lab L d x) = pat o a b d → ¬ (lab L d x = lab L d p ∨ c d (lab L d x) = 1) := by
    rintro x d g (k | k)
    · exact hpat d (by rw [← k]; exact g)
    · exact (pat_one o a b ab d).1 (g.symm.trans k)
  have single : ∀ x ∈ Y, ∀ e, (∀ f, f ≠ e → ¬ Seen L Q f (lab L f x)) →
      (e = o ∧ c o (lab L o x) = 1) ∨ (e ≠ o ∧ lab L e x = lab L e p) := fun x hx e he => by
    have col : ∀ f, f ≠ e → c f (lab L f x) = pat o a b f := fun f fe => uns sQ (he f fe)
    obtain ⟨d, hd⟩ := inY x hx
    have de : d = e := by by_contra k; exact offp x d (col d k) hd
    subst de
    by_cases k : d = o
    · subst k
      refine .inl ⟨rfl, type_odd _ (hc x) d a b ab ?_ col⟩
      rcases hd with g | g
      · show c d (lab L d x) ≠ b
        rw [g]; simpa [pat] using hpat d
      · show c d (lab L d x) ≠ b
        rw [g]; rcases ab with ab | ab <;> rw [ab.2] <;> decide
    · exact .inr ⟨k, hd.resolve_right (type_pair _ (hc x) o a b ab d k col)⟩
  refine .probe Y Q cQ fun w hw _ => ?_
  have sw : ∃ d, Seen L Q d (lab L d w) := by
    by_contra q; push Not at q
    obtain ⟨d, hd⟩ := inY w hw
    exact offp w d (uns sQ (q d)) hd
  rcases pure_class h Y Q w sw (fun d q hq r hr e ⟨x, hx, x1, x2⟩ => by
      rcases single x hx d x2 with ⟨rfl, k⟩ | ⟨k1, k2⟩
      · exact q1 q hq r hr (by rw [← x1]; exact k) e
      · exact q2 d k1 q hq r hr (x1.symm.trans k2) (e.symm.trans (x1.symm.trans k2)))
    with ⟨K, cK, hK'⟩ | ⟨q, hq, hK'⟩
  · exact last K _ cK hK'
  -- all places left are on one line of `q`
  have line : ∃ e, (e = o → c e (lab L e q) = 1) ∧ (e ≠ o → c e (lab L e q) ≠ a ∧ c e (lab L e q) ≠ 1) ∧
      ∀ x ∈ cls (latinGraph L) Y Q w, lab L e x = lab L e q ∧
        ∀ f, f ≠ e → c f (lab L f x) = pat o a b f := by
    obtain ⟨e, e1, e2⟩ := hK' w (mem_cls.mpr ⟨hw, fun _ _ => rfl⟩)
    have se := single w hw e e2
    refine ⟨e, fun k => ?_, fun k => ?_, fun x hx => ?_⟩
    · subst k; rw [← e1]; exact (se.resolve_right fun z => z.1 rfl).2
    · have := (se.resolve_left fun z => k z.1).2
      refine ⟨by rw [← e1, this]; simpa [pat, k] using hpat e, ?_⟩
      rw [← e1]
      exact type_pair _ (hc w) o a b ab e k fun f fe => uns sQ (e2 f fe)
    · obtain ⟨d, d1, d2⟩ := hK' x hx
      have sd := single x (mem_cls.mp hx).1 d d2
      have : d = e := by
        rcases se with ⟨k1, k2⟩ | ⟨k1, k2⟩ <;> rcases sd with ⟨l1, l2⟩ | ⟨l1, l2⟩
        · rw [l1, k1]
        · subst k1; exact absurd (e1 ▸ k2) (q3 q hq d l1 (d1.symm.trans l2)).1
        · subst l1; exact absurd (d1 ▸ l2) (q3 q hq e k1 (e1.symm.trans k2)).1
        · exact (q3 q hq e k1 (e1.symm.trans k2)).2 d l1 (d1.symm.trans l2)
      subst this
      exact ⟨d1, fun f fe => uns sQ (d2 f fe)⟩
  -- third round
  obtain ⟨e, l1, l2, l3⟩ := line
  obtain ⟨R, cR, sR⟩ := H3 (pat3 o e a b) (pat3_ok o e a b ab)
  have no : ∀ x ∈ cl (latinGraph L) (cls (latinGraph L) Y Q w),
      ¬ ∃ d, ∀ f, f ≠ d → ¬ Seen L R f (lab L f x) := by
    rintro x hx ⟨d, hd⟩
    refine type_third _ (hc x) o a b ab e ?_ ⟨d, fun f fd => uns sR (hd f fd)⟩
    obtain ⟨y, hy, f, hf⟩ := step hx
    obtain ⟨y1, y2⟩ := l3 y hy
    by_cases k : f = e
    · subst k; left; show (_ → c f (lab L f x) = 1) ∧ (_ → c f (lab L f x) ≠ a ∧ c f (lab L f x) ≠ 1)
      rw [hf, y1]; exact ⟨l1, l2⟩
    · right; exact ⟨f, k, by show c f (lab L f x) = _; rw [hf]; exact y2 f k⟩
  refine .probe _ R cR fun u hu _ => ?_
  have su : ∃ d, Seen L R d (lab L d u) := by
    by_contra q; push Not at q; exact no u hu ⟨0, fun f _ => q f⟩
  obtain ⟨K, cK, r, hr⟩ := six h _ R u su
  exact last K _ cK fun x hx => (hr x hx).resolve_right fun ⟨d, _, hd⟩ => no x (mem_cls.mp hx).1 ⟨d, hd⟩

end MetricDimension

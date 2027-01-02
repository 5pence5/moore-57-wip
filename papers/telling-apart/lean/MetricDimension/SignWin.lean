import MetricDimension.SignGame

/-! The strategy for two classes of lines: the general round, and the first rounds. -/

open Finset

set_option linter.unusedSectionVars false
set_option linter.deprecated false

namespace MetricDimension

variable {I : Type} [Fintype I] [DecidableEq I] {L : I → I → I} {κ : Fin 3 → I → Bool} {m : ℕ} {τ : ℝ}

/-- **The general round**: each possible position is on a named line, or has a line of the second class. -/
theorem Ends.step (E : Ends L κ m τ) (N : Fin 3 → Finset I) (cN : ∀ d, (N d).card ≤ 6) (Y : Finset (I × I))
    (hY : ∀ u ∈ Y, (∃ d, lab L d u ∈ N d) ∨ ∃ d, κ d (lab L d u) = true)
    (six : (∃ u ∈ Y, ∀ d, lab L d u ∉ N d) → ∀ K : Finset (I × I), K.card ≤ 6 → Win (latinGraph L) m (cl (latinGraph L) K)) :
    Win (latinGraph L) m Y := by
  have h := E.sg.lat
  obtain ⟨F, P, H, cP, NH, R, Fk, Ni⟩ := E.fair N cN
  refine .probe _ P cP fun v hv _ => ?_
  by_cases hh : ∃ e, lab L e v ∈ H e
  · obtain ⟨e, he⟩ := hh
    by_cases s1 : ∃ f, f ≠ e ∧ Seen L P f (lab L f v)
    · obtain ⟨f, fe, s⟩ := s1
      exact E.heavy fe (R.hv e _ he) s
    push Not at s1
    have un : ∀ u ∈ cls (latinGraph L) Y P v, lab L e u = lab L e v ∧ ∀ f, f ≠ e → F f (lab L f u) = (false, false) := fun u hu => by
      have on := (same_of hu).heavy h (R.hv e _ he)
      refine ⟨on, fun f fe => ?_⟩
      have ns : ¬ Seen L P f (lab L f u) := fun ⟨q, hq, qf⟩ => by
        obtain ⟨g, hg⟩ := (same_of hu).symm.sees h hq ⟨f, qf.symm⟩
        by_cases ge : g = e
        · subst ge
          have : u = q := h.lab_inj fe qf.symm (on.trans hg)
          subst this
          have := (same_of hu).symm.eq h hq
          subst this
          exact s1 f fe ⟨v, hq, rfl⟩
        · exact s1 g ge ⟨q, hq, hg.symm⟩
      have c : ¬ ((F f (lab L f u)).1 = true ∨ (F f (lab L f u)).2 = true) := fun c => ns (seen_hit R (.inr c))
      push Not at c
      exact Prod.ext (by simpa using c.1) (by simpa using c.2)
    have k0 : κ e (lab L e v) = false := by
      have a := (un v (mem_cls.mpr ⟨hv, fun _ _ => rfl⟩)).2
      rw [E.sg.par e v, ← Fk, ← Fk, a _ (three_one e), a _ (three_two e)]; rfl
    exact E.line e _ _ _ k0 (Ni e) _ fun u hu => ⟨(un u hu).1, mem_filter.mpr ⟨mem_univ _, (un u hu).2 _ (three_one e)⟩,
      mem_filter.mpr ⟨mem_univ _, (un u hu).2 _ (three_two e)⟩⟩
  · push Not at hh
    have noN : ∀ d, lab L d v ∉ N d := fun d q => hh d (NH d q)
    obtain ⟨T, T1, noK, -⟩ := lit h R (Y := Y) hh
    have two : ∀ u ∈ cls (latinGraph L) Y P v, ∃ e f, e ≠ f ∧ Seen L P e (lab L e u) ∧ Seen L P f (lab L f u) := fun u hu => by
      have hu' := (mem_cls.mp hu).1
      obtain ⟨d, hd⟩ := (hY u hu').resolve_left fun ⟨d, q⟩ => noK u hu d (NH d q)
      have p := E.sg.par d u
      rw [hd] at p
      have sd : Seen L P d (lab L d u) := seen_hit R (.inr (.inl (by rw [Fk]; exact hd)))
      cases c : κ (d + 1) (lab L (d + 1) u)
      · rw [c] at p
        exact ⟨d, d + 2, (three_two d).symm, sd, seen_hit R (.inr (.inl (by rw [Fk]; simpa using p.symm)))⟩
      · exact ⟨d, d + 1, (three_one d).symm, sd, seen_hit R (.inr (.inl (by rw [Fk]; exact c)))⟩
    have vK : v ∈ cls (latinGraph L) Y P v := mem_cls.mpr ⟨hv, fun _ _ => rfl⟩
    have sv : ∃ d, Seen L P d (lab L d v) := by
      obtain ⟨e, _, _, s, _⟩ := two v vK
      exact ⟨e, s⟩
    have no2 : ∀ u ∈ cls (latinGraph L) Y P v, ∀ d, ¬ ∀ e, e ≠ d → ¬ Seen L P e (lab L e u) := fun u hu d q => by
      obtain ⟨e, f, ef, s1, s2⟩ := two u hu
      by_cases c : e = d
      · exact q f (fun r => ef (c.trans r.symm)) s2
      · exact q e c s1
    rcases read h R.hv R.li Y v sv with ⟨K, cK, hK⟩ | ⟨d, i, hi, _⟩ | ⟨q, _, hq⟩
    · exact (six ⟨v, hv, noN⟩ K cK).mono _ (cl_mono hK)
    · rename_i hx
      exact absurd (hx v vK).2 (no2 v vK d)
    · obtain ⟨d, _, _, r⟩ := hq v vK
      exact absurd r (no2 v vK d)

lemma nearby (h : IsLatin L) {A : Finset (I × I)} {u : I × I} (hu : u ∈ cl (latinGraph L) A) : ∃ a ∈ A, ∃ e, lab L e u = lab L e a := by
  obtain ⟨a, ha, q⟩ := mem_cl.mp hu
  rcases q with rfl | q
  · exact ⟨u, ha, 0, rfl⟩
  · exact ⟨a, ha, (latin_adj.mp q).2⟩

theorem Ends.six (E : Ends L κ m τ) (K : Finset (I × I)) (cK : K.card ≤ 6) : Win (latinGraph L) m (cl (latinGraph L) K) := by
  have a : ∀ u ∈ cl (latinGraph L) K, ∃ d, lab L d u ∈ K.image (lab L d) := fun u hu => by
    obtain ⟨a, ha, e, he⟩ := nearby E.sg.lat hu
    exact ⟨e, mem_image.mpr ⟨a, ha, he.symm⟩⟩
  refine E.step (fun d => K.image (lab L d)) (fun d => card_image_le.trans cK) _ (fun u hu => .inl (a u hu)) fun ⟨u, hu, q⟩ => ?_
  obtain ⟨d, hd⟩ := a u hu
  exact absurd hd (q d)

/-- **The strategy wins.** -/
theorem Ends.all (E : Ends L κ m τ) : Win (latinGraph L) m univ := by
  have h := E.sg.lat
  obtain ⟨P, H, cP, R⟩ := E.start
  refine .probe _ P cP fun v _ _ => ?_
  -- positions near a cell `q` of class zero
  have near2 : ∀ (q : I × I) (A : Finset (I × I)), (∀ u ∈ A, ∃ d, lab L d u = lab L d q ∧ ∀ e, e ≠ d → κ e (lab L e u) = true) →
      Win (latinGraph L) m (cl (latinGraph L) A) := fun q A hA => by
    refine E.step (fun d => {lab L d q}) (fun d => by rw [card_singleton]; norm_num) _ (fun u hu => ?_) fun _ => E.six
    obtain ⟨a, ha, e, he⟩ := nearby h hu
    obtain ⟨d, hd, hd'⟩ := hA a ha
    by_cases c : e = d
    · subst c; exact .inl ⟨e, mem_singleton.mpr (he.trans hd)⟩
    · exact .inr ⟨e, by rw [he]; exact hd' e c⟩
  have hi : ∀ u d, κ d (lab L d u) = false → Seen L P d (lab L d u) := fun u d q => seen_hit R (.inr q)
  have kinds : ∀ u, (∀ d, κ d (lab L d u) = false) ∨ ∃ d, κ d (lab L d u) = false ∧ ∀ e, e ≠ d → κ e (lab L e u) = true := fun u => by
    have : ∀ t : Fin 3 → Bool, (t 0 ^^ t 1 ^^ t 2) = false → (∀ d, t d = false) ∨ ∃ d, t d = false ∧ ∀ e, e ≠ d → t e = true := by decide
    exact this (fun e => κ e (lab L e u)) (E.sg.zero u)
  by_cases hh : ∃ e, lab L e v ∈ H e
  · obtain ⟨e, he⟩ := hh
    by_cases s1 : ∃ f, f ≠ e ∧ Seen L P f (lab L f v)
    · obtain ⟨f, fe, s⟩ := s1
      exact E.heavy fe (R.hv e _ he) s
    push Not at s1
    refine near2 v _ fun u hu => ⟨e, (same_of hu).heavy h (R.hv e _ he), fun f fe => ?_⟩
    by_contra c
    have c : κ f (lab L f u) = false := by simpa using c
    obtain ⟨q, hq, qf⟩ := hi u f c
    obtain ⟨g, hg⟩ := (same_of hu).symm.sees h hq ⟨f, qf.symm⟩
    have on := (same_of hu).heavy h (R.hv e _ he)
    by_cases ge : g = e
    · subst ge
      have : u = q := h.lab_inj fe qf.symm (on.trans hg)
      subst this
      have := (same_of hu).symm.eq h hq
      subst this
      exact s1 f fe ⟨v, hq, rfl⟩
    · exact s1 g ge ⟨q, hq, hg.symm⟩
  push Not at hh
  obtain ⟨T, T1, noK, TP⟩ := lit h R (Y := univ) hh
  set K := cls (latinGraph L) univ P v with hK
  have vK : v ∈ K := mem_cls.mpr ⟨mem_univ _, fun _ _ => rfl⟩
  have cT : ∀ u ∈ K, ∀ q ∈ T, ∀ e, lab L e u = lab L e q → κ e (lab L e u) = false := fun u _ q hq e r => by rw [r]; exact T1.po q hq e
  -- all or none of the positions have three lines of the first class
  by_cases all : ∀ u ∈ K, ∀ d, κ d (lab L d u) = false
  · exact E.mono K (fun _ => false) all (img3 h T1.c3 T1.ad T1.li 0 fun u hu e _ => T1.hi u hu e (all u hu e))
  push Not at all
  obtain ⟨u, hu, d', hd'⟩ := all
  obtain ⟨d, d1, d2⟩ := (kinds u).resolve_left fun q => hd' (q d')
  obtain ⟨q, hq, r⟩ := T1.hi u hu d d1
  have Tq : ∀ q' ∈ T, q' = q := fun q' hq' => by
    obtain ⟨e, he⟩ := T1.ad u hu q' hq'
    have : e = d := by
      by_contra c
      have a := cT u hu q' hq' e he
      rw [d2 e c] at a; exact absurd a (by decide)
    subst this
    exact T1.li u hu q' hq' q hq e he r
  by_cases qK : ∃ w ∈ K, ∀ d, κ d (lab L d w) = false
  · -- then the target is at the probe
    obtain ⟨w, hw, c⟩ := qK
    obtain ⟨q0, h0, r0⟩ := T1.hi w hw 0 (c 0)
    obtain ⟨q1, h1, r1⟩ := T1.hi w hw 1 (c 1)
    rw [Tq q0 h0] at r0; rw [Tq q1 h1] at r1
    have wq : w = q := h.lab_inj (show (0 : Fin 3) ≠ 1 by decide) r0 r1
    have hqP : q ∈ P := TP hq
    refine (E.two q q ⟨0, rfl⟩).mono _ (cl_mono fun y hy => ?_)
    subst wq
    have e1 := (same_of hw).symm.eq h hqP
    have e2 := (same_of hy).eq h (e1 ▸ hqP)
    rw [e2, e1]; simp
  · push Not at qK
    refine near2 q _ fun w hw => ?_
    obtain ⟨d, d1, d2⟩ := (kinds w).resolve_left fun c => by obtain ⟨d, hd⟩ := qK w hw; exact hd (c d)
    obtain ⟨q', hq', r'⟩ := T1.hi w hw d d1
    exact ⟨d, by rw [r', Tq q' hq'], d2⟩

end MetricDimension

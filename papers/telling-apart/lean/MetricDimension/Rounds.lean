import MetricDimension.LastAbelian

/-! One round of the game in terms of classes of lines. -/

open Finset Filter

namespace MetricDimension

variable {I C : Type} [Fintype I] [DecidableEq I] {L : I → I → I}

lemma three_one : ∀ d : Fin 3, d + 1 ≠ d := by decide
lemma three_two : ∀ d : Fin 3, d + 2 ≠ d := by decide
lemma three_cov : ∀ d e : Fin 3, e = d ∨ e = d + 1 ∨ e = d + 2 := by decide

/-- There are `m` probes that hit all lines whose class is not in `U`, at cells whose type is in `S`, with
a few heavy lines, among them the lines in `N`. -/
def Round (L : I → I → I) (m : ℕ) (c : Fin 3 → I → C) (U : Fin 3 → Set C) (S : Set (Fin 3 → C)) : Prop :=
  ∀ N : Fin 3 → Finset I, (∀ d, (N d).card ≤ 1) → ∃ (P : Finset (I × I)) (H : Fin 3 → Finset I), P.card ≤ m ∧
    (∀ d, N d ⊆ H d) ∧ (∀ d, ∀ i ∈ H d, 3 ≤ (P.filter fun x => lab L d x = i).card) ∧
    (∀ d, ∀ i ∉ H d, ∀ x ∈ P, ∀ y ∈ P, lab L d x = i → lab L d y = i → x = y) ∧
    (∀ d, ∀ i ∉ H d, ∀ x ∈ P, lab L d x = i → (fun e => c e (lab L e x)) ∈ S) ∧
    ∀ d, ∀ i ∉ H d, c d i ∉ U d → ∃ x ∈ P, lab L d x = i

/-- What the answers of a round tell: at most six cells are left, or the target has only one line with
a probe, which is heavy, or has one probe `p`. -/
lemma read (h : IsLatin L) {P : Finset (I × I)} {H : Fin 3 → Finset I}
    (hv : ∀ d, ∀ i ∈ H d, 3 ≤ (P.filter fun x => lab L d x = i).card)
    (li : ∀ d, ∀ i ∉ H d, ∀ x ∈ P, ∀ y ∈ P, lab L d x = i → lab L d y = i → x = y)
    (Y : Finset (I × I)) (v : I × I) (sv : ∃ d, Seen L P d (lab L d v)) :
    (∃ K : Finset (I × I), K.card ≤ 6 ∧ cls (latinGraph L) Y P v ⊆ K) ∨
    (∃ d, ∃ i ∈ H d, ∀ x ∈ cls (latinGraph L) Y P v, lab L d x = i ∧ ∀ e, e ≠ d → ¬ Seen L P e (lab L e x)) ∨
    ∃ p ∈ P, ∀ x ∈ cls (latinGraph L) Y P v, ∃ d, lab L d x = lab L d p ∧ lab L d p ∉ H d ∧
      ∀ e, e ≠ d → ¬ Seen L P e (lab L e x) := by
  obtain ⟨K, cK, p, hK⟩ := six h Y P v sv
  have same : ∀ x ∈ cls (latinGraph L) Y P v, ∀ y ∈ cls (latinGraph L) Y P v, Same L P x y := fun x hx y hy q hq =>
    ((mem_cls.mp hx).2 q hq).trans ((mem_cls.mp hy).2 q hq).symm
  by_cases pure : ∃ x ∈ cls (latinGraph L) Y P v, ∃ d, lab L d x = lab L d p ∧ ∀ e, e ≠ d → ¬ Seen L P e (lab L e x)
  swap
  · refine .inl ⟨K, cK, fun x hx => (hK x hx).resolve_right fun q => pure ⟨x, hx, q⟩⟩
  obtain ⟨x, hx, d, xd, xe⟩ := pure
  right
  have xP : x ∉ P := fun t => xe (d + 1) (three_one d) ⟨x, t, rfl⟩
  -- what `x` sees is on its line `d`
  have on : ∀ q ∈ P, (∃ e, lab L e x = lab L e q) → lab L d x = lab L d q := fun q hq ⟨e, he⟩ => by
    by_cases c : e = d
    · exact c ▸ he
    · exact absurd ⟨q, hq, he.symm⟩ (xe e c)
  have yP : ∀ y ∈ cls (latinGraph L) Y P v, y ∉ P := fun y hy t => xP (by
    have := (same y hy x hx).eq h t; rwa [this])
  by_cases hH : lab L d x ∈ H d
  · left
    refine ⟨d, _, hH, fun y hy => ?_⟩
    have yd := (same x hx y hy).heavy h (hv d _ hH)
    refine ⟨yd, fun e ed ⟨q, hq, qe⟩ => yP y hy ?_⟩
    have a := on q hq ((same y hy x hx).sees h hq ⟨e, qe.symm⟩)
    rwa [h.lab_inj ed qe.symm (yd.trans a)]
  · right
    have sees : ∃ q ∈ P, lab L d q = lab L d x := by
      obtain ⟨e, q, hq, qe⟩ := sv
      obtain ⟨g, hg⟩ := Same.sees h (x := v) (y := x) (fun r hr => ((mem_cls.mp hx).2 r hr).symm) hq ⟨e, qe.symm⟩
      exact ⟨q, hq, (on q hq ⟨g, hg⟩).symm⟩
    obtain ⟨q, hq, qd⟩ := sees
    have only : ∀ r ∈ P, (∃ e, lab L e x = lab L e r) → r = q := fun r hr s =>
      li d _ hH r hr q hq (on r hr s).symm qd
    refine ⟨q, hq, fun y hy => ?_⟩
    have s := same x hx y hy
    obtain ⟨g, hg⟩ := s.sees h hq ⟨d, qd.symm⟩
    refine ⟨g, hg, fun t => ?_, fun e ed ⟨r, hr, re⟩ => ?_⟩
    · have a := hv g _ t
      have : (P.filter fun z => lab L g z = lab L g q) ⊆ {q} := fun z hz => by
        obtain ⟨z1, z2⟩ := mem_filter.mp hz
        exact mem_singleton.mpr (only z z1 (s.symm.sees h z1 ⟨g, hg.trans z2.symm⟩))
      have := card_le_card this
      rw [card_singleton] at this; omega
    · have a := only r hr (s.symm.sees h hr ⟨e, re.symm⟩)
      subst a
      exact yP y hy (by rwa [h.lab_inj ed re.symm hg])

/-- **One round.** `N` has the named lines. -/
theorem round_win (h : IsLatin L) {m : ℕ} {c : Fin 3 → I → C} {U : Fin 3 → Set C} {S : Set (Fin 3 → C)}
    (R : Round L m c U S) (six : ∀ K : Finset (I × I), K.card ≤ 6 → Win (latinGraph L) m (cl (latinGraph L) K))
    (Y : Finset (I × I)) (N : Fin 3 → Finset I) (cN : ∀ d, (N d).card ≤ 1)
    (A0 : ∀ Z ⊆ Y, (∀ x ∈ Z, ∀ d, c d (lab L d x) ∈ U d ∧ lab L d x ∉ N d) → Win (latinGraph L) m (cl (latinGraph L) Z))
    (A1 : ∀ Z ⊆ Y, ∀ d i, (∀ x ∈ Z, lab L d x = i ∧ ∀ e, e ≠ d → c e (lab L e x) ∈ U e ∧ lab L e x ∉ N e) →
      Win (latinGraph L) m (cl (latinGraph L) Z))
    (A2 : ∀ Z ⊆ Y, ∀ p, (fun e => c e (lab L e p)) ∈ S →
      (∀ x ∈ Z, ∃ d, lab L d x = lab L d p ∧ lab L d p ∉ N d ∧ ∀ e, e ≠ d → c e (lab L e x) ∈ U e ∧ lab L e x ∉ N e) →
      Win (latinGraph L) m (cl (latinGraph L) Z)) : Win (latinGraph L) m Y := by
  obtain ⟨P, H, cP, NH, hv, li, po, hi⟩ := R N cN
  have uns : ∀ d i, ¬ Seen L P d i → c d i ∈ U d ∧ i ∉ N d := fun d i s => by
    have a : i ∉ H d := fun t => by
      obtain ⟨x, hx⟩ := card_pos.mp (lt_of_lt_of_le (by norm_num) (hv d i t))
      exact s ⟨x, (mem_filter.mp hx).1, (mem_filter.mp hx).2⟩
    exact ⟨by by_contra q; exact s (hi d i a q), fun t => a (NH d t)⟩
  refine .probe Y P cP fun v hvY _ => ?_
  have sub : cls (latinGraph L) Y P v ⊆ Y := filter_subset _ _
  by_cases sv : ∃ d, Seen L P d (lab L d v)
  · rcases read h hv li Y v sv with ⟨K, cK, hK⟩ | ⟨d, i, _, hx⟩ | ⟨p, hp, hx⟩
    · exact (six K cK).mono _ (cl_mono hK)
    · exact A1 _ sub d i fun x hx' => ⟨(hx x hx').1, fun e ed => uns _ _ ((hx x hx').2 e ed)⟩
    · by_cases em : (cls (latinGraph L) Y P v).Nonempty
      · obtain ⟨y, hy⟩ := em
        obtain ⟨d, -, h2, -⟩ := hx y hy
        exact A2 _ sub p (po d _ h2 p hp rfl) fun x hx' => by
          obtain ⟨d, a, a', b⟩ := hx x hx'
          exact ⟨d, a, fun t => a' (NH d t), fun e ed => uns _ _ (b e ed)⟩
      · rw [not_nonempty_iff_eq_empty.mp em]
        exact A0 ∅ (empty_subset _) (by simp)
  · refine A0 _ sub fun x hx d => uns _ _ fun ⟨q, hq, hqd⟩ => sv ?_
    obtain ⟨e, he⟩ := Same.sees h (x := x) (y := v) (mem_cls.mp hx).2 hq ⟨d, hqd.symm⟩
    exact ⟨e, q, hq, he.symm⟩

end MetricDimension

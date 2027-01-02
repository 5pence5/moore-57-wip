import MetricDimension.ProbeLatin

/-! The known lower bound `2 (n - 1) / 3` for the localization number of every Latin square graph
(Ahirwar, Bonato, Gittins, Huang, Marbach and Zaidman). -/

open Finset

set_option linter.unusedSectionVars false

namespace MetricDimension

variable {I : Type*} [Fintype I] [DecidableEq I]

/-- On each line two cells get the same answers, if there are fewer than `2 (n - 1) / 3` probes. -/
lemma line_pair {L : I → I → I} (h : IsLatin L) (P : Finset (I × I))
    (hP : 3 * P.card + 2 < 2 * Fintype.card I) (d : Fin 3) (j : I) :
    ∃ x y, x ≠ y ∧ lab L d x = j ∧ lab L d y = j ∧
      ∀ p ∈ P, (latinGraph L).dist x p = (latinGraph L).dist y p := by
  classical
  let l : Finset (I × I) := univ.filter fun x => lab L d x = j
  let U := l \ P
  let Q := P.filter fun p => lab L d p ≠ j
  let S : I × I → Finset (I × I) := fun x => Q.filter fun p => ∃ e, lab L e x = lab L e p
  have cl : Fintype.card I ≤ l.card := by
    obtain ⟨e, he⟩ : ∃ e : Fin 3, e ≠ d := ⟨d + 1, by fin_cases d <;> decide⟩
    rw [← Finset.card_univ]
    refine Finset.card_le_card_of_surjOn (lab L e) fun i _ => ?_
    obtain ⟨x, x1, x2⟩ := h.meet he i j
    exact ⟨x, by simp [l, x2], x1⟩
  have cU : Fintype.card I ≤ U.card + (P.filter fun p => ¬ lab L d p ≠ j).card := by
    refine cl.trans ((card_le_card (t := U ∪ P.filter fun p => ¬ lab L d p ≠ j) fun x hx => ?_).trans
      (card_union_le _ _))
    by_cases hp : x ∈ P
    · exact mem_union_right _ (mem_filter.mpr ⟨hp, not_not.mpr (mem_filter.mp hx).2⟩)
    · exact mem_union_left _ (mem_sdiff.mpr ⟨hx, hp⟩)
  have cP := Finset.card_filter_add_card_filter_not (s := P) (fun p => lab L d p ≠ j)
  change Q.card + _ = _ at cP
  -- each probe outside the line sees at most two of its cells
  have two : ∑ x ∈ U, (S x).card ≤ 2 * Q.card := by
    have : ∑ x ∈ U, (S x).card = ∑ p ∈ Q, (U.filter fun x => ∃ e, lab L e x = lab L e p).card :=
      Finset.sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow _
    rw [this, mul_comm, ← smul_eq_mul]
    refine Finset.sum_le_card_nsmul _ _ _ fun p hp => ?_
    have pj := (mem_filter.mp hp).2
    have c2 : ((univ : Finset (Fin 3)).erase d).card = 2 := by simp
    rw [← c2]
    have ex : ∀ x ∈ U.filter (fun x => ∃ e, lab L e x = lab L e p),
        ∃ e, e ≠ d ∧ lab L e x = lab L e p := fun x hx => by
      obtain ⟨hU, e, he⟩ := mem_filter.mp hx
      refine ⟨e, fun q => pj ?_, he⟩
      rw [← q, ← he, q]; exact (mem_filter.mp (mem_sdiff.mp hU).1).2
    let f : I × I → Fin 3 := fun x => if q : ∃ e, e ≠ d ∧ lab L e x = lab L e p then q.choose else d
    have hf : ∀ x ∈ U.filter (fun x => ∃ e, lab L e x = lab L e p),
        f x ≠ d ∧ lab L (f x) x = lab L (f x) p := fun x hx => by
      have q := ex x hx
      simp only [f, dif_pos q]; exact q.choose_spec
    refine Finset.card_le_card_of_injOn f (fun x hx => mem_erase.mpr ⟨(hf x hx).1, mem_univ _⟩)
      fun x hx y hy e => ?_
    have a := hf x hx
    have b := hf y hy
    rw [← e] at b
    exact h.lab_inj a.1.symm
      (((mem_filter.mp (mem_sdiff.mp (mem_filter.mp hx).1).1).2).trans
        ((mem_filter.mp (mem_sdiff.mp (mem_filter.mp hy).1).1).2).symm) (a.2.trans b.2.symm)
  -- so two of them see the same probes
  obtain ⟨x, hx, y, hy, xy, exy⟩ : ∃ x ∈ U, ∃ y ∈ U, x ≠ y ∧ S x = S y := by
    by_contra k
    push Not at k
    have inj : Set.InjOn S U := fun x hx y hy e => by
      by_contra q; exact k x hx y hy q e
    have e0 : (U.filter fun x => S x = ∅).card ≤ 1 := Finset.card_le_one.mpr fun a ha b hb =>
      inj (mem_filter.mp ha).1 (mem_filter.mp hb).1 ((mem_filter.mp ha).2.trans (mem_filter.mp hb).2.symm)
    have e1 : (U.filter fun x => (S x).card = 1).card ≤ Q.card := by
      have : (U.filter fun x => (S x).card = 1).image S ⊆ Q.image fun p => {p} := fun s hs => by
        obtain ⟨x, hx, rfl⟩ := mem_image.mp hs
        obtain ⟨p, hp⟩ := Finset.card_eq_one.mp (mem_filter.mp hx).2
        exact mem_image.mpr ⟨p, (mem_filter.mp (show p ∈ S x by rw [hp]; simp)).1, hp.symm⟩
      rw [← Finset.card_image_of_injOn (inj.mono (by intro x hx; exact (mem_filter.mp hx).1))]
      exact (card_le_card this).trans card_image_le
    have : ∑ _x ∈ U, 2 ≤ ∑ x ∈ U, ((S x).card + 2 * (if S x = ∅ then 1 else 0)
        + if (S x).card = 1 then 1 else 0) := Finset.sum_le_sum fun x _ => by
      by_cases q : S x = ∅
      · simp [q]
      · have := Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr q)
        split_ifs <;> omega
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.card_filter,
      ← Finset.card_filter, Finset.sum_const, smul_eq_mul] at this
    omega
  have jx := (mem_filter.mp (mem_sdiff.mp hx).1).2
  have jy := (mem_filter.mp (mem_sdiff.mp hy).1).2
  refine ⟨x, y, xy, jx, jy, fun p hp => ?_⟩
  have px : x ≠ p := fun e => (mem_sdiff.mp hx).2 (e ▸ hp)
  have py : y ≠ p := fun e => (mem_sdiff.mp hy).2 (e ▸ hp)
  have key : (∃ e, lab L e x = lab L e p) ↔ ∃ e, lab L e y = lab L e p := by
    by_cases q : lab L d p = j
    · exact ⟨fun _ => ⟨d, by rw [jy, q]⟩, fun _ => ⟨d, by rw [jx, q]⟩⟩
    · have hQ : p ∈ Q := mem_filter.mpr ⟨hp, q⟩
      have := Finset.ext_iff.mp exy p
      simpa [S, hQ] using this
  by_cases q : ∃ e, lab L e x = lab L e p
  · rw [SimpleGraph.dist_eq_one_iff_adj.mpr (latin_adj.mpr ⟨px, q⟩),
      SimpleGraph.dist_eq_one_iff_adj.mpr (latin_adj.mpr ⟨py, key.mp q⟩)]
  · rw [dist_eq_two h.diamTwo px fun a => q (latin_adj.mp a).2,
      dist_eq_two h.diamTwo py fun a => q (key.mpr (latin_adj.mp a).2)]

/-- **Known lower bound.** For a Latin square of order `n` at least `2 (n - 1) / 3` probes are needed. -/
theorem latin_two_thirds {L : I → I → I} (h : IsLatin L) {m : ℕ} (hw : m ∈ probeNumbers (latinGraph L)) :
    2 * Fintype.card I ≤ 3 * m + 2 := by
  by_contra hcon
  have main : ∀ Y, Win (latinGraph L) m Y → ∀ (d : Fin 3) (j : I), (∀ x, lab L d x = j → x ∈ Y) → False := by
    intro Y hw
    induction hw with
    | probe Y P hP _ ih =>
      intro d j hY
      obtain ⟨x, y, xy, hx, hy, e⟩ := line_pair h P (by omega) d j
      have mx : x ∈ cls (latinGraph L) Y P x := mem_filter.mpr ⟨hY x hx, fun _ _ => rfl⟩
      have my : y ∈ cls (latinGraph L) Y P x := mem_filter.mpr ⟨hY y hy, fun p hp => (e p hp).symm⟩
      refine ih x (hY x hx) (Finset.one_lt_card.mpr ⟨x, mx, y, my, xy⟩) d j fun z hz => ?_
      refine mem_cl.mpr ⟨x, mx, ?_⟩
      by_cases q : z = x
      · exact .inl q
      · exact .inr (latin_adj.mpr ⟨q, d, hz.trans hx.symm⟩)
  have : 0 < Fintype.card I := by omega
  obtain ⟨j⟩ := Fintype.card_pos_iff.mp this
  exact main univ hw 0 j fun x _ => mem_univ _

end MetricDimension

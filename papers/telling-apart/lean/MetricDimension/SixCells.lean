import MetricDimension.Place

/-! Reading the answers of the last round. Lines have three colours such that on each special line the two
other lines of a cell have equal colours, except at cells that get a probe. -/

open Finset

namespace MetricDimension

variable {I : Type} [Fintype I] [DecidableEq I] {L : I → I → I}

/-- Two cells with the same answers. -/
def Same (L : I → I → I) (P : Finset (I × I)) (x y : I × I) : Prop :=
  ∀ p ∈ P, (latinGraph L).dist x p = (latinGraph L).dist y p

lemma Same.symm {P : Finset (I × I)} {x y : I × I} (s : Same L P x y) : Same L P y x := fun p hp => (s p hp).symm

lemma Same.sees (h : IsLatin L) {P : Finset (I × I)} {x y p : I × I} (s : Same L P x y) (hp : p ∈ P)
    (a : ∃ d, lab L d x = lab L d p) : ∃ d, lab L d y = lab L d p := (latin_dist h (s p hp)).2 a

lemma Same.eq (h : IsLatin L) {P : Finset (I × I)} {x y : I × I} (s : Same L P x y) (hx : x ∈ P) : y = x :=
  (latin_dist h (s x hx)).1 rfl

/-- Three probes on a line show if the target is on it. -/
lemma Same.heavy (h : IsLatin L) {P : Finset (I × I)} {x y : I × I} (s : Same L P x y) {d : Fin 3}
    (hv : 3 ≤ (P.filter fun p => lab L d p = lab L d x).card) : lab L d y = lab L d x := by
  by_contra c
  have sub : (P.filter fun p => lab L d p = lab L d x) ⊆
      (univ.erase d).biUnion fun e => univ.filter fun p => lab L d p = lab L d x ∧ lab L e p = lab L e y := fun p hp => by
    obtain ⟨p1, p2⟩ := mem_filter.mp hp
    obtain ⟨e, he⟩ := s.sees h p1 ⟨d, p2.symm⟩
    have ed : e ≠ d := by rintro rfl; exact c (he.trans p2)
    exact mem_biUnion.mpr ⟨e, mem_erase.mpr ⟨ed, mem_univ _⟩, mem_filter.mpr ⟨mem_univ _, p2, he.symm⟩⟩
  have b := (card_le_card sub).trans (card_biUnion_le.trans (sum_le_card_nsmul _ _ 1 fun e he =>
    one_meet h (mem_erase.mp he).1.symm _ _))
  rw [card_erase_of_mem (mem_univ _)] at b
  simp at b
  omega

set_option synthInstance.maxHeartbeats 400000 in
set_option synthInstance.maxSize 4096 in
set_option maxRecDepth 8000 in
lemma no_colours : ∀ d c c' : Fin 3,
    (d + 1 ≠ d → d + 2 ≠ d → d + 1 ≠ d + 2 → c ≠ d + 1 → c = d + 1 + 1 ∧ c' = d + 2 + 1 ∨ c = d + 1 + 2 ∧ c' = d + 2 + 2) →
    (d + 2 ≠ d → d + 1 ≠ d → d + 2 ≠ d + 1 → c ≠ d + 2 → c = d + 2 + 1 ∧ c' = d + 1 + 1 ∨ c = d + 2 + 2 ∧ c' = d + 1 + 2) →
    (d + 1 ≠ d → d + 2 ≠ d → d + 1 ≠ d + 2 → c' ≠ d + 1 → c' = d + 1 + 1 ∧ c = d + 2 + 1 ∨ c' = d + 1 + 2 ∧ c = d + 2 + 2) →
    (d + 2 ≠ d → d + 1 ≠ d → d + 2 ≠ d + 1 → c' ≠ d + 2 → c' = d + 2 + 1 ∧ c = d + 1 + 1 ∨ c' = d + 2 + 2 ∧ c = d + 1 + 2) →
    False := by decide

theorem resolve (h : IsLatin L) (f : Fin 3 → I → Fin 3) {P Q : Finset (I × I)} {H : Fin 3 → Finset I}
    (heavy : ∀ d, ∀ i ∈ H d, 3 ≤ (P.filter fun x => lab L d x = i).card)
    (typ : ∀ d, ∀ i ∉ H d, ∀ x ∈ P, lab L d x = i →
      (∀ e, f e (lab L e x) = e + 1) ∨ ∀ e, f e (lab L e x) = e + 2)
    (hit : ∀ d, ∀ i ∉ H d, f d i ≠ d → ∃ x ∈ P, lab L d x = i)
    {K : Finset (I × I)} (sp : ∀ k ∈ K, ∀ d, lab L d k ∈ H d)
    (reg : ∀ k ∈ K, ∀ d, ∀ v, lab L d v = lab L d k →
      v ∈ P ∪ Q ∨ ∃ c, ∀ e, e ≠ d → lab L e v ∉ H e ∧ f e (lab L e v) = c) :
    ∀ x ∈ cl (latinGraph L) K, ∀ y ∈ cl (latinGraph L) K,
      (∀ p ∈ P ∪ Q, (latinGraph L).dist x p = (latinGraph L).dist y p) → x = y := by
  classical
  intro x hx y hy s
  have s : Same L (P ∪ Q) x y := s
  have sP : Same L P x y := fun p hp => s p (mem_union_left _ hp)
  by_cases xP : x ∈ P ∪ Q
  · exact (s.eq h xP).symm
  by_cases yP : y ∈ P ∪ Q
  · exact s.symm.eq h yP
  obtain ⟨k, hk, d, hd⟩ : ∃ k ∈ K, ∃ d, lab L d x = lab L d k := by
    obtain ⟨k, hk, rfl | q⟩ := mem_cl.mp hx
    · exact ⟨x, hk, 0, rfl⟩
    · obtain ⟨_, d, hd⟩ := latin_adj.mp q
      exact ⟨k, hk, d, hd⟩
  have hv := heavy d _ (sp k hk d)
  rw [← hd] at hv
  have yd : lab L d y = lab L d x := sP.heavy h hv
  obtain ⟨c, hc⟩ := (reg k hk d x hd).resolve_left xP
  obtain ⟨c', hc'⟩ := (reg k hk d y (yd.trans hd)).resolve_left yP
  -- a probe on a second line of `x`
  have key : ∀ {x y : I × I}, lab L d y = lab L d x → Same L P x y → x ∉ P → ∀ {c c' : Fin 3},
      (∀ e, e ≠ d → lab L e x ∉ H e ∧ f e (lab L e x) = c) → (∀ e, e ≠ d → lab L e y ∉ H e ∧ f e (lab L e y) = c') →
      ∀ e g : Fin 3, e ≠ d → g ≠ d → e ≠ g → c ≠ e →
        x = y ∨ (c = e + 1 ∧ c' = g + 1) ∨ (c = e + 2 ∧ c' = g + 2) := by
    intro x y yd s xP c c' hc hc' e g ed gd eg ce
    obtain ⟨q, hq, qe⟩ := hit e _ (hc e ed).1 (by rw [(hc e ed).2]; exact ce)
    obtain ⟨a, ha⟩ := s.sees h hq ⟨e, qe.symm⟩
    by_cases a1 : a = d
    · subst a1
      exact absurd (h.lab_inj ed (qe) (ha.symm.trans yd) ▸ hq) xP
    by_cases a2 : a = e
    · subst a2
      exact .inl (h.lab_inj ed (qe.symm.trans ha.symm) yd.symm)
    have ag : a = g := by
      revert a1 a2 ed gd eg; clear * -; revert a d e g; decide
    subst ag
    right
    have t := typ e _ (hc e ed).1 q hq qe
    rcases t with t | t
    · left
      have t1 := t e; have t2 := t a
      rw [qe, (hc e ed).2] at t1
      rw [← ha, (hc' a gd).2] at t2
      exact ⟨t1, t2⟩
    · right
      have t1 := t e; have t2 := t a
      rw [qe, (hc e ed).2] at t1
      rw [← ha, (hc' a gd).2] at t2
      exact ⟨t1, t2⟩
  have xP' : x ∉ P := fun t => xP (mem_union_left _ t)
  have yP' : y ∉ P := fun t => yP (mem_union_left _ t)
  have k1 := key yd sP xP' hc hc' (d + 1) (d + 2)
  have k2 := key yd sP xP' hc hc' (d + 2) (d + 1)
  have k3 := key yd.symm sP.symm yP' hc' hc (d + 1) (d + 2)
  have k4 := key yd.symm sP.symm yP' hc' hc (d + 2) (d + 1)
  by_contra xy
  have yx : ¬ y = x := fun e => xy e.symm
  simp only [xy, yx, false_or] at k1 k2 k3 k4
  exact no_colours d c c' k1 k2 k3 k4

end MetricDimension

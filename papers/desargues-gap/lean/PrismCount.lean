import Prism

/-!
# Counting prisms that do not close
-/

open Finset Classical Configuration Configuration.ProjectivePlane

set_option linter.unusedSectionVars false

namespace DesarguesGap

noncomputable section

variable {P L : Type*} [Membership P L] [ProjectivePlane P L] [Fintype P] [Fintype L]

variable (P L) in
/-- the failing configurations -/
def FS : Finset ((P × L) × P × P × P × P) := {t | Fail t.1.1 t.1.2 t.2.1 t.2.2.1 t.2.2.2.1 t.2.2.2.2}

/-- the prisms with respect to `l` that do not close, as `(p, p', q, q', r, r')` -/
def BP (l : L) : Finset (P × P × P × P × P × P) :=
  {t | Prism l t.1 t.2.1 t.2.2.1 t.2.2.2.1 t.2.2.2.2.1 t.2.2.2.2.2 ∧
    dr l t.2.2.1 t.2.2.2.2.1 ≠ dr l t.2.2.2.1 t.2.2.2.2.2}

/-- prisms that do not close with auxiliary points -/
def BA (P L : Type*) [Membership P L] [ProjectivePlane P L] [Fintype P] [Fintype L] :
    Finset (L × (P × P × P × P × P × P) × P × P) :=
  {t | t.2.1 ∈ BP t.1 ∧ Aux t.1 t.2.1.1 t.2.1.2.1 t.2.1.2.2.1 t.2.1.2.2.2.1 t.2.1.2.2.2.2.1 t.2.1.2.2.2.2.2
    t.2.2.1 t.2.2.2}

section
variable {l : L} {p p' q q' r r' C p₂ : P}

lemma Prism.q_eq (h : Prism l p p' q q' r r') :
    q' = mt P (jn L (dr l p p') q) (jn L (dr l p q) p') := by
  have dl := dr_l h.lp h.pp
  have el := dr_l h.lp h.pq
  have h1 : q' ∈ jn L (dr l p p') q := mem_of_dr h.lq h.qq (jr (nep dl h.lq)) (by rw [h.d1]; exact jl (nep dl h.lq))
  have h2 : q' ∈ jn L (dr l p q) p' := mem_of_dr h.lp' h.pq' (jr (nep el h.lp')) (h.e1 ▸ jl (nep el h.lp'))
  refine (meq (fun e => h.g1 ?_) h1 h2).symm
  have h3 : jn L (dr l p p') q = jn L p p' := leq (nep dl h.lp') (jl (nep dl h.lq)) (e ▸ jr (nep el h.lp'))
    (dr_jn h.lp h.pp) (jr h.pp)
  exact h3 ▸ jr (nep dl h.lq)

lemma Prism.r_eq (h : Prism l p p' q q' r r') :
    r' = mt P (jn L (dr l p p') r) (jn L (dr l p r) p') := h.swap.q_eq

lemma rec2 (hP : Prism l p p' q q' r r') (hA : Aux l p p' q q' r r' C p₂) :
    dr l p p' = mt P (jn L p p') (ax l p p' C) ∧ l = jn L (dr l p q) (dr l p p') ∧
      C = mt P (jn L p p₂) (ax l p p' C) := by
  have dl := dr_l hP.lp hP.pp
  have hdC : dr l p p' ≠ C := nep dl hA.lC
  have n1 : jn L p p' ≠ ax l p p' C := (nel (jr hdC) hA.c1).symm
  have hCp : C ≠ p := by rintro rfl; exact hA.c1 (jl hP.pp)
  have e1 : jn L p p₂ = jn L C p := jeq hA.np.symm (jr hCp) hA.m
  refine ⟨(meq n1 (dr_jn hP.lp hP.pp) (jl hdC)).symm, (jeq (fun e => hP.g1 ?_) (dr_l hP.lp hP.pq) dl).symm,
    (meq (fun e => ?_) (e1 ▸ jl hCp) (jr hdC)).symm⟩
  · exact mem_of_dr hP.lp hP.pq (jl hP.pp) (e ▸ dr_jn hP.lp hP.pp)
  · have h1 : p ∈ ax l p p' C := by
      have := jl (L := L) hA.np.symm
      rw [e] at this; exact this
    have : ax l p p' C = jn L p p' := leq (nep dl hP.lp) (jl hdC) h1 (dr_jn hP.lp hP.pp) (jl hP.pp)
    exact hA.c1 (this ▸ jr hdC)

lemma rec4 (hP : Prism l p p' q q' r r') (hA : Aux l p p' q q' r r' C p₂) :
    dr l p p' = dr l (cc l p p' C p₂) C ∧ p = mt P (jn L C p₂) (jn L (dr l p p') p') ∧
      q = mt P (jn L C (img C l p p₂ q)) (jn L (dr l p₂ (img C l p p₂ q)) p) ∧
      r = mt P (jn L C (img C l p p₂ r)) (jn L (dr l p₂ (img C l p p₂ r)) p) := by
  obtain ⟨v, hq, ⟨q1, q2, q3, q4, q5⟩, ⟨c1, c2, c3, hpp, c4, c5⟩, -⟩ := half hP hA
  have dl := dr_l hP.lp hP.pp
  have hdC : dr l p p' ≠ C := nep dl hA.lC
  have hCp : C ≠ p := by rintro rfl; exact hA.c1 (jl hP.pp)
  have hdp := nep dl hP.lp'
  have jd : jn L (dr l p p') p' = jn L p p' := jeq hdp (dr_jn hP.lp hP.pp) (jr hP.pp)
  have jC : jn L C p₂ = jn L C p := jeq hA.nC.symm (jl hCp) hA.m
  have key : ∀ {q q' r r'}, Prism l p p' q q' r r' → Aux l p p' q q' r r' C p₂ →
      q = mt P (jn L C (img C l p p₂ q)) (jn L (dr l p₂ (img C l p p₂ q)) p) := by
    intro q q' r r' hP hA
    obtain ⟨v, hq, ⟨q1, q2, q3, q4, q5⟩, -, -⟩ := half hP hA
    have hCq := hq.cx v
    have h1 : C ≠ img C l p p₂ q := by
      intro e
      exact (img_off v hq).2 (show img C l p p₂ q ∈ jn L C p from e ▸ jl v.AC)
    have e1 : jn L C (img C l p p₂ q) = jn L C q := jeq h1 (jl hCq) q1
    have el := dr_l hP.lp hP.pq
    have e2 : jn L (dr l p q) p = jn L p q := jeq (nep el hP.lp) (dr_jn hP.lp hP.pq) (jl hP.pq)
    rw [e1, ← q4, e2]
    exact (meq (fun e => hA.c2 (by rw [← e]; exact jl hCq)) (jr hCq) (jr hP.pq)).symm
  refine ⟨?_, ?_, key hP hA, key hP.swap (hA.swap hP)⟩
  · refine (dr_eq c3 (fun e => hA.c1 ?_) c2 (jr hdC) dl (jl hdC)).symm
    rw [e] at c1
    have : jn L C p = jn L p₂ p' := leq hA.nC hA.m (jl hCp) (jl hpp) c1
    have : p' ∈ jn L C p := this ▸ jr hpp
    have : jn L p p' = jn L C p := jeq hP.pp (jr hCp) this
    exact this ▸ jl hCp
  · rw [jd, jC]
    exact (meq (fun e => hA.c1 (by rw [← e]; exact jl hCp)) (jr hCp) (jl hP.pp)).symm
end

lemma card_BA_le : #(BA P L) ≤ 4 * (#(FS P L) * Fintype.card P) := by
  have hc : #(FS P L ×ˢ (univ : Finset P)) = #(FS P L) * Fintype.card P := by
    rw [card_product, card_univ]
  let B₁ : Finset (L × (P × P × P × P × P × P) × P × P) := {t ∈ BA P L |
    Fail t.2.2.1 t.1 t.2.1.1 t.2.2.2 t.2.1.2.2.1 t.2.1.2.2.2.2.1}
  let B₂ : Finset (L × (P × P × P × P × P × P) × P × P) := {t ∈ BA P L |
    Fail (dr t.1 t.2.1.1 t.2.1.2.2.1) (ax t.1 t.2.1.1 t.2.1.2.1 t.2.2.1) t.2.1.1 t.2.1.2.2.1 t.2.2.2 t.2.1.2.1}
  let B₃ : Finset (L × (P × P × P × P × P × P) × P × P) := {t ∈ BA P L |
    Fail (dr t.1 t.2.1.1 t.2.1.2.2.2.2.1) (ax t.1 t.2.1.1 t.2.1.2.1 t.2.2.1) t.2.1.1 t.2.1.2.2.2.2.1 t.2.2.2 t.2.1.2.1}
  let B₄ : Finset (L × (P × P × P × P × P × P) × P × P) := {t ∈ BA P L |
    Fail (cc t.1 t.2.1.1 t.2.1.2.1 t.2.2.1 t.2.2.2) t.1 t.2.2.2 t.2.1.2.1
      (img t.2.2.1 t.1 t.2.1.1 t.2.2.2 t.2.1.2.2.1) (img t.2.2.1 t.1 t.2.1.1 t.2.2.2 t.2.1.2.2.2.2.1)}
  have h0 : BA P L ⊆ (B₁ ∪ B₂) ∪ (B₃ ∪ B₄) := by
    rintro ⟨l, ⟨p, p', q, q', r, r'⟩, C, p₂⟩ ht
    obtain ⟨-, h1, hA⟩ := mem_filter.1 ht
    obtain ⟨-, hP, hne⟩ := mem_filter.1 h1
    by_contra hh
    simp only [mem_union, not_or] at hh
    obtain ⟨⟨a1, a2⟩, a3, a4⟩ := hh
    exact hne (prism hP hA (fun f => a1 (mem_filter.2 ⟨ht, f⟩)) (fun f => a2 (mem_filter.2 ⟨ht, f⟩))
      (fun f => a3 (mem_filter.2 ⟨ht, f⟩)) (fun f => a4 (mem_filter.2 ⟨ht, f⟩)))
  have un : ∀ {t}, t ∈ BA P L → Prism t.1 t.2.1.1 t.2.1.2.1 t.2.1.2.2.1 t.2.1.2.2.2.1 t.2.1.2.2.2.2.1 t.2.1.2.2.2.2.2 ∧
      Aux t.1 t.2.1.1 t.2.1.2.1 t.2.1.2.2.1 t.2.1.2.2.2.1 t.2.1.2.2.2.2.1 t.2.1.2.2.2.2.2 t.2.2.1 t.2.2.2 := by
    intro t ht
    obtain ⟨-, h1, hA⟩ := mem_filter.1 ht
    exact ⟨(mem_filter.1 h1).2.1, hA⟩
  have c1 : #B₁ ≤ #(FS P L) * Fintype.card P := by
    rw [← hc]
    refine card_le_card_of_injOn (fun t => (((t.2.2.1, t.1), t.2.1.1, t.2.2.2, t.2.1.2.2.1, t.2.1.2.2.2.2.1), t.2.1.2.1))
      (fun t ht => ?_) ?_
    · exact mem_coe.2 (mem_product.2 ⟨mem_filter.2 ⟨mem_univ _, (mem_filter.1 ht).2⟩, mem_univ _⟩)
    · rintro ⟨l, ⟨p, p', q, q', r, r'⟩, C, p₂⟩ ht ⟨m, ⟨b, b', c, c', d, d'⟩, D, b₂⟩ ht' e
      obtain ⟨hP, -⟩ := un (mem_filter.1 (mem_coe.1 ht)).1
      obtain ⟨hP', -⟩ := un (mem_filter.1 (mem_coe.1 ht')).1
      simp only [Prod.mk.injEq] at e
      obtain ⟨⟨⟨rfl, rfl⟩, rfl, rfl, rfl, rfl⟩, rfl⟩ := e
      have e1 := hP.q_eq.trans hP'.q_eq.symm
      have e2 := hP.r_eq.trans hP'.r_eq.symm
      simp only at e1 e2
      rw [e1, e2]
  have c2 : #B₂ ≤ #(FS P L) * Fintype.card P := by
    rw [← hc]
    refine card_le_card_of_injOn (fun t => (((dr t.1 t.2.1.1 t.2.1.2.2.1, ax t.1 t.2.1.1 t.2.1.2.1 t.2.2.1),
      t.2.1.1, t.2.1.2.2.1, t.2.2.2, t.2.1.2.1), t.2.1.2.2.2.2.1)) (fun t ht => ?_) ?_
    · exact mem_coe.2 (mem_product.2 ⟨mem_filter.2 ⟨mem_univ _, (mem_filter.1 ht).2⟩, mem_univ _⟩)
    · rintro ⟨l, ⟨p, p', q, q', r, r'⟩, C, p₂⟩ ht ⟨m, ⟨b, b', c, c', d, d'⟩, D, b₂⟩ ht' e
      obtain ⟨hP, hA⟩ := un (mem_filter.1 (mem_coe.1 ht)).1
      obtain ⟨hP', hA'⟩ := un (mem_filter.1 (mem_coe.1 ht')).1
      simp only [Prod.mk.injEq] at e
      obtain ⟨⟨⟨e1, e2⟩, rfl, rfl, rfl, rfl⟩, rfl⟩ := e
      obtain ⟨k1, k2, k3⟩ := rec2 hP hA
      obtain ⟨k1', k2', k3'⟩ := rec2 hP' hA'
      simp only at k1 k2 k3 k1' k2' k3'
      have e3 : dr l p p' = dr m p p' := by rw [k1, k1', e2]
      obtain rfl : l = m := by rw [k2, k2', e1, e3]
      obtain rfl : C = D := by rw [k3, k3', e2]
      have e1 := hP.q_eq.trans hP'.q_eq.symm
      have e2 := hP.r_eq.trans hP'.r_eq.symm
      simp only at e1 e2
      rw [e1, e2]
  have c3 : #B₃ ≤ #B₂ := by
    refine card_le_card_of_injOn (fun t => (t.1, (t.2.1.1, t.2.1.2.1, t.2.1.2.2.2.2.1, t.2.1.2.2.2.2.2,
      t.2.1.2.2.1, t.2.1.2.2.2.1), t.2.2)) (fun t ht => ?_) ?_
    · obtain ⟨h1, h2⟩ := mem_filter.1 ht
      obtain ⟨hP, hA⟩ := un h1
      have hne := (mem_filter.1 (mem_filter.1 h1).2.1).2.2
      refine mem_coe.2 (mem_filter.2 ⟨mem_filter.2 ⟨mem_univ _, mem_filter.2 ⟨mem_univ _, hP.swap, ?_⟩,
        hA.swap hP⟩, h2⟩)
      intro e
      refine hne ?_
      rw [dr_comm hP.qr, dr_comm hP.qr']; exact e
    · rintro ⟨l, ⟨p, p', q, q', r, r'⟩, C, p₂⟩ _ ⟨m, ⟨b, b', c, c', d, d'⟩, D, b₂⟩ _ e
      simp only [Prod.mk.injEq] at e ⊢
      tauto
  have c4 : #B₄ ≤ #(FS P L) * Fintype.card P := by
    rw [← hc]
    refine card_le_card_of_injOn (fun t => (((cc t.1 t.2.1.1 t.2.1.2.1 t.2.2.1 t.2.2.2, t.1), t.2.2.2, t.2.1.2.1,
      img t.2.2.1 t.1 t.2.1.1 t.2.2.2 t.2.1.2.2.1, img t.2.2.1 t.1 t.2.1.1 t.2.2.2 t.2.1.2.2.2.2.1), t.2.2.1))
      (fun t ht => ?_) ?_
    · exact mem_coe.2 (mem_product.2 ⟨mem_filter.2 ⟨mem_univ _, (mem_filter.1 ht).2⟩, mem_univ _⟩)
    · rintro ⟨l, ⟨p, p', q, q', r, r'⟩, C, p₂⟩ ht ⟨m, ⟨b, b', c, c', d, d'⟩, D, b₂⟩ ht' e
      obtain ⟨hP, hA⟩ := un (mem_filter.1 (mem_coe.1 ht)).1
      obtain ⟨hP', hA'⟩ := un (mem_filter.1 (mem_coe.1 ht')).1
      obtain ⟨k1, k2, k3, k4⟩ := rec4 hP hA
      obtain ⟨k1', k2', k3', k4'⟩ := rec4 hP' hA'
      simp only [Prod.mk.injEq] at e
      obtain ⟨⟨⟨e1, e2⟩, e3, e4, e5, e6⟩, e7⟩ := e
      simp only at k1 k2 k3 k4 k1' k2' k3' k4' hP hP'
      have e8 : dr l p p' = dr m b b' := by rw [k1, k1', e1, e2, e7]
      have e9 : p = b := by rw [k2, k2', e8, e7, e3, e4]
      have e10 : q = c := by rw [k3, k3', e5, e7, e2, e3, e9]
      have e11 : r = d := by rw [k4, k4', e6, e7, e2, e3, e9]
      subst e2 e3 e4 e7 e9 e10 e11
      have e1 := hP.q_eq.trans hP'.q_eq.symm
      have e2 := hP.r_eq.trans hP'.r_eq.symm
      rw [e1, e2]
  have h1 := (card_le_card h0).trans (card_union_le _ _)
  have h2 := card_union_le B₁ B₂
  have h3 := card_union_le B₃ B₄
  omega

end

end DesarguesGap

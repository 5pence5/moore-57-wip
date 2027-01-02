import Planes.Exchange

/-!
# Failures of Desargues' theorem, in the usual words
-/

open Configuration Function
open scoped Classical

namespace Planes
universe u

/-- Two triangles `A` and `B` in perspective from a centre `O`. The lines `m i` through `O` are different and contain
`A i` and `B i`, which are different from each other and from `O`. Neither triangle lies on a line. The sides
opposite to `A k` and `B k` are `a k` and `b k`, and `C k` is on both. -/
@[ext] structure Perspective (P L : Type u) [Membership P L] where
  O : P
  m : Fin 3 → L
  A : Fin 3 → P
  B : Fin 3 → P
  a : Fin 3 → L
  b : Fin 3 → L
  C : Fin 3 → P
  O_mem : ∀ i, O ∈ m i
  A_mem : ∀ i, A i ∈ m i
  B_mem : ∀ i, B i ∈ m i
  A_side : ∀ i k, i ≠ k → A i ∈ a k
  B_side : ∀ i k, i ≠ k → B i ∈ b k
  C_a : ∀ k, C k ∈ a k
  C_b : ∀ k, C k ∈ b k
  m_inj : Injective m
  A_ne : ∀ i, A i ≠ O
  B_ne : ∀ i, B i ≠ O
  AB_ne : ∀ i, A i ≠ B i
  A_tri : ¬ ∃ l : L, ∀ i, A i ∈ l
  B_tri : ¬ ∃ l : L, ∀ i, B i ∈ l

/-- The corresponding sides meet on a line. -/
def Perspective.Closes {P L : Type u} [Membership P L] (T : Perspective P L) : Prop := ∃ l : L, ∀ k, T.C k ∈ l

/-- **Desargues' theorem holds in the plane.** -/
def Desarguesian (P L : Type u) [Membership P L] : Prop := ∀ T : Perspective P L, T.Closes

/-- The number of pairs of triangles in perspective for which Desargues' theorem fails. -/
noncomputable def failures (P L : Type u) [Membership P L] : ℕ := Nat.card {T : Perspective P L // ¬ T.Closes}

section
variable {P L : Type u} [Membership P L] [ProjectivePlane P L] [Fintype P] [Fintype L]

theorem exists_line (p q : P) : ∃ l : L, p ∈ l ∧ q ∈ l := by
  by_contra h
  push Not at h
  have h1 := lines_two (L := L) p q
  rw [Finset.sum_eq_zero fun l _ => ite_eq_right fun h' => h l h'.1 h'.2] at h1
  have : (0 : ℤ) ≤ ProjectivePlane.order P L * if p = q then 1 else 0 := by positivity
  omega

omit [Fintype P] [Fintype L] in
/-- Two different lines have at most one common point. -/
theorem pt_eq {p q : P} {l k : L} (hlk : l ≠ k) (h1 : p ∈ l) (h2 : p ∈ k) (h3 : q ∈ l) (h4 : q ∈ k) : p = q :=
  (Nondegenerate.eq_or_eq h1 h3 h2 h4).resolve_right hlk

omit [Fintype P] [Fintype L] in
theorem ln_eq {p q : P} {l k : L} (hpq : p ≠ q) (h1 : p ∈ l) (h2 : q ∈ l) (h3 : p ∈ k) (h4 : q ∈ k) : l = k :=
  (Nondegenerate.eq_or_eq h1 h2 h3 h4).resolve_left hpq

/-- If two of the lines through the centre are equal, the three points are on a line. First case. -/
theorem col_of_eq₁ {m ai aj ak bi bj bk : L} {Ai Aj Ak Bi Bk Ci Cj Ck : P}
    (hAi : Ai ∈ m) (hAj : Aj ∈ m) (hBi : Bi ∈ m)
    (h1 : Ai ∈ ak) (h2 : Aj ∈ ak) (h3 : Aj ∈ ai) (h4 : Ak ∈ ai) (h5 : Ai ∈ aj) (h6 : Ak ∈ aj)
    (k1 : Bi ∈ bk) (k3 : Bi ∈ bi) (k4 : Bk ∈ bi) (k5 : Bi ∈ bj) (k6 : Bk ∈ bj)
    (c1 : Ci ∈ ai) (c2 : Cj ∈ aj) (c3 : Ck ∈ ak) (d1 : Ci ∈ bi) (d2 : Cj ∈ bj) (d3 : Ck ∈ bk)
    (si : ai ≠ bi) (sk : ak ≠ bk) (hA : ¬ (Ai = Aj ∧ Aj = Ak)) (hB : Bi ≠ Bk) :
    ∃ l : L, Ci ∈ l ∧ Cj ∈ l ∧ Ck ∈ l := by
  have hb : bi = bj := ln_eq hB k3 k4 k5 k6
  subst hb
  by_cases hk : ak = m
  · subst hk
    have : Ck = Bi := pt_eq sk c3 d3 hBi k1
    exact ⟨bi, d1, d2, this ▸ k3⟩
  · have hAA : Ai = Aj := pt_eq hk h1 hAi h2 hAj
    subst hAA
    have ha : ai = aj := ln_eq (fun h => hA ⟨rfl, h⟩) h3 h4 h5 h6
    subst ha
    have : Ci = Cj := pt_eq si c1 d1 c2 d2
    obtain ⟨l, hl, hl'⟩ := exists_line (L := L) Ci Ck
    exact ⟨l, hl, this ▸ hl, hl'⟩

theorem col_of_eq {m ai aj ak bi bj bk : L} {Ai Aj Ak Bi Bj Bk Ci Cj Ck : P}
    (hAi : Ai ∈ m) (hAj : Aj ∈ m) (hBi : Bi ∈ m) (hBj : Bj ∈ m)
    (h1 : Ai ∈ ak) (h2 : Aj ∈ ak) (h3 : Aj ∈ ai) (h4 : Ak ∈ ai) (h5 : Ai ∈ aj) (h6 : Ak ∈ aj)
    (k1 : Bi ∈ bk) (k2 : Bj ∈ bk) (k3 : Bj ∈ bi) (k4 : Bk ∈ bi) (k5 : Bi ∈ bj) (k6 : Bk ∈ bj)
    (c1 : Ci ∈ ai) (c2 : Cj ∈ aj) (c3 : Ck ∈ ak) (d1 : Ci ∈ bi) (d2 : Cj ∈ bj) (d3 : Ck ∈ bk)
    (si : ai ≠ bi) (sk : ak ≠ bk) (hA : ¬ (Ai = Aj ∧ Aj = Ak)) (hB : ¬ (Bi = Bj ∧ Bj = Bk)) :
    ∃ l : L, Ci ∈ l ∧ Cj ∈ l ∧ Ck ∈ l := by
  by_cases hb : Bi = Bj
  · subst hb
    exact col_of_eq₁ hAi hAj hBi h1 h2 h3 h4 h5 h6 k1 k3 k4 k5 k6 c1 c2 c3 d1 d2 d3 si sk hA fun h => hB ⟨rfl, h⟩
  · by_cases ha : Ai = Aj
    · subst ha
      exact col_of_eq₁ hBi hBj hAi k1 k2 k3 k4 k5 k6 h1 h3 h4 h5 h6 d1 d2 d3 c1 c2 c3 si.symm sk.symm hB
        fun h => hA ⟨rfl, h⟩
    · exact absurd ((ln_eq ha h1 h2 hAi hAj).trans (ln_eq hb hBi hBj k1 k2)) sk

/-- If a vertex is the centre, the three points are on a line. -/
theorem col_of_centre {mj mk ai aj ak bi bj bk : L} {O Aj Ak Bj Bk Ci Cj Ck : P}
    (oj : O ∈ mj) (ok : O ∈ mk) (hAj : Aj ∈ mj) (hAk : Ak ∈ mk) (hBj : Bj ∈ mj) (hBk : Bk ∈ mk)
    (h1 : O ∈ ak) (h2 : Aj ∈ ak) (h3 : Aj ∈ ai) (h4 : Ak ∈ ai) (h5 : O ∈ aj) (h6 : Ak ∈ aj)
    (k2 : Bj ∈ bk) (k3 : Bj ∈ bi) (k4 : Bk ∈ bi) (k6 : Bk ∈ bj)
    (c1 : Ci ∈ ai) (c2 : Cj ∈ aj) (c3 : Ck ∈ ak) (d1 : Ci ∈ bi) (d2 : Cj ∈ bj) (d3 : Ck ∈ bk)
    (si : ai ≠ bi) (sj : aj ≠ bj) (sk : ak ≠ bk) (hA : ¬ (O = Aj ∧ Aj = Ak)) :
    ∃ l : L, Ci ∈ l ∧ Cj ∈ l ∧ Ck ∈ l := by
  by_cases hj : O = Aj
  · subst hj
    have hk : O ≠ Ak := fun h => hA ⟨rfl, h⟩
    have e1 : aj = mk := ln_eq hk h5 h6 ok hAk
    have e2 : ai = mk := ln_eq hk h3 h4 ok hAk
    subst e1; subst e2
    have g1 : Cj = Bk := pt_eq sj c2 d2 hBk k6
    have g2 : Ci = Bk := pt_eq si c1 d1 hBk k4
    obtain ⟨l, hl, hl'⟩ := exists_line (L := L) Bk Ck
    exact ⟨l, g2 ▸ hl, g1 ▸ hl, hl'⟩
  · have e1 : ak = mj := ln_eq hj h1 h2 oj hAj
    subst e1
    have g1 : Ck = Bj := pt_eq sk c3 d3 hBj k2
    by_cases hk : O = Ak
    · subst hk
      have e2 : ai = ak := ln_eq hj h4 h3 oj hAj
      subst e2
      have g2 : Ci = Bj := pt_eq si c1 d1 hBj k3
      obtain ⟨l, hl, hl'⟩ := exists_line (L := L) Bj Cj
      exact ⟨l, g2 ▸ hl, hl', g1 ▸ hl⟩
    · have e2 : aj = mk := ln_eq hk h5 h6 ok hAk
      subst e2
      have g2 : Cj = Bk := pt_eq sj c2 d2 hBk k6
      exact ⟨bi, d1, g2 ▸ k4, g1 ▸ k3⟩

/-- If two corresponding vertices are equal, the three points are on a line. -/
theorem col_of_vertex {aj ak bj bk : L} {X Ci Cj Ck : P} (h1 : X ∈ ak) (h5 : X ∈ aj) (k1 : X ∈ bk) (k5 : X ∈ bj)
    (c2 : Cj ∈ aj) (c3 : Ck ∈ ak) (d2 : Cj ∈ bj) (d3 : Ck ∈ bk) (sj : aj ≠ bj) (sk : ak ≠ bk) :
    ∃ l : L, Ci ∈ l ∧ Cj ∈ l ∧ Ck ∈ l := by
  obtain ⟨l, hl, hl'⟩ := exists_line (L := L) X Ci
  exact ⟨l, hl', pt_eq sj h5 k5 c2 d2 ▸ hl, pt_eq sk h1 k1 c3 d3 ▸ hl⟩

omit [ProjectivePlane P L] [Fintype P] [Fintype L] in
theorem sat_openP {s : Asg P L} : Sat openP s ↔ s.1 0 ∈ s.2 0 ∧ s.1 0 ∈ s.2 1 ∧ s.1 0 ∈ s.2 2 ∧ s.1 1 ∈ s.2 0 ∧ s.1 1 ∈ s.2 4 ∧ s.1 1 ∈ s.2 5 ∧
    s.1 2 ∈ s.2 1 ∧ s.1 2 ∈ s.2 3 ∧ s.1 2 ∈ s.2 5 ∧ s.1 3 ∈ s.2 2 ∧ s.1 3 ∈ s.2 3 ∧ s.1 3 ∈ s.2 4 ∧ s.1 4 ∈ s.2 0 ∧ s.1 4 ∈ s.2 7 ∧ s.1 4 ∈ s.2 8 ∧ s.1 5 ∈ s.2 1 ∧ s.1 5 ∈ s.2 6 ∧ s.1 5 ∈ s.2 8 ∧ s.1 6 ∈ s.2 2 ∧ s.1 6 ∈ s.2 6 ∧ s.1 6 ∈ s.2 7 ∧ s.1 7 ∈ s.2 3 ∧ s.1 7 ∈ s.2 6 ∧ s.1 8 ∈ s.2 4 ∧ s.1 8 ∈ s.2 7 ∧ s.1 9 ∈ s.2 5 ∧ s.1 9 ∈ s.2 8 := by
  constructor
  · intro h
    exact ⟨h 0 0 (by decide +kernel), h 0 1 (by decide +kernel), h 0 2 (by decide +kernel), h 1 0 (by decide +kernel), h 1 4 (by decide +kernel), h 1 5 (by decide +kernel), h 2 1 (by decide +kernel), h 2 3 (by decide +kernel), h 2 5 (by decide +kernel), h 3 2 (by decide +kernel), h 3 3 (by decide +kernel), h 3 4 (by decide +kernel), h 4 0 (by decide +kernel), h 4 7 (by decide +kernel), h 4 8 (by decide +kernel), h 5 1 (by decide +kernel), h 5 6 (by decide +kernel), h 5 8 (by decide +kernel), h 6 2 (by decide +kernel), h 6 6 (by decide +kernel), h 6 7 (by decide +kernel), h 7 3 (by decide +kernel), h 7 6 (by decide +kernel), h 8 4 (by decide +kernel), h 8 7 (by decide +kernel), h 9 5 (by decide +kernel), h 9 8 (by decide +kernel)⟩
  · rintro ⟨h0_0, h0_1, h0_2, h1_0, h1_4, h1_5, h2_1, h2_3, h2_5, h3_2, h3_3, h3_4, h4_0, h4_7, h4_8, h5_1, h5_6, h5_8, h6_2, h6_6, h6_7, h7_3, h7_6, h8_4, h8_7, h9_5, h9_8⟩ ⟨i, hi⟩ ⟨j, hj⟩ hij
    simp only [openP, List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hij
    rcases hij with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact h0_0
    · exact h0_1
    · exact h0_2
    · exact h1_0
    · exact h1_4
    · exact h1_5
    · exact h2_1
    · exact h2_3
    · exact h2_5
    · exact h3_2
    · exact h3_3
    · exact h3_4
    · exact h4_0
    · exact h4_7
    · exact h4_8
    · exact h5_1
    · exact h5_6
    · exact h5_8
    · exact h6_2
    · exact h6_6
    · exact h6_7
    · exact h7_3
    · exact h7_6
    · exact h8_4
    · exact h8_7
    · exact h9_5
    · exact h9_8

/-- A choice that fails is nondegenerate. -/
theorem nondegenerate {s : Asg P L} (h : Fail s) :
    (s.2 0 ≠ s.2 1 ∧ s.2 0 ≠ s.2 2 ∧ s.2 1 ≠ s.2 2) ∧ (s.1 1 ≠ s.1 0 ∧ s.1 2 ≠ s.1 0 ∧ s.1 3 ≠ s.1 0) ∧
    (s.1 4 ≠ s.1 0 ∧ s.1 5 ≠ s.1 0 ∧ s.1 6 ≠ s.1 0) ∧ (s.1 1 ≠ s.1 4 ∧ s.1 2 ≠ s.1 5 ∧ s.1 3 ≠ s.1 6) ∧
    (¬ ∃ l : L, s.1 1 ∈ l ∧ s.1 2 ∈ l ∧ s.1 3 ∈ l) ∧ ¬ ∃ l : L, s.1 4 ∈ l ∧ s.1 5 ∈ l ∧ s.1 6 ∈ l := by
  obtain ⟨⟨hs, hd⟩, hn⟩ := h
  obtain ⟨h0_0, h0_1, h0_2, h1_0, h1_4, h1_5, h2_1, h2_3, h2_5, h3_2, h3_3, h3_4, h4_0, h4_7, h4_8, h5_1, h5_6, h5_8, h6_2, h6_6, h6_7, h7_3, h7_6, h8_4, h8_7, h9_5, h9_8⟩ := sat_openP.1 hs
  have hd' : ((((True ∧ s.1 4 ≠ s.1 5) ∧ s.1 1 ≠ s.1 2) ∧ s.2 5 ≠ s.2 8) ∧ s.2 4 ≠ s.2 7) ∧ s.2 3 ≠ s.2 6 := hd
  obtain ⟨⟨⟨⟨⟨-, sB⟩, sA⟩, s2⟩, s1⟩, s0⟩ := hd'
  have m01 : s.2 0 ≠ s.2 1 := by
    intro e
    obtain ⟨l, u, v, w⟩ := col_of_eq (Ai := s.1 1) (Aj := s.1 2) (Ak := s.1 3) (Bi := s.1 4) (Bj := s.1 5) (Bk := s.1 6)
      h1_0 (e ▸ h2_1) h4_0 (e ▸ h5_1)
      h1_5 h2_5 h2_3 h3_3 h1_4 h3_4
      h4_8 h5_8 h5_6 h6_6 h4_7 h6_7
      h7_3 h8_4 h9_5 h7_6 h8_7 h9_8 s0 s2 (fun h => sA h.1) (fun h => sB h.1)
    exact hn ⟨l, u, v, w⟩
  have m02 : s.2 0 ≠ s.2 2 := by
    intro e
    obtain ⟨l, u, v, w⟩ := col_of_eq (Ai := s.1 1) (Aj := s.1 3) (Ak := s.1 2) (Bi := s.1 4) (Bj := s.1 6) (Bk := s.1 5)
      h1_0 (e ▸ h3_2) h4_0 (e ▸ h6_2)
      h1_4 h3_4 h3_3 h2_3 h1_5 h2_5
      h4_7 h6_7 h6_6 h5_6 h4_8 h5_8
      h7_3 h9_5 h8_4 h7_6 h9_8 h8_7 s0 s1 (fun h => sA (h.1.trans h.2)) (fun h => sB (h.1.trans h.2))
    exact hn ⟨l, u, w, v⟩
  have m12 : s.2 1 ≠ s.2 2 := by
    intro e
    obtain ⟨l, u, v, w⟩ := col_of_eq (Ai := s.1 2) (Aj := s.1 3) (Ak := s.1 1) (Bi := s.1 5) (Bj := s.1 6) (Bk := s.1 4)
      h2_1 (e ▸ h3_2) h5_1 (e ▸ h6_2)
      h2_3 h3_3 h3_4 h1_4 h2_5 h1_5
      h5_6 h6_6 h6_7 h4_7 h5_8 h4_8
      h8_4 h9_5 h7_3 h8_7 h9_8 h7_6 s1 s0 (fun h => sA (h.1.trans h.2).symm) (fun h => sB (h.1.trans h.2).symm)
    exact hn ⟨l, w, u, v⟩
  have AO0 : s.1 1 ≠ s.1 0 := by
    intro e
    obtain ⟨l, u, v, w⟩ := col_of_centre (O := s.1 0) (Aj := s.1 2) (Ak := s.1 3) (Bj := s.1 5) (Bk := s.1 6)
      h0_1 h0_2 h2_1 h3_2 h5_1 h6_2
      (e ▸ h1_5) h2_5 h2_3 h3_3 (e ▸ h1_4) h3_4
      h5_8 h5_6 h6_6 h6_7
      h7_3 h8_4 h9_5 h7_6 h8_7 h9_8 s0 s1 s2 
      (fun h => absurd (⟨e.trans h.1, h.2⟩ : s.1 1 = s.1 2 ∧ s.1 2 = s.1 3) (fun h => sA h.1))
    exact hn ⟨l, u, v, w⟩
  have AO1 : s.1 2 ≠ s.1 0 := by
    intro e
    obtain ⟨l, u, v, w⟩ := col_of_centre (O := s.1 0) (Aj := s.1 1) (Ak := s.1 3) (Bj := s.1 4) (Bk := s.1 6)
      h0_0 h0_2 h1_0 h3_2 h4_0 h6_2
      (e ▸ h2_5) h1_5 h1_4 h3_4 (e ▸ h2_3) h3_3
      h4_8 h4_7 h6_7 h6_6
      h8_4 h7_3 h9_5 h8_7 h7_6 h9_8 s1 s0 s2 
      (fun h => absurd (⟨e.trans h.1, h.2⟩ : s.1 2 = s.1 1 ∧ s.1 1 = s.1 3) (fun h => sA h.1.symm))
    exact hn ⟨l, v, u, w⟩
  have AO2 : s.1 3 ≠ s.1 0 := by
    intro e
    obtain ⟨l, u, v, w⟩ := col_of_centre (O := s.1 0) (Aj := s.1 1) (Ak := s.1 2) (Bj := s.1 4) (Bk := s.1 5)
      h0_0 h0_1 h1_0 h2_1 h4_0 h5_1
      (e ▸ h3_4) h1_4 h1_5 h2_5 (e ▸ h3_3) h2_3
      h4_7 h4_8 h5_8 h5_6
      h9_5 h7_3 h8_4 h9_8 h7_6 h8_7 s2 s0 s1 
      (fun h => absurd (⟨e.trans h.1, h.2⟩ : s.1 3 = s.1 1 ∧ s.1 1 = s.1 2) (fun h => sA h.2))
    exact hn ⟨l, v, w, u⟩
  have BO0 : s.1 4 ≠ s.1 0 := by
    intro e
    obtain ⟨l, u, v, w⟩ := col_of_centre (O := s.1 0) (Aj := s.1 5) (Ak := s.1 6) (Bj := s.1 2) (Bk := s.1 3)
      h0_1 h0_2 h5_1 h6_2 h2_1 h3_2
      (e ▸ h4_8) h5_8 h5_6 h6_6 (e ▸ h4_7) h6_7
      h2_5 h2_3 h3_3 h3_4
      h7_6 h8_7 h9_8 h7_3 h8_4 h9_5 s0.symm s1.symm s2.symm 
      (fun h => absurd (⟨e.trans h.1, h.2⟩ : s.1 4 = s.1 5 ∧ s.1 5 = s.1 6) (fun h => sB h.1))
    exact hn ⟨l, u, v, w⟩
  have BO1 : s.1 5 ≠ s.1 0 := by
    intro e
    obtain ⟨l, u, v, w⟩ := col_of_centre (O := s.1 0) (Aj := s.1 4) (Ak := s.1 6) (Bj := s.1 1) (Bk := s.1 3)
      h0_0 h0_2 h4_0 h6_2 h1_0 h3_2
      (e ▸ h5_8) h4_8 h4_7 h6_7 (e ▸ h5_6) h6_6
      h1_5 h1_4 h3_4 h3_3
      h8_7 h7_6 h9_8 h8_4 h7_3 h9_5 s1.symm s0.symm s2.symm 
      (fun h => absurd (⟨e.trans h.1, h.2⟩ : s.1 5 = s.1 4 ∧ s.1 4 = s.1 6) (fun h => sB h.1.symm))
    exact hn ⟨l, v, u, w⟩
  have BO2 : s.1 6 ≠ s.1 0 := by
    intro e
    obtain ⟨l, u, v, w⟩ := col_of_centre (O := s.1 0) (Aj := s.1 4) (Ak := s.1 5) (Bj := s.1 1) (Bk := s.1 2)
      h0_0 h0_1 h4_0 h5_1 h1_0 h2_1
      (e ▸ h6_7) h4_7 h4_8 h5_8 (e ▸ h6_6) h5_6
      h1_4 h1_5 h2_5 h2_3
      h9_8 h7_6 h8_7 h9_5 h7_3 h8_4 s2.symm s0.symm s1.symm 
      (fun h => absurd (⟨e.trans h.1, h.2⟩ : s.1 6 = s.1 4 ∧ s.1 4 = s.1 5) (fun h => sB h.2))
    exact hn ⟨l, v, w, u⟩
  have AB0 : s.1 1 ≠ s.1 4 := by
    intro e
    obtain ⟨l, u, v, w⟩ := col_of_vertex (X := s.1 1) (Ci := s.1 7) h1_5 h1_4 (e ▸ h4_8) (e ▸ h4_7) h8_4 h9_5 h8_7 h9_8 s1 s2
    exact hn ⟨l, u, v, w⟩
  have AB1 : s.1 2 ≠ s.1 5 := by
    intro e
    obtain ⟨l, u, v, w⟩ := col_of_vertex (X := s.1 2) (Ci := s.1 8) h2_5 h2_3 (e ▸ h5_8) (e ▸ h5_6) h7_3 h9_5 h7_6 h9_8 s0 s2
    exact hn ⟨l, v, u, w⟩
  have AB2 : s.1 3 ≠ s.1 6 := by
    intro e
    obtain ⟨l, u, v, w⟩ := col_of_vertex (X := s.1 3) (Ci := s.1 9) h3_4 h3_3 (e ▸ h6_7) (e ▸ h6_6) h7_3 h8_4 h7_6 h8_7 s0 s1
    exact hn ⟨l, v, w, u⟩
  have triA : ¬ ∃ l : L, s.1 1 ∈ l ∧ s.1 2 ∈ l ∧ s.1 3 ∈ l := by
    rintro ⟨l, u, v, w⟩
    have n01 : s.1 1 ≠ s.1 2 := fun e => m01 (ln_eq AO1.symm h0_0 (e ▸ h1_0) h0_1 h2_1)
    have n02 : s.1 1 ≠ s.1 3 := fun e => m02 (ln_eq AO2.symm h0_0 (e ▸ h1_0) h0_2 h3_2)
    have n12 : s.1 2 ≠ s.1 3 := fun e => m12 (ln_eq AO2.symm h0_1 (e ▸ h2_1) h0_2 h3_2)
    have e0 : s.2 3 = l := ln_eq n12 h2_3 h3_3 v w
    have e1 : s.2 4 = l := ln_eq n02 h1_4 h3_4 u w
    have e2 : s.2 5 = l := ln_eq n01 h1_5 h2_5 u v
    exact hn ⟨l, e0 ▸ h7_3, e1 ▸ h8_4, e2 ▸ h9_5⟩
  have triB : ¬ ∃ l : L, s.1 4 ∈ l ∧ s.1 5 ∈ l ∧ s.1 6 ∈ l := by
    rintro ⟨l, u, v, w⟩
    have n01 : s.1 4 ≠ s.1 5 := fun e => m01 (ln_eq BO1.symm h0_0 (e ▸ h4_0) h0_1 h5_1)
    have n02 : s.1 4 ≠ s.1 6 := fun e => m02 (ln_eq BO2.symm h0_0 (e ▸ h4_0) h0_2 h6_2)
    have n12 : s.1 5 ≠ s.1 6 := fun e => m12 (ln_eq BO2.symm h0_1 (e ▸ h5_1) h0_2 h6_2)
    have e0 : s.2 6 = l := ln_eq n12 h5_6 h6_6 v w
    have e1 : s.2 7 = l := ln_eq n02 h4_7 h6_7 u w
    have e2 : s.2 8 = l := ln_eq n01 h4_8 h5_8 u v
    exact hn ⟨l, e0 ▸ h7_6, e1 ▸ h8_7, e2 ▸ h9_8⟩
  exact ⟨⟨m01, m02, m12⟩, ⟨AO0, AO1, AO2⟩, ⟨BO0, BO1, BO2⟩, ⟨AB0, AB1, AB2⟩, triA, triB⟩

/-- The pair of triangles in a choice that fails. -/
def toPersp (s : Asg P L) (h : Fail s) : Perspective P L where
  O := s.1 0
  m := ![s.2 0, s.2 1, s.2 2]
  A := ![s.1 1, s.1 2, s.1 3]
  B := ![s.1 4, s.1 5, s.1 6]
  a := ![s.2 3, s.2 4, s.2 5]
  b := ![s.2 6, s.2 7, s.2 8]
  C := ![s.1 7, s.1 8, s.1 9]
  O_mem i := by have := sat_openP.1 h.1.1; fin_cases i <;> simp <;> tauto
  A_mem i := by have := sat_openP.1 h.1.1; fin_cases i <;> simp <;> tauto
  B_mem i := by have := sat_openP.1 h.1.1; fin_cases i <;> simp <;> tauto
  A_side i k hik := by have := sat_openP.1 h.1.1; fin_cases i <;> fin_cases k <;> simp at hik ⊢ <;> tauto
  B_side i k hik := by have := sat_openP.1 h.1.1; fin_cases i <;> fin_cases k <;> simp at hik ⊢ <;> tauto
  C_a i := by have := sat_openP.1 h.1.1; fin_cases i <;> simp <;> tauto
  C_b i := by have := sat_openP.1 h.1.1; fin_cases i <;> simp <;> tauto
  m_inj i k hik := by
    obtain ⟨⟨h1, h2, h3⟩, -⟩ := nondegenerate h
    fin_cases i <;> fin_cases k <;> simp_all [eq_comm]
  A_ne i := by obtain ⟨-, h1, -⟩ := nondegenerate h; fin_cases i <;> simp <;> tauto
  B_ne i := by obtain ⟨-, -, h1, -⟩ := nondegenerate h; fin_cases i <;> simp <;> tauto
  AB_ne i := by obtain ⟨-, -, -, h1, -⟩ := nondegenerate h; fin_cases i <;> simp <;> tauto
  A_tri := by
    obtain ⟨-, -, -, -, h1, -⟩ := nondegenerate h
    rintro ⟨l, hl⟩; exact h1 ⟨l, hl 0, hl 1, hl 2⟩
  B_tri := by
    obtain ⟨-, -, -, -, -, h1⟩ := nondegenerate h
    rintro ⟨l, hl⟩; exact h1 ⟨l, hl 0, hl 1, hl 2⟩

theorem toPersp_not_closes (s : Asg P L) (h : Fail s) : ¬ (toPersp s h).Closes := by
  rintro ⟨l, hl⟩; exact h.2 ⟨l, hl 0, hl 1, hl 2⟩

def ofPersp (T : Perspective P L) (r : Fin 6 → P) (q : Fin 7 → L) : Asg P L :=
  (![T.O, T.A 0, T.A 1, T.A 2, T.B 0, T.B 1, T.B 2, T.C 0, T.C 1, T.C 2, r 0, r 1, r 2, r 3, r 4, r 5],
   ![T.m 0, T.m 1, T.m 2, T.a 0, T.a 1, T.a 2, T.b 0, T.b 1, T.b 2, q 0, q 1, q 2, q 3, q 4, q 5, q 6])

omit [Fintype P] [Fintype L] in
theorem ofPersp_fail {T : Perspective P L} (hT : ¬ T.Closes) (r : Fin 6 → P) (q : Fin 7 → L) :
    Fail (ofPersp T r q) := by
  have side : ∀ k, T.a k ≠ T.b k := by
    intro k e
    obtain ⟨i, j, hik, hjk, hij⟩ : ∃ i j : Fin 3, i ≠ k ∧ j ≠ k ∧ i ≠ j := by clear e; revert k; decide
    have e1 := ln_eq (T.AB_ne i) (T.A_side i k hik) (e ▸ T.B_side i k hik) (T.A_mem i) (T.B_mem i)
    have e2 := ln_eq (T.AB_ne j) (T.A_side j k hjk) (e ▸ T.B_side j k hjk) (T.A_mem j) (T.B_mem j)
    exact hij (T.m_inj (e1.symm.trans e2))
  have vert : ∀ X : Fin 3 → P, (∀ i, X i ∈ T.m i) → (∀ i, X i ≠ T.O) → X 0 ≠ X 1 := fun X h1 h2 e =>
    absurd (T.m_inj (ln_eq (h2 1).symm (T.O_mem 0) (e ▸ h1 0) (T.O_mem 1) (h1 1))) (by decide)
  refine ⟨⟨sat_openP.2 ?_, ?_⟩, fun ⟨l, h0, h1, h2⟩ => hT ⟨l, fun k => ?_⟩⟩
  · exact ⟨T.O_mem 0, T.O_mem 1, T.O_mem 2, T.A_mem 0, T.A_side 0 1 (by decide), T.A_side 0 2 (by decide), T.A_mem 1, T.A_side 1 0 (by decide), T.A_side 1 2 (by decide), T.A_mem 2, T.A_side 2 0 (by decide), T.A_side 2 1 (by decide), T.B_mem 0, T.B_side 0 1 (by decide), T.B_side 0 2 (by decide), T.B_mem 1, T.B_side 1 0 (by decide), T.B_side 1 2 (by decide), T.B_mem 2, T.B_side 2 0 (by decide), T.B_side 2 1 (by decide), T.C_a 0, T.C_b 0, T.C_a 1, T.C_b 1, T.C_a 2, T.C_b 2⟩
  · exact ⟨⟨⟨⟨⟨trivial, vert T.B T.B_mem T.B_ne⟩, vert T.A T.A_mem T.A_ne⟩, side 2⟩, side 1⟩, side 0⟩
  · fin_cases k
    exacts [h0, h1, h2]

def failEquiv : {s : Asg P L // Fail s} ≃ {T : Perspective P L // ¬ T.Closes} × (Fin 6 → P) × (Fin 7 → L) where
  toFun s := (⟨toPersp s.1 s.2, toPersp_not_closes _ _⟩, ![s.1.1 10, s.1.1 11, s.1.1 12, s.1.1 13, s.1.1 14, s.1.1 15],
    ![s.1.2 9, s.1.2 10, s.1.2 11, s.1.2 12, s.1.2 13, s.1.2 14, s.1.2 15])
  invFun t := ⟨ofPersp t.1.1 t.2.1 t.2.2, ofPersp_fail t.1.2 _ _⟩
  left_inv s := by
    refine Subtype.ext (Prod.ext (funext fun i => ?_) (funext fun i => ?_)) <;> fin_cases i <;> rfl
  right_inv t := by
    obtain ⟨⟨T, hT⟩, r, q⟩ := t
    refine Prod.ext (Subtype.ext ?_) (Prod.ext ?_ ?_)
    · apply Perspective.ext <;> first | rfl | (funext i; fin_cases i <;> rfl)
    · funext i; fin_cases i <;> rfl
    · funext i; fin_cases i <;> rfl

theorem cnt_fail : cnt P L Fail = failures P L * ((Fintype.card P : ℤ) ^ 6 * (Fintype.card L : ℤ) ^ 7) := by
  have h : cnt P L Fail = Fintype.card {s : Asg P L // Fail s} := by
    unfold cnt; rw [Finset.sum_boole, Fintype.card_subtype]
  rw [h, ← Nat.card_eq_fintype_card, Nat.card_congr failEquiv, Nat.card_prod, Nat.card_prod]
  unfold failures
  simp

theorem failures_eq_zero : failures P L = 0 ↔ Desarguesian P L := by
  have : Finite (Perspective P L) := Finite.of_injective
    (fun T => (T.O, T.m, T.A, T.B, T.a, T.b, T.C)) fun T T' h => by
      simp only [Prod.mk.injEq] at h
      exact Perspective.ext h.1 h.2.1 h.2.2.1 h.2.2.2.1 h.2.2.2.2.1 h.2.2.2.2.2.1 h.2.2.2.2.2.2
  unfold failures
  rw [Nat.card_eq_zero, or_iff_left (not_infinite_iff_finite.2 inferInstance), isEmpty_subtype]
  exact forall_congr' fun T => not_not
end

/-- **Main formula.** In two planes of one order, the number of homomorphisms from the cube (points to points and
lines to lines) plus the number of failures of Desargues' theorem is the same. So fewer failures mean more
homomorphisms, and the planes in which Desargues' theorem holds have the most. -/
theorem cube_add_failures {P L P' L' : Type u} [Membership P L] [ProjectivePlane P L] [Fintype P] [Fintype L]
    [Membership P' L'] [ProjectivePlane P' L'] [Fintype P'] [Fintype L']
    (ho : ProjectivePlane.order P L = ProjectivePlane.order P' L') :
    count P L cube + failures P L = count P' L' cube + failures P' L' := by
  have h := exchange ho
  rw [cnt_fail, cnt_fail, ← card_P_eq ho, ← card_L_eq ho] at h
  have hP := card_P_ne P L
  have hL := card_L_ne P L
  refine mul_left_cancel₀ (mul_ne_zero (pow_ne_zero 6 hP) (pow_ne_zero 7 hL)) ?_
  linear_combination h

/-- A plane and its dual have equally many failures. -/
theorem failures_dual (P L : Type u) [Membership P L] [ProjectivePlane P L] [Fintype P] [Fintype L] :
    failures (Dual L) (Dual P) = failures P L := by
  have h := cube_add_failures (P := P) (L := L) (P' := Dual L) (L' := Dual P) (ProjectivePlane.Dual.order P L).symm
  rw [cube_dual] at h
  exact_mod_cast (add_left_cancel h).symm

/-- Desargues' theorem holds in a plane if and only if it holds in the dual plane. -/
theorem desarguesian_dual (P L : Type u) [Membership P L] [ProjectivePlane P L] [Fintype P] [Fintype L] :
    Desarguesian (Dual L) (Dual P) ↔ Desarguesian P L := by
  rw [← failures_eq_zero, ← failures_eq_zero, failures_dual]

end Planes

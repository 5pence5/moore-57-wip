import Planes.Verify

/-!
# The chamfered cube counts the failures of Desargues' theorem

`cube` is the chamfered cube: 16 points, 16 lines, 48 incidences, six square faces and twelve hexagonal faces.
`openP` is the pattern of two triangles in perspective: the centre is point 0, the triangles are the points 1, 2, 3 and 4, 5, 6
on the lines 0, 1, 2 through the centre, their sides are the lines 3, 4, 5 and 6, 7, 8, and the points 7, 8, 9 are
the meeting points of corresponding sides. Desargues' theorem says that these three points lie on a line.
-/

open Configuration Function
open scoped Classical

namespace Planes
universe u

def cube : Pattern := [(0, 4), (0, 8), (0, 12), (1, 5), (1, 10), (1, 14), (2, 6), (2, 9), (2, 15), (3, 7), (3, 11), (3, 13), (4, 0), (4, 4), (4, 5),
  (5, 1), (5, 4), (5, 5), (6, 2), (6, 6), (6, 7), (7, 3), (7, 6), (7, 7), (8, 0), (8, 8), (8, 9), (9, 2), (9, 8), (9, 9),
  (10, 1), (10, 10), (10, 11), (11, 3), (11, 10), (11, 11), (12, 1), (12, 12), (12, 13), (13, 2), (13, 12), (13, 13), (14, 0), (14, 14), (14, 15), (15, 3), (15, 14), (15, 15)]

def openP : Pattern := [(0, 0), (0, 1), (0, 2), (1, 0), (1, 4), (1, 5), (2, 1), (2, 3), (2, 5), (3, 2), (3, 3), (3, 4), (4, 0), (4, 7), (4, 8), (5, 1), (5, 6), (5, 8), (6, 2), (6, 6), (6, 7), (7, 3), (7, 6), (8, 4), (8, 7), (9, 5), (9, 8)]

def desP : Pattern := openP ++ [(7, 9), (8, 9), (9, 9)]

/-! ### From the cube to the Desargues pattern -/

/-- Both identifications at a square face. -/
def both (x y l m : ℕ) (E : Pattern) : Pattern := mergeL l m (mergeP x y E)

/-- At a square face, only the pattern with both identifications can tell planes of one order apart. -/
theorem step {E : Pattern} {x y l m : Fin 16} (hxy : x ≠ y) (hlm : l ≠ m)
    (h1 : ((x : ℕ), (l : ℕ)) ∈ E) (h2 : ((x : ℕ), (m : ℕ)) ∈ E) (h3 : ((y : ℕ), (l : ℕ)) ∈ E)
    (h4 : ((y : ℕ), (m : ℕ)) ∈ E) (hb1 : Blind.{u} (mergeP x y E)) (hb2 : Blind.{u} (mergeL l m E))
    {P L P' L' : Type u} [Membership P L] [ProjectivePlane P L] [Fintype P] [Fintype L]
    [Membership P' L'] [ProjectivePlane P' L'] [Fintype P'] [Fintype L']
    (ho : ProjectivePlane.order P L = ProjectivePlane.order P' L') :
    (Fintype.card P * Fintype.card L : ℤ) * (count P L E - count P' L' E) =
      -(count P L (both x y l m E) - count P' L' (both x y l m E)) := by
  have e := count_c4 (P := P) (L := L) hxy hlm h1 h2 h3 h4
  have e' := count_c4 (P := P') (L := L') hxy hlm h1 h2 h3 h4
  rw [← hb1.eq P L P' L' ho, ← hb2.eq P L P' L' ho, ← card_L_eq ho, ← card_P_eq ho] at e'
  unfold both
  linear_combination e - e'

def last : Pattern := both 14 15 14 15 (both 12 13 12 13 (both 10 11 10 11 (both 8 9 8 9 (both 6 7 6 7 (both 4 5 4 5 cube)))))

theorem cube_to_last {P L P' L' : Type u} [Membership P L] [ProjectivePlane P L] [Fintype P] [Fintype L]
    [Membership P' L'] [ProjectivePlane P' L'] [Fintype P'] [Fintype L']
    (ho : ProjectivePlane.order P L = ProjectivePlane.order P' L') :
    (Fintype.card P * Fintype.card L : ℤ) ^ 6 * (count P L cube - count P' L' cube) =
      count P L last - count P' L' last := by
  have h0 : (Fintype.card P * Fintype.card L : ℤ) * (count P L cube - count P' L' cube) =
      -(count P L (both 4 5 4 5 cube) - count P' L' (both 4 5 4 5 cube)) :=
    step (E := cube) (x := 4) (y := 5) (l := 4) (m := 5) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide)
    (Blind.of_tree Data.tree_ok (Data.cubeQ.getD 0 ⟨0, 0, 0, false⟩) (by decide +kernel))
    (Blind.of_tree Data.tree_ok (Data.cubeQ.getD 1 ⟨0, 0, 0, false⟩) (by decide +kernel)) ho
  have h1 : (Fintype.card P * Fintype.card L : ℤ) * (count P L (both 4 5 4 5 cube) - count P' L' (both 4 5 4 5 cube)) =
      -(count P L (both 6 7 6 7 (both 4 5 4 5 cube)) - count P' L' (both 6 7 6 7 (both 4 5 4 5 cube))) :=
    step (E := (both 4 5 4 5 cube)) (x := 6) (y := 7) (l := 6) (m := 7) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide)
    (Blind.of_tree Data.tree_ok (Data.cubeQ.getD 2 ⟨0, 0, 0, false⟩) (by decide +kernel))
    (Blind.of_tree Data.tree_ok (Data.cubeQ.getD 3 ⟨0, 0, 0, false⟩) (by decide +kernel)) ho
  have h2 : (Fintype.card P * Fintype.card L : ℤ) * (count P L (both 6 7 6 7 (both 4 5 4 5 cube)) - count P' L' (both 6 7 6 7 (both 4 5 4 5 cube))) =
      -(count P L (both 8 9 8 9 (both 6 7 6 7 (both 4 5 4 5 cube))) - count P' L' (both 8 9 8 9 (both 6 7 6 7 (both 4 5 4 5 cube)))) :=
    step (E := (both 6 7 6 7 (both 4 5 4 5 cube))) (x := 8) (y := 9) (l := 8) (m := 9) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide)
    (Blind.of_tree Data.tree_ok (Data.cubeQ.getD 4 ⟨0, 0, 0, false⟩) (by decide +kernel))
    (Blind.of_tree Data.tree_ok (Data.cubeQ.getD 5 ⟨0, 0, 0, false⟩) (by decide +kernel)) ho
  have h3 : (Fintype.card P * Fintype.card L : ℤ) * (count P L (both 8 9 8 9 (both 6 7 6 7 (both 4 5 4 5 cube))) - count P' L' (both 8 9 8 9 (both 6 7 6 7 (both 4 5 4 5 cube)))) =
      -(count P L (both 10 11 10 11 (both 8 9 8 9 (both 6 7 6 7 (both 4 5 4 5 cube)))) - count P' L' (both 10 11 10 11 (both 8 9 8 9 (both 6 7 6 7 (both 4 5 4 5 cube))))) :=
    step (E := (both 8 9 8 9 (both 6 7 6 7 (both 4 5 4 5 cube)))) (x := 10) (y := 11) (l := 10) (m := 11) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide)
    (Blind.of_tree Data.tree_ok (Data.cubeQ.getD 6 ⟨0, 0, 0, false⟩) (by decide +kernel))
    (Blind.of_tree Data.tree_ok (Data.cubeQ.getD 7 ⟨0, 0, 0, false⟩) (by decide +kernel)) ho
  have h4 : (Fintype.card P * Fintype.card L : ℤ) * (count P L (both 10 11 10 11 (both 8 9 8 9 (both 6 7 6 7 (both 4 5 4 5 cube)))) - count P' L' (both 10 11 10 11 (both 8 9 8 9 (both 6 7 6 7 (both 4 5 4 5 cube))))) =
      -(count P L (both 12 13 12 13 (both 10 11 10 11 (both 8 9 8 9 (both 6 7 6 7 (both 4 5 4 5 cube))))) - count P' L' (both 12 13 12 13 (both 10 11 10 11 (both 8 9 8 9 (both 6 7 6 7 (both 4 5 4 5 cube)))))) :=
    step (E := (both 10 11 10 11 (both 8 9 8 9 (both 6 7 6 7 (both 4 5 4 5 cube))))) (x := 12) (y := 13) (l := 12) (m := 13) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide)
    (Blind.of_tree Data.tree_ok (Data.cubeQ.getD 8 ⟨0, 0, 0, false⟩) (by decide +kernel))
    (Blind.of_tree Data.tree_ok (Data.cubeQ.getD 9 ⟨0, 0, 0, false⟩) (by decide +kernel)) ho
  have h5 : (Fintype.card P * Fintype.card L : ℤ) * (count P L (both 12 13 12 13 (both 10 11 10 11 (both 8 9 8 9 (both 6 7 6 7 (both 4 5 4 5 cube))))) - count P' L' (both 12 13 12 13 (both 10 11 10 11 (both 8 9 8 9 (both 6 7 6 7 (both 4 5 4 5 cube)))))) =
      -(count P L (both 14 15 14 15 (both 12 13 12 13 (both 10 11 10 11 (both 8 9 8 9 (both 6 7 6 7 (both 4 5 4 5 cube)))))) - count P' L' (both 14 15 14 15 (both 12 13 12 13 (both 10 11 10 11 (both 8 9 8 9 (both 6 7 6 7 (both 4 5 4 5 cube))))))) :=
    step (E := (both 12 13 12 13 (both 10 11 10 11 (both 8 9 8 9 (both 6 7 6 7 (both 4 5 4 5 cube)))))) (x := 14) (y := 15) (l := 14) (m := 15) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide)
    (Blind.of_tree Data.tree_ok (Data.cubeQ.getD 10 ⟨0, 0, 0, false⟩) (by decide +kernel))
    (Blind.of_tree Data.tree_ok (Data.cubeQ.getD 11 ⟨0, 0, 0, false⟩) (by decide +kernel)) ho
  unfold last
  set v : ℤ := Fintype.card P * Fintype.card L
  linear_combination v ^ 5 * h0 - v ^ 4 * h1 + v ^ 3 * h2 - v ^ 2 * h3 + v * h4 - h5

theorem last_eq_des (P L : Type u) [Membership P L] [Fintype P] [Fintype L] : count P L last = count P L desP :=
  count_relabel P L (f := nibF 0xf9e6d8c5b7a43210) (g := nibF 0xf5e2d4c1b3a09678)
    (okPerm_bijective (by decide +kernel)) (okPerm_bijective (by decide +kernel)) (by decide +kernel)

/-- The cube is its own dual. -/
theorem cube_dual (P L : Type u) [Membership P L] [Fintype P] [Fintype L] :
    count (Dual L) (Dual P) cube = count P L cube := by
  rw [← count_swap P L cube]
  exact (count_relabel (Dual L) (Dual P) (f := nibF 0xdcfeba9876543210) (g := nibF 0xdcfeba9876543210)
    (okPerm_bijective (by decide +kernel)) (okPerm_bijective (by decide +kernel)) (by decide +kernel)).symm

/-! ### Conditions that two points or two lines are different -/

/-- A pair of lines (`true`) or of points (`false`). -/
abbrev Pair := Bool × Fin 16 × Fin 16

def merge (q : Pair) (E : Pattern) : Pattern := if q.1 then mergeL q.2.1 q.2.2 E else mergeP q.2.1 q.2.2 E

section
variable {P L : Type u}

def Equal (q : Pair) (s : Asg P L) : Prop := if q.1 then s.2 q.2.1 = s.2 q.2.2 else s.1 q.2.1 = s.1 q.2.2

/-- All pairs in the list are different. -/
def Dist : List Pair → Asg P L → Prop
  | [], _ => True
  | q :: ps, s => Dist ps s ∧ ¬ Equal q s

/-- The second member of the pair `q` does not occur in the list. -/
def Fresh (q : Pair) (ps : List Pair) : Prop := ∀ r ∈ ps, r.1 = q.1 → r.2.1 ≠ q.2.2 ∧ r.2.2 ≠ q.2.2

instance (q : Pair) (ps : List Pair) : Decidable (Fresh q ps) := by unfold Fresh; infer_instance

/-- Identify the two members of the pair. -/
def ident (q : Pair) (s : Asg P L) : Asg P L :=
  if q.1 then (s.1, update s.2 q.2.2 (s.2 q.2.1)) else (update s.1 q.2.2 (s.1 q.2.1), s.2)

theorem dist_ident {q : Pair} {s : Asg P L} : ∀ {ps : List Pair}, Fresh q ps → (Dist ps (ident q s) ↔ Dist ps s)
  | [], _ => Iff.rfl
  | r :: ps, h => by
    have ih := dist_ident (s := s) (ps := ps) fun r hr => h r (List.mem_cons_of_mem _ hr)
    have h0 := h r List.mem_cons_self
    refine and_congr ih (not_congr ?_)
    obtain ⟨b, x, y⟩ := q
    obtain ⟨b', x', y'⟩ := r
    cases b <;> cases b' <;> simp_all [Equal, ident]

variable [Membership P L]

theorem sat_merge {q : Pair} {E : Pattern} {s : Asg P L} : Sat (merge q E) s ↔ Sat E (ident q s) := by
  obtain ⟨b, x, y⟩ := q
  cases b
  · exact sat_mergeP
  · exact sat_mergeL

variable [ProjectivePlane P L] [Fintype P] [Fintype L]

theorem cnt_ident {q : Pair} (hq : q.2.1 ≠ q.2.2) (Q : Asg P L → Prop) :
    (Fintype.card P : ℤ) * cnt P L (fun s => Q s ∧ Equal q s) = cnt P L fun s => Q (ident q s) := by
  obtain ⟨b, x, y⟩ := q
  cases b
  · exact cnt_mergeP hq Q
  · have : (Fintype.card P : ℤ) = Fintype.card L := by rw [card_P (P := P) (L := L), card_L (P := P) (L := L)]
    rw [this]; exact cnt_mergeL hq Q

/-- The number of choices that satisfy `E` with all pairs in `ps` different. -/
noncomputable def countD (P L : Type u) [Membership P L] [Fintype P] [Fintype L] (ps : List Pair) (E : Pattern) : ℤ :=
  cnt P L fun s => Sat E s ∧ Dist ps s

theorem countD_cons {q : Pair} {ps : List Pair} (hq : q.2.1 ≠ q.2.2) (hf : Fresh q ps) (E : Pattern) :
    (Fintype.card P : ℤ) * countD P L (q :: ps) E =
      Fintype.card P * countD P L ps E - countD P L ps (merge q E) := by
  have e := cnt_add_cnt_not (P := P) (L := L) (fun s => Sat E s ∧ Dist ps s) (Equal q)
  have e1 := cnt_ident (P := P) (L := L) hq fun s => Sat E s ∧ Dist ps s
  have e2 : countD P L (q :: ps) E = cnt P L (fun s => (Sat E s ∧ Dist ps s) ∧ ¬ Equal q s) :=
    cnt_congr fun s => and_assoc.symm
  have e3 : countD P L ps (merge q E) = cnt P L fun s => Sat E (ident q s) ∧ Dist ps (ident q s) :=
    cnt_congr fun s => and_congr sat_merge (dist_ident hf).symm
  rw [e2, e3, ← e1]
  unfold countD
  linear_combination -(Fintype.card P : ℤ) * e
end

/-- All patterns that arise by identifying some of the pairs. The first is `E`. -/
def quo : List Pair → Pattern → List Pattern
  | [], E => [E]
  | q :: ps, E => quo ps E ++ quo ps (merge q E)

def Good : List Pair → Prop
  | [] => True
  | q :: ps => q.2.1 ≠ q.2.2 ∧ Fresh q ps ∧ Good ps

instance instDecidableGood : ∀ ps : List Pair, Decidable (Good ps)
  | [] => inferInstanceAs (Decidable True)
  | q :: ps => by have := instDecidableGood ps; unfold Good; infer_instance

section
variable {P L P' L' : Type u} [Membership P L] [ProjectivePlane P L] [Fintype P] [Fintype L]
    [Membership P' L'] [ProjectivePlane P' L'] [Fintype P'] [Fintype L']

theorem countD_blind (ho : ProjectivePlane.order P L = ProjectivePlane.order P' L') :
    ∀ {ps : List Pair} {E : Pattern}, Good ps → (∀ F ∈ quo ps E, Blind.{u} F) →
      countD P L ps E = countD P' L' ps E
  | [], E, _, h => by
    have h1 := (h E (List.mem_singleton_self E)).eq P L P' L' ho
    have h2 : ∀ (P L : Type u) [Membership P L] [Fintype P] [Fintype L], countD P L [] E = count P L E :=
      fun P L _ _ _ => cnt_congr fun s => by simp [Dist]
    rw [h2, h2, h1]
  | q :: ps, E, hg, h => by
    have h1 := countD_blind ho hg.2.2 fun F hF => h F (List.mem_append_left _ hF)
    have h2 := countD_blind ho hg.2.2 fun F hF => h F (List.mem_append_right _ hF)
    have e := countD_cons (P := P) (L := L) hg.1 hg.2.1 E
    have e' := countD_cons (P := P') (L := L') hg.1 hg.2.1 E
    rw [← h1, ← h2, ← card_P_eq ho] at e'
    exact mul_left_cancel₀ (card_P_ne P L) (e.trans e'.symm)

theorem quo_ne_nil : ∀ (ps : List Pair) (E : Pattern), quo ps E ≠ []
  | [], _ => by simp [quo]
  | q :: ps, E => by simp [quo, quo_ne_nil ps E]

theorem countD_tail (ho : ProjectivePlane.order P L = ProjectivePlane.order P' L') :
    ∀ {ps : List Pair} {E : Pattern}, Good ps → (∀ F ∈ (quo ps E).tail, Blind.{u} F) →
      countD P L ps E - countD P' L' ps E = count P L E - count P' L' E
  | [], E, _, _ => by
    have h2 : ∀ (P L : Type u) [Membership P L] [Fintype P] [Fintype L], countD P L [] E = count P L E :=
      fun P L _ _ _ => cnt_congr fun s => by simp [Dist]
    rw [h2, h2]
  | q :: ps, E, hg, h => by
    rw [quo, List.tail_append_of_ne_nil (quo_ne_nil _ _)] at h
    have h1 := countD_tail ho hg.2.2 fun F hF => h F (List.mem_append_left _ hF)
    have h2 := countD_blind ho hg.2.2 fun F hF => h F (List.mem_append_right _ hF)
    have e := countD_cons (P := P) (L := L) hg.1 hg.2.1 E
    have e' := countD_cons (P := P') (L := L') hg.1 hg.2.1 E
    rw [← h2, ← card_P_eq ho] at e'
    rw [← h1]
    refine mul_left_cancel₀ (card_P_ne P L) ?_
    linear_combination e - e'
end

/-- Corresponding sides are different, and neither triangle has its first two vertices equal. -/
def pairs : List Pair := [(true, 3, 6), (true, 4, 7), (true, 5, 8), (false, 1, 2), (false, 4, 5)]

/-- The pattern `openP` with the three meeting points identified. -/
def pointP : Pattern := mergeP 7 9 (mergeP 7 8 openP)

theorem forall_of_refs {t : Tree} (ht : okAll t t = true) : ∀ {Es : List Pattern} {cs : List Ref},
    (List.zipWith (okRef t 1000) Es cs).all id = true → Es.length = cs.length → ∀ F ∈ Es, Blind.{u} F
  | [], _, _, _, _, hF => absurd hF List.not_mem_nil
  | E :: Es, [], _, h, _, _ => by simp at h
  | E :: Es, c :: cs, h, hl, F, hF => by
    simp only [List.zipWith_cons_cons, List.all_cons, id, Bool.and_eq_true] at h
    rcases List.mem_cons.1 hF with rfl | hF
    · exact Blind.of_tree ht c h.1
    · exact forall_of_refs ht h.2 (by simpa using hl) F hF

theorem des_tail : ∀ F ∈ (quo pairs desP).tail, Blind.{u} F :=
  forall_of_refs Data.tree_ok (cs := Data.desQ) (by decide +kernel) (by decide +kernel)

theorem open_all : ∀ F ∈ quo pairs openP, Blind.{u} F :=
  forall_of_refs Data.tree_ok (cs := Data.openQ) (by decide +kernel) (by decide +kernel)

theorem point_all : ∀ F ∈ quo pairs pointP, Blind.{u} F :=
  forall_of_refs Data.tree_ok (cs := Data.pointQ) (by decide +kernel) (by decide +kernel)

/-! ### Failures of Desargues' theorem -/

section
variable {P L : Type u} [Membership P L] [ProjectivePlane P L] [Fintype P] [Fintype L]

/-- Two triangles in perspective whose three meeting points are not on a line. -/
def Fail (s : Asg P L) : Prop := (Sat openP s ∧ Dist pairs s) ∧ ¬ ∃ l : L, s.1 7 ∈ l ∧ s.1 8 ∈ l ∧ s.1 9 ∈ l

theorem lines_three (a b c : P) : (∑ l : L, if a ∈ l ∧ b ∈ l ∧ c ∈ l then (1 : ℤ) else 0) =
    1 - (if ¬ ∃ l : L, a ∈ l ∧ b ∈ l ∧ c ∈ l then 1 else 0) +
      ProjectivePlane.order P L * if a = b ∧ a = c then 1 else 0 := by
  by_cases h : a = b ∧ a = c
  · obtain ⟨rfl, rfl⟩ := h
    have h1 := lines_one (L := L) a
    have : ∃ l : L, a ∈ l := by
      by_contra hn
      push Not at hn
      simp only [hn, ite_false, Finset.sum_const_zero] at h1
      have : (0 : ℤ) ≤ ProjectivePlane.order P L := by positivity
      omega
    simp only [and_self, this, not_true_eq_false, ite_false, ite_true, h1]; ring
  · rw [ite_eq_right h]
    by_cases hl : ∃ l : L, a ∈ l ∧ b ∈ l ∧ c ∈ l
    · rw [ite_eq_right (not_not.2 hl)]
      obtain ⟨l, ha, hb, hc⟩ := hl
      rw [Finset.sum_eq_single l]
      · rw [ite_eq_left ⟨ha, hb, hc⟩]; ring
      · rintro k - hk
        rw [ite_eq_right]
        rintro ⟨ha', hb', hc'⟩
        refine h ⟨?_, ?_⟩
        · exact (Nondegenerate.eq_or_eq ha hb ha' hb').resolve_right fun h => hk h.symm
        · exact (Nondegenerate.eq_or_eq ha hc ha' hc').resolve_right fun h => hk h.symm
      · simp
    · rw [ite_eq_left hl, Finset.sum_eq_zero]
      · ring
      · exact fun l _ => ite_eq_right fun h => hl ⟨l, h⟩

theorem countD_des : (Fintype.card L : ℤ) * countD P L pairs desP = countD P L pairs openP - cnt P L Fail +
    ProjectivePlane.order P L * cnt P L (fun s => (Sat openP s ∧ Dist pairs s) ∧ s.1 7 = s.1 8 ∧ s.1 7 = s.1 9) := by
  unfold countD cnt
  simp only [Fintype.sum_prod_type]
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [← sum_update 9, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun s _ => ?_
  have h : ∀ l : L, (Sat desP ((t, update s 9 l) : Asg P L) ∧ Dist pairs ((t, update s 9 l) : Asg P L)) ↔
      (Sat openP ((t, s) : Asg P L) ∧ Dist pairs ((t, s) : Asg P L)) ∧ (t 7 ∈ l ∧ t 8 ∈ l ∧ t 9 ∈ l) := by
    intro l
    have h1 : Dist pairs ((t, update s 9 l) : Asg P L) ↔ Dist pairs ((t, s) : Asg P L) := by
      simp [pairs, Dist, Equal]
    have h2 : Sat desP ((t, update s 9 l) : Asg P L) ↔ Sat openP ((t, s) : Asg P L) ∧ (t 7 ∈ l ∧ t 8 ∈ l ∧ t 9 ∈ l) := by
      rw [show ((t, update s 9 l) : Asg P L) = (((t, s) : Asg P L).1, update ((t, s) : Asg P L).2 9 l) from rfl,
        sat_split, show delL ((9 : Fin 16) : ℕ) desP = openP by decide +kernel]
      refine and_congr Iff.rfl ⟨fun h => ⟨h 7 (by decide +kernel), h 8 (by decide +kernel), h 9 (by decide +kernel)⟩, fun h i hi => ?_⟩
      have : i = 7 ∨ i = 8 ∨ i = 9 := by revert i; decide +kernel
      rcases this with rfl | rfl | rfl
      exacts [h.1, h.2.1, h.2.2]
    rw [h1, h2]; tauto
  simp only [h, Fail]
  by_cases hs : Sat openP ((t, s) : Asg P L) ∧ Dist pairs ((t, s) : Asg P L)
  · simp only [hs, and_self, true_and, ite_true]; exact lines_three _ _ _
  · simp [hs]

theorem cnt_point : (Fintype.card P : ℤ) * (Fintype.card P *
    cnt P L (fun s => (Sat openP s ∧ Dist pairs s) ∧ s.1 7 = s.1 8 ∧ s.1 7 = s.1 9)) = countD P L pairs pointP := by
  have e1 := cnt_ident (P := P) (L := L) (q := (false, 7, 8)) (by decide +kernel)
    (fun s => (Sat openP s ∧ Dist pairs s) ∧ s.1 7 = s.1 9)
  have e2 := cnt_ident (P := P) (L := L) (q := (false, 7, 9)) (by decide +kernel)
    (fun s => (Sat openP (ident (false, 7, 8) s) ∧ Dist pairs (ident (false, 7, 8) s)))
  have e3 : cnt P L (fun s => (Sat openP s ∧ Dist pairs s) ∧ s.1 7 = s.1 8 ∧ s.1 7 = s.1 9) =
      cnt P L (fun s => ((Sat openP s ∧ Dist pairs s) ∧ s.1 7 = s.1 9) ∧ Equal (false, 7, 8) s) :=
    cnt_congr fun s => by simp only [Equal]; tauto
  have e4 : cnt P L (fun s => (Sat openP (ident (false, 7, 8) s) ∧ Dist pairs (ident (false, 7, 8) s)) ∧
      (ident (false, 7, 8) s).1 7 = (ident (false, 7, 8) s).1 9) =
      cnt P L (fun s => (Sat openP (ident (false, 7, 8) s) ∧ Dist pairs (ident (false, 7, 8) s)) ∧
        Equal (false, 7, 9) s) := cnt_congr fun s => by simp [Equal, ident]
  rw [e3, e1, e4, e2]
  refine cnt_congr fun s => ?_
  rw [dist_ident (by decide +kernel), dist_ident (by decide +kernel), ← sat_merge, ← sat_merge]; rfl
end

/-- **The exchange.** In two planes of one order, the number of choices that satisfy the cube differs by the number
of failures of Desargues' theorem, up to the factor from free points and lines. -/
theorem exchange {P L P' L' : Type u} [Membership P L] [ProjectivePlane P L] [Fintype P] [Fintype L]
    [Membership P' L'] [ProjectivePlane P' L'] [Fintype P'] [Fintype L']
    (ho : ProjectivePlane.order P L = ProjectivePlane.order P' L') :
    (Fintype.card L : ℤ) * (Fintype.card P * Fintype.card L) ^ 6 * (count P L cube - count P' L' cube) =
      -(cnt P L Fail - cnt P' L' Fail) := by
  have h1 := cube_to_last ho
  rw [last_eq_des, last_eq_des, ← countD_tail ho (ps := pairs) (by decide +kernel) des_tail] at h1
  have h2 := countD_blind ho (ps := pairs) (by decide +kernel) open_all
  have h3 := countD_blind ho (ps := pairs) (by decide +kernel) point_all
  have e := countD_des (P := P) (L := L)
  have e' := countD_des (P := P') (L := L')
  have f : cnt P L (fun s => (Sat openP s ∧ Dist pairs s) ∧ s.1 7 = s.1 8 ∧ s.1 7 = s.1 9) =
      cnt P' L' (fun s => (Sat openP s ∧ Dist pairs s) ∧ s.1 7 = s.1 8 ∧ s.1 7 = s.1 9) := by
    have g := cnt_point (P := P) (L := L)
    have g' := cnt_point (P := P') (L := L')
    rw [← h3, ← card_P_eq ho] at g'
    exact mul_left_cancel₀ (card_P_ne P L) (mul_left_cancel₀ (card_P_ne P L) (g.trans g'.symm))
  rw [← h2, ← f, ← ho, ← card_L_eq ho] at e'
  linear_combination (Fintype.card L : ℤ) * h1 + e - e'

end Planes

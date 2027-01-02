import ExtremalCovers.Tree

/-! Graphs without short cycles: `F_j(A)` counts paths of length `j`. -/

open Finset Polynomial

namespace ExtremalCovers
open SimpleGraph

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- every cycle has length at least `g` -/
def NoShortCycle (G : SimpleGraph V) (g : ℕ) : Prop :=
  ∀ (a : V) (c : G.Walk a a), c.IsCycle → g ≤ c.length

omit [Fintype V] in
/-- two paths with the same ends and short total length coincide -/
lemma paths_eq {G : SimpleGraph V} {g : ℕ} (hG : NoShortCycle G g) {u v : V} (p q : G.Walk u v)
    (hp : p.IsPath) (hq : q.IsPath) (h : p.length + q.length < g) : p = q := by
  classical
  set E : Finset (Sym2 V) := p.edges.toFinset ∪ q.edges.toFinset with hE
  set H : SimpleGraph V := SimpleGraph.fromEdgeSet (E : Set (Sym2 V)) with hH
  have hHE : ∀ e ∈ H.edgeSet, e ∈ E := by
    intro e he
    rw [hH, edgeSet_fromEdgeSet] at he
    exact he.1
  have hEG : ∀ e ∈ E, e ∈ G.edgeSet := by
    intro e he
    rw [hE, mem_union, List.mem_toFinset, List.mem_toFinset] at he
    rcases he with he | he
    · exact p.edges_subset_edgeSet he
    · exact q.edges_subset_edgeSet he
  have hEH : ∀ e ∈ E, e ∈ H.edgeSet := by
    intro e he
    rw [hH, edgeSet_fromEdgeSet]
    exact ⟨he, G.not_isDiag_of_mem_edgeSet (hEG e he)⟩
  have hac : H.IsAcyclic := by
    intro a c hc
    have h1 : ∀ e ∈ c.edges, e ∈ G.edgeSet := fun e he => hEG e (hHE e (c.edges_subset_edgeSet he))
    have h2 := hG a (c.transfer G h1) (hc.transfer h1)
    rw [Walk.length_transfer] at h2
    have h3 : c.length ≤ E.card := by
      rw [← Walk.length_edges, ← List.toFinset_card_of_nodup hc.isTrail.edges_nodup]
      apply card_le_card
      intro e he
      exact hHE e (c.edges_subset_edgeSet (List.mem_toFinset.1 he))
    have h4 : E.card ≤ p.length + q.length := by
      refine (card_union_le _ _).trans ?_
      rw [← Walk.length_edges p, ← Walk.length_edges q]
      exact add_le_add (List.toFinset_card_le _) (List.toFinset_card_le _)
    omega
  have hp1 : ∀ e ∈ p.edges, e ∈ H.edgeSet := fun e he => hEH e (by simp [hE, he])
  have hq1 : ∀ e ∈ q.edges, e ∈ H.edgeSet := fun e he => hEH e (by simp [hE, he])
  have h5 := hac.path_unique ⟨p.transfer H hp1, hp.transfer hp1⟩ ⟨q.transfer H hq1, hq.transfer hq1⟩
  have h6 : p.transfer H hp1 = q.transfer H hq1 := congrArg Subtype.val h5
  have h7 : ((p.transfer H hp1).support) = (q.transfer H hq1).support := by rw [h6]
  rw [Walk.support_transfer, Walk.support_transfer] at h7
  exact Walk.ext_support h7

/-- there is a path of length `j` -/
def HasPath (G : SimpleGraph V) (j : ℕ) (u v : V) : Prop := ∃ p : G.Walk u v, p.IsPath ∧ p.length = j

open Classical in
/-- path matrix -/
noncomputable def NN (G : SimpleGraph V) (j : ℕ) : Matrix V V ℝ :=
  Matrix.of fun u v => if HasPath G j u v then 1 else 0

omit [Fintype V] [DecidableEq V] in
lemma HasPath.symm {G : SimpleGraph V} {j : ℕ} {u v : V} (h : HasPath G j u v) : HasPath G j v u := by
  obtain ⟨p, hp, hl⟩ := h
  exact ⟨p.reverse, hp.reverse, by rw [Walk.length_reverse, hl]⟩

lemma NN_symm (G : SimpleGraph V) (j : ℕ) (u v : V) : NN G j u v = NN G j v u := by
  simp only [NN, Matrix.of_apply]
  congr 1
  exact propext ⟨HasPath.symm, HasPath.symm⟩

lemma hasPath_unique {G : SimpleGraph V} {g : ℕ} (hG : NoShortCycle G g) {u v : V} {i j : ℕ}
    (h1 : HasPath G i u v) (h2 : HasPath G j u v) (h : i + j < g) : i = j := by
  obtain ⟨p, hp, rfl⟩ := h1
  obtain ⟨q, hq, rfl⟩ := h2
  rw [paths_eq hG p q hp hq h]

lemma NN_zero (G : SimpleGraph V) : NN G 0 = 1 := by
  ext u v
  simp only [NN, Matrix.of_apply, Matrix.one_apply]
  congr 1
  apply propext
  constructor
  · rintro ⟨p, -, h⟩; exact Walk.eq_of_length_eq_zero h
  · rintro rfl; exact ⟨Walk.nil, by simp, rfl⟩

lemma NN_one (G : SimpleGraph V) [DecidableRel G.Adj] : NN G 1 = G.adjMatrix ℝ := by
  ext u v
  simp only [NN, Matrix.of_apply, adjMatrix_apply]
  congr 1
  apply propext
  constructor
  · rintro ⟨p, -, h⟩; exact Walk.adj_of_length_eq_one h
  · intro h; exact ⟨h.toWalk, by simp [h.ne], by simp⟩

/-- a path through a neighbour `w` of `u`: either it extends, or it starts by `w, u` -/
lemma step {G : SimpleGraph V} {g : ℕ} (hG : NoShortCycle G g) {u v w : V} (hw : G.Adj u w) {j : ℕ}
    (hj : j + 1 < g) (p : G.Walk w v) (hp : p.IsPath) (hl : p.length = j) :
    (u ∉ p.support) ∨ ∃ r : G.Walk u v, r.IsPath ∧ r.length + 1 = j ∧ w ∉ r.support := by
  by_cases hu : u ∈ p.support
  · right
    have h1 := hp.takeUntil hu
    have h2 := hp.dropUntil hu
    have h3 := congrArg Walk.length (p.take_spec hu)
    rw [Walk.length_append] at h3
    have h4 := paths_eq hG (p.takeUntil u hu) hw.symm.toWalk h1 (by simp [hw.ne']) (by
      simp only [Walk.length_cons, Walk.length_nil]; omega)
    have h5 := congrArg Walk.length h4
    simp only [Walk.length_cons, Walk.length_nil] at h5
    refine ⟨p.dropUntil u hu, h2, by omega, ?_⟩
    have h6 : p = Walk.cons hw.symm (p.dropUntil u hu) := by
      conv_lhs => rw [← p.take_spec hu, h4]
      rfl
    rw [h6, Walk.cons_isPath_iff] at hp
    exact hp.2
  · exact Or.inl hu

lemma NN_rec (G : SimpleGraph V) [DecidableRel G.Adj] {q m : ℕ} (hreg : G.IsRegularOfDegree (q + 1))
    (hG : NoShortCycle G (2 * m + 1)) {j : ℕ} (hj : j + 2 ≤ m) :
    G.adjMatrix ℝ * NN G (j + 1) = NN G (j + 2) + bb q j • NN G j := by
  classical
  ext u v
  rw [adjMatrix_mul_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
  by_cases h2 : HasPath G (j + 2) u v
  · -- exactly one neighbour
    have h0 : ¬ HasPath G j u v := fun h => by have := hasPath_unique hG h h2 (by omega); omega
    obtain ⟨P, hP, hPl⟩ := id h2
    cases P with
    | nil => simp at hPl
    | @cons _ w0 _ hw0 P' =>
      rw [Walk.cons_isPath_iff] at hP
      rw [sum_eq_single w0]
      · have : HasPath G (j + 1) w0 v := ⟨P', hP.1, by simpa using hPl⟩
        simp [NN, this, h2, h0]
      · intro w hw hne
        have hw' : G.Adj u w := by simpa using hw
        simp only [NN, Matrix.of_apply, ite_eq_right_iff, one_ne_zero, imp_false]
        rintro ⟨p, hp, hl⟩
        rcases step hG hw' (by omega) p hp hl with h | ⟨r, hr, hrl, -⟩
        · have := paths_eq hG (Walk.cons hw' p) (Walk.cons hw0 P') ((Walk.cons_isPath_iff _ _).2 ⟨hp, h⟩)
            ((Walk.cons_isPath_iff _ _).2 hP) (by simp only [Walk.length_cons] at *; omega)
          have := congrArg Walk.snd this
          simp at this
          exact hne this
        · exact h0 ⟨r, hr, by omega⟩
      · intro h; exact absurd (by simpa using hw0) h
  by_cases h0 : HasPath G j u v
  · obtain ⟨r, hr, hrl⟩ := id h0
    have key : ∀ w ∈ G.neighborFinset u, NN G (j + 1) w v = if w ∈ r.support then 0 else 1 := by
      intro w hw
      have hw' : G.Adj u w := by simpa using hw
      by_cases hws : w ∈ r.support
      · simp only [hws, if_true, NN, Matrix.of_apply, ite_eq_right_iff, one_ne_zero, imp_false]
        rintro ⟨p, hp, hl⟩
        rcases step hG hw' (by omega) p hp hl with h | ⟨r', hr', hrl', hn⟩
        · exact h2 ⟨Walk.cons hw' p, (Walk.cons_isPath_iff _ _).2 ⟨hp, h⟩, by simp [hl]⟩
        · rw [paths_eq hG r' r hr' hr (by omega)] at hn; exact hn hws
      · have : HasPath G (j + 1) w v := ⟨Walk.cons hw'.symm r, (Walk.cons_isPath_iff _ _).2 ⟨hr, hws⟩, by simp [hrl]⟩
        simp [NN, this, hws]
    rw [sum_congr rfl key]
    have e1 : NN G (j + 2) u v = 0 := by simp [NN, h2]
    have e2 : NN G j u v = 1 := by simp [NN, h0]
    rw [e1, e2, zero_add, mul_one]
    have hdeg : (G.neighborFinset u).card = q + 1 := hreg u
    cases r with
    | nil =>
      have : j = 0 := by simpa using hrl.symm
      subst this
      have : ∀ w ∈ G.neighborFinset u, (if w ∈ (Walk.nil : G.Walk u u).support then (0 : ℝ) else 1) = 1 := by
        intro w hw
        have hw' : G.Adj u w := by simpa using hw
        simp [hw'.ne']
      rw [sum_congr rfl this]; simp [hdeg, bb]
    | @cons _ w0 _ hw0 r' =>
      obtain ⟨i, rfl⟩ : ∃ i, j = i + 1 := ⟨r'.length, by simpa using hrl.symm⟩
      have : ∀ w ∈ G.neighborFinset u, (if w ∈ (Walk.cons hw0 r').support then (0 : ℝ) else 1)
          = 1 - if w = w0 then 1 else 0 := by
        intro w hw
        have hw' : G.Adj u w := by simpa using hw
        by_cases h : w = w0
        · subst h; simp
        · have : w ∉ (Walk.cons hw0 r').support := by
            intro hs
            have a1 := hr.takeUntil hs
            have a2 := congrArg Walk.length (Walk.take_spec (Walk.cons hw0 r') hs)
            rw [Walk.length_append] at a2
            have a3 := paths_eq hG ((Walk.cons hw0 r').takeUntil w hs) hw'.toWalk a1 (by simp [hw'.ne]) (by
              simp only [Walk.length_cons, Walk.length_nil] at *; omega)
            have a4 := congrArg Walk.length a3
            simp only [Walk.length_cons, Walk.length_nil] at a4
            have a5 := Walk.getVert_length_takeUntil hs
            rw [a4] at a5
            simp at a5; exact h a5.symm
          rw [if_neg this, if_neg h, sub_zero]
      rw [sum_congr rfl this, sum_sub_distrib, sum_ite_eq' , if_pos (by simpa using hw0)]
      simp [hdeg, bb]
  · have : ∀ w ∈ G.neighborFinset u, NN G (j + 1) w v = 0 := by
      intro w hw
      have hw' : G.Adj u w := by simpa using hw
      simp only [NN, Matrix.of_apply, ite_eq_right_iff, one_ne_zero, imp_false]
      rintro ⟨p, hp, hl⟩
      rcases step hG hw' (by omega) p hp hl with h | ⟨r', hr', hrl', hn⟩
      · exact h2 ⟨Walk.cons hw' p, (Walk.cons_isPath_iff _ _).2 ⟨hp, h⟩, by simp [hl]⟩
      · exact h0 ⟨r', hr', by omega⟩
    rw [sum_eq_zero this]; simp [NN, h2, h0]

lemma tree_eq_NN (G : SimpleGraph V) [DecidableRel G.Adj] {q m : ℕ} (hreg : G.IsRegularOfDegree (q + 1))
    (hG : NoShortCycle G (2 * m + 1)) (j : ℕ) (hj : j ≤ m) :
    aeval (G.adjMatrix ℝ) (treeP (q : ℝ) j) = NN G j := by
  induction j using Nat.strong_induction_on with
  | _ j ih =>
    match j with
    | 0 => simp [treeP, NN_zero]
    | 1 => simp [treeP, NN_one]
    | j + 2 =>
      rw [treeP, map_sub, map_mul, map_mul, aeval_X, aeval_C, ih (j + 1) (by omega) (by omega),
        ih j (by omega) (by omega), NN_rec G hreg hG (by omega), ← Algebra.smul_def]
      abel

/-- each vertex starts `h_j` paths of length `j` -/
lemma NN_row (G : SimpleGraph V) [DecidableRel G.Adj] {q m : ℕ} (hreg : G.IsRegularOfDegree (q + 1))
    (hG : NoShortCycle G (2 * m + 1)) (j : ℕ) (hj : j ≤ m) (u : V) :
    ∑ v, NN G j u v = hh (q : ℝ) j := by
  induction j using Nat.strong_induction_on generalizing u with
  | _ j ih =>
    match j with
    | 0 => simp [NN_zero, hh, Matrix.one_apply]
    | 1 =>
      have : (G.neighborFinset u).card = q + 1 := hreg u
      rw [neighborFinset_eq_filter] at this
      simp [NN_one, hh, bb, adjMatrix_apply, this]
    | j + 2 =>
      have h := NN_rec G hreg hG hj
      have h1 : ∀ v, NN G (j + 2) u v = (G.adjMatrix ℝ * NN G (j + 1)) u v - bb q j * NN G j u v := by
        intro v; rw [h]; simp
      have hdeg : (G.neighborFinset u).card = q + 1 := hreg u
      simp_rw [h1, adjMatrix_mul_apply, sum_sub_distrib, ← mul_sum]
      rw [sum_comm, sum_congr rfl (fun w _ => ih (j + 1) (by omega) (by omega) w), sum_const, hdeg,
        ih j (by omega) (by omega)]
      simp only [hh, nsmul_eq_mul]
      cases j with
      | zero => simp [hh, bb]; ring
      | succ j => simp [hh, bb]; ring

/-- **orthogonality of traces** for a regular graph without short cycles -/
theorem trace_orth (G : SimpleGraph V) [DecidableRel G.Adj] {q m : ℕ} (hreg : G.IsRegularOfDegree (q + 1))
    (hG : NoShortCycle G (2 * m + 1)) {i j : ℕ} (hi : i ≤ m) (hj : j ≤ m) :
    (aeval (G.adjMatrix ℝ) (treeP (q : ℝ) i * treeP (q : ℝ) j)).trace
      = if i = j then Fintype.card V * hh (q : ℝ) j else 0 := by
  rw [map_mul, tree_eq_NN G hreg hG i hi, tree_eq_NN G hreg hG j hj, Matrix.trace]
  simp only [Matrix.diag_apply, Matrix.mul_apply]
  by_cases h : i = j
  · subst h
    have : ∀ u, ∑ v, NN G i u v * NN G i v u = hh (q : ℝ) i := by
      intro u
      rw [← NN_row G hreg hG i hi u]
      refine sum_congr rfl fun v _ => ?_
      rw [NN_symm G i v u]; simp [NN]
    simp [this]
  · rw [if_neg h]
    refine sum_eq_zero fun u _ => sum_eq_zero fun v _ => ?_
    rw [NN_symm G j v u]
    simp only [NN, Matrix.of_apply]
    by_cases h1 : HasPath G i u v
    · have : ¬ HasPath G j u v := fun h2 => h (hasPath_unique hG h1 h2 (by omega))
      simp [this]
    · simp [h1]

end ExtremalCovers

/-
Two 400-vertex independent sets that carry a projective 3-space
(working paper 68, `../../second-graph.tex`).

For an independent set `C` of 400 vertices a plane `P` of order 7 in `C` corresponds to a second
independent set `D` of 400 vertices with `C \ D = P` (`plane_of_overlap`, `overlap_of_plane`).
`Space G C Ds` lists the 400 planes of `C` through these sets `D`.
-/
import CocliqueOverlap.Moore57
import SpaceSets.Arith

open Finset CocliqueOverlap

namespace SpaceSets

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

/-- `C` has 400 independent vertices and 400 planes `C \ D`, `D ∈ Ds`: 57 through each vertex of `C`
and 8 through each two. This holds when the vertices outside `C` are the lines of `PG(3,7)`. -/
structure Space (G : SimpleGraph V) (C : Finset V) (Ds : Finset (Finset V)) : Prop where
  ind : G.IsIndepSet C
  card : #C = 400
  planes : #Ds = 400
  indD : ∀ D ∈ Ds, G.IsIndepSet D
  cardD : ∀ D ∈ Ds, #D = 400
  meet : ∀ D ∈ Ds, #(C ∩ D) = 343
  one : ∀ x ∈ C, #{D ∈ Ds | x ∉ D} = 57
  two : ∀ x ∈ C, ∀ y ∈ C, x ≠ y → #{D ∈ Ds | x ∉ D ∧ y ∉ D} = 8

variable {C E : Finset V} {Ds Es : Finset (Finset V)}

omit [Fintype V] [DecidableRel G.Adj] in
/-- Sums over the planes, for any part `W` of `C`. -/
theorem Space.sum_one (h : Space G C Ds) {W : Finset V} (hW : W ⊆ C) :
    ∑ D ∈ Ds, #(W \ D) = 57 * #W := by
  have : ∀ D, #(W \ D) = ∑ x ∈ W, if x ∉ D then 1 else 0 := fun D => by
    rw [← card_filter]; congr 1; ext; simp
  simp_rw [this]
  rw [sum_comm, sum_congr rfl fun x hx => by rw [← card_filter, h.one x (hW hx)], sum_const,
    smul_eq_mul, mul_comm]

omit [Fintype V] [DecidableRel G.Adj] in
theorem Space.sum_two (h : Space G C Ds) {W : Finset V} (hW : W ⊆ C) :
    ∑ D ∈ Ds, (#(W \ D) : ℤ) ^ 2 = #W * (8 * #W + 49) := by
  have : ∀ D, (#(W \ D) : ℤ) ^ 2 = ∑ x ∈ W, ∑ y ∈ W, if x ∉ D ∧ y ∉ D then 1 else 0 := fun D => by
    have e : (#(W \ D) : ℤ) = ∑ x ∈ W, if x ∉ D then 1 else 0 := by
      rw [sum_boole]; congr 2; ext; simp
    rw [e, sq, sum_mul_sum]
    exact sum_congr rfl fun x _ => sum_congr rfl fun y _ => by
      by_cases hx : x ∈ D <;> by_cases hy : y ∈ D <;> simp [hx, hy]
  simp_rw [this]
  rw [sum_comm]
  have e : ∀ x ∈ W, ∑ D ∈ Ds, ∑ y ∈ W, (if x ∉ D ∧ y ∉ D then (1 : ℤ) else 0) = 8 * #W + 49 := by
    intro x hx
    rw [sum_comm, ← add_sum_erase _ _ hx]
    have h1 : ∑ D ∈ Ds, (if x ∉ D ∧ x ∉ D then (1 : ℤ) else 0) = 57 := by
      rw [sum_boole]; simp only [and_self]; rw [h.one x (hW hx)]; norm_num
    have h2 : ∀ y ∈ W.erase x, ∑ D ∈ Ds, (if x ∉ D ∧ y ∉ D then (1 : ℤ) else 0) = 8 := fun y hy => by
      rw [sum_boole, h.two x (hW hx) y (hW (mem_of_mem_erase hy)) (ne_of_mem_erase hy).symm]
      norm_num
    rw [h1, sum_congr rfl h2, sum_const, card_erase_of_mem hx, nsmul_eq_mul,
      Nat.cast_sub (card_pos.2 ⟨x, hx⟩)]
    push_cast; ring
  rw [sum_congr rfl e, sum_const, nsmul_eq_mul]

variable (hG : G.IsSRGWith 3250 57 0 1)
include hG

/-- The count for one plane: `8a + 7b = i + 56`. -/
theorem form (h : Space G C Ds) (hE : G.IsIndepSet E) (he : #E = 400) (hne : E ≠ C) {D : Finset V}
    (hD : D ∈ Ds) :
    8 * #((E ∩ C) \ D) + 7 * #(E ∩ (D \ C)) = #(E ∩ C) + 56 := by
  have hs : #((E ∩ C) \ D) + #(E ∩ C ∩ D) = #(E ∩ C) := card_sdiff_add_card_inter _ _
  by_cases hED : E = D
  · subst hED
    have h1 : (E ∩ C) \ E = ∅ := by ext; simp +contextual
    have h2 : E ∩ (E \ C) = E \ C := inter_eq_right.2 sdiff_subset
    have h3 := card_sdiff_add_card_inter E C
    have h4 := h.meet E hD
    rw [inter_comm] at h4
    rw [h1, h2, card_empty]; omega
  · have h1 := (third_294 hG h.ind (h.indD D hD) h.card (h.cardD D hD) (h.meet D hD) hE he hne hED).1
    have e1 : E ∩ (C ∩ D) = E ∩ C ∩ D := (inter_assoc _ _ _).symm
    have e2 : E ∩ (C \ D) = (E ∩ C) \ D := inter_sdiff_assoc _ _ _ |>.symm
    rw [e1, e2] at h1
    omega

/-- The `b` lines of `E` in the plane keep to its `57 - a` points outside `E`. -/
theorem plane_ineq (h : Space G C Ds) (hE : G.IsIndepSet E) {D : Finset V} (hD : D ∈ Ds) (t : ℤ) :
    0 ≤ (#(E ∩ (D \ C)) : ℤ) * (#(E ∩ (D \ C)) + 7) - 8 * (2 * t + 1) * #(E ∩ (D \ C))
      + t * (t + 1) * (57 - #((E ∩ C) \ D)) := by
  have hp := plane_of_overlap hG h.ind (h.indD D hD) h.card (h.cardD D hD) (h.meet D hD)
  set P := C \ D
  set L := E ∩ (D \ C) with hL
  have h8 : ∀ l ∈ L, dg G P l = 8 := fun l hl => hp.points l (mem_inter.1 hl).2
  have h1 := sum_sq_le hG P L h8
  have h0 : ∀ z ∈ P ∩ E, dg G L z = 0 := fun z hz =>
    dg_indep hE inter_subset_left (mem_inter.1 hz).2
  have h2 : ∑ z ∈ P, dg G L z = 8 * #L := by
    rw [sum_dg_comm, sum_congr rfl h8, sum_const, nsmul_eq_mul, mul_comm]
  have s1 := sum_inter_add_sum_sdiff P E (fun z => dg G L z)
  have s2 := sum_inter_add_sum_sdiff P E (fun z => dg G L z * dg G L z)
  rw [sum_eq_zero h0, zero_add, h2] at s1
  rw [sum_eq_zero fun z hz => by rw [h0 z hz, mul_zero], zero_add] at s2
  have hc : (#(P \ E) : ℤ) = 57 - #((E ∩ C) \ D) := by
    have := card_sdiff_add_card_inter P E
    have e : P ∩ E = (E ∩ C) \ D := by ext; simp [P]; tauto
    rw [e, hp.cardP] at this
    omega
  have key : 0 ≤ ∑ z ∈ P \ E, (dg G L z - t) * (dg G L z - t - 1) := sum_nonneg fun z _ => by
    rcases le_or_gt (dg G L z) t with h | h
    · exact mul_nonneg_of_nonpos_of_nonpos (by linarith) (by linarith)
    · exact mul_nonneg (by linarith) (by linarith [Int.add_one_le_of_lt h])
  have e : ∑ z ∈ P \ E, (dg G L z - t) * (dg G L z - t - 1) = ∑ z ∈ P \ E, dg G L z * dg G L z
      - (2 * t + 1) * ∑ z ∈ P \ E, dg G L z + t * (t + 1) * #(P \ E) := by
    rw [mul_sum, ← sum_sub_distrib, mul_comm (t * (t + 1)), ← nsmul_eq_mul, ← sum_const,
      ← sum_add_distrib]
    exact sum_congr rfl fun z _ => by ring
  rw [e, s1, s2, hc] at key
  linarith

theorem ok1_plane (h : Space G C Ds) (hE : G.IsIndepSet E) (he : #E = 400) (hne : E ≠ C)
    {D : Finset V} (hD : D ∈ Ds) :
    #((E ∩ C) \ D) < 58 ∧ bb #(E ∩ C) #((E ∩ C) \ D) = #(E ∩ (D \ C)) ∧
      ok1 #(E ∩ C) #((E ∩ C) \ D) = true := by
  have h1 := form hG h hE he hne hD
  have hp := plane_of_overlap hG h.ind (h.indD D hD) h.card (h.cardD D hD) (h.meet D hD)
  have h2 : #((E ∩ C) \ D) ≤ 57 := by
    rw [← hp.cardP]; exact card_le_card (sdiff_subset_sdiff inter_subset_right subset_rfl)
  have hb : bb #(E ∩ C) #((E ∩ C) \ D) = #(E ∩ (D \ C)) := by unfold bb; omega
  refine ⟨by omega, hb, ?_⟩
  simp only [ok1, hb, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true]
  exact ⟨⟨by omega, by positivity⟩, fun t _ => plane_ineq hG h hE hD t⟩

/-- **First round**: any other independent set of 400 vertices. -/
theorem first (h : Space G C Ds) (hE : G.IsIndepSet E) (he : #E = 400) (hne : E ≠ C) :
    S.contains (#(E ∩ C) : ℤ) = true := by
  have hle := overlap_343 hG hE h.ind he h.card hne
  refine (round1 _ (List.mem_range.2 (Nat.lt_succ_of_le hle))).resolve_right fun hc => ?_
  refine absurd_of_good Ds (fun D => #((E ∩ C) \ D)) h.planes ?_ (h.sum_two inter_subset_right)
    (fun D hD => ⟨(ok1_plane hG h hE he hne hD).1, (ok1_plane hG h hE he hne hD).2.2⟩) hc
  exact_mod_cast h.sum_one inter_subset_right

omit hG [Fintype V] [DecidableRel G.Adj] in
theorem card_swap {D : Finset V} (E C : Finset V) :
    (#(D ∩ E) : ℤ) = #(E ∩ C) - #((E ∩ C) \ D) + #(E ∩ (D \ C)) := by
  have h1 := card_sdiff_add_card_inter (E ∩ C) D
  have h2 := card_sdiff_add_card_inter (D ∩ E) C
  have e1 : (D ∩ E) \ C = E ∩ (D \ C) := by ext; simp; tauto
  have e2 : D ∩ E ∩ C = E ∩ C ∩ D := by ext; simp; tauto
  rw [e1, e2] at h2
  omega

theorem ok2_plane (h : Space G C Ds) (k : Space G E Es) (hne : E ≠ C) {D : Finset V} (hD : D ∈ Ds) :
    ok2 #(E ∩ C) #((E ∩ C) \ D) = true := by
  obtain ⟨-, hb, h1⟩ := ok1_plane hG h k.ind k.card hne hD
  rw [ok2, h1, hb, Bool.true_and, Bool.or_eq_true, decide_eq_true_eq, ← card_swap]
  by_cases hDE : D = E
  · right; rw [hDE, inter_self, k.card]; rfl
  · exact Or.inl (first hG k (h.indD D hD) (h.cardD D hD) hDE)

/-- **Two different 400-sets of this kind have no vertex in common.** -/
theorem disjoint_of_space (h : Space G C Ds) (k : Space G E Es) (hne : E ≠ C) : Disjoint E C := by
  rw [disjoint_iff_inter_eq_empty, ← card_eq_zero]
  have hle := overlap_343 hG k.ind h.ind k.card h.card hne
  have s1 : ∑ D ∈ Ds, #((E ∩ C) \ D) = 57 * #(E ∩ C) := h.sum_one inter_subset_right
  rcases round2 _ (List.mem_range.2 (Nat.lt_succ_of_le hle)) with h0 | h0 | hc
  · exact h0
  · exfalso
    -- some plane has 27 vertices of the overlap and no line of `E`
    have hv : ∀ D ∈ Ds, #((E ∩ C) \ D) = 20 ∨ #((E ∩ C) \ D) = 27 := fun D hD =>
      last _ (List.mem_range.2 (ok1_plane hG h k.ind k.card hne hD).1) (by
        have := ok2_plane hG h k hne hD
        rw [h0] at this; exact_mod_cast this)
    obtain ⟨D, hD, h27⟩ : ∃ D ∈ Ds, #((E ∩ C) \ D) = 27 := by
      by_contra hno
      push Not at hno
      rw [sum_congr rfl fun D hD => (hv D hD).resolve_right (hno D hD), sum_const, h.planes, h0] at s1
      norm_num at s1
    have hb := form hG h k.ind k.card hne hD
    have hb0 : E ∩ (D \ C) = ∅ := card_eq_zero.1 (by omega)
    have hj : #(D ∩ E) = 133 := by
      have := card_swap (D := D) E C
      rw [hb0, h0, h27] at this; simp at this; exact_mod_cast this
    have hDE : D ≠ E := by rintro rfl; rw [inter_self, k.card] at hj; omega
    have hW : (E ∩ C) \ D ⊆ E := sdiff_subset.trans inter_subset_left
    have h6 : ∀ F ∈ Es, 6 ≤ #(((E ∩ C) \ D) \ F) := fun F hF => by
      have f1 := form hG k h.ind h.card hne.symm hF
      have f2 := form hG k (h.indD D hD) (h.cardD D hD) hDE hF
      rw [inter_comm C E, h0] at f1
      rw [hj] at f2
      have e : #(((E ∩ C) \ D) \ F) + #((D ∩ E) \ F) = #((E ∩ C) \ F) := by
        rw [← card_union_of_disjoint]
        · congr 1
          ext x
          have : x ∈ E → x ∈ D → x ∈ C := fun h1 h2 => by
            by_contra h3
            have : x ∈ E ∩ (D \ C) := by simp [h1, h2, h3]
            rw [hb0] at this; simp at this
          simp only [mem_union, mem_sdiff, mem_inter]; tauto
        · rw [disjoint_left]; intro x; simp only [mem_sdiff, mem_inter]; tauto
      omega
    have s := k.sum_one hW
    have s' := sum_le_sum h6
    rw [s, sum_const, k.planes, h27] at s'
    norm_num at s'
  · refine (absurd_of_good Ds (fun D => #((E ∩ C) \ D)) h.planes ?_ (h.sum_two inter_subset_right)
      (fun D hD => ⟨(ok1_plane hG h k.ind k.card hne hD).1, ok2_plane hG h k hne hD⟩) hc).elim
    exact_mod_cast s1

end SpaceSets

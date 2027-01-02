import PetersenParity.Forced.All12
import PetersenParity.Count
/-! # The patterns from which all others follow (certificates filled in by code/genfinal.py) -/
set_option linter.unusedSectionVars false
namespace PetersenParity.Forced
open PetersenParity Finset
universe u v
variable {V : Type v} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj] {k : ℕ}

theorem occ_of_map {W : Type*} {H : SimpleGraph W} (h : Nonempty (H ↪g G)) {n T : ℕ} (f : Fin n → W)
    (hf : (∀ i j, f i = f j → i = j) ∧ ∀ i j, H.Adj (f i) (f j) ↔ (pat n T).Adj i j) : Occ G (pat n T) := by
  obtain ⟨g⟩ := h
  exact ⟨(⟨⟨f, fun i j e => hf.1 i j e⟩, fun {i j} => hf.2 i j⟩ : pat n T ↪g H).trans g⟩

theorem occ_P (hG : Moore G k) (hI : ¬ Involutional G) : Occ G (pat 10 T_P) :=
  occ_of_map (hG.exists_petersenMinus hI) ![(2, false), (0, false), (4, true), (3, true), (1, false), (4, false), (0, true), (3, false), (1, true), (2, true)] (by decide +kernel)
theorem occ_F1 (h : Occurs G F2_04) : Occ G (pat 12 T_F1) := occ_of_map h (![10, 3, 2, 4, 1, 0, 11, 9, 5, 7, 8, 6] : Fin 12 → Fin 12) (by decide +kernel)
theorem occ_F2 (h : Occurs G F1_17) : Occ G (pat 12 T_F2) := occ_of_map h (![7, 2, 4, 1, 5, 3, 8, 6, 0, 10, 11, 9] : Fin 12 → Fin 12) (by decide +kernel)
theorem occ_F3 (h : Occurs G F1_07) : Occ G (pat 12 T_F3) := occ_of_map h (![5, 1, 2, 3, 4, 0, 6, 7, 9, 10, 8, 11] : Fin 12 → Fin 12) (by decide +kernel)
theorem occ_F4 (h : Occurs G F2_0A) : Occ G (pat 12 T_F4) := occ_of_map h (![4, 10, 1, 2, 3, 0, 5, 6, 11, 8, 7, 9] : Fin 12 → Fin 12) (by decide +kernel)
theorem occ_F5 (h : Occurs G F1_05) : Occ G (pat 12 T_F5) := occ_of_map h (![6, 7, 8, 11, 10, 9, 0, 5, 1, 4, 2, 3] : Fin 12 → Fin 12) (by decide +kernel)

/-- The lines of `L1`. -/
def edges : List (Fin 13 × Fin 13) := [(0, 1), (0, 2), (0, 3), (1, 4), (2, 5), (3, 6), (1, 7), (2, 8), (3, 9), (1, 10), (2, 11), (3, 12), (4, 5), (5, 6), (6, 7), (7, 8), (8, 9), (9, 10), (10, 11), (11, 12)]

/-- A return map with a cycle of length at least four gives the pattern `L1`. -/
theorem occ_L1 (hG : Moore G k) (hI : ¬ Involutional G) : Occ G (pat 13 T_L1) := by
  have h := hG.long_cycle hI
  unfold ShortCycles at h
  push Not at h
  obtain ⟨r, a, b, c, w0, w1, w2, w3, w4, w5, w6, w7, w8, w9, ra, rb, rc, ab, bc, ac, e0, e1, e2, e3, e4, e5, e6, e7, e8, e9,
    z0, z1, z2, z3, z4, z5, z6, z7, z8, -, p0, p1, p2, p3, p4, p5, p6, p7, p8, d3, d6, d9⟩ := h
  have T := @hG.tri
  have U := @hG.uniq
  have n0_1 : r ≠ a := ra.ne
  have n0_2 : r ≠ b := rb.ne
  have n0_3 : r ≠ c := rc.ne
  have n1_2 : a ≠ b := ab
  have n1_3 : a ≠ c := ac
  have n2_3 : b ≠ c := bc
  have n0_4 : r ≠ w0 := z0.symm
  have n0_5 : r ≠ w1 := z1.symm
  have n0_6 : r ≠ w2 := z2.symm
  have n0_7 : r ≠ w3 := z3.symm
  have n0_8 : r ≠ w4 := z4.symm
  have n0_9 : r ≠ w5 := z5.symm
  have n0_10 : r ≠ w6 := z6.symm
  have n0_11 : r ≠ w7 := z7.symm
  have n0_12 : r ≠ w8 := z8.symm
  have n1_4 : a ≠ w0 := e0.ne
  have n2_4 : b ≠ w0 := by rintro rfl; exact T ra e0 rb.symm
  have n3_4 : c ≠ w0 := by rintro rfl; exact T ra e0 rc.symm
  have n1_5 : a ≠ w1 := by rintro rfl; exact T rb e1 ra.symm
  have n2_5 : b ≠ w1 := e1.ne
  have n3_5 : c ≠ w1 := by rintro rfl; exact T rb e1 rc.symm
  have n1_6 : a ≠ w2 := by rintro rfl; exact T rc e2 ra.symm
  have n2_6 : b ≠ w2 := by rintro rfl; exact T rc e2 rb.symm
  have n3_6 : c ≠ w2 := e2.ne
  have n1_7 : a ≠ w3 := e3.ne
  have n2_7 : b ≠ w3 := by rintro rfl; exact T ra e3 rb.symm
  have n3_7 : c ≠ w3 := by rintro rfl; exact T ra e3 rc.symm
  have n1_8 : a ≠ w4 := by rintro rfl; exact T rb e4 ra.symm
  have n2_8 : b ≠ w4 := e4.ne
  have n3_8 : c ≠ w4 := by rintro rfl; exact T rb e4 rc.symm
  have n1_9 : a ≠ w5 := by rintro rfl; exact T rc e5 ra.symm
  have n2_9 : b ≠ w5 := by rintro rfl; exact T rc e5 rb.symm
  have n3_9 : c ≠ w5 := e5.ne
  have n1_10 : a ≠ w6 := e6.ne
  have n2_10 : b ≠ w6 := by rintro rfl; exact T ra e6 rb.symm
  have n3_10 : c ≠ w6 := by rintro rfl; exact T ra e6 rc.symm
  have n1_11 : a ≠ w7 := by rintro rfl; exact T rb e7 ra.symm
  have n2_11 : b ≠ w7 := e7.ne
  have n3_11 : c ≠ w7 := by rintro rfl; exact T rb e7 rc.symm
  have n1_12 : a ≠ w8 := by rintro rfl; exact T rc e8 ra.symm
  have n2_12 : b ≠ w8 := by rintro rfl; exact T rc e8 rb.symm
  have n3_12 : c ≠ w8 := e8.ne
  have n4_7 : w0 ≠ w3 := fun e => d3 e.symm
  have n4_10 : w0 ≠ w6 := fun e => d6 e.symm
  have n5_8 : w1 ≠ w4 := by
    intro e; rw [← e] at p3
    exact n4_7 (U (p := a) (q := w1) n1_5 e0.symm p0 e3.symm p3)
  have n6_9 : w2 ≠ w5 := by
    intro e; rw [← e] at p4
    exact n5_8 (U (p := b) (q := w2) n2_6 e1.symm p1 e4.symm p4)
  have n7_10 : w3 ≠ w6 := by
    intro e; rw [← e] at p5
    exact n6_9 (U (p := c) (q := w3) n3_7 e2.symm p2 e5.symm p5)
  have n8_11 : w4 ≠ w7 := by
    intro e; rw [← e] at p6
    exact n7_10 (U (p := a) (q := w4) n1_8 e3.symm p3 e6.symm p6)
  have n9_12 : w5 ≠ w8 := by
    intro e; rw [← e] at p7
    exact n8_11 (U (p := b) (q := w5) n2_9 e4.symm p4 e7.symm p7)
  have n5_11 : w1 ≠ w7 := by
    intro e; rw [← e] at p6
    exact n4_10 (U (p := a) (q := w1) n1_5 e0.symm p0 e6.symm p6)
  have n6_12 : w2 ≠ w8 := by
    intro e; rw [← e] at p7
    exact n5_11 (U (p := b) (q := w2) n2_6 e1.symm p1 e7.symm p7)
  have n4_5 : w0 ≠ w1 := by
    intro e; rw [← e] at e1
    exact z0 (U n1_2 e0.symm e1.symm ra rb)
  have n4_6 : w0 ≠ w2 := by
    intro e; rw [← e] at e2
    exact z0 (U n1_3 e0.symm e2.symm ra rc)
  have n4_8 : w0 ≠ w4 := by
    intro e; rw [← e] at e4
    exact z0 (U n1_2 e0.symm e4.symm ra rb)
  have n4_9 : w0 ≠ w5 := by
    intro e; rw [← e] at e5
    exact z0 (U n1_3 e0.symm e5.symm ra rc)
  have n4_11 : w0 ≠ w7 := by
    intro e; rw [← e] at e7
    exact z0 (U n1_2 e0.symm e7.symm ra rb)
  have n4_12 : w0 ≠ w8 := by
    intro e; rw [← e] at e8
    exact z0 (U n1_3 e0.symm e8.symm ra rc)
  have n5_6 : w1 ≠ w2 := by
    intro e; rw [← e] at e2
    exact z1 (U n2_3 e1.symm e2.symm rb rc)
  have n5_7 : w1 ≠ w3 := by
    intro e; rw [← e] at e3
    exact z1 (U n1_2.symm e1.symm e3.symm rb ra)
  have n5_9 : w1 ≠ w5 := by
    intro e; rw [← e] at e5
    exact z1 (U n2_3 e1.symm e5.symm rb rc)
  have n5_10 : w1 ≠ w6 := by
    intro e; rw [← e] at e6
    exact z1 (U n1_2.symm e1.symm e6.symm rb ra)
  have n5_12 : w1 ≠ w8 := by
    intro e; rw [← e] at e8
    exact z1 (U n2_3 e1.symm e8.symm rb rc)
  have n6_7 : w2 ≠ w3 := by
    intro e; rw [← e] at e3
    exact z2 (U n1_3.symm e2.symm e3.symm rc ra)
  have n6_8 : w2 ≠ w4 := by
    intro e; rw [← e] at e4
    exact z2 (U n2_3.symm e2.symm e4.symm rc rb)
  have n6_10 : w2 ≠ w6 := by
    intro e; rw [← e] at e6
    exact z2 (U n1_3.symm e2.symm e6.symm rc ra)
  have n6_11 : w2 ≠ w7 := by
    intro e; rw [← e] at e7
    exact z2 (U n2_3.symm e2.symm e7.symm rc rb)
  have n7_8 : w3 ≠ w4 := by
    intro e; rw [← e] at e4
    exact z3 (U n1_2 e3.symm e4.symm ra rb)
  have n7_9 : w3 ≠ w5 := by
    intro e; rw [← e] at e5
    exact z3 (U n1_3 e3.symm e5.symm ra rc)
  have n7_11 : w3 ≠ w7 := by
    intro e; rw [← e] at e7
    exact z3 (U n1_2 e3.symm e7.symm ra rb)
  have n7_12 : w3 ≠ w8 := by
    intro e; rw [← e] at e8
    exact z3 (U n1_3 e3.symm e8.symm ra rc)
  have n8_9 : w4 ≠ w5 := by
    intro e; rw [← e] at e5
    exact z4 (U n2_3 e4.symm e5.symm rb rc)
  have n8_10 : w4 ≠ w6 := by
    intro e; rw [← e] at e6
    exact z4 (U n1_2.symm e4.symm e6.symm rb ra)
  have n8_12 : w4 ≠ w8 := by
    intro e; rw [← e] at e8
    exact z4 (U n2_3 e4.symm e8.symm rb rc)
  have n9_10 : w5 ≠ w6 := by
    intro e; rw [← e] at e6
    exact z5 (U n1_3.symm e5.symm e6.symm rc ra)
  have n9_11 : w5 ≠ w7 := by
    intro e; rw [← e] at e7
    exact z5 (U n2_3.symm e5.symm e7.symm rc rb)
  have n10_11 : w6 ≠ w7 := by
    intro e; rw [← e] at e7
    exact z6 (U n1_2 e6.symm e7.symm ra rb)
  have n10_12 : w6 ≠ w8 := by
    intro e; rw [← e] at e8
    exact z6 (U n1_3 e6.symm e8.symm ra rc)
  have n11_12 : w7 ≠ w8 := by
    intro e; rw [← e] at e8
    exact z7 (U n2_3 e7.symm e8.symm rb rc)
  have far : ¬ G.Adj w0 w8 := fun e => d9 (U (p := a) (q := w8) n1_12 e9.symm p8.symm e0.symm e)
  let f : Fin 13 → V := ![r, a, b, c, w0, w1, w2, w3, w4, w5, w6, w7, w8]
  have h : Occ G (pat 13 3191977197770257571097548810031447107237491938612320765168847291787117349434552953164423944645030532909037983202006102991149182971005115649331434866712511494207764822553824380648207466210116505986427400143265037070303820778505907470350) := by
    refine hG.girth5.occ f (fun x y h => ?_) (fun x y h => ?_) (fun x y h h' => ?_)
    · have : ∀ x y : Fin 13, (pat 13 3191977197770257571097548810031447107237491938612320765168847291787117349434552953164423944645030532909037983202006102991149182971005115649331434866712511494207764822553824380648207466210116505986427400143265037070303820778505907470350).Adj x y → (x, y) ∈ edges ∨ (y, x) ∈ edges := by decide +kernel
      have key : ∀ e ∈ edges, G.Adj (f e.1) (f e.2) := by
        simp only [edges, List.forall_mem_cons]
        exact ⟨ra, rb, rc, e0, e1, e2, e3, e4, e5, e6, e7, e8, p0, p1, p2, p3, p4, p5, p6, p7, fun _ h => absurd h List.not_mem_nil⟩
      rcases this x y h with h | h
      · exact key _ h
      · exact (key _ h).symm
    · by_contra c
      have key : ∀ x y : Fin 13, x < y → f x ≠ f y := by
        intro x y hxy
        fin_cases x <;> fin_cases y <;> first | (exact absurd hxy (by decide)) | assumption
      rcases lt_or_gt_of_ne c with q | q
      · exact key x y q h
      · exact key y x q h.symm
    · have : ∀ x y : Fin 13, x ≠ y → ¬ (pat 13 3191977197770257571097548810031447107237491938612320765168847291787117349434552953164423944645030532909037983202006102991149182971005115649331434866712511494207764822553824380648207466210116505986427400143265037070303820778505907470350).Adj x y → (x = 4 ∧ y = 12) ∨ (x = 12 ∧ y = 4) ∨ Near (pat 13 3191977197770257571097548810031447107237491938612320765168847291787117349434552953164423944645030532909037983202006102991149182971005115649331434866712511494207764822553824380648207466210116505986427400143265037070303820778505907470350) x y := by
        unfold Near; decide +kernel
      rcases this x y h h' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | h
      · exact Or.inr far
      · exact Or.inr fun e => far e.symm
      · exact Or.inl h
  exact occ_of_map h (![8, 6, 10, 4, 12, 0, 7, 9, 5, 11, 2, 1, 3] : Fin 13 → Fin 13) (by decide +kernel)

/-- What is used about `G`: it is a Moore graph of degree at least 57 with the patterns from the earlier files. -/
structure Base (G : SimpleGraph V) [DecidableRel G.Adj] (k : ℕ) : Prop where
  moore : Moore G k
  deg : 57 ≤ k
  ne : Nonempty V
  inv : ¬ Involutional G
  f2 : Occurs G F2_0A ∧ Occurs G F2_04

variable (B : Base G k)
include B
theorem Base.r12 : ∀ r ∈ R_12, Occ G (pat r.1 r.2) := by
  have hG := B.moore
  obtain ⟨h7, h5, h17⟩ := hG.occurs_F1 B.inv
  simp only [R_12, List.forall_mem_cons]
  exact ⟨occ_P hG B.inv, occ_F1 B.f2.2, occ_F2 h17, occ_F3 h7, occ_F4 B.f2.1, occ_F5 h5, fun _ h => absurd h List.not_mem_nil⟩

omit B in
theorem no_X {W : Type*} [Fintype W] {H : SimpleGraph W} (h : Fintype.card W ≤ 12) : ¬ Occ H (pat 13 T_X) := by
  rintro ⟨f⟩
  have := Fintype.card_le_of_injective f f.injective
  rw [Fintype.card_fin] at this; omega

/-- All patterns on at most 12 points. -/
theorem Base.small12 {W : Type u} [Fintype W] {H : SimpleGraph W} (h : Fintype.card W ≤ 12) (g : Girth5 H) (t : TwoDeg H) :
    Occ G H := by
  classical
  have := B.ne
  exact small B.moore B.deg B.r12 L_12_eq D_12_ok (by decide) run12 (by decide) _ W H rfl h g t (no_X h) fun h => Bool.noConfusion h

omit B in
theorem twoDeg_R2 : TwoDeg (pat 13 T_R2) := by
  have key : ∀ v : Fin 13, (univ.filter fun w => w ≤ v ∧ (pat 13 T_R2).Adj v w).card ≤ 2 := by decide +kernel
  intro S hS
  refine ⟨S.max' hS, S.max'_mem hS, fun N hN h => le_trans (card_le_card (t := univ.filter fun w => w ≤ S.max' hS ∧
    (pat 13 T_R2).Adj (S.max' hS) w) fun w hw => ?_) (key (S.max' hS))⟩
  exact mem_filter.2 ⟨mem_univ _, S.le_max' _ (hN hw), h w hw⟩

omit B in
theorem girth5_R2 : Girth5 (pat 13 T_R2) := by
  have h1 : ∀ x y z, (pat 13 T_R2).Adj x y → (pat 13 T_R2).Adj y z → (pat 13 T_R2).Adj z x → False := by decide +kernel
  have h2 : ∀ p q, p ≠ q → ∀ w, (pat 13 T_R2).Adj w p → (pat 13 T_R2).Adj w q → ∀ w', (pat 13 T_R2).Adj w' p →
      (pat 13 T_R2).Adj w' q → w = w' := by decide +kernel
  exact ⟨fun a b c => h1 _ _ _ a b c, fun n a b c d => h2 _ _ n _ a b _ c d⟩

theorem Base.occ_R : Occ G (pat 13 T_R) := by
  classical
  have h1 : End (pat 13 T_R2) 7 8 := by unfold End Two; decide +kernel
  have h2 : End (pat 13 T_R2) 8 7 := by unfold End Two; decide +kernel
  refine copy_sound B.moore.girth5 (attach_line B.moore girth5_R2 (by decide +kernel) ?_ (fun S hS => ?_)
    (s := 7) (t := 8) (by decide +kernel) h1 h2) R_R2
  · have := B.deg
    rw [Fintype.card_fin]; omega
  · have f : (pat 13 T_R2).induce ((S : Set (Fin 13))ᶜ) ↪g pat 13 T_R2 := SimpleGraph.Embedding.induce _
    refine B.small12 ?_ (girth5_R2.part f) (twoDeg_R2.part f)
    obtain ⟨x, hx⟩ := hS
    have := Fintype.card_subtype_lt (p := fun y => y ∈ ((S : Set (Fin 13))ᶜ)) (x := x) (by simpa using hx)
    rw [Fintype.card_fin] at this
    exact Nat.le_of_lt_succ this
theorem Base.occ_L2 : Occ G (pat 13 T_L2) := derive B.moore _ _ check_L2.1 check_L2.2 (occ_L1 B.moore B.inv)
theorem Base.occ_Q1 : Occ G (pat 13 T_Q1) := derive B.moore _ _ check_Q1.1 check_Q1.2 B.occ_L2
theorem Base.occ_Q2 : Occ G (pat 13 T_Q2) := derive B.moore _ _ check_Q2.1 check_Q2.2 B.occ_L2
theorem Base.occ_Q3 : Occ G (pat 13 T_Q3) := derive B.moore _ _ check_Q3.1 check_Q3.2 B.occ_Q1
theorem Base.occ_Q4 : Occ G (pat 13 T_Q4) := derive B.moore _ _ check_Q4.1 check_Q4.2 B.occ_Q3
theorem Base.occ_Q5 : Occ G (pat 13 T_Q5) := derive B.moore _ _ check_Q5.1 check_Q5.2 B.occ_Q2
theorem Base.occ_Q6 : Occ G (pat 13 T_Q6) := derive B.moore _ _ check_Q6.1 check_Q6.2 B.occ_Q4
theorem Base.occ_Q7 : Occ G (pat 13 T_Q7) := derive B.moore _ _ check_Q7.1 check_Q7.2 B.occ_Q5
theorem Base.occ_Q8 : Occ G (pat 13 T_Q8) := derive B.moore _ _ check_Q8.1 check_Q8.2 (B.r12 (_, T_F5) (by simp [R_12]))
theorem Base.occ_Y : Occ G (pat 13 T_Y) := derive B.moore _ _ check_Y.1 check_Y.2 B.occ_R
theorem Base.occ_Q9 : Occ G (pat 13 T_Q9) := derive B.moore _ _ check_Q9.1 check_Q9.2 (B.r12 (_, T_F3) (by simp [R_12]))
theorem Base.occ_Q10 : Occ G (pat 13 T_Q10) := derive B.moore _ _ check_Q10.1 check_Q10.2 B.occ_Q9
theorem Base.occ_Q11 : Occ G (pat 13 T_Q11) := derive B.moore _ _ check_Q11.1 check_Q11.2 B.occ_Q8
theorem Base.occ_Q12 : Occ G (pat 13 T_Q12) := derive B.moore _ _ check_Q12.1 check_Q12.2 B.occ_Q11
theorem Base.occ_Q13 : Occ G (pat 13 T_Q13) := derive B.moore _ _ check_Q13.1 check_Q13.2 B.occ_Q11
theorem Base.occ_Q14 : Occ G (pat 13 T_Q14) := derive B.moore _ _ check_Q14.1 check_Q14.2 B.occ_Q12
theorem Base.occ_Q15 : Occ G (pat 13 T_Q15) := derive B.moore _ _ check_Q15.1 check_Q15.2 B.occ_Q8
theorem Base.occ_Q16 : Occ G (pat 13 T_Q16) := derive B.moore _ _ check_Q16.1 check_Q16.2 B.occ_L2
theorem Base.occ_Q17 : Occ G (pat 13 T_Q17) := derive B.moore _ _ check_Q17.1 check_Q17.2 B.occ_Q8
theorem Base.occ_Q18 : Occ G (pat 13 T_Q18) := derive B.moore _ _ check_Q18.1 check_Q18.2 B.occ_Q2
theorem Base.occ_Q19 : Occ G (pat 13 T_Q19) := derive B.moore _ _ check_Q19.1 check_Q19.2 B.occ_L2
theorem Base.occ_Q20 : Occ G (pat 13 T_Q20) := derive B.moore _ _ check_Q20.1 check_Q20.2 B.occ_Q19
theorem Base.occ_Q21 : Occ G (pat 13 T_Q21) := derive B.moore _ _ check_Q21.1 check_Q21.2 B.occ_Q14
end PetersenParity.Forced

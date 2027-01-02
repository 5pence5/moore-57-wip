import PetersenParity.Forced.Seeds
import PetersenParity.Forced.All13
import PetersenParity.Forced.All16
/-! # Small patterns in every Moore graph of degree 57

`G` is a 57-regular graph on 3,250 points with girth at least five and `H` is a finite graph with girth at least five.
`H` occurs in `G` if it is an induced subgraph of `G`. -/
set_option linter.unusedSectionVars false
namespace PetersenParity.Forced
open PetersenParity Finset
universe u v
variable {V : Type v} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj] {k : ℕ}

theorem _root_.PetersenParity.Girth5.of_egirth {W : Type*} {H : SimpleGraph W} (h : 5 ≤ H.egirth) : Girth5 H := by
  constructor
  · intro x y z xy yz zx
    have hc : (SimpleGraph.Walk.cons xy (.cons yz (.cons zx .nil))).IsCycle := by
      rw [SimpleGraph.Walk.isCycle_def]
      have := xy.ne; have := yz.ne; have := zx.ne
      simp_all [eq_comm]
    have := h.trans hc.egirth_le_length
    simp at this; exact absurd this (by decide)
  · intro p q w w' hpq h1 h2 h3 h4
    by_contra hw
    have hc : (SimpleGraph.Walk.cons h1 (.cons h3.symm (.cons h4 (.cons h2.symm .nil)))).IsCycle := by
      rw [SimpleGraph.Walk.isCycle_def]
      have := h1.ne; have := h2.ne; have := h3.ne; have := h4.ne
      simp_all [eq_comm]
    have := h.trans hc.egirth_le_length
    simp at this; exact absurd this (by decide)

theorem Base.of_57 (hreg : G.IsRegularOfDegree 57) (hcard : Fintype.card V = 57 ^ 2 + 1) (hgirth : 5 ≤ G.egirth) : Base G 57 := by
  have hG := Moore.of_girth hreg hcard hgirth
  have : Nonempty V := Fintype.card_pos_iff.1 (by omega)
  exact ⟨hG, le_rfl, this, fun hI => absurd (hG.mod_four hI (by decide) (by decide)) (by decide), hG.occurs_F2 (by decide)⟩

theorem Base.r16 (B : Base G k) : ∀ r ∈ R_16, Occ G (pat r.1 r.2) := by
  have h := B.r12
  simp only [R_12, R_16, List.forall_mem_cons] at h ⊢
  exact ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1, B.occ_Y, fun _ h => absurd h List.not_mem_nil⟩

theorem Base.r13 (B : Base G k) : ∀ r ∈ R_13, Occ G (pat r.1 r.2) := by
  have h := B.r12
  simp only [R_12, R_13, List.forall_mem_cons] at h ⊢
  exact ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1, occ_L1 B.moore B.inv, B.occ_L2, B.occ_Q1, B.occ_Q2, B.occ_Q3, B.occ_Q4, B.occ_Q5, B.occ_Q6, B.occ_Q7, B.occ_Q8, B.occ_Y, B.occ_Q9, B.occ_Q10, B.occ_Q11, B.occ_Q12, B.occ_Q13, B.occ_Q14, B.occ_Q15, B.occ_Q16, B.occ_Q17, B.occ_Q18, B.occ_Q19, B.occ_Q20, B.occ_Q21,
    fun _ h => absurd h List.not_mem_nil⟩

/-! ### The Petersen graph -/
def L3 : List (ℕ × ℕ) := [(10, 20775753723740780863039751723421983139701077881734165299455200168896385051777911643712514706291491172544180921118105106325048371390491695103840704123360335368786527341510656014), (10, 20281092920794571794945562297242573953828509556079562098101012944748392168210012307618151083336199355598768979179515735241881814380366523185357008367769377271344450569177661454)]
theorem run3 : go (par3 L3) 30 1 0 0 0 = true := by decide +kernel

/-- No part of `H` is a Petersen graph. -/
def NoPetersen {W : Type*} (H : SimpleGraph W) : Prop := ∀ f : petersen →g H, ¬ Function.Injective f

theorem no_L3 {W : Type*} {H : SimpleGraph W} (h : NoPetersen H) : ∀ p ∈ L3, ¬ Occ H (pat p.1 p.2) := by
  have key : ∀ {T : ℕ} (p : ZMod 5 × Bool → Fin 10), ((∀ x y, p x = p y → x = y) ∧ ∀ x y, petersen.Adj x y → (pat 10 T).Adj (p x) (p y)) →
      ¬ Occ H (pat 10 T) := fun p hp ⟨f⟩ =>
    h ⟨fun x => f (p x), fun {x y} e => f.map_adj_iff.2 (hp.2 x y e)⟩ fun x y e => hp.1 x y (f.injective e)
  simp only [L3, List.forall_mem_cons]
  exact ⟨key (fun x => (![0, 1, 8, 4, 3, 2, 6, 7, 9, 5] : Fin 10 → Fin 10) ⟨x.1.val + (if x.2 then 5 else 0), by have := ZMod.val_lt x.1; split <;> omega⟩) (by decide +kernel), key (fun x => (![0, 1, 9, 4, 3, 2, 7, 6, 8, 5] : Fin 10 → Fin 10) ⟨x.1.val + (if x.2 then 5 else 0), by have := ZMod.val_lt x.1; split <;> omega⟩) (by decide +kernel),
    fun _ h => absurd h List.not_mem_nil⟩

/-- Ten points that carry a Petersen graph span at least 15 lines. -/
theorem noPetersen_of_four {W : Type*} [DecidableEq W] {H : SimpleGraph W} [DecidableRel H.Adj]
    (hs : ∀ S : Finset W, (H.induce (S : Set W)).edgeFinset.card ≤ S.card + 4) : NoPetersen H := by
  intro f hf
  let S : Finset W := univ.image f
  have hS : S.card = 10 := by rw [card_image_of_injective _ hf]; decide
  let g : ZMod 5 × Bool → ↥(S : Set W) := fun x => ⟨f x, mem_image_of_mem _ (mem_univ _)⟩
  have hg : Function.Injective g := fun x y e => hf (congrArg Subtype.val e)
  have h15 : petersen.edgeFinset.card = 15 := by decide +kernel
  have h := card_le_card_of_injOn (s := petersen.edgeFinset) (t := (H.induce (S : Set W)).edgeFinset) (Sym2.map g)
    (fun e he => ?_) (Sym2.map.injective hg).injOn
  · have := hs S; omega
  · induction e using Sym2.ind with
    | _ x y =>
      rw [mem_coe, SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet] at he
      rw [Sym2.map_mk, mem_coe, SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet]
      exact f.map_adj he

/-! ### The theorems -/
section
variable (hreg : G.IsRegularOfDegree 57) (hcard : Fintype.card V = 57 ^ 2 + 1) (hgirth : 5 ≤ G.egirth)
variable {W : Type u} [Fintype W] (H : SimpleGraph W) (hH : 5 ≤ H.egirth)
include hreg hcard hgirth hH

/-- **Theorem A.** Every graph of girth at least five on at most 12 points, in which every nonempty set of points has a
member with at most two neighbours in the set, is an induced subgraph of `G`. -/
theorem patterns_12 (hW : Fintype.card W ≤ 12) (t : TwoDeg H) : Nonempty (H ↪g G) :=
  (Base.of_57 hreg hcard hgirth).small12 hW (.of_egirth hH) t

/-- **Theorem B.** Every graph of girth at least five on at most 11 points that contains no Petersen graph is an induced subgraph
of `G`. -/
theorem patterns_11 (hW : Fintype.card W ≤ 11) (hP : NoPetersen H) : Nonempty (H ↪g G) :=
  patterns_12 hreg hcard hgirth H hH (by omega)
    (twoDeg_of run3 (.of_egirth hH) (no_L3 hP) fun S _ => (card_le_univ S).trans hW)

/-- The one pattern on 13 points that stays open. -/
def openPattern : SimpleGraph (Fin 13) := pat 13 T_X

/-- **Theorem C.** The same for 13 points, with one possible exception. -/
theorem patterns_13 (hW : Fintype.card W ≤ 13) (t : TwoDeg H) (hX : ¬ Nonempty (openPattern ≃g H)) : Nonempty (H ↪g G) := by
  classical
  have B := Base.of_57 hreg hcard hgirth
  have := B.ne
  refine small B.moore B.deg B.r13 L_13_eq D_13_ok (by decide) run13 (by decide) _ W H rfl hW (.of_egirth hH) t ?_
    fun h => Bool.noConfusion h
  rintro ⟨f⟩
  have h1 : Fintype.card (Fin 13) = Fintype.card W :=
    le_antisymm (Fintype.card_le_of_injective f f.injective) (by rw [Fintype.card_fin]; exact hW)
  exact hX ⟨⟨Equiv.ofBijective f ((Fintype.bijective_iff_injective_and_card f).2 ⟨f.injective, h1⟩), f.map_adj_iff⟩⟩

open Classical in
/-- **Theorem D.** Let `H` have girth at least five and at most 16 points. If `H` contains no Petersen graph and any `s` points of
`H` span at most `s + 5` lines, then `H` is an induced subgraph of `G`. -/
theorem patterns_16 (hW : Fintype.card W ≤ 16) (hP : NoPetersen H)
    (hs : ∀ S : Finset W, (H.induce (S : Set W)).edgeFinset.card ≤ S.card + 5) : Nonempty (H ↪g G) := by
  have B := Base.of_57 hreg hcard hgirth
  have := B.ne
  have sp : Sparse H := by
    intro S
    have h1 := (H.induce (S : Set W)).sum_degrees_eq_twice_card_edges
    have h2 : ∑ v ∈ S, (S.filter fun w => H.Adj v w).card = ∑ v : ↥(S : Set W), (H.induce (S : Set W)).degree v := by
      rw [← sum_coe_sort S]
      refine sum_congr rfl fun v _ => ?_
      rw [← SimpleGraph.card_neighborFinset_eq_degree]
      symm
      refine card_bij (fun w _ => (w : W)) (fun w hw => ?_) (fun w _ w' _ e => Subtype.ext e) fun w hw => ?_
      · exact mem_filter.2 ⟨w.2, by simpa using hw⟩
      · obtain ⟨a, b⟩ := mem_filter.1 hw
        exact ⟨⟨w, a⟩, by simpa using b, rfl⟩
    have h3 := hs S
    have h4 : ∑ v ∈ S, (S.filter fun w => H.Adj v w).card ≤ 2 * (S.card + 5) := by
      rw [h2, h1]; omega
    convert h4
  have t : TwoDeg H := twoDeg_of run3 (.of_egirth hH) (no_L3 hP) sp.le
  refine small B.moore B.deg B.r16 L_16_eq D_16_ok (by decide) run16 (by decide) _ W H rfl hW (.of_egirth hH) t ?_ fun _ => sp
  -- the open pattern has 13 points and 19 lines
  rintro ⟨f⟩
  have h := sp.part f univ
  have h' : ∑ v, ((univ : Finset (Fin 13)).filter fun w => (pat 13 T_X).Adj v w).card ≤ 2 * (13 + 5) := by
    convert h
    simp
  exact absurd h' (by decide +kernel)

open Classical in
/-- **Theorem E.** If any `s` points of `H` span at most `s + 4` lines, no condition on the Petersen graph is needed. -/
theorem patterns_16_four (hW : Fintype.card W ≤ 16)
    (hs : ∀ S : Finset W, (H.induce (S : Set W)).edgeFinset.card ≤ S.card + 4) : Nonempty (H ↪g G) :=
  patterns_16 hreg hcard hgirth H hH hW (noPetersen_of_four hs) fun S => (hs S).trans (by omega)
end
end PetersenParity.Forced

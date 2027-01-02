/- Further facts on the 400 planes of a set of space type. -/
import SpaceSets.Polar

open Finset CocliqueOverlap

namespace SpaceSets

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
variable {C E : Finset V} {Ds : Finset (Finset V)} (hG : G.IsSRGWith 3250 57 0 1)
include hG

/-- Two planes share eight points and one line. -/
theorem meet_planes (h : Space G C Ds) {D D' : Finset V} (hD : D ∈ Ds) (hD' : G.IsIndepSet D')
    (hc : #D' = 400) (hm : #(D' ∩ C) = 343) (hne : D' ≠ D) :
    #((D' ∩ C) \ D) = 49 ∧ #(D' ∩ (D \ C)) = 1 ∧ #((C \ D) \ D') = 8 := by
  have hyC : D' ≠ C := fun e => by rw [e, inter_self, h.card] at hm; omega
  have f := form hG h hD' hc hyC hD
  have t := (third_294 hG h.ind (h.indD D hD) h.card (h.cardD D hD) (h.meet D hD) hD' hc hyC hne).2
  have m2 := h.meet D hD
  have c0 := h.card
  have h3 := card_sdiff_add_card_inter (D' ∩ C) D
  rw [inter_assoc] at h3
  have h4 := card_sdiff_add_card_inter (C \ D) D'
  have h5 := card_sdiff_add_card_inter C D
  have e : (C \ D) ∩ D' = (D' ∩ C) \ D := by ext; simp; tauto
  rw [e] at h4
  omega

/-- The list `Ds` contains every plane. -/
theorem Space.all (h : Space G C Ds) (hE : G.IsIndepSet E) (he : #E = 400) (hm : #(E ∩ C) = 343) :
    E ∈ Ds := by
  by_contra hno
  have h1 := h.sum_one (W := E ∩ C) inter_subset_right
  rw [sum_congr rfl fun D hD => (meet_planes hG h hD hE he hm (by rintro rfl; exact hno hD)).1,
    sum_const, h.planes, hm] at h1
  norm_num at h1

/-- Each line is in eight planes. -/
theorem Space.planes_on (h : Space G C Ds) {l : V} (hl : l ∉ C) : #{D ∈ Ds | l ∈ D} = 8 := by
  have h8 := eight hG h.ind h.card hl
  obtain ⟨a, b, ha, hb, hab⟩ := one_lt_card_iff.1 (by unfold dg at h8; omega :
    1 < #(G.neighborFinset l ∩ C))
  simp only [mem_inter, SimpleGraph.mem_neighborFinset] at ha hb
  rw [← h.two a ha.2 b hb.2 hab]
  congr 1
  refine filter_congr fun D hD => ⟨fun hlD => ⟨fun h' => ?_, fun h' => ?_⟩, fun hh => ?_⟩
  · exact h.indD D hD (mem_coe.2 hlD) (mem_coe.2 h') ha.1.ne ha.1
  · exact h.indD D hD (mem_coe.2 hlD) (mem_coe.2 h') hb.1.ne hb.1
  · obtain ⟨g, hg, -⟩ := (plane_of_overlap hG h.ind (h.indD D hD) h.card (h.cardD D hD)
      (h.meet D hD)).one_line hG (mem_sdiff.2 ⟨ha.2, hh.1⟩) (mem_sdiff.2 ⟨hb.2, hh.2⟩) hab
    rw [uc hG hab ha.1 hb.1 hg.2.1 hg.2.2]
    exact (mem_sdiff.1 hg.1).1

theorem star_inj {x y : V} (hG' : G.IsIndepSet C) (hx : x ∈ C) (h : ∀ l ∉ C, G.Adj l x → G.Adj l y) :
    x = y := by
  by_contra hne
  have hd : #(G.neighborFinset x) = 57 := by
    rw [G.card_neighborFinset_eq_degree, hG.regular.degree_eq]
  obtain ⟨a, b, ha, hb, hab⟩ := one_lt_card_iff.1 (by omega : 1 < #(G.neighborFinset x))
  rw [SimpleGraph.mem_neighborFinset] at ha hb
  have out : ∀ l, G.Adj x l → l ∉ C := fun l hl hC => hG' (mem_coe.2 hx) (mem_coe.2 hC) hl.ne hl
  exact hab (uc hG hne ha.symm (h a (out a ha) ha.symm) hb.symm (h b (out b hb) hb.symm))

omit hG in
/-- A graph of degree 57 on 3250 vertices without cycles of length 3 and 4 is a Moore graph. -/
theorem srg_of (hV : Fintype.card V = 3250) (hr : ∀ v, #(G.neighborFinset v) = 57)
    (tri : ∀ a b w, G.Adj a b → G.Adj w a → G.Adj w b → False)
    (un : ∀ a b w w', a ≠ b → G.Adj w a → G.Adj w b → G.Adj w' a → G.Adj w' b → w = w') :
    G.IsSRGWith 3250 57 0 1 := by
  have cn : ∀ a b, Fintype.card (G.commonNeighbors a b) = #(G.neighborFinset a ∩ G.neighborFinset b) := by
    intro a b
    rw [← Set.toFinset_card]; congr 1; ext; rw [Set.mem_toFinset]; simp [SimpleGraph.mem_commonNeighbors]
  have z0 : ∀ a b, G.Adj a b → #(G.neighborFinset a ∩ G.neighborFinset b) = 0 := fun a b hab => by
    rw [card_eq_zero, eq_empty_iff_forall_notMem]
    intro w hw
    simp only [mem_inter, SimpleGraph.mem_neighborFinset] at hw
    exact tri a b w hab hw.1.symm hw.2.symm
  have z1 : ∀ a b, a ≠ b → #(G.neighborFinset a ∩ G.neighborFinset b) ≤ 1 := fun a b hab =>
    card_le_one.2 fun w hw w' hw' => by
      simp only [mem_inter, SimpleGraph.mem_neighborFinset] at hw hw'
      exact un a b w w' hab hw.1.symm hw.2.symm hw'.1.symm hw'.2.symm
  refine ⟨hV, fun v => by rw [← G.card_neighborFinset_eq_degree]; exact hr v, fun a b hab => ?_,
    fun a b hab hn => ?_⟩
  · rw [cn, z0 a b hab]
  · rw [cn]
    have s1 : ∑ y, #(G.neighborFinset a ∩ G.neighborFinset y) = 57 * 57 := by
      have : ∀ y, #(G.neighborFinset a ∩ G.neighborFinset y) = ∑ w ∈ G.neighborFinset a,
          if y ∈ G.neighborFinset w then 1 else 0 := fun y => by
        rw [← card_filter]; congr 1; ext w; simp [G.adj_comm]
      simp_rw [this]
      rw [sum_comm, sum_congr rfl fun w _ => by rw [← card_filter, filter_mem_eq_inter, univ_inter, hr w],
        sum_const, hr a, smul_eq_mul]
    have s2 : ∑ y ∈ (G.neighborFinset a)ᶜ.erase a, #(G.neighborFinset a ∩ G.neighborFinset y) =
        ∑ y ∈ (G.neighborFinset a)ᶜ.erase a, 1 := by
      rw [← sum_add_sum_compl (G.neighborFinset a), sum_eq_zero fun y hy =>
        z0 a y ((SimpleGraph.mem_neighborFinset _ _ _).1 hy), zero_add,
        ← add_sum_erase _ _ (by simp : a ∈ (G.neighborFinset a)ᶜ), inter_self, hr] at s1
      rw [sum_const, card_erase_of_mem (by simp), card_compl, hV, hr, smul_eq_mul]
      omega
    exact (sum_eq_sum_iff_of_le fun y hy => z1 a y (ne_of_mem_erase hy).symm).1 s2 b (by
      simp [hab.symm, hn])

end SpaceSets

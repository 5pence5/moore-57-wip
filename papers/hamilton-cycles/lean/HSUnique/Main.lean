import HSUnique.Total
import HSUnique.Seven
/-! # Uniqueness of the Hoffman–Singleton graph, and degrees up to 7 -/
namespace HSUnique
variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj] {k : ℕ}

namespace Moore
variable (hG : Moore G k)
include hG

theorem exists_pent [Nonempty V] (hk : 2 ≤ k) : ∃ c0 c1 c2 c3 c4, Pent G c0 c1 c2 c3 c4 := by
  have two : ∀ v x, ∃ y, y ≠ x ∧ G.Adj v y := by
    intro v x
    have h1 : 1 < (G.neighborFinset v).card := by
      rw [SimpleGraph.card_neighborFinset_eq_degree, hG.regular v]; omega
    obtain ⟨y, hy, hne⟩ := Finset.exists_mem_ne h1 x
    exact ⟨y, hne, by simpa using hy⟩
  obtain ⟨v⟩ := ‹Nonempty V›
  obtain ⟨a, -, va⟩ := two v v
  obtain ⟨b, ba, vb⟩ := two v a
  obtain ⟨c, cv, ac⟩ := two a v
  have cb : c ≠ b := by rintro rfl; exact hG.tri va ac vb.symm
  have cb' : ¬ G.Adj c b := fun h => cv (hG.uniq ba.symm ac.symm h va vb)
  obtain ⟨h1, h2⟩ := hG.cn_spec cb cb'
  exact ⟨v, a, c, _, b, va, ac, h1.symm, h2, vb.symm⟩

omit hG [Fintype V] [DecidableEq V] [DecidableRel G.Adj] in
/-- If every pentagram attached to the pentagon closes, there is a frame with `k - 2` pentagrams. -/
theorem _root_.HSUnique.exists_frame {c0 c1 c2 c3 c4 : V} (hc : Pent G c0 c1 c2 c3 c4)
    (hcl : ∀ p, G.Adj p c0 → p ≠ c1 → p ≠ c4 → Closed G c1 c2 c3 c4 p) :
    ∃ E, Frame G {p // G.Adj p c0 ∧ p ≠ c1 ∧ p ≠ c4}
      (![c0, c1, c2, c3, c4] : Fin 5 → V) E := by
  choose x1 x2 x3 x4 h1 h2 h3 h4 h5 h6 h7 h8 h9 using
    fun b : {p // G.Adj p c0 ∧ p ≠ c1 ∧ p ≠ c4} => hcl b.1 b.2.1 b.2.2.1 b.2.2.2
  refine ⟨fun b => (![b.1, x1 b, x2 b, x3 b, x4 b] : Fin 5 → V), ?_, ?_, ?_, ?_⟩
  · intro i; fin_cases i
    exacts [hc.h01, hc.h12, hc.h23, hc.h34, hc.h40]
  · intro b i; fin_cases i
    exacts [b.2.1, h1 b, h2 b, h3 b, h4 b]
  · intro b i; fin_cases i
    exacts [h5 b, h8 b, h6 b, h9 b, h7 b]
  · intro b b' e; exact Subtype.ext e

theorem card_petals {c0 c1 c2 c3 c4 : V} (hc : Pent G c0 c1 c2 c3 c4) :
    Fintype.card {p // G.Adj p c0 ∧ p ≠ c1 ∧ p ≠ c4} + 2 = k := by
  have c14 : c1 ≠ c4 := by rintro rfl; exact hG.tri hc.h12 hc.h23 hc.h34
  rw [Fintype.card_subtype]
  have e : (Finset.univ.filter fun p => G.Adj p c0 ∧ p ≠ c1 ∧ p ≠ c4) =
      ((G.neighborFinset c0).erase c1).erase c4 := by
    ext p; simp [G.adj_comm p c0]; tauto
  have a1 := Finset.card_erase_add_one (s := (G.neighborFinset c0).erase c1) (a := c4)
    (by simp [c14.symm, hc.h40.symm])
  have a2 := Finset.card_erase_add_one (s := G.neighborFinset c0) (a := c1) (by simpa using hc.h01)
  rw [SimpleGraph.card_neighborFinset_eq_degree, hG.regular c0] at a2
  rw [e]; omega

end Moore

/-- **Uniqueness.** Every Moore graph of diameter two and degree 7 is the Hoffman–Singleton graph. -/
theorem unique_seven [Nonempty V] (hG : Moore G 7) : Nonempty (HS ≃g G) := by
  obtain ⟨c0, c1, c2, c3, c4, hc⟩ := hG.exists_pent (by norm_num)
  obtain ⟨E, h⟩ := exists_frame hc fun p hp p1 p4 => hG.closed (by norm_num) hc hp p1 p4
  have hcard := hG.card_petals hc
  have e : F ≃ {p // G.Adj p c0 ∧ p ≠ c1 ∧ p ≠ c4} :=
    Fintype.equivOfCardEq (by rw [ZMod.card]; omega)
  have h' : Frame G F _ fun b => E (e b) :=
    ⟨h.cc, fun b => h.ec _, fun b => h.ee _, fun b b' q => e.injective (h.inj0 _ _ q)⟩
  exact h'.iso hG

/-- A vertex off the pentagon and its petals exists as soon as `k ≥ 4`. -/
theorem Moore.exists_far (hG : Moore G k) (hk : 4 ≤ k) {c0 c1 c2 c3 c4 p : V}
    (hc : Pent G c0 c1 c2 c3 c4) (hp : G.Adj p c0) (p1 : p ≠ c1) (p4 : p ≠ c4) :
    ∃ f, G.Adj p f ∧ Far G c0 c1 c2 c3 c4 f := by
  have := hG.card_S hc hp p1 p4
  obtain ⟨f, hf⟩ := Finset.card_pos.1 (show 0 < (hG.S c0 c1 c2 c3 c4 p).card by omega)
  exact ⟨f, hG.mem_S.1 hf⟩

/-- A far vertex has five petals. If it also has a far neighbour, the degree is at least 6. -/
theorem Moore.far_degree (hG : Moore G k) {c0 c1 c2 c3 c4 p f : V} (hc : Pent G c0 c1 c2 c3 c4)
    (hp : G.Adj p c0) (hf : Far G c0 c1 c2 c3 c4 f) (pf : G.Adj p f) :
    5 ≤ k ∧ ∀ y, G.Adj f y → Far G c0 c1 c2 c3 c4 y → 6 ≤ k := by
  obtain ⟨hs, d12, d13, d14, d23, d24, d34⟩ := hG.petals hc hp hf pf
  have card4 : (({x | G.Adj f x ∧ x ≠ p ∧ ¬ Far G c0 c1 c2 c3 c4 x} : Finset V)).card = 4 := by
    rw [hs, Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_pair d34] <;>
      simp_all
  have sub : insert p ({x | G.Adj f x ∧ x ≠ p ∧ ¬ Far G c0 c1 c2 c3 c4 x} : Finset V) ⊆
      G.neighborFinset f := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_filter, Finset.mem_univ, true_and] at hx
    rw [SimpleGraph.mem_neighborFinset]
    rcases hx with rfl | hx
    exacts [pf.symm, hx.1]
  have ins := Finset.card_insert_of_notMem (a := p)
    (s := ({x | G.Adj f x ∧ x ≠ p ∧ ¬ Far G c0 c1 c2 c3 c4 x} : Finset V)) (by simp)
  have le := Finset.card_le_card sub
  have deg := G.card_neighborFinset_eq_degree f
  rw [hG.regular f] at deg
  rw [card4] at ins
  refine ⟨by omega, fun y fy hy => ?_⟩
  by_contra hk
  have eq := Finset.eq_of_subset_of_card_le sub (by omega)
  have hy' : y ∈ G.neighborFinset f := by simpa using fy
  rw [← eq] at hy'
  simp only [Finset.mem_insert, Finset.mem_filter, Finset.mem_univ, true_and] at hy'
  rcases hy' with rfl | h
  exacts [hy.1 hp, h.2.2 hy]

/-- **Degrees 4, 5 and 6 are impossible**, with no eigenvalues. A far vertex needs five petals, so
`k ≥ 5`. At `k = 5` it has no far neighbour, but the count says there are far walks. At `k = 6` the
count says that all four pentagrams close, and a far vertex has at most one neighbour in each. -/
theorem no_four_five_six [Nonempty V] (h4 : 4 ≤ k) (h6 : k ≤ 6) : ¬ Moore G k := by
  intro hG
  obtain ⟨c0, c1, c2, c3, c4, hc⟩ := hG.exists_pent (by omega)
  have hcard := hG.card_petals hc
  obtain ⟨⟨p, hp, p1, p4⟩⟩ := Fintype.card_pos_iff.1
    (show 0 < Fintype.card {p // G.Adj p c0 ∧ p ≠ c1 ∧ p ≠ c4} by omega)
  obtain ⟨f, pf, hf⟩ := hG.exists_far h4 hc hp p1 p4
  have k5 := (hG.far_degree hc hp hf pf).1
  have hk : k = 5 ∨ k = 6 := by omega
  rcases hk with rfl | rfl
  · have e : Moore.walks G c0 c1 c2 c3 c4 p = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      rintro ⟨f1, f2, f3, f4⟩ hw
      simp only [Moore.walks, Finset.mem_filter, Finset.mem_univ, true_and] at hw
      obtain ⟨⟨g1, g2, -⟩, h1, h2, -, -⟩ := hw
      exact absurd ((hG.far_degree hc hp h1 g1).2 f2 g2 h2) (by norm_num)
    have := hG.formula hc hp p1 p4
    rw [e] at this
    split_ifs at this <;> norm_num at this
  · obtain ⟨E, h⟩ := exists_frame hc fun p hp p1 p4 => hG.closed (by norm_num) hc hp p1 p4
    have hx : Fr G (![c0, c1, c2, c3, c4] : Fin 5 → V) f := by
      intro i; fin_cases i
      exacts [hf.1, hf.2.1, hf.2.2.1, hf.2.2.2.1, hf.2.2.2.2]
    obtain ⟨g, hg, -⟩ := h.petals_apart hG hcard hx
    have := Fintype.card_le_of_injective g hg
    rw [ZMod.card] at this
    omega

/-- At degree 57 the count is 137,700, or 137,698 when the pentagram does not close. -/
theorem count_57 (hG : Moore G 57) {c0 c1 c2 c3 c4 p : V} (hc : Pent G c0 c1 c2 c3 c4)
    (hp : G.Adj p c0) (p1 : p ≠ c1) (p4 : p ≠ c4) :
    (Moore.walks G c0 c1 c2 c3 c4 p).card = if Closed G c1 c2 c3 c4 p then 137700 else 137698 := by
  have h := hG.formula hc hp p1 p4
  split_ifs at h ⊢ <;> norm_num at h <;> omega

end HSUnique

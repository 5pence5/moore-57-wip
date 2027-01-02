import MatchingsDRG.Tutte
import MatchingsDRG.Dist

/-!
# Matchings in antipodal distance-regular graphs of diameter 3

Conjecture 4.1 of Cioabă, Koolen and Li (2017) for this class: in a graph of degree `k` and even
order, any `⌈k/2⌉ - 1` disjoint edges lie in a perfect matching.
-/

open Finset

set_option linter.unusedSectionVars false

namespace MatchingsDRG

universe w
variable {V : Type w} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
variable {I : Type*} [Fintype I] [DecidableEq I] {φ : V → I} {r μ : ℕ}

/-- Deleting fewer than `n - 1` vertices leaves a perfect matching, outside the bipartite case. -/
theorem IsCover.delete (h : IsCover G φ r μ) (hμ : 1 ≤ μ) (hr : 2 ≤ r)
    (hn : 3 ≤ Fintype.card I) (hbip : r = 2 → μ + 3 ≤ Fintype.card I) (X : Set V)
    (hX : X.ncard + 2 ≤ Fintype.card I) (hev : Even (Nat.card (Xᶜ : Set V))) :
    ∃ N : (G.induce Xᶜ).Subgraph, N.IsPerfectMatching := by
  by_contra hno
  obtain ⟨C, _, _, S, p, hS, hXS, hc⟩ := exists_cut X hev hno
  have h1 : X.ncard ≤ S.card := by
    rw [← Set.ncard_coe_finset]; exact Set.ncard_le_ncard hXS
  have := h.good hS hμ hr hn hbip (by omega)
  omega

/-- The bipartite case: two sides of `n` vertices, each vertex joined to all but one of the other
side. -/
theorem IsCover.bip (h : IsCover G φ 2 μ) (hμ : 1 ≤ μ) (hn : 3 ≤ Fintype.card I)
    (col : V → Bool) (hcol : ∀ u v, G.Adj u v → col u ≠ col v) {M : G.Subgraph}
    (hM : M.IsMatching) (hX : M.verts.ncard + 2 ≤ Fintype.card I)
    (hev : Even (Nat.card (M.vertsᶜ : Set V))) :
    ∃ N : (G.induce M.vertsᶜ).Subgraph, N.IsPerfectMatching := by
  classical
  by_contra hno
  obtain ⟨C, _, _, S, p, hS, hXS, hc⟩ := exists_cut M.verts hev hno
  have h1 : M.verts.ncard ≤ S.card := by
    rw [← Set.ncard_coe_finset]; exact Set.ncard_le_ncard hXS
  by_cases hc2 : Fintype.card C = 2
  · have h2 := card_hit (φ := φ) (S := S)
    have h3 := card_image_le (s := S) (f := φ)
    by_cases hm : 2 ≤ (missed φ S).card
    · have := h.miss hS hμ (by omega) hm
      omega
    · omega
  have fib3 : ∀ a b c, a ≠ b → a ≠ c → b ≠ c → φ a = φ c → φ b = φ c → False := by
    intro a b c hab hac hbc h1 h2
    have h3 : ({a, b, c} : Finset V) ⊆ univ.filter fun v => φ v = φ c := by
      intro v hv
      simp only [mem_insert, mem_singleton] at hv
      rcases hv with rfl | rfl | rfl <;> simp [h1, h2]
    have h4 := card_le_card h3
    rw [h.fibre, card_eq_three.2 ⟨a, b, c, hab, hac, hbc, rfl⟩] at h4
    omega
  have same : ∀ x y, x ∉ S → y ∉ S → p x ≠ p y → col x ≠ col y → φ x = φ y := by
    intro x y hx hy hp hxy
    by_contra hf
    have h2 := h.agr_cut hS hx hy hp hf
    obtain ⟨k, hk⟩ := card_pos.1 (by omega : 0 < (h.agr x y).card)
    rw [mem_agr] at hk
    have hna : ¬ G.Adj x y := fun ha => hp (hS.closed x y hx hy ha)
    have hkx : k ≠ φ x := by
      rintro rfl
      rw [nb_self] at hk
      exact hna ((h.adj_iff).2 ⟨Ne.symm hf, hk.symm⟩).symm
    have hky : k ≠ φ y := by
      rintro rfl
      rw [nb_self] at hk
      exact hna ((h.adj_iff).2 ⟨hf, hk⟩)
    have h3 := hcol _ _ (h.nb_spec hkx).2
    have h4 := hcol _ _ (h.nb_spec hky).2
    rw [hk] at h3
    revert h3 h4 hxy
    cases col x <;> cases col y <;> cases col (h.nb y k) <;> simp
  have third : ∀ a b : C, ∃ c, c ≠ a ∧ c ≠ b := by
    intro a b
    by_contra hall; push Not at hall
    have h2 : (univ : Finset C) ⊆ {a, b} := by
      intro c _
      simp only [mem_insert, mem_singleton]
      by_cases e : c = a
      · exact Or.inl e
      · exact Or.inr (hall c e)
    have h3 := (card_le_card h2).trans card_le_two
    rw [card_univ] at h3; omega
  -- all vertices outside `S` lie on one side
  have mono : ∀ x y, x ∉ S → y ∉ S → col x = col y := by
    intro x y hx hy
    by_contra hxy
    obtain ⟨c, hcx, hcy⟩ := third (p x) (p y)
    obtain ⟨z, hz, rfl⟩ := hS.surj c
    have key : ∀ x y z, x ∉ S → y ∉ S → z ∉ S → p z ≠ p x → p z ≠ p y → col x ≠ col y →
        col z = col x → False := by
      intro x y z hx hy hz hzx hzy hxy hczx
      have h2 := same z y hz hy hzy (by rw [hczx]; exact hxy)
      have hne : z ≠ x := fun e => hzx (by rw [e])
      have hne2 : z ≠ y := fun e => hzy (by rw [e])
      have hne3 : x ≠ y := fun e => hxy (by rw [e])
      by_cases hp : p x = p y
      · obtain ⟨d, hd1, hd2⟩ := third (p x) (p z)
        obtain ⟨t, ht, rfl⟩ := hS.surj d
        have hty : t ≠ y := fun e => hd1 (by rw [e, hp])
        have htz : t ≠ z := fun e => hd2 (by rw [e])
        by_cases hct : col t = col x
        · have h3 := same t y ht hy (by rw [← hp]; exact hd1) (by rw [hct]; exact hxy)
          exact fib3 t z y htz hty hne2 h3 h2
        · have h3 := same t z ht hz hd2 (by rw [hczx]; exact hct)
          exact fib3 t z y htz hty hne2 (h3.trans h2) h2
      · exact fib3 x z y (Ne.symm hne) hne3 hne2 (same x y hx hy hp hxy) h2
    by_cases hcz : col z = col x
    · exact key x y z hx hy hz hcx hcy hxy hcz
    · refine key y x z hy hx hz hcy hcx (Ne.symm hxy) ?_
      revert hcz hxy
      cases col x <;> cases col y <;> cases col z <;> simp
  obtain ⟨c, _⟩ := third (Classical.choice (Fintype.card_pos_iff.1 (by omega)))
    (Classical.choice (Fintype.card_pos_iff.1 (by omega)))
  obtain ⟨x, hx, -⟩ := hS.surj c
  set b := col x with hb
  -- the two sides have the same size
  have hdeg : ∀ v, G.degree v = Fintype.card I - 1 := by
    intro v
    rw [← SimpleGraph.card_neighborFinset_eq_degree, ← card_univ, ← card_erase_of_mem (mem_univ (φ v))]
    refine card_bij (fun u _ => φ u) ?_ ?_ ?_
    · intro u hu
      rw [SimpleGraph.mem_neighborFinset] at hu
      exact mem_erase.2 ⟨(h.ne hu).symm, mem_univ _⟩
    · intro u hu u' hu' he
      rw [SimpleGraph.mem_neighborFinset] at hu hu'
      rw [← h.nb_eq hu, he, h.nb_eq hu']
    · intro i hi
      have := h.nb_spec (ne_of_mem_erase hi)
      exact ⟨h.nb v i, by rw [SimpleGraph.mem_neighborFinset]; exact this.2, this.1⟩
  have hside : (univ.filter fun v => col v = b).card = (univ.filter fun v => col v ≠ b).card := by
    have hw : G.IsBipartiteWith ((univ.filter fun v => col v = b : Finset V) : Set V)
        ((univ.filter fun v => col v ≠ b : Finset V) : Set V) := by
      constructor
      · rw [disjoint_coe]; exact disjoint_filter_filter_not _ _ _
      · intro u v huv
        have := hcol u v huv
        simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq]
        by_cases hu : col u = b
        · left; exact ⟨hu, fun e => this (by rw [hu, e])⟩
        · right
          refine ⟨hu, ?_⟩
          revert this hu
          cases col u <;> cases col v <;> cases b <;> simp
    have h2 := SimpleGraph.isBipartiteWith_sum_degrees_eq hw
    simp only [hdeg, sum_const, smul_eq_mul] at h2
    exact Nat.eq_of_mul_eq_mul_right (by omega) h2
  -- the matching covers equally many vertices on both sides
  have hpart : ∀ v ∈ M.verts, ∃ w ∈ M.verts, M.Adj v w := fun v hv => by
    obtain ⟨w, hw, -⟩ := hM hv
    exact ⟨w, hw.snd_mem, hw⟩
  choose! f hf1 hf2 using hpart
  have hhalf : (M.verts.toFinset.filter fun v => col v ≠ b).card ≤
      (M.verts.toFinset.filter fun v => col v = b).card := by
    refine card_le_card_of_injOn f ?_ ?_
    · intro v hv
      simp only [coe_filter, Set.mem_toFinset, Set.mem_ofPred_eq] at hv ⊢
      refine ⟨hf1 v hv.1, ?_⟩
      have h2 := hcol _ _ (hf2 v hv.1).adj_sub
      have h3 := hv.2
      revert h2 h3
      cases col v <;> cases col (f v) <;> cases b <;> simp
    · intro v hv v' hv' he
      simp only [coe_filter, Set.mem_toFinset, Set.mem_ofPred_eq] at hv hv'
      have h2 := hf2 v hv.1
      rw [he] at h2
      exact hM.eq_of_adj_right h2 (hf2 v' hv'.1)
  have hXc : M.verts.ncard = (M.verts.toFinset.filter fun v => col v = b).card +
      (M.verts.toFinset.filter fun v => col v ≠ b).card := by
    rw [Set.ncard_eq_toFinset_card', card_filter_add_card_filter_not]
  have h5 : (M.verts.toFinset.filter fun v => col v = b).card ≤ (S.filter fun v => col v = b).card := by
    refine card_le_card fun v hv => ?_
    simp only [mem_filter, Set.mem_toFinset] at hv ⊢
    exact ⟨hXS hv.1, hv.2⟩
  have h6 : (S.filter fun v => col v ≠ b) = univ.filter fun v => col v ≠ b := by
    ext v
    simp only [mem_filter, mem_univ, true_and, and_iff_right_iff_imp]
    intro hv
    by_contra hvS
    exact hv (mono v x hvS hx)
  have h7 := card_filter_add_card_filter_not (s := S) (fun v => col v = b)
  have h8 : (univ.filter fun v => v ∉ S).card + (S.filter fun v => col v = b).card ≤
      (univ.filter fun v => col v = b).card := by
    rw [← card_union_of_disjoint]
    · refine card_le_card fun v hv => ?_
      simp only [mem_union, mem_filter, mem_univ, true_and] at hv ⊢
      rcases hv with hv | hv
      · exact mono v x hv hx
      · exact hv.2
    · rw [disjoint_left]
      intro v hv hv'
      simp only [mem_filter, mem_univ, true_and] at hv hv'
      exact hv hv'.1
  have h9 : Fintype.card C ≤ (univ.filter fun v => v ∉ S).card := by
    rw [← card_univ]
    choose g hg1 hg2 using hS.surj
    refine card_le_card_of_injOn g (fun c _ => by simp [hg1 c]) ?_
    intro c _ d _ he
    rw [← hg2 c, he, hg2 d]
  simp only [ne_eq] at *
  rw [h6] at h7
  omega

section
variable [DecidableRel G.Adj]
open Covers

/-- The cover structure from the distance conditions. -/
theorem isCover_of_cover {rel : V → V → Prop} [DecidableRel rel] {k a : ℕ}
    (h : Cover G rel k a μ) (x0 : V) :
    ∃ (I : Type w) (_ : Fintype I) (_ : DecidableEq I) (φ : V → I),
      IsCover G φ (fib rel x0).card μ ∧ Fintype.card I = k + 1 := by
  classical
  let s : Setoid V := ⟨rel, ⟨h.refl, h.symm, h.trans⟩⟩
  have hφ : ∀ u v : V, (Quotient.mk s u = Quotient.mk s v) ↔ rel u v := fun u v => Quotient.eq
  have hc : IsCover G (Quotient.mk s) (fib rel x0).card μ := by
    constructor
    · intro i
      induction i using Quotient.inductionOn with
      | h x =>
        rw [h.fib_card_eq x0 x]
        congr 1; ext v
        simp only [mem_filter, mem_univ, true_and, mem_fib, hφ]
        exact ⟨h.symm, h.symm⟩
    · intro u v huv e
      exact h.na ((hφ u v).1 e) huv
    · intro u j hj
      induction j using Quotient.inductionOn with
      | h y =>
        have hr : ¬ rel u y := fun e => hj ((hφ y u).2 (h.symm e))
        obtain ⟨w, hw1, hw2⟩ := h.ex u y hr
        refine ⟨w, ⟨(hφ w y).2 (h.symm hw1), hw2⟩, ?_⟩
        rintro w' ⟨h1, h2⟩
        exact h.uniq h2 hw2 (h.trans ((hφ w' y).1 h1) hw1)
    · intro u v huv ha
      rw [← h.two u v (fun e => huv ((hφ u v).2 e)) ha, ← Set.ncard_coe_finset]
      congr 1; ext z
      simp [SimpleGraph.mem_commonNeighbors]
  refine ⟨Quotient s, inferInstance, inferInstance, Quotient.mk s, hc, ?_⟩
  have h1 := hc.card_V
  rw [h.card_eq x0] at h1
  have h2 : 0 < (fib rel x0).card := card_pos.2 ⟨x0, by simpa using h.refl x0⟩
  exact (Nat.eq_of_mul_eq_mul_right h2 h1).symm

/-- What is used about the graph, with the two cases. -/
lemma setup (hd : IsDistanceRegular G) (ha : IsAntipodalThree G) {k : ℕ}
    (hk : G.IsRegularOfDegree k) :
    ∃ (I : Type w) (_ : Fintype I) (_ : DecidableEq I) (φ : V → I) (r μ : ℕ),
      IsCover G φ r μ ∧ Fintype.card I = k + 1 ∧ 1 ≤ μ ∧ 2 ≤ r ∧ 2 ≤ k ∧
      ((r = 2 → μ + 3 ≤ Fintype.card I) ∨ (r = 2 ∧ G.Colorable 2)) := by
  obtain ⟨k', a, μ, h⟩ := exists_cover hd ha
  obtain ⟨x, x', hx⟩ := ha.2.1
  have hne : x ≠ x' := by rintro rfl; simp at hx
  have hr : 2 ≤ (fib (far G) x).card := by
    rw [← card_pair hne]
    apply card_le_card
    intro t ht
    simp only [mem_insert, mem_singleton] at ht
    rcases ht with rfl | rfl
    · simpa using h.refl _
    · exact mem_fib.mpr (Or.inr hx)
  obtain rfl : k' = k := by
    rw [← h.reg x, ← hk x, ← SimpleGraph.card_neighborFinset_eq_degree]
    congr 1; ext z; simp
  obtain ⟨I, i1, i2, φ, hc, hn⟩ := isCover_of_cover h x
  obtain ⟨y, hy⟩ : ∃ y, G.Adj x y := by
    obtain ⟨w, hw⟩ := hd.1.exists_walk_length_eq_dist x x'
    cases w with
    | nil => exact absurd rfl hne
    | @cons _ s _ e w => exact ⟨s, e⟩
  have hcount := h.count hy
  rw [h.fib_card_eq y x] at hcount
  have hμ := h.pos
  have h1 : 1 ≤ ((fib (far G) x).card - 1) * μ := Nat.mul_pos (by omega) hμ
  refine ⟨I, i1, i2, φ, _, μ, hc, hn, hμ, hr, by omega, ?_⟩
  by_cases h2 : (fib (far G) x).card = 2
  · rcases Nat.eq_zero_or_pos a with rfl | ha0
    · exact Or.inr ⟨h2, bipartite h h2⟩
    · left; intro _
      rw [h2] at hcount; omega
  · exact Or.inl fun e => absurd e h2

/-- **Deleting vertices.** Let `G` be a distance-regular graph of diameter 3 and degree `k`, not
bipartite, in which being equal or at distance 3 is an equivalence relation. After deleting any
fewer than `k` vertices, if an even number of vertices remains, they have a perfect matching. -/
theorem delete_few (hd : IsDistanceRegular G) (ha : IsAntipodalThree G)
    (hb : ¬ G.Colorable 2) {k : ℕ} (hk : G.IsRegularOfDegree k) (X : Set V) (hX : X.ncard < k)
    (hev : Even (Nat.card (Xᶜ : Set V))) :
    ∃ N : (G.induce Xᶜ).Subgraph, N.IsPerfectMatching := by
  obtain ⟨I, _, _, φ, r, μ, h, hn, hμ, hr, hk2, hcase⟩ := setup hd ha hk
  have h3 := hcase.resolve_right fun e => hb e.2
  exact h.delete hμ hr (by omega) h3 X (by omega) hev

/-- **Vertex cuts.** In the same graphs, if the vertices outside `S` are divided into `c ≥ 2`
nonempty classes with no edges between different classes, then `|S| ≥ k + c - 2`. -/
theorem cut_large (hd : IsDistanceRegular G) (ha : IsAntipodalThree G)
    (hb : ¬ G.Colorable 2) {k : ℕ} (hk : G.IsRegularOfDegree k) {C : Type*} [Fintype C]
    [DecidableEq C] (S : Finset V) (p : V → C) (hS : IsCut G S p) (hc : 2 ≤ Fintype.card C) :
    k + Fintype.card C ≤ S.card + 2 := by
  obtain ⟨I, _, _, φ, r, μ, h, hn, hμ, hr, hk2, hcase⟩ := setup hd ha hk
  have h3 := hcase.resolve_right fun e => hb e.2
  have := h.good hS hμ hr (by omega) h3 hc
  omega

/-- **The conjecture of Cioabă, Koolen and Li for antipodal graphs of diameter 3.**
Let `G` be a distance-regular graph of diameter 3, degree `k` and even order, in which being equal
or at distance 3 is an equivalence relation. Then every matching with fewer than `k/2` edges is
contained in a perfect matching. -/
theorem matching_extension (hd : IsDistanceRegular G) (ha : IsAntipodalThree G)
    (heven : Even (Fintype.card V)) {k : ℕ} (hk : G.IsRegularOfDegree k) {M : G.Subgraph}
    (hM : M.IsMatching) (hcard : 2 * M.edgeSet.ncard < k) :
    ∃ M' : G.Subgraph, M'.IsPerfectMatching ∧ M ≤ M' := by
  apply extend hM
  have hv := ncard_verts hM
  have hev : Even (Nat.card (M.vertsᶜ : Set V)) := by
    have h1 := Set.ncard_add_ncard_compl M.verts
    rw [Nat.card_eq_fintype_card, hv] at h1
    rw [Nat.card_coe_set_eq]
    rw [← h1] at heven
    exact (Nat.even_add.1 heven).1 (even_two_mul _)
  obtain ⟨I, _, _, φ, r, μ, h, hn, hμ, hr, hk2, hcase⟩ := setup hd ha hk
  rcases hcase with h3 | ⟨rfl, hcol⟩
  · exact h.delete hμ hr (by omega) h3 _ (by omega) hev
  · obtain ⟨col⟩ := hcol
    refine h.bip hμ (by omega) (fun v => decide (col v = 0)) ?_ hM (by omega) hev
    intro u v huv
    have h4 := col.valid huv
    have h5 : ∀ a b : Fin 2, a ≠ b → decide (a = 0) ≠ decide (b = 0) := by decide
    exact h5 _ _ h4

end
end MatchingsDRG

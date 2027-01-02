import Mathlib

/-!
# Large cliques from counting

Let `G` be a finite graph of degree `k` in which two adjacent vertices have exactly `l` common
neighbours and two other vertices have at most `m`.  If
`l * (l + 3 * (m - 2)) < 2 * l * (l - 1) - 2 * (k - 1 - l) * (m - 1)`, then every edge lies in
exactly one maximal clique with more than `(l + m + 2) / 2` vertices.
-/

open Finset

namespace Lines

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

/-- The neighbours of `x`. -/
abbrev nb (G : SimpleGraph V) [DecidableRel G.Adj] (x : V) : Finset V := G.neighborFinset x

/-- The counting conditions. -/
structure Counts (G : SimpleGraph V) [DecidableRel G.Adj] (k l m : ℕ) : Prop where
  deg : ∀ x, (nb G x).card = k
  adj : ∀ x y, G.Adj x y → (nb G x ∩ nb G y).card = l
  non : ∀ x y, x ≠ y → ¬ G.Adj x y → (nb G x ∩ nb G y).card ≤ m

/-- A line is a maximal clique with more than `(l + m + 2) / 2` vertices. -/
def IsLine (G : SimpleGraph V) (l m : ℕ) (K : Finset V) : Prop :=
  (∀ x ∈ K, ∀ y ∈ K, x ≠ y → G.Adj x y) ∧ (∀ v ∉ K, ∃ y ∈ K, ¬ G.Adj v y) ∧
    l + m + 2 < 2 * K.card

variable {k l m : ℕ}

lemma swap (A B : Finset V) :
    ∑ u ∈ A, (nb G u ∩ B).card = ∑ w ∈ B, (nb G w ∩ A).card := by
  have h : ∀ A B : Finset V, ∀ u, (nb G u ∩ B).card = ∑ w ∈ B, if G.Adj u w then 1 else 0 := by
    intro _ B u
    rw [← card_filter]; congr 1; ext w; simp [and_comm]
  simp_rw [h A B, h B A]
  rw [sum_comm]
  simp_rw [G.adj_comm]

/-- The degrees inside the common neighbourhood of an edge are large on average. -/
lemma degrees_lower (h : Counts G k l m) {x z : V} (hxz : G.Adj x z) :
    l * l ≤ ∑ u ∈ nb G x ∩ nb G z, (nb G u ∩ (nb G x ∩ nb G z)).card + l + (k - 1 - l) * (m - 1) := by
  set L := nb G x ∩ nb G z with hL
  set W := (nb G x \ nb G z).erase z with hW
  have hz : z ∈ nb G x \ nb G z := by simp [hxz]
  have cW : W.card = k - 1 - l := by
    have h1 := card_sdiff_add_card_inter (nb G x) (nb G z)
    rw [h.deg, h.adj x z hxz] at h1
    rw [hW, card_erase_of_mem hz]; omega
  have h1 : ∀ u ∈ L, l = (nb G u ∩ L).card + 1 + (nb G u ∩ W).card := by
    intro u hu
    simp only [hL, mem_inter, SimpleGraph.mem_neighborFinset] at hu
    rw [← h.adj u x hu.1.symm]
    have : nb G u ∩ nb G x = insert z ((nb G u ∩ L) ∪ (nb G u ∩ W)) := by
      ext w
      simp only [hL, hW, mem_insert, mem_union, mem_inter, mem_erase, mem_sdiff,
        SimpleGraph.mem_neighborFinset]
      constructor
      · rintro ⟨a, b⟩
        by_cases e : w = z
        · exact Or.inl e
        · by_cases c : G.Adj z w
          · exact Or.inr (Or.inl ⟨a, b, c⟩)
          · exact Or.inr (Or.inr ⟨a, e, b, c⟩)
      · rintro (rfl | ⟨a, b, -⟩ | ⟨a, -, b, -⟩)
        · exact ⟨hu.2.symm, hxz⟩
        · exact ⟨a, b⟩
        · exact ⟨a, b⟩
    rw [this, card_insert_of_notMem (by simp [hL, hW]), card_union_of_disjoint]
    · ring
    · rw [disjoint_left]; intro w; simp only [hL, hW, mem_inter, mem_erase, mem_sdiff]; tauto
  have h2 : ∀ w ∈ W, (nb G w ∩ L).card ≤ m - 1 := by
    intro w hw
    simp only [hW, mem_erase, mem_sdiff, SimpleGraph.mem_neighborFinset] at hw
    have := h.non w z hw.1 (fun q => hw.2.2 q.symm)
    have h3 : nb G w ∩ L ⊆ (nb G w ∩ nb G z).erase x := by
      intro u; simp only [hL, mem_inter, mem_erase, SimpleGraph.mem_neighborFinset]
      rintro ⟨a, b, c⟩; exact ⟨b.ne', a, c⟩
    have h4 := card_le_card h3
    rw [card_erase_of_mem (by simp [hw.2.1.symm, hxz.symm])] at h4
    omega
  have h3 : ∑ u ∈ L, l = ∑ u ∈ L, ((nb G u ∩ L).card + 1 + (nb G u ∩ W).card) := sum_congr rfl h1
  rw [sum_const, h.adj x z hxz, sum_add_distrib, sum_add_distrib, swap L W, sum_const,
    h.adj x z hxz] at h3
  have h4 := sum_le_card_nsmul W _ _ h2
  rw [cW] at h4
  simp only [smul_eq_mul, mul_one] at h3 h4
  omega

lemma exists_maximal {Q : Finset V} (hQ : ∀ x ∈ Q, ∀ y ∈ Q, x ≠ y → G.Adj x y) :
    ∃ K, Q ⊆ K ∧ (∀ x ∈ K, ∀ y ∈ K, x ≠ y → G.Adj x y) ∧ ∀ v ∉ K, ∃ y ∈ K, ¬ G.Adj v y := by
  classical
  obtain ⟨K, hK, hmax⟩ := exists_max_image
    (univ.filter fun K : Finset V => Q ⊆ K ∧ ∀ x ∈ K, ∀ y ∈ K, x ≠ y → G.Adj x y) card
    ⟨Q, by simpa using hQ⟩
  simp only [mem_filter, mem_univ, true_and] at hK hmax
  refine ⟨K, hK.1, hK.2, fun v hv => ?_⟩
  by_contra q
  push Not at q
  have := hmax (insert v K) ⟨hK.1.trans (subset_insert _ _), by
    intro a ha b hb hab
    rw [mem_insert] at ha hb
    rcases ha with rfl | ha <;> rcases hb with rfl | hb
    · exact absurd rfl hab
    · exact q b hb
    · exact (q a ha).symm
    · exact hK.2 a ha b hb hab⟩
  rw [card_insert_of_notMem hv] at this
  omega

/-- Every edge lies in a line. -/
theorem exists_line (h : Counts G k l m) (hm : 2 ≤ m) (hk : l + 1 ≤ k)
    (hn : (l : ℤ) * (l + 3 * (m - 2)) < 2 * l * (l - 1) - 2 * (k - 1 - l) * (m - 1))
    {x z : V} (hxz : G.Adj x z) : ∃ K, IsLine G l m K ∧ x ∈ K ∧ z ∈ K := by
  have low := degrees_lower h hxz
  have cL := h.adj x z hxz
  set L := nb G x ∩ nb G z with hL
  have mL : ∀ u, u ∈ L ↔ G.Adj x u ∧ G.Adj z u := by intro u; simp [hL]
  set d : V → ℕ := fun u => (nb G u ∩ L).card with hd
  have key : ∀ u v, G.Adj x u → G.Adj z u → G.Adj x v → G.Adj z v →
      u ≠ v → ¬ G.Adj u v → ((nb G u ∩ L) ∩ (nb G v ∩ L)).card + 2 ≤ m := by
    intro u v a b c e huv huv'
    have h1 := h.non u v huv huv'
    have h2 : insert x (insert z ((nb G u ∩ L) ∩ (nb G v ∩ L))) ⊆ nb G u ∩ nb G v := by
      intro w; simp only [mem_insert, mem_inter, mL, SimpleGraph.mem_neighborFinset]
      rintro (rfl | rfl | q)
      · exact ⟨a.symm, c.symm⟩
      · exact ⟨b.symm, e.symm⟩
      · exact ⟨q.1.1, q.2.1⟩
    have h3 := card_le_card h2
    rw [card_insert_of_notMem (by simp [mL, hxz.ne]), card_insert_of_notMem (by simp [mL])] at h3
    omega
  set Q := L.filter (fun u => l + m < 2 * d u + 2) with hQ
  have cQ : ∀ u ∈ Q, ∀ v ∈ Q, u ≠ v → G.Adj u v := by
    intro u hu v hv huv
    by_contra q
    simp only [hQ, mem_filter, mL] at hu hv
    have h1 := key u v hu.1.1 hu.1.2 hv.1.1 hv.1.2 huv q
    have h2 := card_union_add_card_inter (nb G u ∩ L) (nb G v ∩ L)
    have h3 : ((nb G u ∩ L) ∪ (nb G v ∩ L)).card ≤ l := by
      rw [← cL]; exact card_le_card (union_subset inter_subset_right inter_subset_right)
    have h4 := hu.2
    have h5 := hv.2
    simp only [hd] at h4 h5
    omega
  obtain ⟨K, hQK, hK, hmax⟩ := exists_maximal (G := G) (Q := insert x (insert z Q)) (by
    intro a ha b hb hab
    simp only [mem_insert] at ha hb
    have qx : ∀ u ∈ Q, G.Adj x u ∧ G.Adj z u := fun u hu => (mL u).mp (mem_filter.mp hu).1
    rcases ha with rfl | rfl | ha <;> rcases hb with rfl | rfl | hb
    · exact absurd rfl hab
    · exact hxz
    · exact (qx b hb).1
    · exact hxz.symm
    · exact absurd rfl hab
    · exact (qx b hb).2
    · exact (qx a ha).1.symm
    · exact (qx a ha).2.symm
    · exact cQ a ha b hb hab)
  have xK : x ∈ K := hQK (by simp)
  have zK : z ∈ K := hQK (by simp)
  refine ⟨K, ⟨hK, hmax, ?_⟩, xK, zK⟩
  by_contra small
  push Not at small
  set C := K ∩ L with hC
  set R := L \ K with hR
  have cC : K.card = C.card + 2 := by
    have : K = insert x (insert z C) := by
      ext w
      simp only [hC, mem_insert, mem_inter, mL]
      constructor
      · intro hw
        by_cases e : w = x
        · exact Or.inl e
        by_cases f : w = z
        · exact Or.inr (Or.inl f)
        exact Or.inr (Or.inr ⟨hw, hK x xK w hw (Ne.symm e), hK z zK w hw (Ne.symm f)⟩)
      · rintro (rfl | rfl | q)
        · exact xK
        · exact zK
        · exact q.1
    conv_lhs => rw [this]
    rw [card_insert_of_notMem (by simp [hC, mL, hxz.ne]), card_insert_of_notMem (by simp [hC, mL])]
  have cR : C.card + R.card = l := by
    rw [← cL, hC, hR, inter_comm, add_comm]; exact card_sdiff_add_card_inter L K
  have split : ∑ u ∈ L, d u = ∑ u ∈ C, d u + ∑ u ∈ R, d u := by
    have e : L = C ∪ R := by
      ext w; simp only [hC, hR, mem_union, mem_inter, mem_sdiff]; tauto
    conv_lhs => rw [e]
    refine sum_union (disjoint_left.mpr fun w hw hw' => ?_)
    exact (mem_sdiff.mp hw').2 (mem_inter.mp hw).1
  have up1 : ∀ u ∈ R, 2 * d u ≤ l + m - 2 := by
    intro u hu
    simp only [hR, mem_sdiff] at hu
    have : u ∉ Q := fun q => hu.2 (hQK (by simp [q]))
    simp only [hQ, mem_filter, not_and, not_lt] at this
    have := this hu.1
    omega
  have up2 : ∀ u ∈ C, d u ≤ (C.card - 1) + (nb G u ∩ R).card := by
    intro u hu
    have h1 : nb G u ∩ L ⊆ C.erase u ∪ (nb G u ∩ R) := by
      intro w; simp only [hC, hR, mem_union, mem_erase, mem_inter, mem_sdiff,
        SimpleGraph.mem_neighborFinset]
      rintro ⟨a, b⟩
      by_cases c : w ∈ K
      · exact Or.inl ⟨a.ne', c, b⟩
      · exact Or.inr ⟨a, b, c⟩
    calc d u ≤ _ := card_le_card h1
      _ ≤ _ := card_union_le _ _
      _ = _ := by rw [card_erase_of_mem hu]
  have up3 : ∀ v ∈ R, (nb G v ∩ C).card ≤ m - 2 := by
    intro v hv
    simp only [hR, mem_sdiff, mL] at hv
    obtain ⟨y, hy, hvy⟩ := hmax v hv.2
    have yx : y ≠ x := by rintro rfl; exact hvy hv.1.1.symm
    have yz : y ≠ z := by rintro rfl; exact hvy hv.1.2.symm
    have h1 := key v y hv.1.1 hv.1.2 (hK x xK y hy yx.symm) (hK z zK y hy yz.symm)
      (by rintro rfl; exact hv.2 hy) hvy
    have h2 : nb G v ∩ C ⊆ (nb G v ∩ L) ∩ (nb G y ∩ L) := by
      intro w; simp only [hC, mem_inter, SimpleGraph.mem_neighborFinset]
      rintro ⟨a, b, c⟩
      exact ⟨⟨a, c⟩, hK y hy w b (by rintro rfl; exact hvy a), c⟩
    have := card_le_card h2
    omega
  have s1 := sum_le_card_nsmul R _ _ up1
  rw [← mul_sum] at s1
  have s2 := sum_le_sum up2
  rw [sum_add_distrib, sum_const, swap C R] at s2
  have s3 := sum_le_card_nsmul R _ _ up3
  simp only [smul_eq_mul] at s1 s2 s3
  change l * l ≤ ∑ u ∈ L, d u + l + _ at low
  rw [split] at low
  obtain ⟨m', rfl⟩ : ∃ m', m = m' + 2 := ⟨m - 2, by omega⟩
  obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 + l := ⟨k - 1 - l, by omega⟩
  have e1 : l + (m' + 2) - 2 = l + m' := by omega
  have e2 : k' + 1 + l - 1 - l = k' := by omega
  have e3 : m' + 2 - 1 = m' + 1 := by omega
  have e4 : m' + 2 - 2 = m' := by omega
  rw [e1] at s1; rw [e2, e3] at low; rw [e4] at s3
  have s4 : C.card * (C.card - 1) ≤ C.card * C.card := Nat.mul_le_mul_left _ (Nat.sub_le _ _)
  have small' : 2 * C.card ≤ l + m' := by omega
  generalize C.card = c at *
  generalize R.card = r at *
  generalize ∑ u ∈ C, d u = a at *
  generalize ∑ u ∈ R, d u = b at *
  generalize ∑ w ∈ R, (nb G w ∩ C).card = g at *
  generalize c * (c - 1) = f at *
  subst cR
  zify at *
  push_cast at hn
  nlinarith [mul_nonneg (Int.natCast_nonneg c) (sub_nonneg.mpr small'),
    mul_nonneg (Int.natCast_nonneg c) (Int.natCast_nonneg m')]

/-- Two different lines do not share two vertices. -/
theorem line_unique (h : Counts G k l m) {K K' : Finset V} (hK : IsLine G l m K)
    (hK' : IsLine G l m K') {x z : V} (hxz : x ≠ z) (x1 : x ∈ K) (z1 : z ∈ K) (x2 : x ∈ K')
    (z2 : z ∈ K') : K = K' := by
  by_contra hne
  have adj := hK.1 x x1 z z1 hxz
  have : ¬ K ⊆ K' := by
    intro q
    refine hne (q.antisymm fun v hv => ?_)
    by_contra hv'
    obtain ⟨y, hy, hvy⟩ := hK.2.1 v hv'
    exact hvy (hK'.1 v hv y (q hy) (by rintro rfl; exact hv' hy))
  obtain ⟨u, hu, hu'⟩ := not_subset.mp this
  obtain ⟨w, hw, huw⟩ := hK'.2.1 u hu'
  have hw' : w ∉ K := fun q => huw (hK.1 u hu w q (by rintro rfl; exact hu' hw))
  have h1 : (K ∩ K').card ≤ m := by
    refine le_trans (card_le_card ?_) (h.non u w (by rintro rfl; exact hu' hw) huw)
    intro v hv
    rw [mem_inter] at hv
    simp only [mem_inter, SimpleGraph.mem_neighborFinset]
    exact ⟨hK.1 u hu v hv.1 (by rintro rfl; exact hu' hv.2),
      hK'.1 w hw v hv.2 (by rintro rfl; exact hw' hv.1)⟩
  have h2 : (K ∪ K').card ≤ l + 2 := by
    have : K ∪ K' ⊆ insert x (insert z (nb G x ∩ nb G z)) := by
      intro v hv
      simp only [mem_insert, mem_inter, SimpleGraph.mem_neighborFinset]
      by_cases e : v = x
      · exact Or.inl e
      by_cases f : v = z
      · exact Or.inr (Or.inl f)
      refine Or.inr (Or.inr ?_)
      rcases mem_union.mp hv with q | q
      · exact ⟨hK.1 x x1 v q (Ne.symm e), hK.1 z z1 v q (Ne.symm f)⟩
      · exact ⟨hK'.1 x x2 v q (Ne.symm e), hK'.1 z z2 v q (Ne.symm f)⟩
    have h3 := card_le_card this
    have h4 := card_insert_le x (insert z (nb G x ∩ nb G z))
    have h5 := card_insert_le z (nb G x ∩ nb G z)
    have h6 := h.adj x z adj
    omega
  have h3 := card_union_add_card_inter K K'
  have h4 := hK.2.2
  have h5 := hK'.2.2
  omega

end Lines

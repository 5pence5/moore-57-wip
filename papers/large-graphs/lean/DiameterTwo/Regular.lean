import DiameterTwo.Copies
/-! Making a graph regular by adding edges. If every degree is between `D - e` and `D`, the total
number of spare links is more than `3 D e`, and `|W| D` is even, then edges can be added until the graph
is regular of degree `D`. -/
open Finset SimpleGraph
open scoped Classical
namespace Copies
variable {W : Type*} [Fintype W]

/-- The neighbourhood and the degree, with classical decidability fixed once. -/
noncomputable def nb (G : SimpleGraph W) (z : W) : Finset W := univ.filter fun y => G.Adj z y
noncomputable def dg (G : SimpleGraph W) (z : W) : ℕ := (nb G z).card
theorem mem_nb (G : SimpleGraph W) (z y : W) : y ∈ nb G z ↔ G.Adj z y := by simp [nb]
theorem card_nb (G : SimpleGraph W) (z : W) : (nb G z).card = dg G z := rfl
theorem dg_eq (G : SimpleGraph W) [DecidableRel G.Adj] (z : W) : dg G z = G.degree z := by
  rw [← card_neighborFinset_eq_degree, ← card_nb]
  congr 1; ext y; rw [mem_nb, mem_neighborFinset]

theorem deg_add (G : SimpleGraph W) {a b : W} (hab : a ≠ b) (h : ¬ G.Adj a b) (z : W) :
    dg (G ⊔ edge a b) z = dg G z + (if z = a then 1 else 0) + (if z = b then 1 else 0) := by
  have e : nb (G ⊔ edge a b) z =
      nb G z ∪ ((if z = a then {b} else ∅) ∪ (if z = b then {a} else ∅)) := by
    ext y
    simp only [mem_nb, sup_adj, edge_adj, mem_union]
    by_cases h1 : z = a <;> by_cases h2 : z = b <;> simp [h1, h2] <;> aesop
  rw [← card_nb, e, card_union_of_disjoint, card_union_of_disjoint,
    card_nb]
  · split_ifs <;> simp
  · split_ifs with h1 h2 <;> simp
    exact fun h3 => hab h3.symm
  · rw [Finset.disjoint_left]
    intro y hy
    rw [mem_nb] at hy
    by_cases h1 : z = a <;> by_cases h2 : z = b
    · exact absurd (h1.symm.trans h2) hab
    · have : y ≠ b := fun h3 => h (h1 ▸ h3 ▸ hy)
      simp [h1, hab, this]
    · have : y ≠ a := fun h3 => h (h2 ▸ h3 ▸ hy).symm
      simp [h2, hab.symm, this]
    · simp [h1, h2]

theorem deg_del (G : SimpleGraph W) {a b : W} (h : G.Adj a b) (z : W) :
    dg (G \ edge a b) z + (if z = a then 1 else 0) + (if z = b then 1 else 0) = dg G z := by
  have n : ¬ (G \ edge a b).Adj a b := by simp [sdiff_adj, edge_adj, h.ne]
  rw [← deg_add _ h.ne n]
  congr 1
  · rw [sdiff_sup_cancel]
    rw [edge_le_iff]; exact Or.inr h

theorem exists_regular (H : SimpleGraph W) (D e : ℕ) (hu : ∀ v, dg H v ≤ D)
    (hl : ∀ v, D ≤ dg H v + e) (hev : Even (Fintype.card W * D))
    (big : 3 * D * e < ∑ v, (D - dg H v)) :
    ∃ G : SimpleGraph W, H ≤ G ∧ ∀ v, dg G v = D := by
  let A : Finset (SimpleGraph W) := univ.filter fun G => H ≤ G ∧ ∀ v, dg G v ≤ D
  obtain ⟨G, hG, hmax⟩ := A.exists_max_image (fun G => ∑ v, dg G v)
    ⟨H, by simp only [A, mem_filter, mem_univ, true_and]; exact ⟨le_rfl, hu⟩⟩
  simp only [A, mem_filter, mem_univ, true_and] at hG hmax
  obtain ⟨hHG, hd⟩ := hG
  refine ⟨G, hHG, ?_⟩
  by_contra hne
  push Not at hne
  obtain ⟨u, hu'⟩ := hne
  have ru : dg G u < D := lt_of_le_of_ne (hd u) hu'
  -- a second deficient vertex, or the same one with two spare links
  have second : ∃ v, dg G v < D ∧ (u = v → dg G u + 2 ≤ D) := by
    by_contra hc
    push Not at hc
    have h1 := (hc u ru).2
    have h2 : ∀ v, v ≠ u → dg G v = D := by
      intro v hv
      by_contra h3
      exact hv (hc v (lt_of_le_of_ne (hd v) h3)).1.symm
    have h3 : ∑ v, dg G v + 1 = Fintype.card W * D := by
      rw [← add_sum_erase univ _ (mem_univ u), sum_congr rfl (fun v hv => h2 v (ne_of_mem_erase hv))]
      rw [sum_const, card_erase_of_mem (mem_univ u), card_univ, smul_eq_mul]
      have : 0 < Fintype.card W := Fintype.card_pos_iff.2 ⟨u⟩
      obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero this.ne'
      rw [hk]; simp only [Nat.succ_eq_add_one, Nat.add_sub_cancel]
      have : dg G u + 1 = D := by omega
      rw [← this]; ring
    have h9 : ∑ v, dg G v = 2 * #G.edgeFinset := by
      rw [← G.sum_degrees_eq_twice_card_edges]; exact sum_congr rfl fun v _ => dg_eq G v
    rw [← h3, h9] at hev
    obtain ⟨k, hk⟩ := hev
    omega
  obtain ⟨v, rv, huv⟩ := second
  -- deficient vertices are pairwise linked
  have clique : ∀ a b, a ≠ b → dg G a < D → dg G b < D → G.Adj a b := by
    intro a b hab ha hb
    by_contra h
    have h1 := hmax (G ⊔ edge a b) ⟨hHG.trans le_sup_left, fun z => by
      rw [deg_add G hab h]
      by_cases h1 : z = a <;> by_cases h2 : z = b
      · exact absurd (h1.symm.trans h2) hab
      · rw [h1]; simp only [hab, ite_true, ite_false]; omega
      · rw [h2]; simp only [hab.symm, ite_true, ite_false]; omega
      · simp only [h1, h2, ite_false]; exact hd z⟩
    simp only [deg_add G hab h, sum_add_distrib, sum_ite_eq', mem_univ, ite_true] at h1
    omega
  have ball : ∀ a, dg G a < D → (insert a (nb G a)).card ≤ D := by
    intro a ha
    refine (card_insert_le _ _).trans ?_
    rw [card_nb]; exact ha
  have rem : ∑ z, (D - dg G z) ≤ D * e := by
    have h1 : ∑ z, (D - dg G z) = ∑ z ∈ insert u (nb G u), (D - dg G z) := by
      symm
      apply sum_subset (subset_univ _)
      intro z _ hz
      rw [mem_insert, mem_nb, not_or] at hz
      by_contra h2
      exact hz.2 (clique u z (Ne.symm hz.1) ru (by omega))
    rw [h1]
    calc _ ≤ ∑ _z ∈ insert u (nb G u), e := sum_le_sum fun z _ => by
            have := hl z
            have : dg H z ≤ dg G z := card_le_card fun y hy => by
              rw [mem_nb] at hy ⊢; exact hHG hy
            omega
      _ ≤ D * e := by rw [sum_const, smul_eq_mul]; exact Nat.mul_le_mul_right _ (ball u ru)
  -- the added edges
  set F := G \ H with hF
  have dF : ∀ z, dg F z + dg H z = dg G z := by
    intro z
    rw [← card_nb, ← card_nb,
      ← card_nb, ← card_union_of_disjoint]
    · congr 1; ext y
      simp only [mem_union, mem_nb, hF, sdiff_adj]
      constructor
      · rintro (h | h)
        · exact h.1
        · exact hHG h
      · intro h; by_cases h' : H.Adj z y
        · exact Or.inr h'
        · exact Or.inl ⟨h, h'⟩
    · rw [Finset.disjoint_left]; intro y h1 h2
      rw [mem_nb] at h1 h2
      exact h1.2 h2
  have dFe : ∀ z, dg F z ≤ e := fun z => by have := dF z; have := hl z; have := hd z; omega
  have tot : 2 * (D * e) < ∑ z, dg F z := by
    have h1 : ∑ z, (D - dg H z) = ∑ z, dg F z + ∑ z, (D - dg G z) := by
      rw [← sum_add_distrib]
      refine sum_congr rfl fun z _ => ?_
      have := dF z; have := hd z; omega
    have : 3 * D * e = 3 * (D * e) := by ring
    omega
  have sw : ∃ x y, F.Adj x y ∧ x ≠ u ∧ ¬ G.Adj u x ∧ y ≠ v ∧ ¬ G.Adj v y := by
    by_contra hc
    push Not at hc
    have h1 : ∀ x, dg F x ≤ (if x ∈ insert u (nb G u) then e else 0) +
        ∑ y ∈ insert v (nb G v), if F.Adj x y then 1 else 0 := by
      intro x
      by_cases hx : x ∈ insert u (nb G u)
      · rw [ite_eq_left hx]; exact (dFe x).trans (Nat.le_add_right _ _)
      · rw [ite_eq_right hx, zero_add, ← card_filter, ← card_nb]
        apply card_le_card
        intro y hy
        rw [mem_nb] at hy
        rw [mem_insert, mem_nb, not_or] at hx
        rw [mem_filter, mem_insert, mem_nb]
        refine ⟨?_, hy⟩
        by_cases h2 : y = v
        · exact Or.inl h2
        · exact Or.inr (hc x y hy hx.1 hx.2 h2)
    have h2 := sum_le_sum fun x (_ : x ∈ (univ : Finset W)) => h1 x
    rw [sum_add_distrib, sum_comm, sum_ite_mem, univ_inter, sum_const, smul_eq_mul] at h2
    have h3 : ∀ y, (∑ x, if F.Adj x y then 1 else 0) = dg F y := by
      intro y
      rw [← card_filter, ← card_nb]
      congr 1; ext x; simp [mem_nb, F.adj_comm]
    simp_rw [h3] at h2
    have h4 : ∑ y ∈ insert v (nb G v), dg F y ≤ D * e := by
      calc _ ≤ ∑ _y ∈ insert v (nb G v), e := sum_le_sum fun z _ => dFe z
        _ ≤ D * e := by rw [sum_const, smul_eq_mul]; exact Nat.mul_le_mul_right _ (ball v rv)
    have h5 := Nat.mul_le_mul_right e (ball u ru)
    omega
  obtain ⟨x, y, hxy, xu, nux, yv, nvy⟩ := sw
  have gxy : G.Adj x y := hxy.1
  set G1 := G \ edge x y with hG1
  have n1 : ¬ G1.Adj u x := fun h => nux h.1
  set G2 := G1 ⊔ edge u x with hG2
  have n2 : ¬ G2.Adj v y := by
    rw [hG2, sup_adj, edge_adj]
    rintro (h | ⟨⟨h1, h2⟩ | ⟨h1, h2⟩, _⟩)
    · exact nvy h.1
    · exact gxy.ne h2.symm
    · by_cases h3 : u = v
      · exact xu (h1.symm.trans h3.symm)
      · exact nux (h1 ▸ clique u v h3 ru rv)
  have deg : ∀ z, dg (G2 ⊔ edge v y) z =
      dg G z + (if z = u then 1 else 0) + (if z = v then 1 else 0) := by
    intro z
    have h1 := deg_add G2 (Ne.symm yv) n2 z
    have h2 := deg_add G1 (Ne.symm xu) n1 z
    have h3 := deg_del G gxy z
    rw [← hG2] at h2
    rw [← hG1] at h3
    omega
  have h1 := hmax (G2 ⊔ edge v y) ⟨by
      intro a b hab
      refine Or.inl (Or.inl ⟨hHG hab, ?_⟩)
      rw [edge_adj]
      rintro ⟨⟨rfl, rfl⟩ | ⟨rfl, rfl⟩, _⟩
      · exact hxy.2 hab
      · exact hxy.2 hab.symm, fun z => by
      rw [deg]
      by_cases h1 : z = u <;> by_cases h2 : z = v
      · have := huv (h1.symm.trans h2); subst h1; simp [h2] at *; omega
      · subst h1; simp [h2]; omega
      · subst h2; simp [h1]; omega
      · simp [h1, h2]; exact hd z⟩
  simp only [deg, sum_add_distrib, sum_ite_eq', mem_univ, ite_true] at h1
  omega

end Copies

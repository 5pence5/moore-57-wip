import HSUnique.Formula
/-! # The count `(k-3)(k-6)(k-7)` -/
set_option linter.unusedSectionVars false
namespace HSUnique
variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj] {k : ℕ}
namespace Moore
variable (hG : Moore G k)
include hG

theorem S_refl {c0 c1 c2 c3 c4 p : V} : hG.S c0 c4 c3 c2 c1 p = hG.S c0 c1 c2 c3 c4 p := by
  ext f; rw [hG.mem_S, hG.mem_S, far_refl]

/-- **The count, for every degree.** Let `c` be a pentagon and `p` a further neighbour of `c0`. The
number of far walks `p f₁ f₂ f₃ f₄ p` is `(k-3)(k-6)(k-7)`, less two if the pentagram through `p` does
not close. -/
theorem formula {c0 c1 c2 c3 c4 p : V} (hc : Pent G c0 c1 c2 c3 c4) (hp : G.Adj p c0)
    (p1 : p ≠ c1) (p4 : p ≠ c4) :
    ((walks G c0 c1 c2 c3 c4 p).card : ℤ) =
      (k - 3) * (k - 6) * (k - 7) - (if Closed G c1 c2 c3 c4 p then 0 else 2) := by
  have T : ∀ {x y z}, G.Adj x y → G.Adj y z → G.Adj z x → False := hG.tri
  have SS := @SimpleGraph.Adj.symm _ G
  have hs := hG.card_S hc hp p1 p4
  have pc2 : p ≠ c2 := by rintro rfl; exact T hc.h01 hc.h12 hp
  have c20 : c2 ≠ c0 := by rintro rfl; exact T hc.h23 hc.h34 hc.h40
  have c24 : c2 ≠ c4 := by rintro rfl; exact T hc.h40 hc.h01 hc.h12
  obtain ⟨a2, b2⟩ := hG.cn_spec pc2 (fun h => p1 (hG.uniq c20 h hp hc.h12 (SS hc.h01)))
  set x2 := hG.cn p c2
  have x24 : x2 ≠ c4 := by intro e; rw [e] at b2; exact T hc.h23 hc.h34 b2
  have x23 : x2 ≠ c3 := by
    intro e; rw [e] at a2
    exact p4 (hG.uniq (by rintro rfl; exact T hc.h01 hc.h12 hc.h23) hp (SS a2) hc.h40 (SS hc.h34))
  obtain ⟨a4, b4⟩ := hG.cn_spec x24 (fun h => x23 (hG.uniq c24 b2 h (SS hc.h23) hc.h34))
  have e13 : ∑ f ∈ hG.S c0 c1 c2 c3 c4 p, ∑ f' ∈ hG.S c0 c1 c2 c3 c4 p,
      (if G.Adj (hG.cn f c1) (hG.cn f' c3) then 1 else 0) = (hG.S c0 c1 c2 c3 c4 p).card := by
    rw [Finset.sum_congr rfl (fun f hf => hG.s13 hc hp p1 p4 hf)]; simp
  have e42 : ∑ f ∈ hG.S c0 c1 c2 c3 c4 p, ∑ f' ∈ hG.S c0 c1 c2 c3 c4 p,
      (if G.Adj (hG.cn f c4) (hG.cn f' c2) then 1 else 0) = (hG.S c0 c1 c2 c3 c4 p).card := by
    rw [← hG.S_refl, Finset.sum_congr rfl (fun f hf => hG.s13 hc.refl hp p4 p1 hf)]; simp
  have e14 : ∑ f ∈ hG.S c0 c1 c2 c3 c4 p, ∑ f' ∈ hG.S c0 c1 c2 c3 c4 p,
      (if G.Adj (hG.cn f c1) (hG.cn f' c4) then 1 else 0) + 1 = (hG.S c0 c1 c2 c3 c4 p).card +
        (if Closed G c1 c2 c3 c4 p then 1 else 0) := by
    have h1 := Finset.sum_congr rfl (fun f hf => hG.s14 hc hp p1 p4 b2 (SS a2) b4 (SS a4) hf)
    have h2 := hG.exc hc hp p1 p4 b2 (SS a2) b4 (SS a4)
    rw [Finset.sum_add_distrib] at h1
    simp only [Finset.sum_const, smul_eq_mul, mul_one] at h1
    omega
  have sw : ∀ a b : V, ∑ f ∈ hG.S c0 c1 c2 c3 c4 p, ∑ f' ∈ hG.S c0 c1 c2 c3 c4 p,
      (if G.Adj (hG.cn f a) (hG.cn f' b) then 1 else 0) =
      ∑ f ∈ hG.S c0 c1 c2 c3 c4 p, ∑ f' ∈ hG.S c0 c1 c2 c3 c4 p,
      (if G.Adj (hG.cn f b) (hG.cn f' a) then 1 else 0) := by
    intro a b
    rw [Finset.sum_comm]
    simp only [G.adj_comm]
  have pr0 : ∀ e ∈ (hG.S c0 c1 c2 c3 c4 p).offDiag,
      Finset.card {x | (G.Adj e.1 x ∧ x ≠ p) ∧ Far G c0 c1 c2 c3 c4 x ∧
        Far G c0 c1 c2 c3 c4 (hG.cn x e.2)} + 9 = k + ((((if G.Adj (hG.cn e.1 c1) (hG.cn e.2 c3) then 1 else 0) +
        (if G.Adj (hG.cn e.1 c3) (hG.cn e.2 c1) then 1 else 0)) +
       ((if G.Adj (hG.cn e.1 c4) (hG.cn e.2 c2) then 1 else 0) +
        (if G.Adj (hG.cn e.1 c2) (hG.cn e.2 c4) then 1 else 0))) +
       ((if G.Adj (hG.cn e.1 c1) (hG.cn e.2 c4) then 1 else 0) +
        (if G.Adj (hG.cn e.1 c4) (hG.cn e.2 c1) then 1 else 0))) := by
    rintro ⟨f, f'⟩ he
    obtain ⟨h1, h2, h3⟩ := Finset.mem_offDiag.1 he
    obtain ⟨h1, h1'⟩ := hG.mem_S.1 h1
    obtain ⟨h2, h2'⟩ := hG.mem_S.1 h2
    have h := hG.pair hc hp h1' h2' h1 h2 h3
    rwa [hG.bb hc hp h1' h2' h1 h2 h3] at h
  have pr := Finset.sum_congr rfl pr0
  rw [Finset.sum_add_distrib, ← hG.card_walks, Finset.sum_add_distrib, Finset.sum_const,
    Finset.sum_const, Finset.offDiag_card, smul_eq_mul, smul_eq_mul] at pr
  rw [Finset.sum_subset (s₁ := (hG.S c0 c1 c2 c3 c4 p).offDiag)
    (s₂ := hG.S c0 c1 c2 c3 c4 p ×ˢ hG.S c0 c1 c2 c3 c4 p)] at pr
  · rw [Finset.sum_product] at pr
    simp only [Finset.sum_add_distrib] at pr
    rw [sw c3 c1, sw c2 c4, sw c4 c1, e13, e42] at pr
    have hle : (hG.S c0 c1 c2 c3 c4 p).card ≤
      (hG.S c0 c1 c2 c3 c4 p).card * (hG.S c0 c1 c2 c3 c4 p).card := Nat.le_mul_self _
    clear e13 e42 sw pr0
    generalize (hG.S c0 c1 c2 c3 c4 p).card = s at *
    zify [hle] at pr e14 hs
    rw [← hs]
    split_ifs at e14 ⊢ <;> push_cast at * <;> linear_combination pr + 2 * e14 - ((s : ℤ) * s - s) * hs
  · intro e he
    rw [Finset.mem_offDiag] at he
    rw [Finset.mem_product]; exact ⟨he.1, he.2.1⟩
  · rintro ⟨f, f'⟩ he hne
    rw [Finset.mem_product] at he
    have e : f = f' := by
      by_contra h
      exact hne (Finset.mem_offDiag.2 ⟨he.1, he.2, h⟩)
    subst e
    obtain ⟨h, hf⟩ := hG.mem_S.1 he.1
    have z1 := (hG.petal hc hf).1
    have z2 := (hG.petal hc.rot (far_rot.2 hf)).1
    have z3 := (hG.petal hc.rot.rot (far_rot.2 (far_rot.2 hf))).1
    have z4 := (hG.petal hc.rot.rot.rot (far_rot.2 (far_rot.2 (far_rot.2 hf)))).1
    have z : ∀ {x y}, G.Adj x f → G.Adj y f → ¬ G.Adj x y := fun h h' h'' => T (SS h) h'' h'
    simp only [ite_eq_right (z z1 z3), ite_eq_right (z z3 z1), ite_eq_right (z z4 z2),
      ite_eq_right (z z2 z4), ite_eq_right (z z1 z4), ite_eq_right (z z4 z1),
      add_zero]

/-- At degrees 3, 6 and 7 the count leaves no room: every pentagon and every further neighbour of it
lie in a common Petersen graph. -/
theorem closed {c0 c1 c2 c3 c4 p : V} (hk : k = 3 ∨ k = 6 ∨ k = 7) (hc : Pent G c0 c1 c2 c3 c4)
    (hp : G.Adj p c0) (p1 : p ≠ c1) (p4 : p ≠ c4) : Closed G c1 c2 c3 c4 p := by
  have h := hG.formula hc hp p1 p4
  by_contra hn
  rw [ite_eq_right hn] at h
  rcases hk with rfl | rfl | rfl <;> norm_num at h

end Moore
end HSUnique

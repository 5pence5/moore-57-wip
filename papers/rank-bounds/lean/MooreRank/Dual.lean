import MooreRank.Root
/-! # Vectors that pair with the products of two neighbours -/
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
namespace MooreRank
open Matrix Finset
variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj] {k : ℕ}

/-- weighted number of pairs of adjacent vertices, one next to `c` and one next to `j` -/
def M (G : SimpleGraph V) [DecidableRel G.Adj] (c j : V) (f g : V → K3) : K3 :=
  e G (a G c * f) (a G j * g)

theorem M_add_left (c j : V) (f f' g : V → K3) : M G c j (f + f') g = M G c j f g + M G c j f' g := by
  rw [M, mul_add, e_add_left]; rfl
theorem M_add_right (c j : V) (f g g' : V → K3) : M G c j f (g + g') = M G c j f g + M G c j f g' := by
  rw [M, mul_add, e_add_right]; rfl
theorem M_neg_left (c j : V) (f g : V → K3) : M G c j (-f) g = -M G c j f g := by
  rw [M, mul_neg, e, neg_dotProduct]; rfl
theorem M_neg_right (c j : V) (f g : V → K3) : M G c j f (-g) = -M G c j f g := by
  rw [M, mul_neg, e, mulVec_neg, dotProduct_neg]; rfl

/-- the leaf at `s` below `c`, moved into the space of the root -/
def om (v c s : V) : V → K3 := u s + u c - u v

section
variable (hG : Moore G k) [Nonempty V] (hk : (k : K3) = 0) {v : V}

theorem N_om (c s : V) : N G *ᵥ om v c s = b G s + b G c - b G v := by
  simp only [om, mulVec_add, mulVec_sub, N_u]

include hG
/-- a leaf `s` below `c` -/
structure Leaf (G : SimpleGraph V) (v c s : V) : Prop where
  hc : G.Adj v c
  hs : G.Adj c s
  ne : s ≠ v

theorem Leaf.far {c s i : V} (h : Leaf G v c s) (hi : G.Adj v i) (hic : i ≠ c) :
    s ≠ i ∧ ¬ G.Adj s i := by
  constructor
  · rintro rfl; exact hG.tri h.hc h.hs hi.symm
  · intro h'; exact h.ne (hG.uniq hic h' h.hs.symm hi h.hc)
theorem Leaf.far_root {c s : V} (h : Leaf G v c s) : ¬ G.Adj s v := fun h' =>
  hG.tri h.hc h.hs h'

theorem Leaf.van {c s : V} (h : Leaf G v c s) : Van G v (om v c s) := by
  intro i hi
  rw [N_om]
  simp only [Pi.add_apply, Pi.sub_apply]
  rw [b_adj hi.symm]
  by_cases hic : i = c
  · subst hic; rw [b_self, b_adj h.hs]; decide
  · have h1 := h.far hG hi hic
    rw [b_far h1.1.symm (fun h' => h1.2 h'.symm),
      b_far hic (fun h' => hG.tri hi h' h.hc.symm)]; decide

/-- values on the branch that contains the leaf -/
theorem Leaf.same {c s : V} (h : Leaf G v c s) :
    a G c * (N G *ᵥ om v c s) = a G c * (-(u s + 1) + u v) := by
  ext q; simp only [Pi.mul_apply]
  by_cases hq : G.Adj q c
  · congr 1
    rw [N_om]; simp only [Pi.add_apply, Pi.sub_apply, Pi.neg_apply, Pi.one_apply, u_apply]
    rw [b_adj hq]
    by_cases hv : q = v
    · subst hv
      rw [b_self, b_far h.ne.symm (fun h' => h.far_root hG h'.symm)]; simp [h.ne.symm]
    · have h1 : ¬ G.Adj q v := fun h' => hG.tri hq h.hc.symm h'.symm
      rw [b_far hv h1]
      by_cases hs : q = s
      · subst hs; rw [b_self]; simp [hv]; decide
      · rw [b_far hs (fun h' => hG.tri hq h.hs h'.symm)]; simp [hs, hv]
  · simp [a, hq]

/-- values on any other branch -/
theorem Leaf.other {c s j : V} (h : Leaf G v c s) (hj : G.Adj v j) (hjc : j ≠ c) :
    a G j * (N G *ᵥ om v c s) = a G j * (a G s + 1 + -u v) := by
  ext q; simp only [Pi.mul_apply]
  by_cases hq : G.Adj q j
  · congr 1
    rw [N_om]; simp only [Pi.add_apply, Pi.neg_apply, Pi.sub_apply, Pi.one_apply, u_apply]
    by_cases hv : q = v
    · subst hv
      have h1 : ¬ G.Adj q s := fun h' => h.far_root hG h'.symm
      rw [b_self, b_far h.ne.symm h1, b_adj h.hc]; simp [a, h1]
    · have h1 : ¬ G.Adj q v := fun h' => hG.tri hq hj.symm h'.symm
      have h2 : q ≠ c := by rintro rfl; exact hG.tri hq hj.symm h.hc
      have h3 : ¬ G.Adj q c := fun h' => hv (hG.uniq hjc hq h' hj h.hc)
      rw [b_far hv h1, b_far h2 h3]
      have h4 : q ≠ s := by rintro rfl; exact (h.far hG hj hjc).2 hq
      simp [hv, b, N_apply, h4, a]
  · simp [a, hq]

include hk
theorem A2 {p q : V} (h : p ≠ q) (h' : ¬ G.Adj p q) : a G p ⬝ᵥ a G q = 1 := by
  have := congrFun (congrFun (A_sq hG hk) p) q
  rw [Matrix.mul_apply] at this
  simp only [Matrix.sub_apply, of_apply, Matrix.one_apply, h, h', ite_false,
    A_apply, sub_zero] at this
  rw [← this]; exact sum_congr rfl fun r _ => by simp [a, A_apply, G.adj_comm]

theorem M_eq_right {c j : V} (f g : V → K3) :
    M G c j f g = ∑ q, a G j q * g q * ∑ p, a G c p * f p * A G p q := by
  rw [M, e_sum, sum_comm]
  refine sum_congr rfl fun q _ => ?_
  rw [mul_sum]; exact sum_congr rfl fun p _ => by simp only [Pi.mul_apply]; ring
theorem M_symm {c j : V} (f g : V → K3) : M G c j f g = M G j c g f := e_symm _ _

theorem M_unit {c j s : V} (g : V → K3) (hs : G.Adj c s) :
    M G c j (u s) g = ∑ q, a G s q * a G j q * g q := by
  rw [M_eq_right hG hk]
  refine sum_congr rfl fun q _ => ?_
  rw [sum_eq_single s]
  · simp [a, u, hs.symm, G.adj_comm q s]; split_ifs <;> rfl
  · intro p _ hp; simp [u_apply, hp]
  · simp

theorem M_root_left {c j : V} (hc : G.Adj v c) (hj : G.Adj v j) (g : V → K3) :
    M G c j (u v) g = 0 := by
  rw [M_unit hG hk g hc.symm]
  refine sum_eq_zero fun q _ => ?_
  by_cases h1 : G.Adj q v
  · have : ¬ G.Adj q j := fun h => hG.tri h1 hj h.symm
    simp [a, this]
  · simp [a, h1]
theorem M_root_right {c j : V} (hc : G.Adj v c) (hj : G.Adj v j) (f : V → K3) :
    M G c j f (u v) = 0 := by rw [M_symm hG hk, M_root_left hG hk hj hc]

/-- paths of length two from `c` into the branch `j` -/
theorem M_one_left {c j : V} (hc : G.Adj v c) (hj : G.Adj v j) (hcj : c ≠ j) (g : V → K3)
    (hg : g v = 0) : M G c j 1 g = ∑ q, a G j q * g q := by
  rw [M_eq_right hG hk]
  refine sum_congr rfl fun q _ => ?_
  by_cases h1 : G.Adj q j
  · by_cases hqv : q = v
    · subst hqv; simp [hg]
    · have h2 : ¬ G.Adj c q := fun h => hqv (hG.uniq hcj h.symm h1 hc hj)
      have h3 : c ≠ q := by rintro rfl; exact hG.tri hc h1 hj.symm
      have := A2 hG hk h3 h2
      have h4 : ∑ p, a G c p * (1 : V → K3) p * A G p q = 1 := by
        rw [← this]; exact sum_congr rfl fun p _ => by simp [a]
      rw [h4, mul_one]
  · simp [a, h1]

theorem M_one_one {c j : V} (hc : G.Adj v c) (hj : G.Adj v j) (hcj : c ≠ j) :
    M G c j 1 1 = -1 := by
  have h1 : (1 : V → K3) = (1 + -u v) + u v := by simp
  conv_lhs => enter [5]; rw [h1]
  rw [M_add_right, M_root_right hG hk hc hj, add_zero,
    M_one_left hG hk hc hj hcj _ (by simp [u])]
  have h2 := one_dot_a hG hk j
  have h3 : ∑ q, a G j q * ((1 : V → K3) + -u v) q = (1 : V → K3) ⬝ᵥ a G j - a G j ⬝ᵥ u v := by
    rw [dotProduct, dotProduct, ← sum_sub_distrib]
    exact sum_congr rfl fun q _ => by simp; ring
  rw [h3, h2, dot_u]; simp [a, hj]

/-- **The pairing of two neighbours with two leaves.** -/
theorem pair_dual {c i j s t : V} (hs : Leaf G v c s) (ht : Leaf G v i t) (hj : G.Adj v j)
    (hci : c ≠ i) (hjc : j ≠ c) (hji : j ≠ i) (hst : s ≠ t) (hst' : ¬ G.Adj s t) :
    gram G (E G (u c) (u j)) (E G (om v c s) (om v i t)) =
      (∑ q, a G s q * a G j q * a G t q) - 1 := by
  have hc := hs.hc
  have hS := hs.van hG
  have hT := ht.van hG
  rw [gram_E hG hk]
  simp only [N_u, u_dot]
  rw [hS c hc, hT c hc, e_bb hG hk hT hS hc hj, e_bb hG hk hS hT hc hj,
    hs.same hG, ht.other hG hj hji, ht.other hG hc hci, hs.other hG hj hjc]
  have hta : a G t v = 0 := by
    have : ¬ G.Adj v t := fun h => ht.far_root hG h.symm
    simp [a, this]
  have hsa : a G s v = 0 := by
    have : ¬ G.Adj v s := fun h => hs.far_root hG h.symm
    simp [a, this]
  have jt : ∑ q, a G j q * a G t q = 1 :=
    A2 hG hk (ht.far hG hj hji).1.symm fun h => (ht.far hG hj hji).2 h.symm
  have js : ∑ q, a G j q * a G s q = 1 :=
    A2 hG hk (hs.far hG hj hjc).1.symm fun h => (hs.far hG hj hjc).2 h.symm
  have ct : ∑ q, a G c q * a G t q = 1 :=
    A2 hG hk (ht.far hG hc hci).1.symm fun h => (ht.far hG hc hci).2 h.symm
  have m1 : M G c j (u s) 1 = 1 := by
    rw [M_unit hG hk _ hs.hs, ← js]; exact sum_congr rfl fun q _ => by simp; ring
  have m2 := M_one_left hG hk hc hj hjc.symm (a G t) hta
  have m3 := M_one_left hG hk hc hj hjc.symm (a G s) hsa
  have m4 := M_one_left hG hk hj hc hjc (a G t) hta
  rw [← M_symm hG hk] at m4
  have m5 : M G c j (a G t) (a G s) = 0 := by
    rw [M, e_sum]
    refine sum_eq_zero fun p _ => sum_eq_zero fun q _ => ?_
    simp only [Pi.mul_apply, a, A_apply]
    split_ifs with h1 h2 h3 h4 h5 <;> simp
    have hps : p ≠ s := by rintro rfl; exact hst' h3
    have : q = c := hG.uniq hps h1.symm h5 h2.symm hs.hs
    subst this; exact hG.tri hc h4 hj.symm
  have m6 := M_one_one hG hk hc hj hjc.symm
  have f1 : e G (a G c * (-(u s + 1) + u v)) (a G j * (a G t + 1 + -u v)) =
      -(∑ q, a G s q * a G j q * a G t q) - 1 := by
    change M G c j _ _ = _
    simp only [M_add_left, M_neg_left, M_add_right, M_neg_right, M_root_left hG hk hc hj,
      M_root_right hG hk hc hj, m1, m2, m6, jt, M_unit hG hk (a G t) hs.hs]
    ring
  have f2 : e G (a G c * (a G t + 1 + -u v)) (a G j * (a G s + 1 + -u v)) = 1 := by
    change M G c j _ _ = _
    simp only [M_add_left, M_neg_left, M_add_right, M_neg_right, M_root_left hG hk hc hj,
      M_root_right hG hk hc hj, m3, m4, m5, m6, js, ct]
    ring
  rw [f1, f2, S_comm _ _ c, S_comm _ _ j]
  generalize ∑ q, a G s q * a G j q * a G t q = x
  generalize S G (N G *ᵥ om v c s) (N G *ᵥ om v i t) c = y
  generalize S G (N G *ᵥ om v c s) (N G *ᵥ om v i t) j = z
  have h3 : (3 : K3) = 0 := by decide
  linear_combination h3

end
end MooreRank

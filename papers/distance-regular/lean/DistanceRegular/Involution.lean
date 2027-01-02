import DistanceRegular.Graph
import DistanceRegular.InvolutionMatrix
/-! # A Moore graph of degree 57 has no automorphism of order two -/
set_option linter.unusedSectionVars false
namespace DistanceRegular
open Matrix Polynomial

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

/-- adjacency as an integer -/
def ad (G : SimpleGraph V) [DecidableRel G.Adj] (x y : V) : ℤ := if G.Adj x y then 1 else 0

theorem ad_comm (x y : V) : ad G x y = ad G y x := by simp [ad, G.adj_comm]
theorem ad_self (x : V) : ad G x x = 0 := by simp [ad]
theorem ad_sq (x y : V) : ad G x y * ad G x y = ad G x y := by unfold ad; split_ifs <;> simp

/-- number of neighbours in `S` -/
def dg (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V) (x : V) : ℤ := ∑ y ∈ S, ad G x y

/-- `S` contains the common neighbour of any two of its points. -/
def Closed (G : SimpleGraph V) (S : Finset V) : Prop :=
  ∀ x ∈ S, ∀ y ∈ S, x ≠ y → ∀ w, G.Adj w x → G.Adj w y → w ∈ S

namespace Moore
variable {k : ℕ} (hG : Moore G k)
include hG

theorem dg_univ (x : V) : dg G Finset.univ x = k := by
  have := hG.regular x
  rw [← this, ← SimpleGraph.card_neighborFinset_eq_degree, SimpleGraph.neighborFinset_eq_filter]
  simp [dg, ad]

theorem col (y : V) : ∑ z, ad G z y = k := by
  rw [← hG.dg_univ y, dg]; exact Finset.sum_congr rfl fun z _ => ad_comm z y

/-- The square of the adjacency matrix, inside a closed set. -/
theorem sq {S : Finset V} (hS : Closed G S) {x y : V} (hx : x ∈ S) (hy : y ∈ S) :
    ∑ z ∈ S, ad G x z * ad G z y = 1 - ad G x y + if x = y then dg G S x - 1 else 0 := by
  split_ifs with h
  · subst h
    simp only [ad_comm _ x, ad_sq]
    rw [← ad_comm, ad_self, dg]
    simp only [ad_comm x]; ring
  by_cases ha : G.Adj x y
  · rw [Finset.sum_eq_zero]
    · simp [ad, ha]
    · intro z _
      unfold ad
      split_ifs with h1 h2 <;> simp
      exact hG.tri h1 h2 ha.symm
  · obtain ⟨w, h1, h2⟩ := hG.ex h ha
    rw [Finset.sum_eq_single_of_mem w (hS x hx y hy h w h1 h2)]
    · simp [ad, ha, h1.symm, h2]
    · intro z _ hz
      unfold ad
      split_ifs with h3 h4 <;> simp
      exact hz (hG.uniq h h3.symm h4 h1 h2)

/-- A closed set in which every point has `d` neighbours has `d² + 1` points. -/
theorem card_closed {S : Finset V} (hS : Closed G S) {d : ℤ} (hd : ∀ x ∈ S, dg G S x = d)
    (hne : S.Nonempty) : (S.card : ℤ) = d ^ 2 + 1 := by
  obtain ⟨x, hx⟩ := hne
  have h1 : ∑ y ∈ S, ∑ z ∈ S, ad G x z * ad G z y = d * d := by
    rw [Finset.sum_comm]
    simp_rw [← Finset.mul_sum]
    rw [Finset.sum_congr rfl fun z hz => by rw [show ∑ y ∈ S, ad G z y = d from hd z hz],
      ← Finset.sum_mul, show ∑ y ∈ S, ad G x y = d from hd x hx]
  rw [Finset.sum_congr rfl fun y hy => hG.sq hS hx hy, Finset.sum_add_distrib,
    Finset.sum_sub_distrib, Finset.sum_ite_eq, ite_eq_left hx,
    show ∑ y ∈ S, ad G x y = d from hd x hx, hd x hx] at h1
  simp at h1; linarith

/-- In a closed set, nonadjacent points have equally many neighbours. -/
theorem dg_eq {S : Finset V} (hS : Closed G S) {x y : V} (hx : x ∈ S) (hy : y ∈ S)
    (h : ¬ G.Adj x y) : dg G S x = dg G S y := by
  have h1 : ∑ z ∈ S, (∑ w ∈ S, ad G x w * ad G w z) * ad G z y =
      ∑ w ∈ S, ad G x w * ∑ z ∈ S, ad G w z * ad G z y := by
    simp_rw [Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]; simp only [mul_assoc]
  have e1 : ∀ z ∈ S, (∑ w ∈ S, ad G x w * ad G w z) * ad G z y =
      (1 - ad G x z + if x = z then dg G S x - 1 else 0) * ad G z y :=
    fun z hz => by rw [hG.sq hS hx hz]
  have e2 : ∀ w ∈ S, ad G x w * ∑ z ∈ S, ad G w z * ad G z y =
      ad G x w * (1 - ad G w y + if w = y then dg G S w - 1 else 0) :=
    fun w hw => by rw [hG.sq hS hw hy]
  rw [Finset.sum_congr rfl e1, Finset.sum_congr rfl e2] at h1
  have h2 := hG.sq hS hx hy
  have h0 : ad G x y = 0 := by simp [ad, h]
  simp only [add_mul, sub_mul, mul_add, mul_sub, one_mul, mul_one, Finset.sum_add_distrib,
    Finset.sum_sub_distrib, ite_mul, mul_ite, zero_mul, mul_zero, Finset.sum_ite_eq,
    Finset.sum_ite_eq', hx, hy, ite_true, h0] at h1
  have h3 : ∑ z ∈ S, ad G z y = dg G S y := by simp only [dg, ad_comm y]
  rw [h3] at h1
  have h4 : ∑ z ∈ S, ad G x z = dg G S x := rfl
  rw [h4] at h1
  linarith

/-- Either all degrees in a closed set agree, or it is a star. -/
theorem regular_or_star {S : Finset V} (hS : Closed G S) :
    (∃ d, ∀ x ∈ S, dg G S x = d) ∨ ∃ c ∈ S, ∀ y ∈ S, y ≠ c → G.Adj c y := by
  by_contra! h
  obtain ⟨hr, hs⟩ := h
  obtain ⟨x, hx, -⟩ := hr 0
  obtain ⟨y, hy, hxy⟩ := hr (dg G S x)
  obtain ⟨p, hp, hpx, h1⟩ := hs x hx
  obtain ⟨q, hq, hqy, h2⟩ := hs y hy
  have e1 := hG.dg_eq hS hx hp h1
  have e2 := hG.dg_eq hS hy hq h2
  have a1 : G.Adj y x := by by_contra h; exact hxy (hG.dg_eq hS hy hx h)
  have a2 : G.Adj y p := by by_contra h; exact hxy ((hG.dg_eq hS hy hp h).trans e1.symm)
  have a3 : G.Adj q x := by by_contra h; exact hxy (e2.trans (hG.dg_eq hS hq hx h))
  have a4 : G.Adj q p := by
    by_contra h; exact hxy ((e2.trans (hG.dg_eq hS hq hp h)).trans e1.symm)
  exact hqy (hG.uniq hpx.symm a3 a4 a1 a2)

end Moore

section
variable (α : V → V)

abbrev Half (α : V → V) := {v : V // Fintype.equivFin V v < Fintype.equivFin V (α v)}
abbrev fixed (α : V → V) : Finset V := Finset.univ.filter fun v => α v = v

/-- fixed points, and one point from each other orbit, and its image -/
def parts : (fixed α ⊕ Half α) ⊕ Half α → V
  | .inl (.inl x) => x
  | .inl (.inr x) => x
  | .inr x => α x

variable {α}
theorem parts_bij (h2 : ∀ v, α (α v) = v) : Function.Bijective (parts α) := by
  constructor
  · have F : ∀ x : fixed α, α x = x := fun x => (Finset.mem_filter.1 x.2).2
    have H : ∀ x : Half α, α x ≠ x := fun x h => by
      have := x.2; rw [h] at this; exact lt_irrefl _ this
    have I : ∀ {x y}, α x = α y → x = y := fun {x y} h => by rw [← h2 x, h, h2]
    have N : ∀ x y : Half α, (x : V) ≠ α y := fun x y h => by
      have hx := x.2; have hy := y.2; rw [h, h2] at hx; exact lt_asymm hx hy
    rintro ((x | x) | x) ((y | y) | y) h <;> change (_ : V) = _ at h
    · rw [Subtype.ext h]
    · have h : (x : V) = y := h
      exact (H y (by rw [← h]; exact F x)).elim
    · have h : (x : V) = α y := h
      have h' := F x; rw [h, h2] at h'; exact (H y h'.symm).elim
    · have h : (x : V) = y := h
      exact (H x (by rw [h]; exact F y)).elim
    · rw [Subtype.ext h]
    · exact (N x y h).elim
    · have h : α x = (y : V) := h
      have h' := F y; rw [← h, h2] at h'; exact (H x h'.symm).elim
    · exact (N y x h.symm).elim
    · rw [Subtype.ext (I h)]
  · intro v
    rcases lt_trichotomy (Fintype.equivFin V v) (Fintype.equivFin V (α v)) with h | h | h
    · exact ⟨.inl (.inr ⟨v, h⟩), rfl⟩
    · exact ⟨.inl (.inl ⟨v, by simpa using ((Fintype.equivFin V).injective h).symm⟩), rfl⟩
    · exact ⟨.inr ⟨α v, by rwa [h2]⟩, h2 v⟩

/-- the matrix `65A - J` -/
def mx (G : SimpleGraph V) [DecidableRel G.Adj] : Matrix V V ℤ := fun x y => 65 * ad G x y - 1

theorem Moore.mx_sq (hG : Moore G 57) (hV : Fintype.card V = 3250) :
    mx G * mx G + (65 : ℤ) • mx G = (236600 : ℤ) • 1 := by
  have hS : Closed G Finset.univ := fun _ _ _ _ _ _ _ _ => Finset.mem_univ _
  ext x y
  have h1 := hG.sq hS (Finset.mem_univ x) (Finset.mem_univ y)
  have h2 := hG.dg_univ x
  have h4 := hG.col y
  have h5 : ∑ z, ad G x z = (57 : ℕ) := h2
  have h6 : (mx G * mx G) x y = 4225 * ∑ z, ad G x z * ad G z y - 65 * ∑ z, ad G x z
      - 65 * ∑ z, ad G z y + 3250 := by
    rw [Matrix.mul_apply]
    simp only [mx, Finset.mul_sum]
    rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib,
      show (3250 : ℤ) = ∑ _z : V, 1 by simp [hV], ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun z _ => by ring
  simp only [Matrix.add_apply, Matrix.smul_apply, h6, h1, h4, h5, h2, mx, Matrix.one_apply,
    smul_eq_mul]
  split_ifs <;> push_cast <;> ring

theorem Moore.closed_fixed {k : ℕ} (hG : Moore G k) (ha : ∀ x y, G.Adj x y → G.Adj (α x) (α y)) :
    Closed G (fixed α) := by
  intro x hx y hy h w h1 h2
  have hx' : α x = x := (Finset.mem_filter.1 hx).2
  have hy' : α y = y := (Finset.mem_filter.1 hy).2
  have i1 := ha _ _ h1
  have i2 := ha _ _ h2
  rw [hx'] at i1; rw [hy'] at i2
  exact Finset.mem_filter.2 ⟨Finset.mem_univ _, hG.uniq h i1 i2 h1 h2⟩

/-- A moved point is adjacent to its image or to exactly one fixed point, not both. -/
theorem Moore.moved {k : ℕ} (hG : Moore G k) (h2 : ∀ v, α (α v) = v)
    (ha : ∀ x y, G.Adj x y → G.Adj (α x) (α y)) {v : V} (hv : α v ≠ v) :
    ad G v (α v) + dg G (fixed α) v = 1 := by
  have hm : ∀ w, G.Adj v w → α w = w → G.Adj w (α v) := fun w h e => by
    have := ha _ _ h; rw [e] at this; exact this.symm
  by_cases h : G.Adj v (α v)
  · rw [dg, Finset.sum_eq_zero]
    · simp [ad, h]
    · intro w hw
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw
      have : ¬ G.Adj v w := fun h' => hG.tri h' (hm w h' hw) h.symm
      unfold ad; rw [ite_eq_right this]
  · obtain ⟨w, h3, h4⟩ := hG.ex hv.symm h
    have hw : α w = w := hG.uniq hv.symm (by simpa [h2] using ha _ _ h4) (ha _ _ h3) h3 h4
    rw [dg, Finset.sum_eq_single_of_mem w (by simpa using hw)]
    · simp [ad, h, h3.symm]
    · intro z hz hzw
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hz
      have : ¬ G.Adj v z := fun h' => hzw (hG.uniq hv.symm h'.symm (hm z h' hz) h3 h4)
      simp [ad, this]

theorem map_two_roots (a b : ℕ) : ((X - C 455) ^ a * (X + C 520) ^ b : ℤ[X]).map
    (Int.castRingHom (ZMod 2)) = (X + 1) ^ a * X ^ b := by
  have h1 : (Int.castRingHom (ZMod 2)) 455 = -1 := by decide
  have h2 : (Int.castRingHom (ZMod 2)) 520 = 0 := by decide
  simp only [Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_sub, Polynomial.map_add,
    map_X, map_C, h1, h2]
  simp [sub_eq_add_neg, CharTwo.neg_eq]

set_option maxHeartbeats 1000000 in
/-- The counting identity and the mod 2 comparison, together. -/
theorem Moore.key (hG : Moore G 57) (hV : Fintype.card V = 3250) (h2 : ∀ v, α (α v) = v)
    (ha : ∀ x y, G.Adj x y → G.Adj (α x) (α y)) (m : ℕ)
    (hm : X ^ m ∣ (((mx G).submatrix Subtype.val Subtype.val :
      Matrix (fixed α) (fixed α) ℤ).map (Int.castRingHom (ZMod 2))).charpoly) :
    3200 + ∑ x ∈ fixed α, dg G (fixed α) x + 15 * m ≤ 65 * (fixed α).card ∧
    58 * ((fixed α).card : ℤ) ≤ 3250 + ∑ x ∈ fixed α, dg G (fixed α) x ∧
    Even (fixed α).card := by
  have hinv : ∀ x y, ad G (α x) (α y) = ad G x y := fun x y => by
    have : G.Adj (α x) (α y) ↔ G.Adj x y :=
      ⟨fun h => by simpa [h2] using ha _ _ h, ha x y⟩
    simp [ad, this]
  let e := Equiv.ofBijective _ (parts_bij h2)
  let q := Fintype.card (Half α)
  let f := (fixed α).card
  have hcard : f + 2 * q = 3250 := by
    have := Fintype.card_congr e
    rw [Fintype.card_sum, Fintype.card_sum, Fintype.card_coe] at this
    change f + q + q = _ at this; omega
  -- the sum of any function over `V`
  have hsum : ∀ g : V → ℤ, ∑ v, g v = ∑ x ∈ fixed α, g x + ∑ x : Half α, (g x + g (α x)) := by
    intro g
    rw [← Equiv.sum_comp e, Fintype.sum_sum_type, Fintype.sum_sum_type, Finset.sum_add_distrib,
      ← Finset.sum_coe_sort (fixed α) g, add_assoc]
    rfl
  let t := ∑ x : Half α, ad G x (α x)
  let D := ∑ x ∈ fixed α, dg G (fixed α) x
  have hne : ∀ x : Half α, α x ≠ x := fun x h => by have := x.2; rw [h] at this; exact lt_irrefl _ this
  have ht0 : 0 ≤ t := Finset.sum_nonneg fun x _ => by unfold ad; split_ifs <;> simp
  have hcount : 2 * t + 58 * f = 3250 + D := by
    have h1 := hsum (dg G (fixed α))
    have h3 : ∑ v, dg G (fixed α) v = 57 * f := by
      unfold dg; rw [Finset.sum_comm]
      rw [Finset.sum_congr rfl fun x _ => show ∑ y, ad G y x = 57 by exact_mod_cast hG.col x]
      simp [f, mul_comm]
    have h4 : ∑ x : Half α, (dg G (fixed α) x + dg G (fixed α) (α x)) = 2 * q - 2 * t := by
      have : ∀ x : Half α, dg G (fixed α) x + dg G (fixed α) (α x) = 2 - 2 * ad G x (α x) := by
        intro x
        have i1 := hG.moved h2 ha (hne x)
        have i2 := hG.moved h2 ha (v := α x) (by rw [h2]; exact (hne x).symm)
        rw [h2, ad_comm] at i2
        linarith
      simp_rw [this]
      rw [Finset.sum_sub_distrib, ← Finset.mul_sum]; simp [q, t, mul_comm]
    have : (f : ℤ) + 2 * q = 3250 := by exact_mod_cast hcard
    rw [h3, h4] at h1
    change _ = D + _ at h1
    linarith
  -- block form
  let B : Matrix (fixed α) (Half α) ℤ := fun x y => mx G x y
  let K : Matrix (Half α) (Half α) ℤ := fun x y => mx G x y
  let L : Matrix (Half α) (Half α) ℤ := fun x y => mx G x (α y)
  let P : Matrix (fixed α) (fixed α) ℤ := (mx G).submatrix Subtype.val Subtype.val
  have hmx : ∀ x y, mx G (α x) (α y) = mx G x y := fun x y => by simp [mx, hinv]
  have hmx1 : ∀ x y, mx G (α x) y = mx G x (α y) := fun x y => by rw [← hmx, h2]
  have hfix : ∀ x : fixed α, α x = x := fun x => (Finset.mem_filter.1 x.2).2
  have hblock : (mx G).submatrix e e =
      fromBlocks (fromBlocks P B Bᵀ K) (fromRows B L) (fromCols Bᵀ L) K := by
    have hs : ∀ x y, mx G x y = mx G y x := fun x y => by simp [mx, ad_comm]
    ext ((x | x) | x) ((y | y) | y)
    · rfl
    · rfl
    · change mx G x (α y) = mx G x y
      rw [← hmx1, hfix]
    · exact hs _ _
    · rfl
    · rfl
    · change mx G (α x) y = mx G y x
      rw [hmx1, hfix, hs]
    · exact hmx1 _ _
    · exact hmx _ _
  have hchar := charpoly_mod_two P B Bᵀ K L
  rw [← hblock, show (mx G).submatrix e e = Matrix.reindex e.symm e.symm (mx G) from rfl,
    Matrix.charpoly_reindex] at hchar
  -- the whole matrix
  obtain ⟨u, v, huv, htr, hc⟩ := charpoly_two_roots _ (hG.mx_sq hV)
  have htr1 : (mx G).trace = -3250 := by simp [Matrix.trace, mx, ad_self, hV]
  -- the part negated by the swap
  have hsub : ∀ x y, (K - L) x y = mx G x y - mx G x (α y) := fun _ _ => rfl
  have hKL : (K - L) * (K - L) + (65 : ℤ) • (K - L) = (236600 : ℤ) • 1 := by
    have hq := hG.mx_sq hV
    ext x y
    have q1 := congrFun (congrFun hq x) y
    have q2 := congrFun (congrFun hq x) (α y)
    simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.mul_apply, smul_eq_mul,
      Matrix.one_apply, Subtype.val_inj] at q1 q2
    have hxy : (x : V) ≠ α y := by
      intro h; have hx := x.2; have hy := y.2
      rw [h, h2] at hx; exact lt_asymm hx hy
    rw [ite_eq_right hxy, hsum] at q2
    rw [hsum] at q1
    have q3 : ∑ z ∈ fixed α, mx G x z * mx G z (α y) = ∑ z ∈ fixed α, mx G x z * mx G z y :=
      Finset.sum_congr rfl fun z hz => by rw [← hmx1, hfix ⟨z, hz⟩]
    rw [q3] at q2
    have q4 : ∑ z, (K - L) x z * (K - L) z y =
        ∑ z : Half α, (mx G x z * mx G z y + mx G x (α z) * mx G (α z) y) -
        ∑ z : Half α, (mx G x z * mx G z (α y) + mx G x (α z) * mx G (α z) (α y)) := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun z _ => ?_
      rw [hsub, hsub, hmx, hmx1 z y]; ring
    simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.mul_apply, q4, smul_eq_mul,
      Matrix.one_apply]
    rw [hsub]
    linarith
  obtain ⟨u', v', huv', htr', hc'⟩ := charpoly_two_roots _ hKL
  have htr2 : (K - L).trace = -65 * t := by
    simp only [Matrix.trace, Matrix.diag, hsub, mx, ad_self, t, Finset.mul_sum]
    exact Finset.sum_congr rfl fun z _ => by ring
  have hle : m + 2 * v' ≤ v := by
    rw [hc, hc', map_two_roots, map_two_roots] at hchar
    apply X_pow_dvd (b := u)
    rw [hchar, pow_add]
    refine mul_dvd_mul hm ⟨(X + 1) ^ (2 * u'), by ring⟩
  rw [htr1] at htr
  rw [htr2] at htr'
  change _ = q at huv'
  rw [hV] at huv
  change 3200 + D + 15 * m ≤ 65 * f ∧ 58 * (f : ℤ) ≤ 3250 + D ∧ Even f
  refine ⟨by omega, by omega, ⟨1625 - q, by omega⟩⟩

/-- **A Moore graph of degree 57 has no automorphism of order two.** -/
theorem no_involution (G : SimpleGraph V) [DecidableRel G.Adj] (hG : Moore G 57) (σ : G ≃g G)
    (h2 : ∀ v, σ (σ v) = v) (v : V) : σ v = v := by
  have hU : Closed G Finset.univ := fun _ _ _ _ _ _ _ _ => Finset.mem_univ _
  have hV : Fintype.card V = 3250 := by
    have := hG.card_closed hU (fun x _ => hG.dg_univ x) ⟨v, Finset.mem_univ v⟩
    rw [Finset.card_univ] at this; norm_num at this; exact_mod_cast this
  have ha : ∀ x y, G.Adj x y → G.Adj (σ x) (σ y) := fun x y h => σ.map_rel_iff.2 h
  have hS := hG.closed_fixed (α := σ) ha
  let S := fixed (σ : V → V)
  rcases hG.regular_or_star hS with ⟨d, hd⟩ | ⟨c, hc, hstar⟩
  · obtain ⟨k1, k2, k3⟩ := hG.key hV h2 ha 0 (by simp)
    rw [Finset.sum_congr rfl hd, Finset.sum_const, nsmul_eq_mul] at k1 k2
    have hne : S.Nonempty := by
      rw [← Finset.card_pos]; by_contra h
      have : S.card = 0 := by omega
      change 3200 + (S.card : ℤ) * d + 15 * (0 : ℕ) ≤ 65 * S.card at k1
      rw [this] at k1; norm_num at k1
    have hf := hG.card_closed hS hd hne
    obtain ⟨x, hx⟩ := hne
    have d0 : 0 ≤ d := by
      rw [← hd x hx]; exact Finset.sum_nonneg fun y _ => by unfold ad; split_ifs <;> simp
    have d1 : d ≤ 57 := by
      rw [← hd x hx]
      have := hG.dg_univ x
      norm_num at this; rw [← this]
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
        fun y _ _ => by unfold ad; split_ifs <;> simp
    obtain ⟨j, hj⟩ := k3
    rw [hf] at k1 k2
    have hj' : d ^ 2 + 1 = 2 * (j : ℤ) := by rw [← hf, hj]; push_cast; ring
    have : d = 57 := by interval_cases d <;> omega
    have hall : S = Finset.univ := by
      rw [← Finset.card_eq_iff_eq_univ, hV]; rw [this] at hf; norm_num at hf; exact_mod_cast hf
    have : v ∈ S := hall ▸ Finset.mem_univ v
    simpa [S] using this
  · exfalso
    have hleaf : ∀ x ∈ S, ∀ y ∈ S, x ≠ c → y ≠ c → ad G x y = 0 := fun x hx y hy h1 h3 => by
      have : ¬ G.Adj x y := fun h => hG.tri (hstar x hx h1) h (hstar y hy h3).symm
      simp [ad, this]
    have hcent : ∀ x ∈ S, x ≠ c → ad G c x = 1 := fun x hx h => by simp [ad, hstar x hx h]
    have hdc : dg G S c = S.card - 1 := by
      rw [dg, ← Finset.add_sum_erase _ _ hc, ad_self, Finset.sum_congr rfl fun x hx =>
        hcent x (Finset.mem_of_mem_erase hx) (Finset.ne_of_mem_erase hx)]
      rw [Finset.sum_const, Finset.card_erase_of_mem hc]
      have : 0 < S.card := Finset.card_pos.2 ⟨c, hc⟩
      simp only [nsmul_eq_mul, mul_one]; change _ + ((S.card - 1 : ℕ) : ℤ) = _; rw [Nat.cast_sub this]; push_cast; ring
    have hdl : ∀ x ∈ S.erase c, dg G S x = 1 := fun x hx => by
      have hx1 := Finset.mem_of_mem_erase hx
      have hx2 := Finset.ne_of_mem_erase hx
      rw [dg, Finset.sum_eq_single_of_mem c hc fun y hy h => hleaf x hx1 y hy hx2 h, ad_comm,
        hcent x hx1 hx2]
    have hD : ∑ x ∈ S, dg G S x = 2 * S.card - 2 := by
      rw [← Finset.add_sum_erase _ _ hc, hdc, Finset.sum_congr rfl hdl, Finset.sum_const,
        Finset.card_erase_of_mem hc]
      have : 0 < S.card := Finset.card_pos.2 ⟨c, hc⟩
      simp only [nsmul_eq_mul, mul_one]; change _ + ((S.card - 1 : ℕ) : ℤ) = _; rw [Nat.cast_sub this]; push_cast; ring
    have h58 : (S.card : ℤ) - 1 ≤ 57 := by
      rw [← hdc]
      have := hG.dg_univ c
      norm_num at this; rw [← this]
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
        fun y _ _ => by unfold ad; split_ifs <;> simp
    let U : Matrix S (Fin 2) (ZMod 2) := fun x => ![if x.1 = c then 1 else 0, if x.1 = c then 0 else 1]
    have hU : ((mx G).submatrix Subtype.val Subtype.val : Matrix S S ℤ).map
        (Int.castRingHom (ZMod 2)) = U * Uᵀ := by
      ext ⟨x, hx⟩ ⟨y, hy⟩
      have hr : (U * Uᵀ) ⟨x, hx⟩ ⟨y, hy⟩ = (if x = c then 1 else 0) * (if y = c then 1 else 0) +
          (if x = c then 0 else 1) * (if y = c then 0 else 1) := by
        rw [Matrix.mul_apply, Fin.sum_univ_two]; rfl
      rw [hr]
      change Int.castRingHom (ZMod 2) (65 * ad G x y - 1) = _
      by_cases h1 : x = c <;> by_cases h3 : y = c
      · rw [h1, h3, ad_self]; simp only [ite_true]; decide
      · rw [h1, hcent y hy h3]; simp only [h3, ite_true, ite_false]; decide
      · rw [h3, ad_comm, hcent x hx h1]; simp only [h1, ite_true, ite_false]; decide
      · rw [hleaf x hx y hy h1 h3]; simp only [h1, h3, ite_false]; decide
    obtain ⟨k1, -, -⟩ := hG.key hV h2 ha (S.card - 2) (by
      change _ ∣ (((mx G).submatrix Subtype.val Subtype.val : Matrix S S ℤ).map _).charpoly
      rw [hU]
      simpa only [Fintype.card_coe] using X_pow_dvd_charpoly U Uᵀ)
    change 3200 + ∑ x ∈ S, dg G S x + 15 * ((S.card - 2 : ℕ) : ℤ) ≤ 65 * S.card at k1
    rw [hD] at k1
    omega

/-- The automorphism group of a Moore graph of degree 57 has odd order. -/
theorem odd_automorphisms (G : SimpleGraph V) [DecidableRel G.Adj] (hG : Moore G 57) :
    Odd (Nat.card (G ≃g G)) := by
  rw [← Nat.not_even_iff_odd, even_iff_two_dvd]
  intro h
  have : Finite (G ≃g G) := Finite.of_injective (fun σ : G ≃g G => (σ : V → V)) DFunLike.coe_injective
  obtain ⟨σ, hσ⟩ := exists_prime_orderOf_dvd_card' 2 h
  have h1 : σ ^ 2 = 1 := by rw [← hσ]; exact pow_orderOf_eq_one σ
  have h3 : σ = 1 := by
    ext v
    exact no_involution G hG σ (fun v => by
      have := DFunLike.congr_fun h1 v; rwa [_root_.sq] at this) v
  rw [h3, orderOf_one] at hσ
  exact absurd hσ (by decide)
end
end DistanceRegular

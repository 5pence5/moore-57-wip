/-
Degree 57 (working paper 15, Corollary 5.3, `../independent-sets.tex`).

`G` is strongly regular with parameters `(3250, 57, 0, 1)`; its largest possible independent sets
have 400 vertices.
* `overlap_343`: two different ones share at most 343 vertices.
* `plane_of_overlap`, `overlap_of_plane`, `overlap_iff_plane`: 343 is reached exactly when `G`
  contains a projective plane of order 7 (57 points, 57 lines, a line joined to its points).
* `third_294`: a third one contains at most 294 of the 343.
-/
import CocliqueOverlap.Basic

open Finset

namespace CocliqueOverlap

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

/-- `P` (points) and `L` (lines) form a projective plane of order 7 inside `G`: 57 of each, eight
points on every line, eight lines on every point. That two points lie on exactly one line is
`IsPlane.one_line`; `IsPlane.indep` says the copy is induced. -/
structure IsPlane (G : SimpleGraph V) [DecidableRel G.Adj] (P L : Finset V) : Prop where
  disj : Disjoint P L
  cardP : #P = 57
  cardL : #L = 57
  lines : ∀ p ∈ P, dg G L p = 8
  points : ∀ l ∈ L, dg G P l = 8

theorem IsPlane.symm {P L : Finset V} (h : IsPlane G P L) : IsPlane G L P :=
  ⟨h.disj.symm, h.cardL, h.cardP, h.points, h.lines⟩

theorem dg_eq_sum (S : Finset V) (x : V) : dg G S x = ∑ y ∈ S, if G.Adj x y then 1 else 0 := by
  rw [sum_boole, dg]
  congr 2
  ext y; simp [and_comm]

/-- Counting edges between two sets in two ways. -/
theorem sum_dg_comm (S T : Finset V) : ∑ x ∈ S, dg G T x = ∑ y ∈ T, dg G S y := by
  simp_rw [dg_eq_sum]
  rw [sum_comm]
  simp_rw [G.adj_comm]

/-- Number of common neighbours of `x` and `y` in `S`. -/
def co (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V) (x y : V) : ℤ :=
  dg G (G.neighborFinset y ∩ S) x

theorem co_eq_sum (S : Finset V) (x y : V) :
    co G S x y = ∑ z ∈ S, (if G.Adj z x then 1 else 0) * (if G.Adj z y then 1 else 0) := by
  rw [co, dg]
  simp_rw [mul_ite, mul_one, mul_zero, ← ite_and]
  rw [sum_boole]
  congr 2
  ext z; simp only [mem_inter, SimpleGraph.mem_neighborFinset, mem_filter, G.adj_comm]
  tauto

theorem sum_co (S P : Finset V) (x : V) :
    ∑ y ∈ P, co G S x y = ∑ z ∈ S, (if G.Adj z x then 1 else 0) * dg G P z := by
  simp_rw [co_eq_sum, dg_eq_sum, mul_sum]
  rw [sum_comm]

theorem sum_sq_co (S P : Finset V) :
    ∑ x ∈ P, ∑ y ∈ P, co G S x y = ∑ z ∈ S, dg G P z * dg G P z := by
  simp_rw [sum_co]
  rw [sum_comm]
  refine sum_congr rfl fun z _ => ?_
  rw [← sum_mul, ← dg_eq_sum]

theorem co_self (S : Finset V) (x : V) : co G S x x = dg G S x := by
  rw [co_eq_sum, dg_eq_sum]
  exact sum_congr rfl fun z _ => by simp [G.adj_comm]

variable (hG : G.IsSRGWith 3250 57 0 1)
include hG

theorem co_le (S : Finset V) {x y : V} (h : x ≠ y) : co G S x y ≤ 1 := by
  have h1 : co G S x y ≤ #(G.neighborFinset x ∩ G.neighborFinset y) := by
    rw [co, dg, ← inter_assoc]
    exact_mod_cast card_le_card inter_subset_left
  have h2 : #(G.neighborFinset x ∩ G.neighborFinset y) ≤ 1 := by
    have h3 : Fintype.card (G.commonNeighbors x y) ≤ 1 := by
      by_cases ha : G.Adj x y
      · rw [hG.of_adj x y ha]; omega
      · rw [hG.of_not_adj h ha]
    rw [← Set.toFinset_card] at h3
    convert h3 using 2
    ext z; simp [SimpleGraph.mem_commonNeighbors]
  exact h1.trans (by exact_mod_cast h2)

omit [DecidableEq V] in
theorem no_triangle {x y z : V} (h1 : G.Adj x y) (h2 : G.Adj z x) (h3 : G.Adj z y) : False := by
  have := hG.of_adj x y h1
  rw [Fintype.card_eq_zero_iff] at this
  exact this.false ⟨z, by simp [SimpleGraph.mem_commonNeighbors, h2.symm, h3.symm]⟩

/-- A family of points with eight lines each: any two share at most one line. -/
theorem sum_sq_le (S A : Finset V) (h8 : ∀ p ∈ A, dg G S p = 8) :
    ∑ z ∈ S, dg G A z * dg G A z ≤ #A * (#A + 7) := by
  rw [← sum_sq_co]
  have h : ∀ x ∈ A, ∑ y ∈ A, co G S x y ≤ #A + 7 := fun x hx => by
    rw [← add_sum_erase _ _ hx, co_self, h8 x hx]
    have := sum_le_sum fun y (hy : y ∈ A.erase x) => co_le hG S (ne_of_mem_erase hy).symm
    rw [sum_const, card_erase_of_mem hx, nsmul_eq_mul, mul_one,
      Nat.cast_sub (card_pos.2 ⟨x, hx⟩)] at this
    push_cast at this; linarith
  have := sum_le_sum h
  rwa [sum_const, nsmul_eq_mul] at this

/-- Two different points lie on exactly one line. -/
theorem IsPlane.one_line {P L : Finset V} (h : IsPlane G P L) {p q : V} (hp : p ∈ P) (hq : q ∈ P)
    (hpq : p ≠ q) : ∃! l, l ∈ L ∧ G.Adj l p ∧ G.Adj l q := by
  have h1 : ∑ y ∈ P.erase p, co G L p y = ∑ y ∈ P.erase p, 1 := by
    have h2 := sum_co (G := G) L P p
    rw [← add_sum_erase _ _ hp, co_self, h.lines p hp, sum_congr (s₁ := L) rfl fun z hz => by
      rw [h.points z hz, show (if G.Adj z p then (1 : ℤ) else 0) = if G.Adj p z then 1 else 0 by
        simp only [G.adj_comm]], ← sum_mul, ← dg_eq_sum, h.lines p hp] at h2
    rw [sum_const, card_erase_of_mem hp, h.cardP]
    norm_num; linarith
  have h3 := (sum_eq_sum_iff_of_le fun y hy => co_le hG L (ne_of_mem_erase hy).symm).1 h1 q
    (mem_erase.2 ⟨hpq.symm, hq⟩)
  rw [co, dg, Nat.cast_eq_one, card_eq_one] at h3
  obtain ⟨l, hl⟩ := h3
  have h4 : ∀ z, z ∈ L ∧ G.Adj z p ∧ G.Adj z q ↔ z = l := fun z => by
    rw [← mem_singleton, ← hl]
    simp only [mem_inter, SimpleGraph.mem_neighborFinset, G.adj_comm]
    tauto
  exact ⟨l, (h4 l).2 rfl, fun z hz => (h4 z).1 hz⟩

/-- The copy of the plane is induced: no edge between two points (or two lines). -/
theorem IsPlane.indep {P L : Finset V} (h : IsPlane G P L) : G.IsIndepSet P :=
  fun p hp q hq hpq ha => by
    obtain ⟨l, ⟨-, h1, h2⟩, -⟩ := h.one_line hG (mem_coe.1 hp) (mem_coe.1 hq) hpq
    exact no_triangle hG ha h1 h2

section two
variable {C D : Finset V} (hC : G.IsIndepSet C) (hD : G.IsIndepSet D) (hc : #C = 400)
  (hd : #D = 400)
include hC hD hc hd

/-- **Two different independent sets of 400 vertices share at most 343.** -/
theorem overlap_343 (hne : C ≠ D) : #(C ∩ D) ≤ 343 := by
  have := overlap_le hG 7 8 (by norm_num) (by norm_num) hC hD (by rw [hc]; norm_num)
    (by rw [hd]; norm_num) (by norm_num) (by norm_num) hne
  norm_num at this
  exact_mod_cast this

/-- Sharing 343 vertices, the two differences are the points and lines of a plane of order 7. -/
theorem plane_of_overlap (h : #(C ∩ D) = 343) : IsPlane G (C \ D) (D \ C) := by
  have key : ∀ {C D : Finset V}, G.IsIndepSet C → G.IsIndepSet D → #C = 400 → #D = 400 →
      ∀ p ∈ C \ D, dg G (D \ C) p = 8 := by
    intro C D hC hD hc hd p hp
    obtain ⟨hpC, hpD⟩ := mem_sdiff.1 hp
    have h1 := outside hG 7 8 (by norm_num) (by norm_num) (by norm_num) hD
      (by rw [hd]; norm_num) hpD
    have h2 := dg_union (G := G) (disjoint_sdiff_inter D C) p
    rw [sdiff_union_inter, h1, dg_indep hC inter_subset_right hpC] at h2
    linarith
  have h1 := card_sdiff_add_card_inter C D
  have h2 := card_sdiff_add_card_inter D C
  rw [inter_comm D C] at h2
  exact ⟨disjoint_sdiff_sdiff, by omega, by omega, key hC hD hc hd, key hD hC hd hc⟩

/-- **A third independent set of 400 vertices contains at most 294 of the 343**, and the numbers
`a`, `b`, `c` of its vertices in the three parts satisfy `c = 7 (a + b) - 56`. -/
theorem third_294 (h : #(C ∩ D) = 343) {E : Finset V} (hE : G.IsIndepSet E) (he : #E = 400)
    (hEC : E ≠ C) (hED : E ≠ D) :
    #(E ∩ (C ∩ D)) + 56 = 7 * (#(E ∩ (C \ D)) + #(E ∩ (D \ C))) ∧ #(E ∩ (C ∩ D)) ≤ 294 := by
  have hpl := plane_of_overlap hG hC hD hc hd h
  set P := C \ D with hP
  set L := D \ C with hL
  set Z := C ∩ D with hZ
  have hCPZ : P ∪ Z = C := sdiff_union_inter C D
  have hDLZ : L ∪ Z = D := by rw [hL, hZ, inter_comm]; exact sdiff_union_inter D C
  have hPZ : Disjoint P Z := disjoint_sdiff_inter C D
  have hLZ : Disjoint L Z := by rw [hL, hZ, inter_comm]; exact disjoint_sdiff_inter D C
  have hU : P ∪ L ∪ Z = C ∪ D := by rw [← hCPZ, ← hDLZ]; ext x; simp only [mem_union]; tauto
  -- the sizes of the parts of `E`
  have c1 : #(E ∩ C) = #(E ∩ P) + #(E ∩ Z) := by
    rw [← hCPZ, inter_union_distrib_left, card_union_of_disjoint
      (hPZ.mono inter_subset_right inter_subset_right)]
  have c2 : #(E ∩ D) = #(E ∩ L) + #(E ∩ Z) := by
    rw [← hDLZ, inter_union_distrib_left, card_union_of_disjoint
      (hLZ.mono inter_subset_right inter_subset_right)]
  have c3 : #(E ∩ (C ∪ D)) = #(E ∩ P) + #(E ∩ L) + #(E ∩ Z) := by
    rw [← hU, inter_union_distrib_left, card_union_of_disjoint, inter_union_distrib_left,
      card_union_of_disjoint (hpl.disj.mono inter_subset_right inter_subset_right)]
    exact (disjoint_union_left.2 ⟨hPZ, hLZ⟩).mono inter_subset_right inter_subset_right
  have b1 := overlap_343 hG hE hC he hc hEC
  have b2 := overlap_343 hG hE hD he hd hED
  -- count the edges between `E` and `Z`
  have hform : (#(E ∩ Z) : ℤ) + 56 = 7 * (#(E ∩ P) + #(E ∩ L)) := by
    have e1 : ∑ x ∈ E, dg G Z x = 7 * #(E \ (C ∪ D)) := by
      rw [← sum_sdiff (sdiff_subset : E \ (C ∪ D) ⊆ E), sdiff_sdiff_right_self,
        sum_eq_zero (s := E ∩ (C ∪ D)) fun x hx => ?_, zero_add]
      · rw [sum_congr rfl fun x hx => (overlap_eq_iff hG 7 8 (by norm_num) (by norm_num) hC hD
          (by rw [hc]; norm_num) (by rw [hd]; norm_num) (by norm_num) (by norm_num) ⟨x⟩).1
          (by rw [h]; norm_num) x (mem_sdiff.1 hx).2, sum_const, nsmul_eq_mul]
        ring
      · rcases mem_union.1 (mem_inter.1 hx).2 with hx | hx
        · exact dg_indep hC inter_subset_left hx
        · exact dg_indep hD inter_subset_right hx
    have e2 : ∑ z ∈ Z, dg G E z = 8 * #(Z \ E) := by
      rw [← sum_sdiff (sdiff_subset : Z \ E ⊆ Z), sdiff_sdiff_right_self,
        sum_eq_zero (s := Z ∩ E) fun x hx => dg_indep hE subset_rfl (mem_inter.1 hx).2, zero_add,
        sum_congr rfl fun x hx => outside hG 7 8 (by norm_num) (by norm_num) (by norm_num) hE
          (by rw [he]; norm_num) (mem_sdiff.1 hx).2, sum_const, nsmul_eq_mul]
      ring
    have e3 := card_sdiff_add_card_inter E (C ∪ D)
    have e4 := card_sdiff_add_card_inter Z E
    rw [inter_comm Z E] at e4
    rw [sum_dg_comm, e2] at e1
    rw [c3] at e3
    omega
  -- the lines missing the points of `E`
  have hineq : 64 * (#(E ∩ P) : ℤ) ≤ (57 - #(E ∩ L)) * (#(E ∩ P) + 7) := by
    set A := E ∩ P with hA
    have hA8 : ∀ p ∈ A, dg G L p = 8 := fun p hp => hpl.lines p (mem_inter.1 hp).2
    have s0 : ∀ z ∈ L ∩ E, dg G A z = 0 := fun z hz =>
      dg_indep hE inter_subset_left (mem_inter.1 hz).2
    have s1 : ∑ z ∈ L \ E, dg G A z = 8 * #A := by
      have := sum_dg_comm (G := G) L A
      rw [sum_congr rfl hA8, sum_const, nsmul_eq_mul,
        ← sum_sdiff (sdiff_subset : L \ E ⊆ L), sdiff_sdiff_right_self,
        sum_eq_zero s0, zero_add] at this
      rw [this]; ring
    have s2 : ∑ z ∈ L \ E, dg G A z * dg G A z ≤ #A * (#A + 7) :=
      (sum_le_sum_of_subset_of_nonneg sdiff_subset fun z _ _ => mul_self_nonneg _).trans
        (sum_sq_le hG L A hA8)
    have s3 := sq_sum_le_card_mul_sum_sq (s := L \ E) (f := fun z => dg G A z)
    simp only [pow_two] at s3
    rw [s1] at s3
    have s4 : (#(L \ E) : ℤ) = 57 - #(E ∩ L) := by
      have := card_sdiff_add_card_inter L E
      rw [inter_comm L E, hpl.cardL] at this
      omega
    have s5 : (0 : ℤ) ≤ #(L \ E) := Int.natCast_nonneg _
    rw [s4] at s3 s5
    have hA0 : (0 : ℤ) ≤ #A := Int.natCast_nonneg _
    rcases hA0.eq_or_lt with h0 | h0
    · rw [← h0]; nlinarith
    · have := mul_le_mul_of_nonneg_left s2 s5
      refine le_of_mul_le_mul_left ?_ h0
      nlinarith
  refine ⟨by exact_mod_cast hform, ?_⟩
  by_contra hlt
  set a := #(E ∩ P)
  set b := #(E ∩ L)
  set c := #(E ∩ Z)
  have h3 : 51 ≤ a + b := by omega
  have h4 : a + b ≤ 53 := by omega
  have ha : a ≤ 42 := by omega
  have ha' : 9 ≤ a := by omega
  obtain h | h | h : b = 51 - a ∨ b = 52 - a ∨ b = 53 - a := by omega
  all_goals
    rw [h, Nat.cast_sub (by omega)] at hineq
    push_cast at hineq
    have ha1 : (a : ℤ) ≤ 42 := by exact_mod_cast ha
    have ha2 : (9 : ℤ) ≤ a := by exact_mod_cast ha'
    nlinarith
end two

/-- **Converse**: a plane of order 7 in `G` gives two independent sets of 400 vertices that share
343. -/
theorem overlap_of_plane {P L : Finset V} (h : IsPlane G P L) :
    ∃ C D : Finset V, G.IsIndepSet C ∧ G.IsIndepSet D ∧ #C = 400 ∧ #D = 400 ∧
      #(C ∩ D) = 343 ∧ C \ D = P ∧ D \ C = L := by
  have hP := h.indep hG
  have hL := h.symm.indep hG
  have cP : (#P : ℤ) = 57 := by rw [h.cardP]; norm_num
  have cL : (#L : ℤ) = 57 := by rw [h.cardL]; norm_num
  have split : ∀ f : V → ℤ, ∑ x, f x = ∑ x ∈ P, f x + ∑ x ∈ L, f x + ∑ x ∈ (P ∪ L)ᶜ, f x :=
    fun f => by rw [← sum_add_sum_compl (P ∪ L), sum_union h.disj]
  -- a vertex outside the plane has at most one neighbour among the points, same for lines
  have q : ∀ {P L : Finset V}, IsPlane G P L → ∑ x ∈ (P ∪ L)ᶜ, dg G P x = 2793 ∧
      ∑ x ∈ (P ∪ L)ᶜ, dg G P x * dg G P x = 2793 := by
    intro P L h
    have hP := h.indep hG
    have cP : (#P : ℤ) = 57 := by rw [h.cardP]; norm_num
    have cL : (#L : ℤ) = 57 := by rw [h.cardL]; norm_num
    have split : ∀ f : V → ℤ, ∑ x, f x =
        ∑ x ∈ P, f x + ∑ x ∈ L, f x + ∑ x ∈ (P ∪ L)ᶜ, f x :=
      fun f => by rw [← sum_add_sum_compl (P ∪ L), sum_union h.disj]
    have h1 := sum_dg hG P
    have h2 := sum_dg_sq hG hP
    rw [split, sum_eq_zero fun x hx => dg_indep hP subset_rfl hx, sum_congr rfl h.points,
      sum_const, nsmul_eq_mul, cL, cP] at h1
    rw [split, sum_eq_zero fun x hx => by rw [dg_indep hP subset_rfl hx, zero_mul],
      sum_congr rfl fun x hx => by rw [h.points x hx],
      sum_const, nsmul_eq_mul, cL, cP] at h2
    push_cast at h1 h2
    constructor <;> linarith
  obtain ⟨p1, p2⟩ := q h
  obtain ⟨l1, l2⟩ := q h.symm
  rw [union_comm L P] at l1 l2
  -- and it has one of each or none of each
  have m1 : ∑ x ∈ (P ∪ L)ᶜ, dg G L x * dg G P x = 2793 := by
    have h1 := sum_nbr (G := G) P (fun x => dg G L x)
    rw [sum_congr (s₁ := P) rfl fun z hz => by rw [sum_nbr_card hG, h.lines z hz,
      ite_eq_right (disjoint_left.1 h.disj hz)], split,
      sum_eq_zero (s := P) fun x hx => by rw [dg_indep hP subset_rfl hx, mul_zero],
      sum_eq_zero (s := L) fun x hx => by rw [dg_indep hL subset_rfl hx, zero_mul],
      sum_const, nsmul_eq_mul, cP, cL] at h1
    push_cast at h1
    linarith
  have a1 : ∀ x ∈ (P ∪ L)ᶜ, dg G L x = dg G P x := by
    have hs : ∑ x ∈ (P ∪ L)ᶜ, (dg G L x - dg G P x) ^ 2 = 0 := by
      have : ∑ x ∈ (P ∪ L)ᶜ, (dg G L x - dg G P x) ^ 2 =
          ∑ x ∈ (P ∪ L)ᶜ, dg G L x * dg G L x + ∑ x ∈ (P ∪ L)ᶜ, dg G P x * dg G P x
            - 2 * ∑ x ∈ (P ∪ L)ᶜ, dg G L x * dg G P x := by
        rw [mul_sum, ← sum_add_distrib, ← sum_sub_distrib]
        exact sum_congr rfl fun x _ => by ring
      rw [this, l2, p2, m1]; norm_num
    intro x hx
    have := (sum_eq_zero_iff_of_nonneg fun y _ => sq_nonneg _).1 hs x hx
    linarith [pow_eq_zero_iff (two_ne_zero) |>.1 this]
  have a2 : ∀ x ∈ (P ∪ L)ᶜ, dg G P x = 0 ∨ dg G P x = 1 := by
    have hs : ∑ x ∈ (P ∪ L)ᶜ, (dg G P x * dg G P x - dg G P x) = 0 := by
      rw [sum_sub_distrib, p1, p2]; norm_num
    intro x hx
    have := (sum_eq_zero_iff_of_nonneg fun y _ => by
      rcases (dg_nonneg (G := G) P y).eq_or_lt with h | h
      · rw [← h]; norm_num
      · nlinarith).1 hs x hx
    have h3 : dg G P x * (dg G P x - 1) = 0 := by linarith
    rcases mul_eq_zero.1 h3 with h | h
    · exact Or.inl h
    · exact Or.inr (by linarith)
  -- the 343 vertices with no neighbour in the plane
  set Z := ((P ∪ L)ᶜ).filter (fun x => dg G P x = 0) with hZ
  have hZ' : ∀ {x}, x ∈ Z ↔ (x ∉ P ∧ x ∉ L) ∧ dg G P x = 0 := fun {x} => by
    simp [hZ]
  have cZ : #Z = 343 := by
    have h1 : ∑ x ∈ (P ∪ L)ᶜ, (1 - dg G P x) = #Z := by
      rw [hZ, ← sum_boole]
      exact sum_congr rfl fun x hx => by rcases a2 x hx with h | h <;> simp [h]
    have h2 : #((P ∪ L)ᶜ) = 3136 := by
      rw [card_compl, hG.card, card_union_of_disjoint h.disj, h.cardP, h.cardL]
    rw [sum_sub_distrib, sum_const, h2, p1] at h1
    norm_num at h1
    exact_mod_cast h1.symm
  have dZ : ∀ z ∈ Z, dg G P z = 0 ∧ dg G L z = 0 := fun z hz => by
    have h1 := hZ'.1 hz
    have h2 : z ∈ (P ∪ L)ᶜ := by simp [h1.1]
    exact ⟨h1.2, by rw [a1 z h2, h1.2]⟩
  have iZ : G.IsIndepSet Z := by
    intro z hz y hy hzy ha
    have hz' := hZ'.1 (mem_coe.1 hz)
    have h1 := sum_nbr_card hG P z
    rw [ite_eq_right hz'.1.1, hz'.2, cP] at h1
    have h2 : ∑ y ∈ G.neighborFinset z, dg G P y = ∑ y ∈ G.neighborFinset z, 1 := by
      rw [h1, sum_const, G.card_neighborFinset_eq_degree, hG.regular.degree_eq]; norm_num
    have h3 : ∀ y ∈ G.neighborFinset z, dg G P y ≤ 1 := fun y hy => by
      have hzy : G.Adj z y := by simpa using hy
      by_cases hyP : y ∈ P
      · rw [dg_indep hP subset_rfl hyP]; norm_num
      · by_cases hyL : y ∈ L
        · exact absurd hzy (dg_eq_zero.1 (dZ z (mem_coe.1 hz)).2 y hyL)
        · rcases a2 y (by simp [hyP, hyL]) with h | h <;> rw [h] <;> norm_num
    have h4 := (sum_eq_sum_iff_of_le h3).1 h2 y (by simpa using ha)
    rw [(dZ y (mem_coe.1 hy)).1] at h4
    norm_num at h4
  have join : ∀ {S : Finset V}, G.IsIndepSet S → (∀ z ∈ Z, dg G S z = 0) →
      G.IsIndepSet (S ∪ Z : Finset V) := by
    intro S hS h0 x hx y hy hxy ha
    rcases mem_union.1 (mem_coe.1 hx) with hx | hx <;>
      rcases mem_union.1 (mem_coe.1 hy) with hy | hy
    · exact hS (mem_coe.2 hx) (mem_coe.2 hy) hxy ha
    · exact dg_eq_zero.1 (h0 y hy) x hx ha.symm
    · exact dg_eq_zero.1 (h0 x hx) y hy ha
    · exact iZ (mem_coe.2 hx) (mem_coe.2 hy) hxy ha
  have dPZ : Disjoint P Z := disjoint_left.2 fun x hx hz => (hZ'.1 hz).1.1 hx
  have dLZ : Disjoint L Z := disjoint_left.2 fun x hx hz => (hZ'.1 hz).1.2 hx
  have dPL := h.disj
  rw [disjoint_left] at dPZ dLZ dPL
  refine ⟨P ∪ Z, L ∪ Z, join hP fun z hz => (dZ z hz).1, join hL fun z hz => (dZ z hz).2,
    ?_, ?_, ?_, ?_, ?_⟩
  · rw [card_union_of_disjoint (disjoint_left.2 dPZ), h.cardP, cZ]
  · rw [card_union_of_disjoint (disjoint_left.2 dLZ), h.cardL, cZ]
  · rw [← cZ]; congr 1; ext x
    simp only [mem_inter, mem_union]
    have := @dPL x; tauto
  · ext x; simp only [mem_sdiff, mem_union]
    have := @dPL x; have := @dPZ x; tauto
  · ext x; simp only [mem_sdiff, mem_union]
    have := @dPL x; have := @dLZ x; tauto

/-- **343 is reached exactly when `G` contains a projective plane of order 7.** -/
theorem overlap_iff_plane :
    (∃ C D : Finset V, G.IsIndepSet C ∧ G.IsIndepSet D ∧ #C = 400 ∧ #D = 400 ∧ #(C ∩ D) = 343) ↔
      ∃ P L : Finset V, IsPlane G P L :=
  ⟨fun ⟨C, D, hC, hD, hc, hd, h⟩ => ⟨C \ D, D \ C, plane_of_overlap hG hC hD hc hd h⟩,
    fun ⟨_, _, h⟩ => by
      obtain ⟨C, D, hC, hD, hc, hd, hi, -⟩ := overlap_of_plane hG h
      exact ⟨C, D, hC, hD, hc, hd, hi⟩⟩

end CocliqueOverlap

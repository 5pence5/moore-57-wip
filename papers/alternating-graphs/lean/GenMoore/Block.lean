import GenMoore.Solvable993
import Mathlib.GroupTheory.GroupAction.Blocks

/-! # The vertices with the same stabiliser form a smaller solution

`N` is a normal subgroup of a vertex-transitive group. The vertices fixed by the stabiliser of `x₀` in `N`
form a block, and the two graphs induced on it are again a pair of the same kind. -/

set_option autoImplicit false

namespace GenMoore

open Matrix Finset

variable {V : Type*} [Fintype V] [DecidableEq V] {k : ℤ} {A B : Matrix V V ℤ}
  {G : Type*} [Group G] [Finite G] [MulAction G V]

/-- `y` is fixed by every element of `N` that fixes `x₀`. -/
def Fixed (N : Subgroup G) (x₀ y : V) : Prop := ∀ g ∈ N, g • x₀ = x₀ → g • y = y

variable {N : Subgroup G} {x₀ : V}

theorem fixed_self : Fixed N x₀ x₀ := fun _ _ h => h

omit [Fintype V] [DecidableEq V] in
theorem fixed_back [MulAction.IsPretransitive G V] [hN : N.Normal] {y : V} (hy : Fixed N x₀ y) {g : G}
    (hg : g ∈ N) (h : g • y = y) : g • x₀ = x₀ := by
  obtain ⟨a, rfl⟩ := MulAction.exists_smul_eq G x₀ y
  have h1 : N ⊓ MulAction.stabilizer G (a • x₀) =
      (N ⊓ MulAction.stabilizer G x₀).map (MulAut.conj a).toMonoidHom := by
    ext u
    constructor
    · rintro ⟨h2, h3⟩
      refine ⟨a⁻¹ * u * a, ⟨?_, ?_⟩, ?_⟩
      · simpa using hN.conj_mem u h2 a⁻¹
      · have h4 : u • a • x₀ = a • x₀ := h3
        change (a⁻¹ * u * a) • x₀ = x₀
        rw [mul_smul, mul_smul, h4, inv_smul_smul]
      · simp [MulAut.conj_apply, mul_assoc]
    · rintro ⟨v, ⟨h2, h3⟩, rfl⟩
      refine ⟨hN.conj_mem v h2 a, ?_⟩
      have h4 : v • x₀ = x₀ := h3
      change (a * v * a⁻¹) • a • x₀ = a • x₀
      rw [mul_smul, mul_smul, inv_smul_smul, h4]
  have h2 : N ⊓ MulAction.stabilizer G x₀ = N ⊓ MulAction.stabilizer G (a • x₀) := by
    refine Subgroup.eq_of_le_of_card_ge (fun u hu => ⟨hu.1, hy u hu.1 hu.2⟩) ?_
    rw [h1, Subgroup.card_map_of_injective (MulAut.conj a).injective]
  have h3 : g ∈ N ⊓ MulAction.stabilizer G x₀ := h2 ▸ ⟨hg, h⟩
  exact h3.2

omit [Fintype V] [DecidableEq V] in
theorem fixed_smul [MulAction.IsPretransitive G V] [hN : N.Normal] {a : G} (ha : Fixed N x₀ (a • x₀)) (z : V) :
    Fixed N x₀ (a • z) ↔ Fixed N x₀ z := by
  constructor
  · intro h g hg h1
    have h2 : (a * g * a⁻¹) • a • x₀ = a • x₀ := by rw [mul_smul, mul_smul, inv_smul_smul, h1]
    have h3 := h _ (hN.conj_mem g hg a) (fixed_back ha (hN.conj_mem g hg a) h2)
    rw [mul_smul, mul_smul, inv_smul_smul] at h3
    exact smul_left_cancel a h3
  · intro h g hg h1
    have h2 : (a⁻¹ * g * a) • x₀ = x₀ := by rw [mul_smul, mul_smul, ha g hg h1, inv_smul_smul]
    have h3 := h _ (by simpa using hN.conj_mem g hg a⁻¹) h2
    rw [mul_smul, mul_smul, inv_smul_eq_iff] at h3
    exact h3

omit [Fintype V] [DecidableEq V] in
theorem fixed_move [MulAction.IsPretransitive G V] [hN : N.Normal] {a : G} {y : V} (hy : Fixed N x₀ y)
    (ha : Fixed N x₀ (a • y)) (z : V) : Fixed N x₀ (a • z) ↔ Fixed N x₀ z := by
  obtain ⟨b, rfl⟩ := MulAction.exists_smul_eq G x₀ y
  rw [← mul_smul] at ha
  have h1 := fixed_smul ha (b⁻¹ • z)
  have h2 := fixed_smul hy (b⁻¹ • z)
  rw [smul_inv_smul] at h2
  rw [mul_smul, smul_inv_smul] at h1
  exact h1.trans h2.symm

omit [Fintype V] [DecidableEq V] in
theorem fixed_isBlock [MulAction.IsPretransitive G V] [hN : N.Normal] :
    MulAction.IsBlock G {y : V | Fixed N x₀ y} := by
  rw [MulAction.isBlock_iff_smul_eq_of_nonempty]
  rintro a ⟨_, ⟨y, hy, rfl⟩, hz⟩
  ext w
  rw [Set.mem_smul_set_iff_inv_smul_mem]
  have h1 := fixed_move hy hz (a⁻¹ • w)
  rw [smul_inv_smul] at h1
  exact h1.symm

/-- The subgroup that preserves the block. -/
def blockStab (N : Subgroup G) (x₀ : V) : Subgroup G where
  carrier := {a | ∀ z, Fixed N x₀ (a • z) ↔ Fixed N x₀ z}
  one_mem' z := by rw [one_smul]
  mul_mem' {a b} ha hb z := by rw [mul_smul, ha, hb]
  inv_mem' {a} ha z := by rw [← ha, smul_inv_smul]

instance : MulAction (blockStab N x₀) {y : V // Fixed N x₀ y} where
  smul a z := ⟨(a : G) • (z : V), (a.2 z).2 z.2⟩
  one_smul z := Subtype.ext (one_smul G (z : V))
  mul_smul a b z := Subtype.ext (mul_smul (a : G) (b : G) (z : V))

instance [MulAction.IsPretransitive G V] [N.Normal] :
    MulAction.IsPretransitive (blockStab N x₀) {y : V // Fixed N x₀ y} where
  exists_smul_eq y z := by
    obtain ⟨a, ha⟩ := MulAction.exists_smul_eq G (y : V) (z : V)
    exact ⟨⟨a, fixed_move y.2 (ha ▸ z.2)⟩, Subtype.ext ha⟩

theorem B_smul (h : Pair k A B) (hG : ∀ (g : G) x y, A (g • x) (g • y) = A x y) (g : G) (x y : V) :
    B (g • x) (g • y) = B x y := by
  have h1 := h.sqA (g • x) (g • y)
  have h2 := h.sqA x y
  rw [← Equiv.sum_comp (MulAction.toPerm g)] at h1
  simp only [MulAction.toPerm_apply, hG, smul_left_cancel_iff] at h1
  linarith

variable [DecidablePred (Fixed N x₀)]

/-- Row sums on the block are constant. -/
theorem row_const [MulAction.IsPretransitive G V] [N.Normal] {M : Matrix V V ℤ}
    (hG : ∀ (g : G) x y, M (g • x) (g • y) = M x y) (y : {y : V // Fixed N x₀ y}) :
    ∑ z : {y : V // Fixed N x₀ y}, M y z = ∑ z : {y : V // Fixed N x₀ y}, M x₀ z := by
  obtain ⟨a, rfl⟩ := MulAction.exists_smul_eq (blockStab N x₀) (⟨x₀, fixed_self⟩ : {y : V // Fixed N x₀ y}) y
  rw [← Equiv.sum_comp (MulAction.toPerm a)]
  exact sum_congr rfl fun z _ => hG a x₀ z

/-- Common neighbours of two vertices of the block are in the block. -/
theorem sq_block (h : Pair k A B) (hG : ∀ (g : G) x y, A (g • x) (g • y) = A x y)
    (y z : {y : V // Fixed N x₀ y}) (hyz : y ≠ z) :
    ∑ w : {y : V // Fixed N x₀ y}, A y w * A w z = 1 - B y z := by
  have hyz' : (y : V) ≠ z := fun h => hyz (Subtype.ext h)
  have h1 := h.sqA y z
  rw [ite_eq_right hyz', zero_add] at h1
  rw [← h1, ← Finset.sum_subtype (univ.filter (Fixed N x₀)) (fun w => by simp) (fun w => A y w * A w z)]
  refine sum_subset (subset_univ _) fun w _ hw => ?_
  rcases h.zoA y w with h2 | h2
  · rw [h2, zero_mul]
  rcases h.zoA w z with h3 | h3
  · rw [h3, mul_zero]
  refine absurd (mem_filter.2 ⟨mem_univ w, fun g hg hgx => ?_⟩) hw
  have h4 : A y (g • w) = 1 := by have := hG g y w; rwa [y.2 g hg hgx, h2] at this
  have h5 : A (g • w) z = 1 := by have := hG g w z; rwa [z.2 g hg hgx, h3] at this
  exact common_unique h hyz' h4 h5 h2 h3

theorem sq_block' (h : Pair k A B) (hG : ∀ (g : G) x y, A (g • x) (g • y) = A x y)
    [MulAction.IsPretransitive G V] [N.Normal] (y z : {y : V // Fixed N x₀ y}) :
    ∑ w : {y : V // Fixed N x₀ y}, A y w * A w z =
      (if y = z then ∑ w : {y : V // Fixed N x₀ y}, A x₀ w - 1 else 0) + 1 - B y z := by
  split_ifs with hyz
  · subst hyz
    rw [h.diagB, ← row_const hG y, sub_zero, sub_add_cancel]
    refine sum_congr rfl fun w _ => ?_
    rw [h.symA w y]
    rcases h.zoA y w with h2 | h2 <;> rw [h2] <;> rfl
  · rw [sq_block h hG y z hyz, zero_add]

theorem count_block (h : Pair k A B) (hG : ∀ (g : G) x y, A (g • x) (g • y) = A x y)
    [MulAction.IsPretransitive G V] [N.Normal] {d e : ℤ}
    (hd : ∑ w : {y : V // Fixed N x₀ y}, A x₀ w = d) (he : ∑ w : {y : V // Fixed N x₀ y}, B x₀ w = e) :
    d * d = d - 1 + Fintype.card {y : V // Fixed N x₀ y} - e := by
  have h1 : ∑ z : {y : V // Fixed N x₀ y}, ∑ w : {y : V // Fixed N x₀ y}, A x₀ w * A w z = d * d := by
    rw [sum_comm]
    have : ∀ w : {y : V // Fixed N x₀ y}, ∑ z : {y : V // Fixed N x₀ y}, A x₀ w * A w z = A x₀ w * d :=
      fun w => by rw [← mul_sum, row_const hG w, hd]
    rw [sum_congr rfl fun w _ => this w, ← sum_mul, hd]
  rw [← h1, sum_congr rfl fun z _ => sq_block' h hG ⟨x₀, fixed_self⟩ z, sum_sub_distrib, he, hd,
    sum_add_distrib, sum_ite_eq, ite_eq_left (mem_univ _), sum_const, card_univ, nsmul_eq_mul, mul_one]

/-- **The fixed vertices of a stabiliser form a smaller solution.** Let `N` be a normal subgroup of a
vertex-transitive group. The two graphs induced on the vertices fixed by the stabiliser of `x₀` in `N` are
again a pair of the same kind, of some degree `d`, unless there are exactly 3 such vertices. Their number
divides the number of vertices, and a group still acts transitively on them. -/
theorem fixed_pair (h : Pair k A B) (hG : ∀ (g : G) x y, A (g • x) (g • y) = A x y)
    [MulAction.IsPretransitive G V] [N.Normal] :
    (∃ d : ℕ, Pair (d : ℤ) (fun y z : {y : V // Fixed N x₀ y} => A y z) (fun y z => B y z)) ∨
      Fintype.card {y : V // Fixed N x₀ y} = 3 := by
  obtain ⟨d, hd⟩ : ∃ d, ∑ w : {y : V // Fixed N x₀ y}, A x₀ w = d := ⟨_, rfl⟩
  obtain ⟨e, he⟩ : ∃ e, ∑ w : {y : V // Fixed N x₀ y}, B x₀ w = e := ⟨_, rfl⟩
  have hB := B_smul h hG
  have h1 := count_block h hG hd he
  have h2 := count_block h.swap hB he hd
  have hd0 : 0 ≤ d := by
    rw [← hd]; exact sum_nonneg fun w _ => by rcases h.zoA x₀ w with h3 | h3 <;> rw [h3]; norm_num
  have he0 : 0 ≤ e := by
    rw [← he]; exact sum_nonneg fun w _ => by rcases h.zoB x₀ w with h3 | h3 <;> rw [h3]; norm_num
  have h3 : (d - e) * (d + e - 2) = 0 := by linarith
  have h4 : d = e ∨ (Fintype.card {y : V // Fixed N x₀ y} : ℤ) = 3 := by
    rcases mul_eq_zero.1 h3 with h5 | h5
    · exact Or.inl (sub_eq_zero.1 h5)
    · have h6 : e = 2 - d := by linarith
      have h7 : d ≤ 2 := by linarith
      interval_cases d
      · right; rw [h6] at h1; linarith
      · left; rw [h6]; norm_num
      · right; rw [h6] at h1; linarith
  rcases h4 with h4 | h4
  swap
  · right; exact_mod_cast h4
  left
  subst h4
  refine ⟨d.toNat, ?_⟩
  rw [Int.toNat_of_nonneg hd0]
  refine ⟨⟨by linarith, fun x y => h.zoA x y, fun x y => h.zoB x y, fun x y => h.symA x y,
    fun x y => h.symB x y, fun x => by rw [row_const hG x, hd], fun x => by rw [row_const hB x, he],
    fun x => h.diagA x, fun x => h.diagB x, fun x y => ?_⟩, fun x y => ?_⟩
  · rw [sq_block' h hG x y, hd]
  · rw [sq_block' h.swap hB x y, he]

/-- **Degree 993: a stabiliser in a normal subgroup fixes few vertices.** Either it is trivial, or the
number of vertices that it fixes divides 50. -/
theorem fixed_dvd [FaithfulSMul G V] (h : Pair 993 A B) (hG : ∀ (g : G) x y, A (g • x) (g • y) = A x y)
    [MulAction.IsPretransitive G V] [N.Normal] :
    Fintype.card {y : V // Fixed N x₀ y} ∣ 50 ∨ ∀ g ∈ N, g • x₀ = x₀ → g = 1 := by
  have hn : Fintype.card V = 986050 := by have := h.card; norm_num at this; exact_mod_cast this
  have hdvd : Fintype.card {y : V // Fixed N x₀ y} ∣ 986050 := by
    have h1 := (fixed_isBlock (N := N) (x₀ := x₀)).ncard_dvd_card ⟨x₀, fixed_self⟩
    rw [Nat.card_eq_fintype_card, hn, ← Nat.card_coe_set_eq] at h1
    rwa [← Nat.card_eq_fintype_card]
  rcases fixed_pair (N := N) (x₀ := x₀) h hG with ⟨d, hd⟩ | h3
  swap
  · rw [h3] at hdvd; norm_num at hdvd
  have hc : Fintype.card {y : V // Fixed N x₀ y} = d ^ 2 + 1 := by exact_mod_cast hd.card
  have key : d = 0 ∨ d = 1 ∨ d = 2 ∨ d = 3 ∨ d = 7 ∨ d = 57 ∨ d = 993 := by
    rcases lt_or_ge d 2 with h2 | h2
    · omega
    · have h4 := transitive (G := blockStab N x₀) hd (by exact_mod_cast h2) fun g x y => hG g x y
      omega
  rcases key with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · left; rw [hc]; norm_num
  · left; rw [hc]; norm_num
  · left; rw [hc]; norm_num
  · left; rw [hc]; norm_num
  · left; rw [hc]; norm_num
  · rw [hc] at hdvd; norm_num at hdvd
  · right
    intro g hg hgx
    refine FaithfulSMul.eq_of_smul_eq_smul (α := V) fun y => ?_
    have h5 : Fixed N x₀ y := by
      by_contra hy
      have := Fintype.card_subtype_lt hy
      omega
    rw [h5 g hg hgx, one_smul]

end GenMoore


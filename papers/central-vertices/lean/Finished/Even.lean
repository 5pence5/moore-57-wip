import Finished.Tight

/-!
# The row count of `M²`, and failures that are spread evenly

For unfinished `x`, the entries of row `x` of `M²` at the vertices joined to `x` through a finished
vertex add up to `-(k - d x) |row x|²`, and the whole row adds up to zero. Bounding the remaining
entries gives the inequality `total`. At degree 57 it excludes graphs with fewer than 226
unfinished vertices in which all unfinished vertices have the same number of unfinished neighbours.
-/

namespace Finished

open Finset SimpleGraph Classical

set_option linter.unusedSectionVars false

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} {k : ℕ}

/-- inner product of two rows -/
noncomputable def M2 (G : SimpleGraph V) (k : ℕ) (x w : V) : ℤ := ∑ y, M G k x y * M G k w y

/-- finished neighbours -/
noncomputable def FinN (G : SimpleGraph V) (x : V) : Finset V := univ.filter fun g => G.Adj g x ∧ Fin G g

theorem mem_FinN {x g : V} : g ∈ FinN G x ↔ G.Adj g x ∧ Fin G g := by simp [FinN]

/-- unfinished vertices joined to `x` through a finished one -/
noncomputable def J (G : SimpleGraph V) (x : V) : Finset V := (FinN G x).biUnion fun g => T G x g

/-- unfinished vertices at which row `x` is zero, not joined to `x` through a finished one -/
noncomputable def Z (G : SimpleGraph V) (k : ℕ) (x : V) : Finset V :=
  (B G).filter fun w => w ≠ x ∧ M G k x w = 0 ∧ w ∉ J G x

theorem mem_J {x w : V} : w ∈ J G x ↔ w ∈ B G ∧ w ≠ x ∧ ∃ g, Fin G g ∧ G.Adj g x ∧ G.Adj g w := by
  simp only [J, mem_biUnion, mem_FinN, mem_T]
  constructor
  · rintro ⟨g, ⟨h1, h2⟩, h3, h4, h5⟩; exact ⟨h3, h5, g, h2, h1, h4⟩
  · rintro ⟨h3, h5, g, h2, h1, h4⟩; exact ⟨g, ⟨h1, h2⟩, h3, h4, h5⟩

theorem M2_symm (x w : V) : M2 G k x w = M2 G k w x := sum_congr rfl fun _ _ => mul_comm _ _

theorem M2_self_nonneg (x : V) : 0 ≤ M2 G k x x := sum_nonneg fun _ _ => mul_self_nonneg _

theorem M2_out (hr : G.IsRegularOfDegree k) (hn : Fintype.card V = k ^ 2 + 1) {x w : V}
    (hw : w ∉ B G) : M2 G k x w = 0 := sum_eq_zero fun y _ => by
  have : M G k w y = 0 := by by_contra h; exact hw (zero_of hr hn h).1
  rw [this, mul_zero]

theorem M2_sum (hr : G.IsRegularOfDegree k) (hn : Fintype.card V = k ^ 2 + 1) (x : V) :
    ∑ w ∈ B G, M2 G k x w = 0 := by
  rw [sum_subset (subset_univ (B G)) fun w _ hw => M2_out hr hn hw]
  unfold M2
  rw [sum_comm]
  refine sum_eq_zero fun y _ => ?_
  rw [← mul_sum, sum_congr rfl fun w _ => M_symm G w y, row hr hn, mul_zero]

theorem J_sum (hr : G.IsRegularOfDegree k) (hn : Fintype.card V = k ^ 2 + 1) {x : V}
    (hx : x ∈ B G) : ∑ w ∈ J G x, M2 G k x w = - ((k - d G x) * M2 G k x x) := by
  unfold J
  rw [sum_biUnion]
  · have : ∀ g ∈ FinN G x, ∑ w ∈ T G x g, M2 G k x w = - M2 G k x x := by
      intro g hg
      have hg := mem_FinN.1 hg
      unfold M2
      rw [sum_comm, ← sum_neg_distrib]
      refine sum_congr rfl fun y _ => ?_
      rw [← mul_sum, T_sum hr hn hx hg.2 hg.1]; ring
    rw [sum_congr rfl this, sum_const, nsmul_eq_mul]
    have := fin_nbrs hr x
    unfold FinN; rw [this]; ring
  · intro g hg h hh hne
    have hg := mem_FinN.1 hg; have hh := mem_FinN.1 hh
    rw [Function.onFun, Finset.disjoint_left]
    exact fun w h1 h2 => hne (T_disj hr hn hg.2 hg.1 hh.1 h1 h2)

/-- **The row count.** -/
theorem row_count (hr : G.IsRegularOfDegree k) (hn : Fintype.card V = k ^ 2 + 1) {x : V}
    (hx : x ∈ B G) : ∑ w ∈ Pos G k x, M2 G k x w + ∑ w ∈ Neg G k x, M2 G k x w
      + ∑ w ∈ Z G k x, M2 G k x w = (k - 1 - d G x) * M2 G k x x := by
  have hJ0 : ∀ w ∈ J G x, M G k x w = 0 := fun w hw => by
    obtain ⟨_, h2, g, h3, h4, h5⟩ := mem_J.1 hw
    exact good_mid hr hn h3 h4.symm h5 h2.symm
  have hU : B G = insert x (Pos G k x ∪ Neg G k x ∪ Z G k x ∪ J G x) := by
    ext w
    simp only [mem_insert, mem_union]
    constructor
    · intro hw
      by_cases h1 : w = x
      · exact Or.inl h1
      right
      rcases lt_trichotomy (M G k x w) 0 with h | h | h
      · exact Or.inl (Or.inl (Or.inr (by simpa [Neg] using h)))
      · by_cases h2 : w ∈ J G x
        · exact Or.inr h2
        · exact Or.inl (Or.inr (mem_filter.2 ⟨hw, h1, h, h2⟩))
      · exact Or.inl (Or.inl (Or.inl (by simpa [Pos] using h)))
    · rintro (h | ((h | h) | h) | h)
      · exact h ▸ hx
      · exact neg_pos_sub hr hn x (mem_union_right _ h)
      · exact neg_pos_sub hr hn x (mem_union_left _ h)
      · exact (mem_filter.1 h).1
      · exact (mem_J.1 h).1
  have h := M2_sum hr hn x
  rw [hU, sum_insert, sum_union, sum_union, sum_union (neg_pos_disj x).symm, J_sum hr hn hx] at h
  · linarith
  · rw [Finset.disjoint_left]; intro w h1 h2
    have h2 := (mem_filter.1 h2).2.2.1
    rcases mem_union.1 h1 with h | h
    · simp [Pos, h2] at h
    · simp [Neg, h2] at h
  · rw [Finset.disjoint_left]; intro w h1 h2
    have h3 := hJ0 w h2
    rcases mem_union.1 h1 with h | h
    · rcases mem_union.1 h with h | h
      · simp [Pos, h3] at h
      · simp [Neg, h3] at h
    · exact (mem_filter.1 h).2.2.2 h2
  · intro h
    have h0 := M_self hr (G := G) x
    rcases mem_union.1 h with h | h
    · rcases mem_union.1 h with h | h
      · rcases mem_union.1 h with h | h
        · simp [Pos, h0] at h
        · simp [Neg, h0] at h
      · exact (mem_filter.1 h).2.1 rfl
    · exact (mem_J.1 h).2.1 rfl

/-- walks of length one or two inside the unfinished vertices -/
theorem walks_le (hr : G.IsRegularOfDegree k) (hn : Fintype.card V = k ^ 2 + 1) {x : V}
    (hx : x ∈ B G) : ((Neg G k x).card : ℤ) + (Pos G k x).card + (Z G k x).card
      ≤ ∑ z ∈ B G, a G x z * d G z := by
  have hnn : ∀ y z, 0 ≤ a G x z * a G z y := fun y z => mul_nonneg (a_nonneg G x z) (a_nonneg G z y)
  have inB : ∀ y, x ≠ y → (∀ z, Fin G z → G.Adj x z → ¬ G.Adj z y) →
      M G k x y + 1 = (∑ z ∈ B G, a G x z * a G z y) + a G x y := by
    intro y hxy h
    have : ∑ z ∈ B G, a G x z * a G z y = ∑ z, a G x z * a G z y := by
      refine sum_subset (subset_univ _) fun z _ hz => ?_
      have hz : Fin G z := by simpa [B] using hz
      by_cases h1 : G.Adj x z
      · simp [a, h z hz h1]
      · simp [a, h1]
    rw [this]; unfold M; simp [hxy]
  have hP : ∀ y ∈ Pos G k x, x ≠ y ∧ M G k x y + 1 = (∑ z ∈ B G, a G x z * a G z y) + a G x y := by
    intro y hy
    have hy : 0 < M G k x y := by simpa [Pos] using hy
    have hxy : x ≠ y := by rintro rfl; rw [M_self hr] at hy; simp at hy
    refine ⟨hxy, inB y hxy fun z hz h1 h2 => ?_⟩
    have := good_mid hr hn hz h1 h2 hxy; lia
  have hZ : ∀ y ∈ Z G k x, x ≠ y ∧ (1 : ℤ) = (∑ z ∈ B G, a G x z * a G z y) + a G x y := by
    intro y hy
    have hy := (mem_filter.1 hy)
    refine ⟨hy.2.1.symm, ?_⟩
    rw [← inB y hy.2.1.symm fun z hz h1 h2 => hy.2.2.2 (mem_J.2 ⟨hy.1, hy.2.1, z, hz, h1.symm, h2⟩),
      hy.2.2.1]; rfl
  have hd : Disjoint (Pos G k x) (Z G k x) := by
    rw [Finset.disjoint_left]; intro w h1 h2
    have := (mem_filter.1 h2).2.2.1; simp [Pos, this] at h1
  have e1 : ((Neg G k x).card : ℤ) + (Pos G k x).card + (Z G k x).card
      = ∑ y ∈ Pos G k x ∪ Z G k x, ((∑ z ∈ B G, a G x z * a G z y) + a G x y) := by
    rw [sum_union hd, ← sum_congr rfl fun y hy => (hP y hy).2, ← sum_congr rfl fun y hy => (hZ y hy).2,
      sum_add_distrib, row_signs hr hn]; simp
  have hsub : Pos G k x ∪ Z G k x ⊆ (B G).erase x := by
    intro y hy
    rcases mem_union.1 hy with h | h
    · exact mem_erase.2 ⟨(hP y h).1.symm, neg_pos_sub hr hn x (mem_union_right _ h)⟩
    · exact mem_erase.2 ⟨(hZ y h).1.symm, (mem_filter.1 h).1⟩
  rw [e1]
  refine (sum_le_sum_of_subset_of_nonneg hsub fun y _ _ =>
    add_nonneg (sum_nonneg fun z _ => hnn y z) (a_nonneg G x y)).trans ?_
  have h1 := add_sum_erase (B G) (fun y => (∑ z ∈ B G, a G x z * a G z y) + a G x y) hx
  have h2 : ∑ y ∈ B G, ((∑ z ∈ B G, a G x z * a G z y) + a G x y)
      = (∑ z ∈ B G, a G x z * d G z) + d G x := by
    rw [sum_add_distrib, sum_comm]; congr 1
    exact sum_congr rfl fun z _ => by rw [← mul_sum]; rfl
  have h3 : ∑ z ∈ B G, a G x z * a G z x = d G x :=
    sum_congr rfl fun z _ => by rw [a_symm G z x, a_sq]
  simp only [h3, a_self, h2] at h1; linarith

/-- **Missed vertices of one vertex.** The entries of `M` among them add up to at least this. -/
theorem missed (hr : G.IsRegularOfDegree k) (hn : Fintype.card V = k ^ 2 + 1) {x : V}
    (hx : x ∈ B G) (t : ℕ) : - ∑ w ∈ Neg G k x, ∑ y ∈ Neg G k x, M G k w y
      ≤ ((Neg G k x).card : ℤ) * (Neg G k x).card - (Neg G k x).card
        - 2 * t * ∑ w ∈ Neg G k x, d G w + t * (t + 1) * ((B G).card - 1 - d G x) := by
  set q := Neg G k x with hq
  let h : V → ℤ := fun z => ∑ w ∈ q, a G z w
  have h0 : ∀ z, 0 ≤ h z := fun z => sum_nonneg fun w _ => a_nonneg G z w
  have qB : q ⊆ B G := fun w hw => neg_pos_sub hr hn x (mem_union_left _ hw)
  have e1 : ∑ w ∈ q, ∑ y ∈ q, M G k w y = ∑ z, h z * h z + ∑ w ∈ q, ∑ y ∈ q, a G w y
      - (q.card : ℤ) * q.card - (k - 1) * q.card := by
    have h1 : ∑ z, h z * h z = ∑ w ∈ q, ∑ y ∈ q, ∑ z, a G w z * a G z y := by
      simp only [h, sum_mul_sum]
      rw [sum_comm]
      refine sum_congr rfl fun w _ => ?_
      rw [sum_comm]
      exact sum_congr rfl fun y _ => sum_congr rfl fun z _ => by rw [a_symm G z w]
    have h2 : ∀ w ∈ q, ∑ y ∈ q, M G k w y = (∑ y ∈ q, ∑ z, a G w z * a G z y) + ∑ y ∈ q, a G w y
        - q.card - (k - 1) := by
      intro w hw
      unfold M
      rw [sum_sub_distrib, sum_sub_distrib, sum_add_distrib, sum_ite_eq]; simp [hw]
    rw [h1, sum_congr rfl h2]
    simp only [sum_add_distrib, sum_sub_distrib, sum_const, nsmul_eq_mul]; ring
  have e2 : 0 ≤ ∑ w ∈ q, ∑ y ∈ q, a G w y := sum_nonneg fun w _ => sum_nonneg fun y _ => a_nonneg G w y
  have e3 : ∑ z, h z = k * q.card := by
    simp only [h]; rw [sum_comm, sum_congr rfl fun w _ => deg' hr w]; simp [mul_comm]
  have e4 : ∑ z ∈ B G, h z = ∑ w ∈ q, d G w := by
    simp only [h]; rw [sum_comm]
    exact sum_congr rfl fun w _ => by unfold d; exact sum_congr rfl fun z _ => a_symm G z w
  have nx : ∀ w ∈ q, ¬ G.Adj x w ∧ ∀ z, G.Adj x z → ¬ G.Adj z w := by
    intro w hw
    have hw : M G k x w < 0 := by simpa [hq, Neg] using hw
    have hxw : x ≠ w := by rintro rfl; rw [M_self hr] at hw; simp at hw
    have hs := fun z (_ : z ∈ univ) => mul_nonneg (a_nonneg G x z) (a_nonneg G z w)
    unfold M at hw
    simp only [hxw, ite_false] at hw
    have h1 := sum_nonneg hs
    have h2 := a_nonneg G x w
    constructor
    · intro c; rw [a_adj G c] at hw; lia
    · intro z c1 c2
      have := single_le_sum hs (mem_univ z)
      rw [a_adj G c1, a_adj G c2] at this; lia
  -- squares at unfinished vertices
  have e5 : (2 * t + 1) * ∑ z ∈ B G, h z - t * (t + 1) * ((B G).card - 1 - d G x)
      ≤ ∑ z ∈ B G, h z * h z := by
    have c1 : ∀ z ∈ B G, (2 * (t : ℤ) + 1) * h z - t * (t + 1) * (1 - a G x z - if x = z then 1 else 0)
        ≤ h z * h z := by
      intro z _
      by_cases c : x = z
      · subst c
        have : h x = 0 := sum_eq_zero fun w hw => by simp [a, (nx w hw).1]
        rw [this, a_self]; simp
      · by_cases c2 : G.Adj x z
        · have : h z = 0 := sum_eq_zero fun w hw => by simp [a, (nx w hw).2 z c2]
          rw [this, a_adj G c2]; simp [c]
        · have : a G x z = 0 := by simp [a, c2]
          rw [this]; simp only [c, ite_false]
          rcases le_or_gt (h z) t with h1 | h1
          · nlinarith [mul_nonneg (sub_nonneg.2 h1) (by linarith : (0:ℤ) ≤ t + 1 - h z)]
          · have h2 : (t : ℤ) + 1 ≤ h z := h1
            nlinarith [mul_nonneg (sub_nonneg.2 h1.le) (sub_nonneg.2 h2)]
    have := sum_le_sum c1
    rw [sum_sub_distrib, ← mul_sum, ← mul_sum, sum_sub_distrib, sum_sub_distrib, sum_ite_eq] at this
    simp only [hx, ite_true, sum_const, nsmul_eq_mul, mul_one] at this
    unfold d; linarith
  have e6 := sum_filter_add_sum_filter_not univ (fun z => z ∈ B G) (fun z => h z * h z)
  have e7 := sum_filter_add_sum_filter_not univ (fun z => z ∈ B G) h
  have hf : univ.filter (fun z => z ∈ B G) = B G := by ext; simp
  rw [hf] at e6 e7
  have e8 : ∑ z ∈ univ.filter (fun z => ¬ z ∈ B G), h z ≤ ∑ z ∈ univ.filter (fun z => ¬ z ∈ B G), h z * h z := by
    refine sum_le_sum fun z _ => ?_
    rcases (h0 z).eq_or_lt with c | c
    · rw [← c]; simp
    · nlinarith
  rw [e1]; rw [e4] at e5 e7
  nlinarith

/-- bound for the two signs of one row, before adding over `x` -/
theorem signs_bound (hr : G.IsRegularOfDegree k) (hn : Fintype.card V = k ^ 2 + 1) (x : V) :
    ∑ w ∈ Pos G k x, M2 G k x w + ∑ w ∈ Neg G k x, M2 G k x w
      ≤ ∑ w ∈ Pos G k x, M G k x w * (Neg G k w).card - (Neg G k x).card
        - ∑ w ∈ Neg G k x, ∑ y ∈ Neg G k x, M G k w y := by
  let p : V → ℤ := fun y => if 0 < M G k x y then 1 else 0
  let q : V → ℤ := fun y => if M G k x y < 0 then 1 else 0
  let c : V → ℤ := fun y => M G k x y - p y + q y
  have hc : ∀ y, 0 ≤ c y := by
    intro y; simp only [c, p, q]
    by_cases hxy : x = y
    · subst hxy; rw [M_self hr]; simp
    · have := M_ge (G := G) (k := k) x y hxy
      split_ifs <;> lia
  have hM : ∀ y, M G k x y = p y - q y + c y := fun y => by simp only [c]; ring
  have sP : ∀ f : V → ℤ, ∑ w ∈ Pos G k x, f w = ∑ w, p w * f w := by
    intro f; unfold Pos; rw [sum_filter]; exact sum_congr rfl fun w _ => by simp only [p]; split_ifs <;> ring
  have sN : ∀ f : V → ℤ, ∑ w ∈ Neg G k x, f w = ∑ w, q w * f w := by
    intro f; unfold Neg; rw [sum_filter]; exact sum_congr rfl fun w _ => by simp only [q]; split_ifs <;> ring
  let Fm : (V → ℤ) → (V → ℤ) → ℤ := fun f g => ∑ w, ∑ y, f w * (M G k w y * g y)
  have Fsymm : ∀ f g, Fm f g = Fm g f := by
    intro f g; simp only [Fm]; rw [sum_comm]
    exact sum_congr rfl fun w _ => sum_congr rfl fun y _ => by rw [M_symm G y w]; ring
  have Fadd : ∀ f g h, Fm f (fun y => g y + h y) = Fm f g + Fm f h := by
    intro f g h; simp only [Fm]; rw [← sum_add_distrib]
    refine sum_congr rfl fun w _ => ?_
    rw [← sum_add_distrib]; exact sum_congr rfl fun y _ => by ring
  have Fneg : ∀ f g, Fm f (fun y => - g y) = - Fm f g := by
    intro f g; simp only [Fm]; rw [← sum_neg_distrib]
    refine sum_congr rfl fun w _ => ?_
    rw [← sum_neg_distrib]; exact sum_congr rfl fun y _ => by ring
  have toF : ∀ f : V → ℤ, ∑ w, f w * M2 G k x w = Fm f p - Fm f q + Fm f c := by
    intro f
    have : ∑ w, f w * M2 G k x w = Fm f (fun y => (p y + - q y) + c y) := by
      simp only [Fm, M2]
      refine sum_congr rfl fun w _ => ?_
      rw [mul_sum]; refine sum_congr rfl fun y _ => ?_
      rw [hM y]; ring
    rw [this, Fadd, Fadd, Fneg]; ring
  -- rows of `M` against nonnegative weights at most one
  have up : ∀ w : V, ∀ g : V → ℤ, (∀ y, 0 ≤ g y) → (∀ y, g y ≤ 1) →
      ∑ y, M G k w y * g y ≤ ∑ y ∈ Pos G k w, M G k w y * g y := by
    intro w g g0 _
    have h := sum_filter_add_sum_filter_not univ (fun y => 0 < M G k w y) (fun y => M G k w y * g y)
    have : ∑ y ∈ univ.filter (fun y => ¬ 0 < M G k w y), M G k w y * g y ≤ 0 :=
      sum_nonpos fun y hy => mul_nonpos_of_nonpos_of_nonneg (by simpa using hy) (g0 y)
    unfold Pos; linarith
  have b1 : Fm p p ≤ ∑ w, p w * ((Neg G k w).card - M G k x w) := by
    simp only [Fm]
    refine sum_le_sum fun w _ => ?_
    rw [← mul_sum]
    by_cases hw : 0 < M G k x w
    · have hp : p w = 1 := by simp [p, hw]
      rw [hp, one_mul, one_mul]
      refine (up w p (fun y => by simp only [p]; split_ifs <;> simp)
        fun y => by simp only [p]; split_ifs <;> simp).trans ?_
      have hx' : x ∈ Pos G k w := by simpa [Pos, M_symm G w x] using hw
      have h1 := add_sum_erase (Pos G k w) (fun y => M G k w y * p y) hx'
      have h2 := add_sum_erase (Pos G k w) (fun y => M G k w y) hx'
      have h3 : ∑ y ∈ (Pos G k w).erase x, M G k w y * p y ≤ ∑ y ∈ (Pos G k w).erase x, M G k w y := by
        refine sum_le_sum fun y hy => ?_
        have : 0 < M G k w y := by simpa [Pos] using (mem_erase.1 hy).2
        simp only [p]; split_ifs <;> lia
      have h4 : p x = 0 := by simp [p, M_self hr]
      rw [row_signs hr hn] at h2
      simp only [h4, mul_zero] at h1
      rw [M_symm G w x] at h2
      linarith
    · have hp : p w = 0 := by simp [p, hw]
      simp [hp]
  have b2 : Fm c p + Fm c q ≤ ∑ w, c w * (Neg G k w).card := by
    rw [← Fadd]; simp only [Fm]
    refine sum_le_sum fun w _ => ?_
    rw [← mul_sum]
    refine mul_le_mul_of_nonneg_left ?_ (hc w)
    refine (up w (fun y => p y + q y) (fun y => by simp only [p, q]; split_ifs <;> simp)
      fun y => by simp only [p, q]; split_ifs <;> first | lia | simp).trans ?_
    rw [← row_signs hr hn]
    refine sum_le_sum fun y hy => ?_
    have : 0 < M G k w y := by simpa [Pos] using hy
    have h2 : p y + q y ≤ 1 := by simp only [p, q]; split_ifs <;> first | lia | simp
    nlinarith
  have b3 : ∑ w ∈ Neg G k x, ∑ y ∈ Neg G k x, M G k w y = Fm q q := by
    rw [sN]; simp only [Fm]
    refine sum_congr rfl fun w _ => ?_
    rw [sN, mul_sum]; exact sum_congr rfl fun y _ => by ring
  have b4 : ∑ w, p w * M G k x w = (Neg G k x).card := by
    rw [← sP, row_signs hr hn]
  have b5 : ∑ w ∈ Pos G k x, M G k x w * (Neg G k w).card
      = ∑ w, p w * (Neg G k w).card + ∑ w, c w * (Neg G k w).card := by
    rw [sP, ← sum_add_distrib]
    refine sum_congr rfl fun w _ => ?_
    have : p w * M G k x w = p w + c w := by
      simp only [c, p, q]
      by_cases hxw : x = w
      · subst hxw; rw [M_self hr]; simp
      · have := M_ge (G := G) (k := k) x w hxw
        split_ifs <;> lia
    rw [← mul_assoc, this]; ring
  rw [sP, sN, toF, toF, b3, b5, Fsymm q p, Fsymm p c, Fsymm q c]
  have b6 : ∑ w, p w * (((Neg G k w).card : ℤ) - M G k x w)
      = ∑ w, p w * (Neg G k w).card - (Neg G k x).card := by
    rw [← b4, ← sum_sub_distrib]; exact sum_congr rfl fun w _ => by ring
  linarith

/-- exchanging the two ends of a sum over pairs -/
theorem swap_sum (S : V → Finset V) (hS : ∀ x ∈ B G, ∀ w, w ∈ S x → w ∈ B G ∧ x ∈ S w)
    (f : V → V → ℤ) : ∑ x ∈ B G, ∑ w ∈ S x, f x w = ∑ x ∈ B G, ∑ w ∈ S x, f w x := by
  refine sum_comm' fun x w => ?_
  constructor
  · rintro ⟨h1, h2⟩; exact ⟨(hS x h1 w h2).2, (hS x h1 w h2).1⟩
  · rintro ⟨h1, h2⟩; exact ⟨(hS w h2 x h1).1, (hS w h2 x h1).2⟩

/-- **The total.** For every `t`, with `m`, `r` the numbers of missed vertices and of vertices in
`Z`, a bound for the weighted sum of the squared row lengths. -/
theorem total (hr : G.IsRegularOfDegree k) (hn : Fintype.card V = k ^ 2 + 1) (t : ℕ) :
    ∑ x ∈ B G, (k - 1 - d G x - (Z G k x).card) * M2 G k x x
      ≤ ∑ x ∈ B G, (2 * ((Neg G k x).card : ℤ) * (Neg G k x).card - 2 * (Neg G k x).card
        - 2 * t * (Neg G k x).card * d G x + t * (t + 1) * ((B G).card - 1 - d G x)) := by
  have h1 := sum_le_sum fun x (_ : x ∈ B G) => signs_bound hr hn x
  have h2 := sum_le_sum fun x (hx : x ∈ B G) => missed hr hn hx t
  have h3 := sum_congr rfl fun x (hx : x ∈ B G) => row_count hr hn hx
  have z1 : ∑ x ∈ B G, ∑ w ∈ Z G k x, M2 G k x w ≤ ∑ x ∈ B G, (Z G k x).card * M2 G k x x := by
    have s := swap_sum (G := G) (Z G k) (fun x hx w hw => by
      have hw := mem_filter.1 hw
      refine ⟨hw.1, mem_filter.2 ⟨hx, hw.2.1.symm, by rw [M_symm]; exact hw.2.2.1, fun h => hw.2.2.2 ?_⟩⟩
      obtain ⟨_, _, g, a1, a2, a3⟩ := mem_J.1 h
      exact mem_J.2 ⟨hw.1, hw.2.1, g, a1, a3, a2⟩) (fun x _ => M2 G k x x)
    have : ∑ x ∈ B G, ∑ w ∈ Z G k x, 2 * M2 G k x w
        ≤ ∑ x ∈ B G, ∑ w ∈ Z G k x, (M2 G k x x + M2 G k w w) := by
      refine sum_le_sum fun x _ => sum_le_sum fun w _ => ?_
      unfold M2; rw [mul_sum, ← sum_add_distrib]
      exact sum_le_sum fun y _ => by nlinarith [sq_nonneg (M G k x y - M G k w y)]
    simp only [sum_add_distrib, ← mul_sum] at this
    rw [← s] at this
    simp only [sum_const, nsmul_eq_mul] at this
    linarith
  have z2 : ∑ x ∈ B G, ∑ w ∈ Neg G k x, d G w = ∑ x ∈ B G, (Neg G k x).card * d G x := by
    rw [swap_sum (G := G) (Neg G k) (fun x _ w hw => ⟨neg_pos_sub hr hn x (mem_union_left _ hw), by
      simpa [Neg, M_symm G w x] using hw⟩) (fun _ w => d G w)]
    simp
  have z3 : ∑ x ∈ B G, ∑ w ∈ Pos G k x, M G k x w * (Neg G k w).card
      = ∑ x ∈ B G, ((Neg G k x).card : ℤ) * (Neg G k x).card := by
    rw [swap_sum (G := G) (Pos G k) (fun x _ w hw => ⟨neg_pos_sub hr hn x (mem_union_right _ hw), by
      simpa [Pos, M_symm G w x] using hw⟩) (fun x w => M G k x w * (Neg G k w).card)]
    refine sum_congr rfl fun x _ => ?_
    rw [← sum_mul, sum_congr rfl fun w _ => M_symm G w x, row_signs hr hn]
  simp only [sum_add_distrib, sum_sub_distrib, sum_neg_distrib] at h1 h2 h3
  rw [← mul_sum, z2] at h2
  rw [z3] at h1
  have g1 : ∑ x ∈ B G, ((k : ℤ) - 1 - d G x - (Z G k x).card) * M2 G k x x
      = ∑ x ∈ B G, ((k : ℤ) - 1 - d G x) * M2 G k x x - ∑ x ∈ B G, (Z G k x).card * M2 G k x x := by
    rw [← sum_sub_distrib]; exact sum_congr rfl fun x _ => by ring
  have g2 : ∑ x ∈ B G, (2 * ((Neg G k x).card : ℤ) * (Neg G k x).card - 2 * (Neg G k x).card
        - 2 * t * (Neg G k x).card * d G x + t * (t + 1) * ((B G).card - 1 - d G x))
      = 2 * ∑ x ∈ B G, ((Neg G k x).card : ℤ) * (Neg G k x).card - 2 * ∑ x ∈ B G, ((Neg G k x).card : ℤ)
        - 2 * t * ∑ x ∈ B G, (Neg G k x).card * d G x
        + ∑ x ∈ B G, (t : ℤ) * (t + 1) * ((B G).card - 1 - d G x) := by
    simp only [mul_sum, ← sum_sub_distrib, ← sum_add_distrib]
    exact sum_congr rfl fun x _ => by ring
  rw [g1, g2]
  linarith

/-- the squared length of a row -/
theorem M2_ge (hr : G.IsRegularOfDegree k) (hn : Fintype.card V = k ^ 2 + 1) (x : V) :
    2 * ((Neg G k x).card : ℤ) ≤ M2 G k x x := by
  have h1 : ∑ y ∈ Neg G k x ∪ Pos G k x, M G k x y * M G k x y ≤ M2 G k x x :=
    sum_le_sum_of_subset_of_nonneg (subset_univ _) fun y _ _ => mul_self_nonneg _
  rw [sum_union (neg_pos_disj x)] at h1
  have h2 : ((Neg G k x).card : ℤ) ≤ ∑ y ∈ Neg G k x, M G k x y * M G k x y := by
    have := card_nsmul_le_sum (Neg G k x) (fun y => M G k x y * M G k x y) 1 fun y hy => by
      have : M G k x y < 0 := by simpa [Neg] using hy
      nlinarith
    simpa using this
  have h3 : ((Neg G k x).card : ℤ) ≤ ∑ y ∈ Pos G k x, M G k x y * M G k x y := by
    rw [← row_signs hr hn]
    refine sum_le_sum fun y hy => ?_
    have : 0 < M G k x y := by simpa [Pos] using hy
    nlinarith
  linarith

/-- **Failures spread evenly, degree 57.** If every unfinished vertex has the same number of
unfinished neighbours, there is no unfinished vertex or there are at least 226. -/
theorem even57 (hr : G.IsRegularOfDegree 57) (hn : Fintype.card V = 57 ^ 2 + 1)
    (hB : (B G).Nonempty) (c : ℤ) (hc : ∀ x ∈ B G, d G x = c) : 226 ≤ (B G).card := by
  by_contra hb
  have b1 : (181 : ℤ) ≤ (B G).card := by exact_mod_cast tight57 hr hn hB
  have b2 : ((B G).card : ℤ) ≤ 225 := by lia
  set b : ℤ := ((B G).card : ℤ) with hbdef
  have c0 : 0 ≤ c := by obtain ⟨x, hx⟩ := hB; rw [← hc x hx]; exact d_nonneg x
  have loc : ∀ x ∈ B G, 57 - c ≤ (Neg G 57 x).card ∧ 57 - c ≤ (Pos G 57 x).card ∧
      ((Neg G 57 x).card : ℤ) + (Pos G 57 x).card + (Z G 57 x).card ≤ c * c := by
    intro x hx
    obtain ⟨y, hy⟩ := exists_neg (k := 57) hx
    obtain ⟨z, hz⟩ := exists_pos hr hn hx
    have h1 := (other_sign hr hn x y).1 hy
    have h2 := (other_sign hr hn x z).2 hz
    rw [hc y (zero_of hr hn hy.ne).2] at h1
    rw [hc z (zero_of hr hn hz.ne').2] at h2
    refine ⟨by exact_mod_cast h2, by exact_mod_cast h1, (walks_le hr hn hx).trans ?_⟩
    rw [sum_congr rfl fun z hz => by rw [hc z hz], ← sum_mul]
    have : ∑ z ∈ B G, a G x z = c := hc x hx
    rw [this]
  have c10 : 10 ≤ c := by
    obtain ⟨x, hx⟩ := hB
    obtain ⟨h1, h2, h3⟩ := loc x hx
    have : (0 : ℤ) ≤ (Z G 57 x).card := by positivity
    by_contra h
    nlinarith
  have c11 : c ≤ 10 := by
    have h := squares_two hr hn
    rw [sum_congr rfl fun x hx => by rw [hc x hx], sum_const, nsmul_eq_mul, ← hbdef] at h
    by_contra h'
    have h2 : 81 ≤ (c - 2) ^ 2 := by nlinarith
    push_cast at h
    nlinarith
  obtain rfl : c = 10 := le_antisymm c11 c10
  have tt := total hr hn 2
  refine absurd tt (not_le.2 (sum_lt_sum_of_nonempty hB fun x hx => ?_))
  obtain ⟨h1, h2, h3⟩ := loc x hx
  have h4 := M2_ge hr hn x
  have hz : (0 : ℤ) ≤ (Z G 57 x).card := by positivity
  rw [hc x hx, ← hbdef]
  generalize ((Neg G 57 x).card : ℤ) = m at *
  generalize ((Pos G 57 x).card : ℤ) = p at *
  generalize ((Z G 57 x).card : ℤ) = r at *
  have m1 : 47 ≤ m := by lia
  have m2 : m ≤ 53 := by lia
  have r1 : r ≤ 53 - m := by lia
  have h5 : (m - 7) * (2 * m) ≤ (((57 : ℕ) : ℤ) - 1 - 10 - r) * M2 G 57 x x := by
    have : (m - 7) ≤ ((57 : ℕ) : ℤ) - 1 - 10 - r := by push_cast; lia
    exact mul_le_mul this h4 (by lia) (by push_cast; lia)
  refine lt_of_lt_of_le ?_ h5
  push_cast
  nlinarith

end Finished

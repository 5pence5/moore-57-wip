import GenMoore.Even

/-!
# Solutions inside the polarity graph of a projective plane

`R x z` says that `z` lies on the polar line of `x`. All we use of a plane of order `q` with a
polarity is that `R` is symmetric, that every row has `q + 1` ones, and that two different points
have exactly one common neighbour. Points with `R x x` are called absolute.
-/

set_option linter.unusedSectionVars false

namespace GenMoore

open Matrix Finset

/-- A projective plane of order `q` with a polarity, seen as a symmetric relation on its points. -/
structure PolarPlane {P : Type*} [Fintype P] (q : ℕ) (R : P → P → Prop) : Prop where
  symm : ∀ x y, R x y → R y x
  deg : ∀ x, Nat.card {z // R x z} = q + 1
  meet : ∀ x y, x ≠ y → ∃! z, R x z ∧ R y z
  card : Fintype.card P = q ^ 2 + q + 1

/-- Mathlib's projective planes with a polarity `π` are of this kind. -/
theorem PolarPlane.of_projectivePlane {P L : Type*} [Membership P L] [Fintype P] [Fintype L]
    [Configuration.ProjectivePlane P L] (π : P ≃ L) (hπ : ∀ x y : P, x ∈ π y → y ∈ π x) :
    PolarPlane (Configuration.ProjectivePlane.order P L) fun x z : P => z ∈ π x where
  symm x y h := hπ y x h
  deg x := Configuration.ProjectivePlane.pointCount_eq P (π x)
  meet x y hxy := by
    have hne : π x ≠ π y := fun h => hxy (π.injective h)
    refine ⟨Configuration.HasPoints.mkPoint hne, Configuration.HasPoints.mkPoint_ax hne, ?_⟩
    rintro z ⟨h1, h2⟩
    have h3 := Configuration.HasPoints.mkPoint_ax (P := P) hne
    exact (Configuration.Nondegenerate.eq_or_eq h1 h3.1 h2 h3.2).resolve_right hne
  card := by
    have := Configuration.ProjectivePlane.card_points P L
    convert this

section

variable {P : Type*} [Fintype P] {q : ℕ} {R : P → P → Prop}

open Classical in
/-- the incidence matrix -/
noncomputable def inc (R : P → P → Prop) (x z : P) : ℤ := if R x z then 1 else 0

theorem inc_zo (x z : P) : inc R x z = 0 ∨ inc R x z = 1 := by
  unfold inc; split_ifs <;> simp

theorem inc_nonneg (x z : P) : 0 ≤ inc R x z := by
  rcases inc_zo (R := R) x z with h | h <;> simp [h]

theorem inc_eq_one {x z : P} : inc R x z = 1 ↔ R x z := by
  unfold inc; split_ifs with h <;> simp [h]

theorem PolarPlane.row (h : PolarPlane q R) (x : P) : ∑ z, inc R x z = q + 1 := by
  classical
  have := h.deg x
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype] at this
  simp only [inc, sum_boole]
  exact_mod_cast this

theorem PolarPlane.inc_symm (h : PolarPlane q R) (x z : P) : inc R x z = inc R z x := by
  have : R x z ↔ R z x := ⟨h.symm x z, h.symm z x⟩
  unfold inc; split_ifs <;> tauto

theorem PolarPlane.pair (h : PolarPlane q R) {x y : P} (hxy : x ≠ y) :
    ∑ z, inc R x z * inc R y z = 1 := by
  classical
  obtain ⟨z, hz, hu⟩ := h.meet x y hxy
  rw [sum_eq_single z]
  · rw [inc_eq_one.2 hz.1, inc_eq_one.2 hz.2, one_mul]
  · intro w _ hw
    rcases inc_zo (R := R) x w with h1 | h1
    · rw [h1, zero_mul]
    rcases inc_zo (R := R) y w with h2 | h2
    · rw [h2, mul_zero]
    exact absurd (hu w ⟨inc_eq_one.1 h1, inc_eq_one.1 h2⟩) hw
  · simp

/-- Two absolute points are never on each other's polar lines. -/
theorem PolarPlane.absolute (h : PolarPlane q R) {x y : P} (hx : R x x) (hy : R y y) (hxy : R x y) :
    x = y := by
  by_contra hne
  obtain ⟨z, -, hu⟩ := h.meet x y hne
  have h1 := hu x ⟨hx, h.symm x y hxy⟩
  have h2 := hu y ⟨hxy, hy⟩
  exact hne (h1.trans h2.symm)

/-- **Seib's bound.** A set of `a` absolute points has `(a - 1)² ≤ q³`. -/
theorem PolarPlane.seib (h : PolarPlane q R) (S : Finset P) (hS : ∀ x ∈ S, R x x) :
    ((S.card : ℤ) - 1) ^ 2 ≤ (q : ℤ) ^ 3 ∨ S.card = 0 := by
  classical
  rcases Nat.eq_zero_or_pos S.card with h0 | hpos
  · exact Or.inr h0
  left
  obtain ⟨a, ha⟩ : ∃ a : ℤ, a = (S.card : ℤ) := ⟨_, rfl⟩
  rw [← ha]
  let m : P → ℤ := fun z => ∑ x ∈ S, inc R x z
  have hm1 : ∀ z ∈ S, m z = 1 := fun z hz => by
    change ∑ x ∈ S, inc R x z = 1
    rw [sum_eq_single_of_mem z hz fun x hx hne => ?_]
    · exact inc_eq_one.2 (hS z hz)
    · rcases inc_zo (R := R) x z with h1 | h1
      · exact h1
      · exact absurd (h.absolute (hS x hx) (hS z hz) (inc_eq_one.1 h1)) hne
  have s1 : ∑ z, m z = a * (q + 1) := by
    simp only [m]; rw [sum_comm]; simp [h.row, ha]
  have s2 : ∑ z, m z * m z = a * (a + q) := by
    simp only [m, sum_mul_sum]
    rw [sum_comm]
    have : ∀ x ∈ S, ∑ z, ∑ y ∈ S, inc R x z * inc R y z = a + q := fun x hx => by
      rw [sum_comm, ← add_sum_erase S _ hx]
      have e1 : ∑ z, inc R x z * inc R x z = q + 1 := by
        rw [← h.row x]
        exact sum_congr rfl fun z _ => by rcases inc_zo (R := R) x z with h1 | h1 <;> simp [h1]
      rw [e1, sum_congr rfl fun y hy => h.pair (ne_of_mem_erase hy).symm]
      simp only [sum_const, card_erase_of_mem hx, nsmul_eq_mul, mul_one]
      rw [Nat.cast_sub hpos, ← ha]; push_cast; ring
    rw [sum_congr rfl this]; simp [ha]
  have c : ((univ \ S).card : ℤ) = q ^ 2 + q + 1 - a := by
    rw [card_sdiff_of_subset (subset_univ S), card_univ, h.card,
      Nat.cast_sub (by rw [← h.card]; exact card_le_univ S), ← ha]
    push_cast; ring
  have t1 : ∑ z ∈ univ \ S, m z = a * q := by
    have := sum_sdiff (f := m) (subset_univ S)
    have e : ∑ z ∈ S, m z = a := by rw [sum_congr rfl hm1]; simp [ha]
    rw [s1, e] at this
    linarith
  have t2 : ∑ z ∈ univ \ S, m z * m z = a * (a + q) - a := by
    have := sum_sdiff (f := fun z => m z * m z) (subset_univ S)
    have e : ∑ z ∈ S, m z * m z = a := by
      rw [sum_congr rfl fun z hz => show m z * m z = 1 by rw [hm1 z hz, one_mul]]; simp [ha]
    rw [s2, e] at this
    linarith
  have cs := sq_sum_le_card_mul_sum_sq (s := univ \ S) (f := m)
  simp only [pow_two (m _)] at cs
  rw [t1, t2, c] at cs
  have hap : 0 < a := by rw [ha]; exact_mod_cast hpos
  have : a * (a * (a - 2) - ((q : ℤ) ^ 3 - 1)) ≤ 0 := by nlinarith
  nlinarith [nonpos_of_mul_nonpos_right this hap]

end

section

variable {V P : Type*} [Fintype V] [DecidableEq V] [Fintype P] {q k : ℕ} {R : P → P → Prop}
  {A B : Matrix V V ℤ}

/-- A set of pairwise adjacent vertices in a graph without 4-cycles has at most three elements. -/
theorem clique_le (zo : ∀ x y, B x y = 0 ∨ B x y = 1)
    (hB : ∀ x y, x ≠ y → ∑ z, B x z * B z y ≤ 1) (S : Finset V)
    (hS : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → B x y = 1) : S.card ≤ 3 := by
  by_contra hc
  obtain ⟨T, hT, hT4⟩ := exists_subset_card_eq (show 4 ≤ S.card by omega)
  obtain ⟨a, b, c, d, hab, hac, had, hbc, hbd, hcd, rfl⟩ := card_eq_four.1 hT4
  have ma : a ∈ S := hT (by simp)
  have mb : b ∈ S := hT (by simp)
  have mc : c ∈ S := hT (by simp)
  have md : d ∈ S := hT (by simp)
  have h1 : ∑ z ∈ ({c, d} : Finset V), B a z * B z b ≤ ∑ z, B a z * B z b :=
    sum_le_sum_of_subset_of_nonneg (subset_univ _) fun z _ _ => by
      rcases zo a z with h | h <;> rcases zo z b with h' | h' <;> simp [h, h']
  rw [sum_pair hcd, hS a ma c mc hac, hS c mc b mb hbc.symm, hS a ma d md had,
    hS d md b mb hbd.symm] at h1
  have := hB a b hab
  omega

/-- The count: each remaining point has `q + 1 - k` deleted points on its polar line, or one fewer if
it is absolute, and each deleted point has at most three remaining points on its polar line. -/
theorem plane_count (h : Half (k : ℤ) A B) (hB : ∀ x y, x ≠ y → ∑ z, B x z * B z y ≤ 1)
    (hP : PolarPlane q R) (φ : V ↪ P) (hφ : ∀ x y, x ≠ y → (R (φ x) (φ y) ↔ A x y = 1)) :
    ∃ a : ℤ, 0 ≤ a ∧ a ≤ (k : ℤ) ^ 2 + 1 ∧ (a = 0 ∨ (a - 1) ^ 2 ≤ (q : ℤ) ^ 3) ∧
      ((k : ℤ) ^ 2 + 1) * (q + 1 - k) - a ≤ 3 * ((q : ℤ) ^ 2 + q - k ^ 2) := by
  classical
  let U : Finset P := univ.map φ
  let S : Finset V := univ.filter fun x => R (φ x) (φ x)
  have hcV : (Fintype.card V : ℤ) = k ^ 2 + 1 := h.card
  have hS : (S.card : ℤ) = ∑ x, inc R (φ x) (φ x) := by
    simp only [S, inc, card_filter]; push_cast; rfl
  refine ⟨S.card, by positivity, ?_, ?_, ?_⟩
  · rw [← hcV]; exact_mod_cast card_le_univ S
  · rcases hP.seib (S.map φ) (by simp [S]) with h1 | h1
    · right; rwa [card_map] at h1
    · left; rw [card_map] at h1; exact_mod_cast h1
  have inside : ∀ x, ∑ y, inc R (φ x) (φ y) = k + inc R (φ x) (φ x) := fun x => by
    rw [← h.rowA x, ← add_sum_erase univ _ (mem_univ x),
      ← add_sum_erase univ (fun y => A x y) (mem_univ x), h.diagA, zero_add, add_comm]
    congr 1
    refine sum_congr rfl fun y hy => ?_
    have := hφ x y (ne_of_mem_erase hy).symm
    rcases h.zoA x y with h1 | h1
    · rw [h1]
      rcases inc_zo (R := R) (φ x) (φ y) with h2 | h2
      · exact h2
      · exact absurd (this.1 (inc_eq_one.1 h2)) (by omega)
    · rw [h1]; exact inc_eq_one.2 (this.2 h1)
  have outside : ∀ x, ∑ d ∈ univ \ U, inc R (φ x) d = q + 1 - k - inc R (φ x) (φ x) := fun x => by
    have := sum_sdiff (f := fun d => inc R (φ x) d) (subset_univ U)
    rw [hP.row, sum_map, inside] at this
    linarith
  have three : ∀ d ∈ univ \ U, ∑ x, inc R (φ x) d ≤ 3 := fun d hd => by
    have h1 := clique_le h.zoB hB (univ.filter fun x => R (φ x) d) fun x hx y hy hxy => by
      simp only [mem_filter, mem_univ, true_and] at hx hy
      have hz : ∑ z, A x z * A z y = 0 := sum_eq_zero fun z _ => by
        rcases h.zoA x z with h1 | h1
        · rw [h1, zero_mul]
        rcases h.zoA z y with h2 | h2
        · rw [h2, mul_zero]
        exfalso
        have hxz : x ≠ z := fun e => by rw [e, h.diagA] at h1; omega
        have hzy : y ≠ z := fun e => by rw [e, h.diagA] at h2; omega
        have e1 := (hφ x z hxz).2 h1
        have e2 := (hφ y z hzy).2 (by rw [h.symA, h2])
        obtain ⟨w, -, hu⟩ := hP.meet (φ x) (φ y) fun e => hxy (φ.injective e)
        have := (hu d ⟨hx, hy⟩).trans (hu (φ z) ⟨e1, e2⟩).symm
        simp [U, this] at hd
      have := h.sqA x y
      rw [hz, ite_eq_right hxy] at this
      linarith
    have h2 : ∑ x, inc R (φ x) d = ((univ.filter fun x => R (φ x) d).card : ℤ) := by
      simp only [inc, card_filter]; push_cast; rfl
    rw [h2]; exact_mod_cast h1
  have key : ∑ x, ∑ d ∈ univ \ U, inc R (φ x) d ≤ ∑ d ∈ univ \ U, 3 := by
    rw [sum_comm]; exact sum_le_sum three
  have cU : ((univ \ U).card : ℤ) = q ^ 2 + q - k ^ 2 := by
    have e : (U.card : ℤ) = k ^ 2 + 1 := by rw [card_map, card_univ, hcV]
    have := card_sdiff_add_card_eq_card (subset_univ U)
    rw [card_univ, hP.card] at this
    have : ((univ \ U).card : ℤ) + U.card = q ^ 2 + q + 1 := by exact_mod_cast this
    linarith
  rw [sum_congr rfl fun x _ => outside x, sum_sub_distrib, ← hS] at key
  simp only [sum_const, card_univ, nsmul_eq_mul, hcV, cU] at key
  linarith

/-- **Theorem 4.1.** Let `A` be `k`-regular on `k² + 1` vertices such that `A` and `B = Θ(A)` have no
4-cycles. If `A` is an induced subgraph of the polarity graph of a plane of order `q`, then `k ≤ q`,
equality needs `k ≤ 5`, and for `k ≥ 7` we have `q > k² / 3 - k - 2`. -/
theorem plane_bound (h : Half (k : ℤ) A B) (hB : ∀ x y, x ≠ y → ∑ z, B x z * B z y ≤ 1)
    (hP : PolarPlane q R) (φ : V ↪ P) (hφ : ∀ x y, x ≠ y → (R (φ x) (φ y) ↔ A x y = 1)) :
    k ≤ q ∧ (q = k → k ≤ 5) ∧ (7 ≤ k → k ^ 2 < 3 * (q + k + 2)) := by
  have hkq : k ≤ q := by
    have h1 := Fintype.card_le_of_embedding φ
    have h2 : Fintype.card V = k ^ 2 + 1 := by exact_mod_cast h.card
    rw [h2, hP.card] at h1
    by_contra hc
    nlinarith
  obtain ⟨a, a0, a1, a2, a3⟩ := plane_count h hB hP φ hφ
  have diag : q = k → k ≤ 5 := by
    rintro rfl
    by_contra hc
    have hk : (6 : ℤ) ≤ q := by exact_mod_cast (by omega : 6 ≤ q)
    have h1 : (q : ℤ) ^ 2 - 3 * q ≤ a - 1 := by linarith
    have h2 : 0 ≤ (q : ℤ) ^ 2 - 3 * q := by nlinarith
    rcases a2 with a2 | a2
    · rw [a2] at h1; linarith
    have h3 : ((q : ℤ) ^ 2 - 3 * q) ^ 2 ≤ q ^ 3 := (pow_le_pow_left₀ h2 h1 2).trans a2
    have h4 : (q : ℤ) ^ 2 * ((q - 3) ^ 2 - q) ≤ 0 := by linarith [h3]
    nlinarith [nonpos_of_mul_nonpos_right h4 (by positivity)]
  refine ⟨hkq, diag, fun h7 => ?_⟩
  by_contra hc
  obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le hkq
  have ht : 1 ≤ t := by
    by_contra h0
    have := diag (by omega)
    omega
  have hc' : 3 * (2 * (k : ℤ) + t + 2) ≤ k ^ 2 := by exact_mod_cast (by nlinarith : 3 * (2 * k + t + 2) ≤ k ^ 2)
  have ht' : (1 : ℤ) ≤ t := by exact_mod_cast ht
  push_cast at a3 a2
  have b1 : 4 * (t : ℤ) ≤ 3 * k := by nlinarith
  have b2 : (k : ℤ) ≤ 11 := by nlinarith
  have hk : k ≤ 11 := by exact_mod_cast b2
  have ht2 : t ≤ 8 := by omega
  interval_cases k <;> interval_cases t <;> first
    | (exfalso; norm_num at hc' b1; done)
    | (exfalso; norm_num at a3 a1; linarith)
    | (exfalso; rcases a2 with a2 | a2
       · rw [a2] at a3; norm_num at a3
       · norm_num at a2 a3; nlinarith)

end

end GenMoore

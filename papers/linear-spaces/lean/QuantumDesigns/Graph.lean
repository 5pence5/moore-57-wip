import QuantumDesigns.Basic

/-! From the block graph back to the geometry. Two blocks are adjacent when they meet. If the
blocks through a point are many compared with the block size, a quantum isomorphism of block
graphs comes from a quantum isomorphism of the incidence systems. -/

open Finset

variable {A : Type*} [CStarAlgebra A]

section matrices

variable {X Y : Type*} [Fintype X] [Fintype Y]

open Classical in
/-- The 0/1 matrix of a relation, with entries in `A`. -/
noncomputable def ind (A : Type*) [CStarAlgebra A] {X Y : Type*} (ρ : X → Y → Prop) :
    Matrix X Y A := fun c d => if ρ c d then 1 else 0

open Classical in
theorem ind_mul (ρ : X → Y → Prop) {Z : Type*} (σ : Y → Z → Prop) (c : X) (d : Z) :
    (ind A ρ * ind A σ) c d = (#{y | ρ c y ∧ σ y d} : A) := by
  rw [Matrix.mul_apply, Finset.card_filter, Nat.cast_sum]
  refine Finset.sum_congr rfl fun y _ => ?_
  by_cases h1 : ρ c y <;> by_cases h2 : σ y d <;> simp [ind, h1, h2]

open Classical in
theorem norm_step (Y₀ : Matrix X Y A) (ρ : X → X → Prop) (ρ' : Y → Y → Prop) (m s : ℕ)
    (hms : 2 * s < m) (h1 : ∀ c, #{c' | ρ c c'} ≤ s) (h2 : ∀ d, #{d' | ρ' d' d} ≤ s)
    (h : m • Y₀ = Y₀ * ind A ρ' - ind A ρ * Y₀ ∨ m • Y₀ = ind A ρ * Y₀ - Y₀ * ind A ρ') :
    Y₀ = 0 := by
  by_cases hne : Nonempty (X × Y)
  swap
  · ext c d; exact absurd ⟨(c, d)⟩ hne
  obtain ⟨⟨c, d⟩, hmax⟩ := Finite.exists_max (fun z : X × Y => ‖Y₀ z.1 z.2‖)
  set K := ‖Y₀ c d‖ with hK
  have hK0 : 0 ≤ K := norm_nonneg _
  have n1 : ‖(Y₀ * ind A ρ') c d‖ ≤ s * K := by
    have e : (Y₀ * ind A ρ') c d = ∑ d' with ρ' d' d, Y₀ c d' := by
      simp [Matrix.mul_apply, ind, Finset.sum_filter]
    rw [e]
    refine (norm_sum_le _ _).trans ((Finset.sum_le_card_nsmul _ _ K fun z _ => hmax (c, z)).trans ?_)
    rw [nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast h2 d) hK0
  have n2 : ‖(ind A ρ * Y₀) c d‖ ≤ s * K := by
    have e : (ind A ρ * Y₀) c d = ∑ c' with ρ c c', Y₀ c' d := by
      simp [Matrix.mul_apply, ind, Finset.sum_filter]
    rw [e]
    refine (norm_sum_le _ _).trans ((Finset.sum_le_card_nsmul _ _ K fun z _ => hmax (z, d)).trans ?_)
    rw [nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast h1 c) hK0
  have n3 : ‖(m • Y₀) c d‖ = m * K := by
    have : (m • Y₀) c d = (m : ℂ) • Y₀ c d := by
      simp [Matrix.smul_apply, Nat.cast_smul_eq_nsmul]
    rw [this, norm_smul]; simp [hK]
  have n4 : (m : ℝ) * K ≤ s * K + s * K := by
    rw [← n3]
    rcases h with h | h <;> rw [h, Matrix.sub_apply]
    · exact (norm_sub_le _ _).trans (add_le_add n1 n2)
    · exact (norm_sub_le _ _).trans (add_le_add n2 n1)
  have hms' : (2 * s + 1 : ℝ) ≤ m := by exact_mod_cast hms
  have : K = 0 := by nlinarith
  ext a b
  have := hmax (a, b)
  simp only at this
  exact norm_le_zero_iff.1 (by linarith)

open Classical in
theorem clique_step (T : Matrix X Y A) (σ ρ : X → X → Prop) (σ' ρ' : Y → Y → Prop) (m s : ℕ)
    (hms : 2 * s < m) (h1 : ∀ c, #{c' | ρ c c'} ≤ s) (h2 : ∀ d, #{d' | ρ' d' d} ≤ s)
    (hJ : ind A σ * ind A σ = m • ind A σ) (hJ' : ind A σ' * ind A σ' = m • ind A σ')
    (hc : ind A σ * ind A ρ = ind A ρ * ind A σ) (hc' : ind A σ' * ind A ρ' = ind A ρ' * ind A σ')
    (h : ind A σ * T + ind A ρ * T = T * ind A σ' + T * ind A ρ') :
    ind A σ * T = T * ind A σ' := by
  set J := ind A σ
  set R := ind A ρ
  set J' := ind A σ'
  set R' := ind A ρ'
  have a : m • (J * T) + R * (J * T) = J * T * J' + J * T * R' := by
    have := congrArg (J * ·) h
    simp only [Matrix.mul_add, ← Matrix.mul_assoc, hJ, hc, Matrix.smul_mul] at this
    simp only [Matrix.mul_assoc] at this ⊢
    exact this
  have a' : J * T * J' + R * (T * J') = m • (T * J') + T * J' * R' := by
    have := congrArg (· * J') h
    simp only [Matrix.add_mul, Matrix.mul_assoc, hJ', ← hc', Matrix.mul_smul] at this
    simp only [Matrix.mul_assoc] at this ⊢
    exact this
  have b : R * (J * T * J') = J * T * J' * R' := by
    have := congrArg (· * J') a
    simp only [Matrix.add_mul, Matrix.mul_assoc, hJ', ← hc', Matrix.smul_mul, Matrix.mul_smul] at this
    simp only [Matrix.mul_assoc] at this ⊢
    exact add_left_cancel this
  have y1 : m • (J * T) - J * T * J' = 0 := by
    apply norm_step _ ρ ρ' m s hms h1 h2
    left
    change _ = _ * R' - R * _
    have a2 : J * T * R' - R * (J * T) = m • (J * T) - J * T * J' := by
      rw [sub_eq_sub_iff_add_eq_add, add_comm, ← a]
    rw [Matrix.sub_mul, Matrix.mul_sub, b, Matrix.smul_mul, Matrix.mul_smul, ← a2, smul_sub]
    abel
  have z1 : m • (T * J') - J * T * J' = 0 := by
    apply norm_step _ ρ ρ' m s hms h1 h2
    right
    change _ = R * _ - _ * R'
    have a2 : R * (T * J') - T * J' * R' = m • (T * J') - J * T * J' := by
      rw [sub_eq_sub_iff_add_eq_add, add_comm, a']
    rw [Matrix.sub_mul, Matrix.mul_sub, b, Matrix.smul_mul, Matrix.mul_smul, ← a2, smul_sub]
    abel
  have e : m • (J * T) = m • (T * J') := by
    rw [sub_eq_zero.1 y1, sub_eq_zero.1 z1]
  ext c d
  have e2 := congrFun (congrFun e c) d
  simp only [Matrix.smul_apply] at e2
  have hm : (m : ℂ) ≠ 0 := by
    have : m ≠ 0 := by omega
    exact_mod_cast this
  rw [← Nat.cast_smul_eq_nsmul ℂ, ← Nat.cast_smul_eq_nsmul ℂ] at e2
  exact smul_right_injective A hm e2

end matrices

/-- Two different blocks with a common point. -/
def Meets {P L : Type*} (I : P → L → Prop) (B C : L) : Prop := B ≠ C ∧ ∃ p, I p B ∧ I p C

theorem Meets.symm {P L : Type*} {I : P → L → Prop} {B C : L} (h : Meets I B C) : Meets I C B :=
  ⟨h.1.symm, h.2.imp fun _ h => ⟨h.2, h.1⟩⟩

open Classical in
/-- The regularity used: blocks of size `k`, `r` blocks on each point, and for two blocks
`B`, `c` meeting in `p` and another point `q` of `B`, exactly `e` blocks other than `B` contain `q`
and meet `c`. -/
structure Regular {P L : Type*} [Fintype P] [Fintype L] (I : P → L → Prop) (k r e : ℕ) : Prop where
  lin : Linear I
  size : ∀ B, #{p | I p B} = k
  deg : ∀ p, #{B | I p B} = r
  cross : ∀ B c p q, B ≠ c → I p B → I p c → I q B → q ≠ p →
    #{c' | c' ≠ B ∧ I q c' ∧ Meets I c c'} = e

open Classical in
/-- A quantum isomorphism of the block graphs: a magic unitary that intertwines the two
adjacency matrices. -/
structure QGraph {P L P' L' : Type*} [Fintype L] [Fintype L'] (I : P → L → Prop)
    (I' : P' → L' → Prop) (A : Type*) [CStarAlgebra A] where
  w : Magic L L' A
  inter : ∀ B E, ∑ C with Meets I B C, w.u C E = ∑ D with Meets I' D E, w.u B D

/-- `c` and `c'` meet `B` in the same point. -/
def Same {P L : Type*} (I : P → L → Prop) (B c c' : L) : Prop :=
  c ≠ B ∧ c' ≠ B ∧ ∃ p, I p B ∧ I p c ∧ I p c'

/-- `c` and `c'` meet `B` in different points, and meet each other. -/
def Cross {P L : Type*} (I : P → L → Prop) (B c c' : L) : Prop :=
  Meets I c B ∧ Meets I c' B ∧ Meets I c c' ∧ ¬ Same I B c c'

section counting

variable {P L : Type*} [Fintype P] [Fintype L] {I : P → L → Prop} {k r e : ℕ}

theorem Same.symm {B c c' : L} (h : Same I B c c') : Same I B c' c :=
  ⟨h.2.1, h.1, h.2.2.imp fun _ h => ⟨h.1, h.2.2, h.2.1⟩⟩

omit [Fintype P] [Fintype L] in
theorem Same.meets {B c c' : L} (h : Same I B c c') : Meets I c B ∧ Meets I c' B := by
  obtain ⟨h1, h2, p, h3, h4, h5⟩ := h
  exact ⟨⟨h1, p, h4, h3⟩, ⟨h2, p, h5, h3⟩⟩

theorem Cross.symm {B c c' : L} (h : Cross I B c c') : Cross I B c' c :=
  ⟨h.2.1, h.1, h.2.2.1.symm, fun h' => h.2.2.2 h'.symm⟩

open Classical in
theorem same_sq (H : Regular I k r e) (B : L) :
    ind A (Same I B) * ind A (Same I B) = (r - 1) • ind A (Same I B) := by
  ext c c''
  have e1 : (ind A (Same I B) * ind A (Same I B)) c c'' =
      (#{c' | Same I B c c' ∧ Same I B c' c''} : A) := ind_mul _ _ _ _
  rw [e1, Matrix.smul_apply]
  by_cases h : Same I B c c''
  · obtain ⟨hc, hc'', p, hp, hpc, hpc''⟩ := h
    have : ({c' | Same I B c c' ∧ Same I B c' c''} : Finset L) =
        ({c' | I p c'} : Finset L).erase B := by
      ext c'
      simp only [mem_filter, mem_univ, true_and, mem_erase]
      constructor
      · rintro ⟨⟨_, h2, q, hq, hqc, hqc'⟩, _⟩
        refine ⟨h2, ?_⟩
        by_cases hqp : q = p
        · exact hqp ▸ hqc'
        · exact absurd (H.lin q p c B hqp hqc hpc hq hp) hc
      · rintro ⟨h2, hp'⟩
        exact ⟨⟨hc, h2, p, hp, hpc, hp'⟩, ⟨h2, hc'', p, hp, hp', hpc''⟩⟩
    rw [this, Finset.card_erase_of_mem (by simpa using hp), H.deg]
    simp [ind, show Same I B c c'' from ⟨hc, hc'', p, hp, hpc, hpc''⟩]
  · have : ({c' | Same I B c c' ∧ Same I B c' c''} : Finset L) = ∅ := by
      ext c'
      simp only [mem_filter, mem_univ, true_and, notMem_empty, iff_false]
      rintro ⟨⟨hc, h2, q, hq, hqc, hqc'⟩, ⟨_, h3, p, hp, hpc', hpc''⟩⟩
      have hqp : q = p := by
        by_contra hqp; exact h2 (H.lin q p c' B hqp hqc' hpc' hq hp)
      subst hqp
      exact h ⟨hc, h3, q, hq, hqc, hpc''⟩
    rw [this]; simp [ind, h]

open Classical in
theorem same_cross_card (H : Regular I k r e) (B c c'' : L) :
    #{c' | Same I B c c' ∧ Cross I B c' c''} =
      if Meets I c B ∧ Meets I c'' B ∧ ¬ Same I B c c'' then e else 0 := by
  split_ifs with h
  · obtain ⟨⟨hc, p, hpc, hp⟩, ⟨hc'', s, hsc, hs⟩, hn⟩ := h
    have hps : p ≠ s := by rintro rfl; exact hn ⟨hc, hc'', p, hp, hpc, hsc⟩
    rw [← H.cross B c'' s p hc''.symm hs hsc hp hps]
    congr 1
    ext c'
    simp only [mem_filter, mem_univ, true_and]
    constructor
    · rintro ⟨⟨_, h2, q, hq, hqc, hqc'⟩, -, -, h3, -⟩
      have hqp : q = p := by by_contra hqp; exact hc (H.lin q p c B hqp hqc hpc hq hp)
      subst hqp
      exact ⟨h2, hqc', h3.symm⟩
    · rintro ⟨h2, hpc', h3⟩
      refine ⟨⟨hc, h2, p, hp, hpc, hpc'⟩, ⟨h2, p, hpc', hp⟩, ⟨hc'', s, hsc, hs⟩, h3.symm, ?_⟩
      rintro ⟨-, -, q, hq, hqc', hqc''⟩
      have h4 : q = s := by by_contra h; exact hc'' (H.lin q s c'' B h hqc'' hsc hq hs)
      have h5 : q = p := by by_contra h; exact h2 (H.lin q p c' B h hqc' hpc' hq hp)
      exact hps (h5 ▸ h4)
  · rw [Finset.card_eq_zero]
    ext c'
    simp only [mem_filter, mem_univ, true_and, notMem_empty, iff_false]
    rintro ⟨⟨hc, h2, q, hq, hqc, hqc'⟩, -, h3, -, h5⟩
    refine h ⟨⟨hc, q, hqc, hq⟩, h3, ?_⟩
    rintro ⟨-, h6, p, hp, hpc, hpc''⟩
    have : p = q := by by_contra hpq; exact hc (H.lin p q c B hpq hpc hqc hp hq)
    subst this
    exact h5 ⟨h2, h6, p, hp, hqc', hpc''⟩

open Classical in
theorem same_cross (H : Regular I k r e) (B : L) :
    ind A (Same I B) * ind A (Cross I B) = ind A (Cross I B) * ind A (Same I B) := by
  ext c c''
  have e1 : (ind A (Same I B) * ind A (Cross I B)) c c'' =
      (#{c' | Same I B c c' ∧ Cross I B c' c''} : A) := ind_mul _ _ _ _
  have e2 : (ind A (Cross I B) * ind A (Same I B)) c c'' =
      (#{c' | Cross I B c c' ∧ Same I B c' c''} : A) := ind_mul _ _ _ _
  have e3 : #{c' | Cross I B c c' ∧ Same I B c' c''} =
      #{c' | Same I B c'' c' ∧ Cross I B c' c} := by
    congr 1; ext c'
    simp only [mem_filter, mem_univ, true_and]
    exact ⟨fun h => ⟨h.2.symm, h.1.symm⟩, fun h => ⟨h.2.symm, h.1.symm⟩⟩
  rw [e1, e2, e3, same_cross_card H, same_cross_card H]
  congr 1
  have : (Meets I c B ∧ Meets I c'' B ∧ ¬ Same I B c c'') ↔
      (Meets I c'' B ∧ Meets I c B ∧ ¬ Same I B c'' c) :=
    ⟨fun h => ⟨h.2.1, h.1, fun h' => h.2.2 h'.symm⟩, fun h => ⟨h.2.1, h.1, fun h' => h.2.2 h'.symm⟩⟩
  simp only [this]

open Classical in
theorem cross_le (H : Regular I k r e) (B c : L) : #{c' | Cross I B c c'} ≤ (k - 1) * e := by
  by_cases h : Meets I c B
  swap
  · have : ({c' | Cross I B c c'} : Finset L) = ∅ := by
      ext c'; simp only [mem_filter, mem_univ, true_and, notMem_empty, iff_false]
      exact fun h' => h h'.1
    rw [this]; simp
  obtain ⟨hc, p, hpc, hp⟩ := h
  have hsub : ({c' | Cross I B c c'} : Finset L) ⊆
      (({q | I q B} : Finset P).erase p).biUnion
        (fun q => {c' | c' ≠ B ∧ I q c' ∧ Meets I c c'}) := by
    intro c' h
    simp only [mem_filter, mem_univ, true_and] at h
    obtain ⟨-, ⟨h2, q, hqc', hq⟩, h3, h4⟩ := h
    simp only [mem_biUnion, mem_erase, mem_filter, mem_univ, true_and]
    refine ⟨q, ⟨?_, hq⟩, h2, hqc', h3⟩
    rintro rfl
    exact h4 ⟨hc, h2, q, hq, hpc, hqc'⟩
  refine (Finset.card_le_card hsub).trans ((Finset.card_biUnion_le_card_mul _ _ e ?_).trans ?_)
  · intro q hq
    simp only [mem_erase, mem_filter, mem_univ, true_and] at hq
    exact (H.cross B c p q hc.symm hp hpc hq.2 hq.1).le
  · rw [Finset.card_erase_of_mem (by simpa using hp), H.size]

end counting

namespace QGraph

variable {P L P' L' : Type*} [Fintype P] [Fintype L] [Fintype P'] [Fintype L']
  {I : P → L → Prop} {I' : P' → L' → Prop} (Q : QGraph I I' A)

/-- The same magic unitary read from the other side. -/
def symm : QGraph I' I A where
  w := ⟨fun x p => Q.w.u p x, fun _ _ => Q.w.star_u _ _, fun _ _ => Q.w.idem _ _,
    Q.w.col, Q.w.row⟩
  inter := by
    classical
    intro D C
    have h := Q.inter C D
    have e1 : ∀ x, Meets I' D x ↔ Meets I' x D := fun _ => ⟨Meets.symm, Meets.symm⟩
    have e2 : ∀ x, Meets I x C ↔ Meets I C x := fun _ => ⟨Meets.symm, Meets.symm⟩
    simp only [e1, e2]
    exact h.symm

theorem adj_left {x y : L} {x' y' : L'} (h : Meets I x y) (h' : ¬ Meets I' x' y') :
    Q.w.u x x' * Q.w.u y y' = 0 := by
  classical
  have e := congrArg (fun t => Q.w.u x x' * t * Q.w.u y y') (Q.inter x y')
  simp only [Finset.mul_sum, Finset.sum_mul] at e
  rw [Finset.sum_eq_single y, Finset.sum_eq_zero] at e
  · simpa [mul_assoc, Q.w.idem] using e
  · intro z hz
    have : x' ≠ z := by rintro rfl; exact h' (by simpa using hz)
    rw [Q.w.row_orth x this, zero_mul]
  · intro z _ hz
    rw [mul_assoc, Q.w.col_orth y' hz, mul_zero]
  · intro hy; exact absurd (by simpa using h) hy

theorem adj_zero {x y : L} {x' y' : L'} (h : ¬ (Meets I x y ↔ Meets I' x' y')) :
    Q.w.u x x' * Q.w.u y y' = 0 := by
  by_cases h1 : Meets I x y
  · exact Q.adj_left h1 (fun h2 => h ⟨fun _ => h2, fun _ => h1⟩)
  · exact Q.symm.adj_left (by by_contra h2; exact h ⟨fun a => absurd a h1, fun a => absurd a h2⟩) h1

open Classical in
theorem key_eq (B : L) (D : L') :
    let T : Matrix L L' A := fun c d => Q.w.u B D * Q.w.u c d
    ind A (Same I B) * T + ind A (Cross I B) * T = T * ind A (Same I' D) + T * ind A (Cross I' D) := by
  intro T
  have h0 : ∀ c d, ¬ (Meets I c B ↔ Meets I' d D) → T c d = 0 := by
    intro c d h
    exact Q.adj_zero (fun h' => h ⟨fun a => (h'.1 a.symm).symm, fun a => (h'.2 a.symm).symm⟩)
  ext c d
  simp only [Matrix.add_apply, Matrix.mul_apply, ← Finset.sum_add_distrib]
  by_cases hc : Meets I c B
  · by_cases hd : Meets I' d D
    · have l : ∀ c', ind A (Same I B) c c' * T c' d + ind A (Cross I B) c c' * T c' d =
          (if c' = c then T c d else 0) + if Meets I c c' then T c' d else 0 := by
        intro c'
        by_cases hc' : Meets I c' B
        · by_cases e : c' = c
          · subst e
            obtain ⟨h1, p, h2, h3⟩ := hc
            have s : Same I B c' c' := ⟨h1, h1, p, h3, h2, h2⟩
            have n : ¬ Meets I c' c' := fun h => h.1 rfl
            simp [ind, s, n, Cross]
          · by_cases s : Same I B c c'
            · have s' := s
              obtain ⟨_, _, p, _, h4, h5⟩ := s'
              have n : Meets I c c' := ⟨Ne.symm e, p, h4, h5⟩
              simp [ind, s, n, Cross, e]
            · simp [ind, s, Cross, hc, hc', e]
        · have z := h0 c' d (by simp [hc', hd])
          have e : c' ≠ c := by rintro rfl; exact hc' hc
          simp [z, e]
      have l' : ∀ d', T c d' * ind A (Same I' D) d' d + T c d' * ind A (Cross I' D) d' d =
          (if d' = d then T c d else 0) + if Meets I' d' d then T c d' else 0 := by
        intro c'
        by_cases hc' : Meets I' c' D
        · by_cases e : c' = d
          · subst e
            obtain ⟨h1, p, h2, h3⟩ := hd
            have s : Same I' D c' c' := ⟨h1, h1, p, h3, h2, h2⟩
            have n : ¬ Meets I' c' c' := fun h => h.1 rfl
            simp [ind, s, n, Cross]
          · by_cases s : Same I' D c' d
            · have s' := s
              obtain ⟨_, _, p, _, h4, h5⟩ := s'
              have n : Meets I' c' d := ⟨e, p, h4, h5⟩
              simp [ind, s, n, Cross, e]
            · simp [ind, s, Cross, hd, hc', e]
        · have z := h0 c c' (by simp [hc', hc])
          have e : c' ≠ d := by rintro rfl; exact hc' hd
          simp [z, e]
      rw [Finset.sum_congr rfl fun c' _ => l c', Finset.sum_congr rfl fun c' _ => l' c',
        Finset.sum_add_distrib, Finset.sum_add_distrib]
      congr 1
      · simp
      · have := congrArg (Q.w.u B D * ·) (Q.inter c d)
        simpa [Finset.mul_sum, Finset.sum_filter, T] using this
    · rw [Finset.sum_eq_zero, Finset.sum_eq_zero]
      · intro d' _
        have a1 : ¬ Same I' D d' d := fun h => hd (h.meets).2
        have a2 : ¬ Cross I' D d' d := fun h => hd h.2.1
        simp [ind, a1, a2]
      · intro c' _
        by_cases hc' : Meets I c' B
        · simp [h0 c' d (by simp [hc', hd])]
        · have a1 : ¬ Same I B c c' := fun h => hc' (h.meets).2
          have a2 : ¬ Cross I B c c' := fun h => hc' h.2.1
          simp [ind, a1, a2]
  · rw [Finset.sum_eq_zero, Finset.sum_eq_zero]
    · intro d' _
      by_cases hc' : Meets I' d' D
      · simp [h0 c d' (by simp [hc', hc])]
      · have a1 : ¬ Same I' D d' d := fun h => hc' (h.meets).1
        have a2 : ¬ Cross I' D d' d := fun h => hc' h.1
        simp [ind, a1, a2]
    · intro c' _
      have a1 : ¬ Same I B c c' := fun h => hc (h.meets).1
      have a2 : ¬ Cross I B c c' := fun h => hc h.1
      simp [ind, a1, a2]

open Classical in
/-- `c` goes to a block on `x`. -/
noncomputable def side (I' : P' → L' → Prop) (w : Magic L L' A) (c : L) (x : P') : A :=
  ∑ d with I' x d, w.u c d

variable {k r e : ℕ}

open Classical in
/-- Under the entry `(B, D)`, for `B, c` on `p` and `D, d` on `x`: "`c` goes to a block on `x`"
is the same as "`d` comes from a block on `p`". -/
theorem side_eq (H : Regular I k r e) (H' : Regular I' k r e) (hr : 2 * ((k - 1) * e) < r - 1)
    {B c : L} {D d : L'} {p : P} {x : P'} (hB : I p B) (hc : I p c) (hcB : c ≠ B)
    (hD : I' x D) (hd : I' x d) (hdD : d ≠ D) :
    Q.w.u B D * side I' Q.w c x = Q.w.u B D * side I Q.symm.w d p := by
  have h := clique_step (fun c d => Q.w.u B D * Q.w.u c d) (Same I B) (Cross I B) (Same I' D)
    (Cross I' D) (r - 1) ((k - 1) * e) hr (cross_le H B)
    (fun d => by
      have := cross_le H' D d
      refine le_trans (le_of_eq ?_) this
      congr 1; ext d'; simp only [mem_filter, mem_univ, true_and]
      exact ⟨Cross.symm, Cross.symm⟩)
    (same_sq H B) (same_sq H' D) (same_cross H B) (same_cross H' D) (Q.key_eq B D)
  have h1 : ∑ c', ind A (Same I B) c c' * (Q.w.u B D * Q.w.u c' d) =
      ∑ d', (Q.w.u B D * Q.w.u c d') * ind A (Same I' D) d' d := congrFun (congrFun h c) d
  simp only [ind, ite_mul, one_mul, zero_mul, mul_ite, mul_one, mul_zero] at h1
  have s1 : ∀ c', Same I B c c' ↔ c' ≠ B ∧ I p c' := by
    intro c'
    constructor
    · rintro ⟨_, h2, q, hq, hqc, hqc'⟩
      have : q = p := by by_contra hqp; exact hcB (H.lin q p c B hqp hqc hc hq hB)
      exact ⟨h2, this ▸ hqc'⟩
    · rintro ⟨h2, h3⟩; exact ⟨hcB, h2, p, hB, hc, h3⟩
  have s2 : ∀ c', Same I' D c' d ↔ c' ≠ D ∧ I' x c' := by
    intro c'
    constructor
    · rintro ⟨h2, _, q, hq, hqc', hqd⟩
      have : q = x := by by_contra hqp; exact hdD (H'.lin q x d D hqp hqd hd hq hD)
      exact ⟨h2, this ▸ hqc'⟩
    · rintro ⟨h2, h3⟩; exact ⟨h2, hdD, x, hD, h3, hd⟩
  have e1 : Q.w.u B D * side I Q.symm.w d p =
      ∑ c', if Same I B c c' then Q.w.u B D * Q.w.u c' d else 0 := by
    rw [side, Finset.mul_sum, Finset.sum_filter]
    refine Finset.sum_congr rfl fun c' _ => ?_
    change (if I p c' then Q.w.u B D * Q.w.u c' d else 0) = _
    by_cases hB' : c' = B
    · subst hB'; rw [Q.w.row_orth c' hdD.symm]; simp
    · simp [s1, hB']
  have e2 : Q.w.u B D * side I' Q.w c x =
      ∑ d', if Same I' D d' d then Q.w.u B D * Q.w.u c d' else 0 := by
    rw [side, Finset.mul_sum, Finset.sum_filter]
    refine Finset.sum_congr rfl fun d' _ => ?_
    by_cases hD' : d' = D
    · subst hD'; rw [Q.w.col_orth d' (Ne.symm hcB)]; simp
    · simp [s2, hD']
  rw [e1, e2, h1]

theorem side_star (w : Magic L L' A) (c : L) (x : P') : star (side I' w c x) = side I' w c x := by
  classical
  simp [side, w.star_u]

open Classical in
theorem bl_side (w : Magic L L' A) (c : L) (D : L') (x : P') :
    w.u c D * side I' w c x = if I' x D then w.u c D else 0 := by
  rw [side, Finset.mul_sum]
  split_ifs with h
  · rw [Finset.sum_eq_single D, w.idem]
    · intro d _ hd; exact w.row_orth c hd.symm
    · intro hn; exact absurd (by simpa using h) hn
  · apply Finset.sum_eq_zero
    intro d hd
    exact w.row_orth c (fun e => h (by rw [e]; simpa using hd))

theorem side_idem (w : Magic L L' A) (c : L) (x : P') :
    side I' w c x * side I' w c x = side I' w c x := by
  classical
  conv_lhs => enter [1]; rw [side]
  conv_rhs => rw [side]
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun d hd => ?_
  rw [bl_side, if_pos (by simpa using hd)]

theorem another {P L : Type*} [Fintype P] [Fintype L] {I : P → L → Prop} {k r e : ℕ} (H : Regular I k r e) (hr : 3 ≤ r) (p : P) (B C : L) :
    ∃ D, I p D ∧ D ≠ B ∧ D ≠ C := by
  classical
  by_contra h
  push Not at h
  have : ({B | I p B} : Finset L) ⊆ {B, C} := by
    intro D hD
    have hD : I p D := by simpa using hD
    by_cases hB : D = B
    · simp [hB]
    · simp [h D hD hB]
  have h1 := Finset.card_le_card this
  rw [H.deg] at h1
  have h2 := Finset.card_le_two (a := B) (b := C)
  omega

section build

variable (H : Regular I k r e) (H' : Regular I' k r e) (hr : 2 * ((k - 1) * e) < r - 1) (h3 : 3 ≤ r)
include H H' hr h3

theorem side_same {p : P} {x : P'} {a b c : L} (ha : I p a) (hb : I p b) (hc : I p c)
    (hab : a ≠ b) (hac : a ≠ c) :
    side I' Q.w a x * side I' Q.w b x = side I' Q.w a x * side I' Q.w c x := by
  classical
  conv_lhs => enter [1]; rw [side]
  conv_rhs => enter [1]; rw [side]
  rw [Finset.sum_mul, Finset.sum_mul]
  refine Finset.sum_congr rfl fun D hD => ?_
  have hD : I' x D := by simpa using hD
  obtain ⟨d, hd, hdD, -⟩ := another H' h3 x D D
  rw [Q.side_eq H H' hr ha hb hab.symm hD hd hdD, Q.side_eq H H' hr ha hc hac.symm hD hd hdD]

theorem side_comm {p : P} {x : P'} {a b : L} (ha : I p a) (hb : I p b) (hab : a ≠ b) :
    side I' Q.w a x * side I' Q.w b x = side I' Q.w b x * side I' Q.w a x := by
  obtain ⟨c, hc, hca, hcb⟩ := another H h3 p a b
  have st : ∀ s t, star (side I' Q.w s x * side I' Q.w t x) = side I' Q.w t x * side I' Q.w s x := by
    intro s t; rw [star_mul, side_star, side_star]
  calc _ = side I' Q.w a x * side I' Q.w c x := Q.side_same H H' hr h3 ha hb hc hab hca.symm
    _ = star (side I' Q.w c x * side I' Q.w a x) := (st _ _).symm
    _ = star (side I' Q.w c x * side I' Q.w b x) := by
        rw [Q.side_same H H' hr h3 hc ha hb hca hcb]
    _ = side I' Q.w b x * side I' Q.w c x := st _ _
    _ = _ := Q.side_same H H' hr h3 hb hc ha hcb.symm hab.symm

theorem side_pair {p : P} {x : P'} {a b c d : L} (ha : I p a) (hb : I p b) (hab : a ≠ b)
    (hc : I p c) (hd : I p d) (hcd : c ≠ d) :
    side I' Q.w a x * side I' Q.w b x = side I' Q.w c x * side I' Q.w d x := by
  by_cases hac : a = c
  · subst hac; exact Q.side_same H H' hr h3 ha hb hd hab hcd
  · rw [Q.side_same H H' hr h3 ha hb hc hab hac, Q.side_comm H H' hr h3 ha hc hac]
    exact Q.side_same H H' hr h3 hc ha hd (Ne.symm hac) hcd

end build

open Classical in
/-- The map of points read off from the map of blocks. -/
theorem exists_points (H : Regular I k r e) (H' : Regular I' k r e)
    (hr : 2 * ((k - 1) * e) < r - 1) (h3 : 3 ≤ r) : ∃ U : P → P' → A,
    ∀ p x a b, I p a → I p b → a ≠ b → side I' Q.w a x * side I' Q.w b x = U p x := by
  have h1 : ∀ p : P, ∃ a b : L, I p a ∧ I p b ∧ a ≠ b := by
    intro p
    have : 0 < #(({B | I p B} : Finset L)) := by rw [H.deg]; omega
    obtain ⟨a, ha⟩ := Finset.card_pos.1 this
    obtain ⟨b, hb, hba, -⟩ := another H h3 p a a
    exact ⟨a, b, by simpa using ha, hb, hba.symm⟩
  choose a b ha hb hab using h1
  exact ⟨fun p x => side I' Q.w (a p) x * side I' Q.w (b p) x, fun p x c d hc hd hcd =>
    Q.side_pair H H' hr h3 hc hd hcd (ha p) (hb p) (hab p)⟩

open Classical in
theorem side_sum (H : Regular I' k r e) {a b : L} (h : Meets I a b) :
    ∑ x, side I' Q.w a x * side I' Q.w b x = 1 := by
  have e1 : ∀ x, side I' Q.w a x * side I' Q.w b x =
      ∑ d, ∑ d', if I' x d ∧ I' x d' then Q.w.u a d * Q.w.u b d' else 0 := by
    intro x
    rw [side, side, Finset.sum_mul, Finset.sum_filter]
    refine Finset.sum_congr rfl fun d _ => ?_
    rw [Finset.mul_sum, Finset.sum_filter]
    split_ifs with h
    · simp [h]
    · simp [h]
  have e2 : ∀ d d', ∑ x, (if I' x d ∧ I' x d' then Q.w.u a d * Q.w.u b d' else 0) =
      Q.w.u a d * Q.w.u b d' := by
    intro d d'
    by_cases hm : Meets I' d d'
    · obtain ⟨hne, x, h1, h2⟩ := hm
      rw [Finset.sum_eq_single x]
      · simp [h1, h2]
      · intro y _ hy
        rw [if_neg]
        rintro ⟨h3, h4⟩
        exact hne (H.lin y x d d' hy h3 h1 h4 h2)
      · simp
    · rw [Q.adj_zero (by simp [h, hm])]; simp
  simp_rw [e1]
  rw [Finset.sum_comm]
  simp_rw [Finset.sum_comm (s := (univ : Finset P')), e2, ← Finset.mul_sum, Q.w.row, mul_one, Q.w.row]

include Q in
/-- **From block graphs to geometries.** -/
theorem exists_qsys (H : Regular I k r e) (H' : Regular I' k r e)
    (hr : 2 * ((k - 1) * e) < r - 1) (h3 : 3 ≤ r) : Nonempty (QSys I I' A) := by
  classical
  obtain ⟨U, hU⟩ := Q.exists_points H H' hr h3
  obtain ⟨V, hV⟩ := Q.symm.exists_points H' H hr h3
  have hp : ∀ p : P, ∃ a b : L, I p a ∧ I p b ∧ a ≠ b := by
    intro p
    have : 0 < #(({B | I p B} : Finset L)) := by rw [H.deg]; omega
    obtain ⟨a, ha⟩ := Finset.card_pos.1 this
    obtain ⟨b, hb, hba, -⟩ := another H h3 p a a
    exact ⟨a, b, by simpa using ha, hb, hba.symm⟩
  have hx : ∀ p : P', ∃ a b : L', I' p a ∧ I' p b ∧ a ≠ b := by
    intro p
    have : 0 < #(({B | I' p B} : Finset L')) := by rw [H'.deg]; omega
    obtain ⟨a, ha⟩ := Finset.card_pos.1 this
    obtain ⟨b, hb, hba, -⟩ := another H' h3 p a a
    exact ⟨a, b, by simpa using ha, hb, hba.symm⟩
  have Ustar : ∀ p x, star (U p x) = U p x := by
    intro p x
    obtain ⟨a, b, ha, hb, hab⟩ := hp p
    rw [← hU p x a b ha hb hab, star_mul, side_star, side_star, Q.side_comm H H' hr h3 hb ha hab.symm]
  have Vstar : ∀ x p, star (V x p) = V x p := by
    intro p x
    obtain ⟨a, b, ha, hb, hab⟩ := hx p
    rw [← hV p x a b ha hb hab, star_mul, side_star, side_star,
      Q.symm.side_comm H' H hr h3 hb ha hab.symm]
  have UP : ∀ p x B, I p B → U p x * side I' Q.w B x = U p x := by
    intro p x B hB
    obtain ⟨c, hc, hcB, -⟩ := another H h3 p B B
    rw [← hU p x c B hc hB hcB, mul_assoc, side_idem]
  have VP : ∀ x p D, I' x D → V x p * side I Q.symm.w D p = V x p := by
    intro p x B hB
    obtain ⟨c, hc, hcB, -⟩ := another H' h3 p B B
    rw [← hV p x c B hc hB hcB, mul_assoc, side_idem]
  have Uidem : ∀ p x, U p x * U p x = U p x := by
    intro p x
    obtain ⟨a, b, ha, hb, hab⟩ := hp p
    conv_lhs => rw [← hU p x a b ha hb hab]
    rw [hU p x a b ha hb hab, ← hU p x a b ha hb hab, ← mul_assoc, hU p x a b ha hb hab,
      UP p x a ha, UP p x b hb]
  have Videm : ∀ p x, V p x * V p x = V p x := by
    intro p x
    obtain ⟨a, b, ha, hb, hab⟩ := hx p
    conv_lhs => rw [← hV p x a b ha hb hab]
    rw [hV p x a b ha hb hab, ← hV p x a b ha hb hab, ← mul_assoc, hV p x a b ha hb hab,
      VP p x a ha, VP p x b hb]
  -- each of the two maps is the other one cut down by a side
  have UV : ∀ p x B, I p B → U p x = side I' Q.w B x * V x p := by
    intro p x B hB
    obtain ⟨c, hc, hcB, -⟩ := another H h3 p B B
    rw [← hU p x B c hB hc hcB.symm]
    conv_lhs => enter [1]; rw [side]
    conv_rhs => enter [1]; rw [side]
    rw [Finset.sum_mul, Finset.sum_mul]
    refine Finset.sum_congr rfl fun D hD => ?_
    have hD : I' x D := by simpa using hD
    obtain ⟨d, hd, hdD, -⟩ := another H' h3 x D D
    rw [Q.side_eq H H' hr hB hc hcB hD hd hdD, ← hV x p D d hD hd hdD.symm, ← mul_assoc]
    have := bl_side (I' := I) Q.symm.w D B p
    rw [if_pos hB] at this
    change Q.w.u B D * _ = Q.w.u B D at this
    rw [this]
  have VU : ∀ p x D, I' x D → V x p = side I Q.symm.w D p * U p x := by
    intro p x D hD
    obtain ⟨d, hd, hdD, -⟩ := another H' h3 x D D
    rw [← hV x p D d hD hd hdD.symm]
    conv_lhs => enter [1]; rw [side]
    conv_rhs => enter [1]; rw [side]
    rw [Finset.sum_mul, Finset.sum_mul]
    refine Finset.sum_congr rfl fun B hB => ?_
    have hB : I p B := by simpa using hB
    obtain ⟨c, hc, hcB, -⟩ := another H h3 p B B
    have h1 := Q.side_eq H H' hr hB hc hcB hD hd hdD
    change Q.w.u B D * _ = Q.w.u B D * _
    rw [← h1, ← hU p x B c hB hc hcB.symm, ← mul_assoc, bl_side, if_pos hD]
  have e : ∀ p x, U p x = V x p := by
    intro p x
    obtain ⟨B, -, hB, -, -⟩ := hp p
    obtain ⟨D, -, hD, -, -⟩ := hx x
    have h1 : U p x = V x p * side I' Q.w B x := by
      have := congrArg star (UV p x B hB)
      rwa [Ustar, star_mul, Vstar, side_star] at this
    have h2 : V x p = U p x * side I Q.symm.w D p := by
      have := congrArg star (VU p x D hD)
      rwa [Vstar, star_mul, Ustar, side_star] at this
    have h3 : U p x * V x p = V x p := by
      conv_lhs => rw [h2]
      rw [← mul_assoc, Uidem, ← h2]
    have h4 : V x p * U p x = U p x := by
      conv_lhs => rw [h1]
      rw [← mul_assoc, Videm, ← h1]
    have h5 := congrArg star h3
    rw [star_mul, Ustar, Vstar, h4] at h5
    exact h5
  refine ⟨⟨⟨U, Ustar, Uidem, ?_, ?_⟩, Q.w, ?_⟩⟩
  · intro p
    obtain ⟨a, b, ha, hb, hab⟩ := hp p
    rw [← Q.side_sum H' ⟨hab, p, ha, hb⟩]
    exact Finset.sum_congr rfl fun x _ => (hU p x a b ha hb hab).symm
  · intro x
    obtain ⟨a, b, ha, hb, hab⟩ := hx x
    rw [← Q.symm.side_sum H ⟨hab, x, ha, hb⟩]
    exact Finset.sum_congr rfl fun p _ => (e p x).trans (hV x p a b ha hb hab).symm
  · intro p x B D h
    by_cases hB : I p B
    · have hD : ¬ I' x D := fun hD => h ⟨fun _ => hD, fun _ => hB⟩
      change U p x * Q.w.u B D = 0
      rw [← UP p x B hB, mul_assoc]
      have := congrArg star (bl_side (I' := I') Q.w B D x)
      rw [star_mul, side_star, Q.w.star_u, if_neg hD, star_zero] at this
      rw [this, mul_zero]
    · have hD : I' x D := by by_contra hD; exact h ⟨fun a => absurd a hB, fun a => absurd a hD⟩
      change U p x * Q.w.u B D = 0
      rw [e, ← VP x p D hD, mul_assoc]
      have := congrArg star (bl_side (I' := I) Q.symm.w D B p)
      rw [star_mul, side_star, Q.symm.w.star_u, if_neg hB, star_zero] at this
      change side I Q.symm.w D p * Q.w.u B D = 0 at this
      rw [this, mul_zero]

end QGraph

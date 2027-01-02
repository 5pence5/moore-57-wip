import Mathlib
/-! # A lower bound for the rank of a block matrix

`n` by `n` blocks, diagonal blocks of rank at least `a`, and in every block row the ranks add up to
at most `s`. Then `n * a ^ 2 ≤ s * rank`. The proof uses tensor powers. -/
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
namespace MooreRank
universe u
open Matrix

variable {F : Type*} [Field F]

section basic
variable {m n o p : Type*} [Fintype m] [Fintype n] [Fintype o] [Fintype p]

theorem exists_factor (M : Matrix m n F) :
    ∃ (P : Matrix m (Fin M.rank) F) (Q : Matrix (Fin M.rank) n F), M = P * Q := by
  classical
  let b := Module.finBasisOfFinrankEq F (LinearMap.range M.mulVecLin) (finrank_range_mulVecLin M)
  let z : n → LinearMap.range M.mulVecLin := fun j =>
    ⟨M.mulVecLin (Pi.single j 1), LinearMap.mem_range_self _ _⟩
  refine ⟨of fun i r => (b r : m → F) i, of fun r j => b.repr (z j) r, ?_⟩
  ext i j
  have h := congrArg (fun v : LinearMap.range M.mulVecLin => (v : m → F) i) (b.sum_repr (z j))
  have h1 : ((z j : LinearMap.range M.mulVecLin) : m → F) i = M i j := by
    simp [z]
  simp only [Submodule.coe_sum, Submodule.coe_smul, Finset.sum_apply, Pi.smul_apply,
    smul_eq_mul] at h
  rw [← h1, ← h, Matrix.mul_apply]
  exact Finset.sum_congr rfl fun r _ => mul_comm _ _

theorem rank_add_le' (A B : Matrix m n F) : (A + B).rank ≤ A.rank + B.rank := by
  simp only [← finrank_range_mulVecLin]
  rw [mulVecLin_add]
  exact (Submodule.finrank_mono (LinearMap.range_add_le _ _)).trans
    (Submodule.finrank_add_le_finrank_add_finrank _ _)

theorem rank_sub_le' (A B : Matrix m n F) : A.rank ≤ (A - B).rank + B.rank := by
  simpa using rank_add_le' (A - B) B

theorem rank_neg' (A : Matrix m n F) : (-A).rank = A.rank := by
  simp only [← finrank_range_mulVecLin]
  rw [show (-A).mulVecLin = -A.mulVecLin from by ext; simp [neg_mulVec], LinearMap.range_neg]

theorem left_inverse [DecidableEq n] (A : Matrix m n F) (h : Function.Injective A.mulVecLin) :
    ∃ P : Matrix n m F, P * A = 1 := by
  classical
  obtain ⟨g, hg⟩ := LinearMap.exists_leftInverse_of_injective _ (LinearMap.ker_eq_bot.2 h)
  refine ⟨LinearMap.toMatrix' g, ?_⟩
  have : A = LinearMap.toMatrix' A.mulVecLin := (Matrix.toMatrix'_mulVecLin A).symm
  rw [this, ← LinearMap.toMatrix'_comp, hg, LinearMap.toMatrix'_id]

theorem exists_minor (M : Matrix m n F) :
    ∃ (P : Matrix (Fin M.rank) m F) (Q : Matrix n (Fin M.rank) F), P * M * Q = 1 := by
  classical
  obtain ⟨A, B, h⟩ := exists_factor M
  have hA : Function.Injective A.mulVecLin := by
    rw [← LinearMap.ker_eq_bot, ← Submodule.finrank_eq_zero]
    have h1 := LinearMap.finrank_range_add_finrank_ker A.mulVecLin
    have h2 : M.rank ≤ A.rank := by
      conv_lhs => rw [h]
      exact rank_mul_le_left _ _
    simp only [Module.finrank_fintype_fun_eq_card, Fintype.card_fin] at h1
    rw [finrank_range_mulVecLin] at h1
    omega
  have hB : Function.Injective Bᵀ.mulVecLin := by
    rw [← LinearMap.ker_eq_bot, ← Submodule.finrank_eq_zero]
    have h1 := LinearMap.finrank_range_add_finrank_ker Bᵀ.mulVecLin
    have h2 : M.rank ≤ Bᵀ.rank := by
      rw [rank_transpose]
      conv_lhs => rw [h]
      exact rank_mul_le_right _ _
    simp only [Module.finrank_fintype_fun_eq_card, Fintype.card_fin] at h1
    rw [finrank_range_mulVecLin] at h1
    omega
  obtain ⟨P, hP⟩ := left_inverse _ hA
  obtain ⟨Q, hQ⟩ := left_inverse _ hB
  refine ⟨P, Qᵀ, ?_⟩
  have hQ' : B * Qᵀ = 1 := by rw [← transpose_one, ← hQ, transpose_mul, transpose_transpose]
  calc P * M * Qᵀ = P * (A * B) * Qᵀ := by rw [← h]
    _ = (P * A) * (B * Qᵀ) := by simp only [Matrix.mul_assoc]
    _ = 1 := by rw [hP, hQ', Matrix.one_mul]

theorem le_rank_of_mul [DecidableEq o] {M : Matrix m n F} (P : Matrix o m F) (Q : Matrix n o F)
    (h : IsUnit (P * M * Q).det) : Fintype.card o ≤ M.rank := by
  rw [← rank_of_isUnit _ ((Matrix.isUnit_iff_isUnit_det _).2 h)]
  exact (rank_mul_le_left _ _).trans (rank_mul_le_right _ _)

theorem rank_lower (M : Matrix m n F) (C : Matrix o n F) (D : Matrix o p F) :
    M.rank + D.rank ≤ (fromBlocks M 0 C D).rank := by
  obtain ⟨P, Q, h⟩ := exists_minor M
  obtain ⟨P', Q', h'⟩ := exists_minor D
  have := le_rank_of_mul (M := fromBlocks M 0 C D) (fromBlocks P 0 0 P') (fromBlocks Q 0 0 Q')
    (by simp [fromBlocks_multiply, h, h'])
  simpa using this

theorem rank_corner (B : Matrix m p F) :
    (fromBlocks 0 B 0 0 : Matrix (m ⊕ o) (n ⊕ p) F).rank ≤ B.rank := by
  classical
  have : (fromBlocks 0 B 0 0 : Matrix (m ⊕ o) (n ⊕ p) F) =
      (fromRows 1 0 : Matrix (m ⊕ o) m F) * B * (fromCols 0 1 : Matrix p (n ⊕ p) F) := by
    rw [fromRows_mul, Matrix.mul_fromCols]
    ext (i | i) (j | j) <;> simp
  rw [this]
  exact (rank_mul_le_left _ _).trans (rank_mul_le_right _ _)

theorem rank_blocks (M : Matrix m n F) (B : Matrix m p F) (C : Matrix o n F) (D : Matrix o p F) :
    M.rank + D.rank ≤ (fromBlocks M B C D).rank + B.rank := by
  have h1 := rank_lower M C D
  have h2 := rank_sub_le' (fromBlocks M 0 C D) (fromBlocks 0 (-B) 0 0)
  have h3 := rank_corner (o := o) (n := n) (-B)
  rw [rank_neg'] at h3
  have h4 : fromBlocks M 0 C D - fromBlocks 0 (-B) 0 0 = fromBlocks M B C D := by
    ext (i | i) (j | j) <;> simp
  rw [h4] at h2
  omega

theorem rank_rows (A : Matrix m n F) (B : Matrix o n F) :
    (fromRows A B).rank ≤ A.rank + B.rank := by
  classical
  have h : fromRows A B = (fromRows 1 0 : Matrix (m ⊕ o) m F) * A +
      (fromRows 0 1 : Matrix (m ⊕ o) o F) * B := by
    ext (i | i) j <;> simp [Matrix.mul_apply, one_apply]
  rw [h]
  exact (rank_add_le' _ _).trans (add_le_add (rank_mul_le_right _ _) (rank_mul_le_right _ _))

open Kronecker in
theorem rank_kron_le (A : Matrix m n F) (B : Matrix o p F) :
    (A ⊗ₖ B).rank ≤ A.rank * B.rank := by
  obtain ⟨P, Q, h⟩ := exists_factor A
  obtain ⟨P', Q', h'⟩ := exists_factor B
  have : A ⊗ₖ B = (P ⊗ₖ P') * (Q ⊗ₖ Q') := by rw [← mul_kronecker_mul, ← h, ← h']
  rw [this]
  refine (rank_mul_le_left _ _).trans ((rank_le_card_width _).trans ?_)
  simp

open Kronecker in
theorem le_rank_kron (A : Matrix m n F) (B : Matrix o p F) :
    A.rank * B.rank ≤ (A ⊗ₖ B).rank := by
  obtain ⟨P, Q, h⟩ := exists_minor A
  obtain ⟨P', Q', h'⟩ := exists_minor B
  have := le_rank_of_mul (M := A ⊗ₖ B) (P ⊗ₖ P') (Q ⊗ₖ Q')
    (by rw [← mul_kronecker_mul, ← mul_kronecker_mul, h, h', one_kronecker_one]; simp)
  simpa using this

end basic

/-- the block in block row `i` and block column `j` -/
def blk {ι m n : Type*} (N : Matrix (ι × m) (ι × n) F) (i j : ι) : Matrix m n F :=
  of fun x y => N (i, x) (j, y)

/-- A matrix with `c` by `c` blocks of rank at most `r`, diagonal blocks of rank at least `a`, and
ranks adding up to at most `s` in every block row. -/
def Good (F : Type*) [Field F] (r s a c : ℕ) : Prop :=
  ∃ (ι m n : Type u) (_ : Fintype ι) (_ : Fintype m) (_ : Fintype n) (N : Matrix (ι × m) (ι × n) F),
    N.rank ≤ r ∧ Fintype.card ι = c ∧ (∀ i, a ≤ (blk N i i).rank) ∧
      ∀ i, ∑ j, (blk N i j).rank ≤ s

open Kronecker in
theorem Good.mul {r s a c r' s' a' c' : ℕ} (h : Good.{u} F r s a c) (h' : Good.{u} F r' s' a' c') :
    Good.{u} F (r * r') (s * s') (a * a') (c * c') := by
  obtain ⟨ι, m, n, _, _, _, N, h1, h2, h3, h4⟩ := h
  obtain ⟨ι', m', n', _, _, _, N', h1', h2', h3', h4'⟩ := h'
  let K : Matrix ((ι × ι') × (m × m')) ((ι × ι') × (n × n')) F :=
    (N ⊗ₖ N').submatrix (Equiv.prodProdProdComm _ _ _ _) (Equiv.prodProdProdComm _ _ _ _)
  have hK : ∀ i j, blk K i j = blk N i.1 j.1 ⊗ₖ blk N' i.2 j.2 := fun i j => by
    ext x y; rfl
  refine ⟨ι × ι', m × m', n × n', inferInstance, inferInstance, inferInstance, K, ?_, ?_, ?_, ?_⟩
  · rw [rank_submatrix]
    exact (rank_kron_le _ _).trans (Nat.mul_le_mul h1 h1')
  · rw [Fintype.card_prod, h2, h2']
  · intro i
    rw [hK]
    exact (Nat.mul_le_mul (h3 _) (h3' _)).trans (le_rank_kron _ _)
  · intro i
    calc ∑ j, (blk K i j).rank ≤ ∑ j : ι × ι', (blk N i.1 j.1).rank * (blk N' i.2 j.2).rank :=
          Finset.sum_le_sum fun j _ => by rw [hK]; exact rank_kron_le _ _
      _ = (∑ j, (blk N i.1 j).rank) * ∑ j, (blk N' i.2 j).rank := by
          rw [Finset.sum_mul_sum, Fintype.sum_prod_type]
      _ ≤ s * s' := Nat.mul_le_mul (h4 _) (h4' _)

theorem Good.pow {r s a c : ℕ} (h : Good.{u} F r s a c) : ∀ k : ℕ, Good.{u} F (r ^ (k + 1)) (s ^ (k + 1))
    (a ^ (k + 1)) (c ^ (k + 1))
  | 0 => by simpa using h
  | k + 1 => by simpa only [pow_succ _ (k + 1)] using (h.pow k).mul h

/-- Choose block rows one at a time. -/
theorem greedy {ι m n : Type u} [Fintype ι] [Fintype m] [Fintype n] [Nonempty ι]
    (N : Matrix (ι × m) (ι × n) F) {a s : ℕ} (h3 : ∀ i, a ≤ (blk N i i).rank)
    (h4 : ∀ i, ∑ j, (blk N i j).rank ≤ s) : ∀ t : ℕ,
    ∃ (R S : Type u) (_ : Fintype R) (_ : Fintype S) (f : R → ι × m) (g : S → ι × n),
      ∑ j, (N.submatrix f (fun y => (j, y))).rank ≤ t * s ∧
      (t * a : ℝ) ≤ (N.submatrix f g).rank + t * (t - 1) / 2 * (s / Fintype.card ι)
  | 0 => ⟨PEmpty, PEmpty, inferInstance, inferInstance, PEmpty.elim, PEmpty.elim, by
      have : ∀ j : ι, (N.submatrix PEmpty.elim (fun y : n => (j, y)) : Matrix PEmpty.{u+1} n F).rank = 0 :=
        fun j => Nat.le_zero.1 ((rank_le_card_height _).trans (by simp))
      simp [this], by simp⟩
  | t + 1 => by
    obtain ⟨R, S, _, _, f, g, h5, h6⟩ := greedy N h3 h4 t
    have hc : (0 : ℝ) < Fintype.card ι := by exact_mod_cast Fintype.card_pos
    obtain ⟨j, hj⟩ : ∃ j, ((N.submatrix f (fun y : n => (j, y))).rank : ℝ) ≤
        t * (s / Fintype.card ι) := by
      by_contra! hn
      have h7 : ∑ j : ι, (t * (s / Fintype.card ι) : ℝ) <
          ∑ j, ((N.submatrix f (fun y : n => (j, y))).rank : ℝ) :=
        Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun j _ => hn j
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at h7
      have h8 : ∑ j, ((N.submatrix f (fun y : n => (j, y))).rank : ℝ) ≤ t * s := by
        exact_mod_cast h5
      have h9 : (Fintype.card ι : ℝ) * (t * (s / Fintype.card ι)) = t * s := by field_simp
      linarith
    refine ⟨R ⊕ m, S ⊕ n, inferInstance, inferInstance, Sum.elim f (fun x => (j, x)),
      Sum.elim g (fun y => (j, y)), ?_, ?_⟩
    · have : ∀ j', (N.submatrix (Sum.elim f (fun x => (j, x))) (fun y : n => (j', y))).rank ≤
          (N.submatrix f (fun y => (j', y))).rank + (blk N j j').rank := fun j' => by
        refine le_trans (le_of_eq ?_) (rank_rows _ _)
        congr 1; ext (x | x) y <;> rfl
      refine (Finset.sum_le_sum fun j' _ => this j').trans ?_
      rw [Finset.sum_add_distrib, add_mul, one_mul]
      exact add_le_add h5 (h4 j)
    · have h7 := rank_blocks (N.submatrix f g) (N.submatrix f (fun y : n => (j, y)))
        (N.submatrix (fun x : m => (j, x)) g) (blk N j j)
      have h8 : fromBlocks (N.submatrix f g) (N.submatrix f (fun y : n => (j, y)))
        (N.submatrix (fun x : m => (j, x)) g) (blk N j j) =
          N.submatrix (Sum.elim f (fun x => (j, x))) (Sum.elim g (fun y => (j, y))) := by
        ext (x | x) (y | y) <;> rfl
      rw [h8] at h7
      have h9 := h3 j
      have h10 : ((N.submatrix f g).rank : ℝ) + a ≤
        (N.submatrix (Sum.elim f (fun x => (j, x))) (Sum.elim g (fun y => (j, y)))).rank +
          (N.submatrix f (fun y : n => (j, y))).rank := by exact_mod_cast (by omega)
      push_cast
      nlinarith

theorem Good.linear {r s a c : ℕ} (h : Good.{u} F r s a c) (hc : 0 < c) (t : ℕ) :
    (t * a : ℝ) ≤ r + t * (t - 1) / 2 * (s / c) := by
  obtain ⟨ι, m, n, _, _, _, N, h1, h2, h3, h4⟩ := h
  have : Nonempty ι := Fintype.card_pos_iff.1 (h2 ▸ hc)
  obtain ⟨R, S, _, _, f, g, -, h6⟩ := greedy N h3 h4 t
  have h7 : ((N.submatrix f g).rank : ℝ) ≤ r := by
    exact_mod_cast (rank_submatrix_le _ _ _).trans h1
  rw [h2] at h6
  linarith

theorem Good.a_le {r s a c : ℕ} (h : Good.{u} F r s a c) (hc : 0 < c) : a ≤ s := by
  obtain ⟨ι, m, n, _, _, _, N, h1, h2, h3, h4⟩ := h
  obtain ⟨i⟩ : Nonempty ι := Fintype.card_pos_iff.1 (h2 ▸ hc)
  exact (h3 i).trans ((Finset.single_le_sum (f := fun j => (blk N i j).rank)
    (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)).trans (h4 i))

/-- **The block rank inequality.** -/
theorem Good.bound {r s a c : ℕ} (h : Good.{u} F r s a c) : c * a ^ 2 ≤ r * s := by
  rcases Nat.eq_zero_or_pos c with rfl | hc
  · simp
  rcases Nat.eq_zero_or_pos a with rfl | ha
  · simp
  have hs : 0 < s := ha.trans_le (h.a_le hc)
  have hc' : (0 : ℝ) < c := by exact_mod_cast hc
  have ha' : (0 : ℝ) < a := by exact_mod_cast ha
  have hs' : (0 : ℝ) < s := by exact_mod_cast hs
  have key : ∀ k : ℕ, ((c * a ^ 2 / s : ℝ)) ^ (k + 1) ≤ 2 * (r : ℝ) ^ (k + 1) := fun k => by
    have h1 := (h.pow k).linear (pow_pos hc _) ⌈((c * a / s : ℝ)) ^ (k + 1)⌉₊
    push_cast at h1
    set x : ℝ := (c * a / s : ℝ) ^ (k + 1) with hx
    have hx0 : 0 < x := by positivity
    have h2 := Nat.le_ceil x
    have h3 := Nat.ceil_lt_add_one hx0.le
    set t : ℝ := (⌈x⌉₊ : ℝ)
    have h4 : (a : ℝ) ^ (k + 1) = x * (s ^ (k + 1) / c ^ (k + 1)) := by
      rw [hx, div_pow, mul_pow]; field_simp
    have h5 : ((c * a ^ 2 / s : ℝ)) ^ (k + 1) = x * a ^ (k + 1) := by
      rw [hx, ← mul_pow]; congr 1; ring
    have h6 : (0 : ℝ) < s ^ (k + 1) / c ^ (k + 1) := by positivity
    have h7 : (0 : ℝ) < (a : ℝ) ^ (k + 1) := by positivity
    have h8 : t * (t - 1) * (s ^ (k + 1) / c ^ (k + 1)) ≤ t * a ^ (k + 1) := by
      rw [h4, mul_assoc]
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (by linarith) h6.le) (by linarith)
    have h9 := mul_le_mul_of_nonneg_right h2 h7.le
    rw [h5]; linarith
  have : (c * a ^ 2 / s : ℝ) ≤ r := by
    by_contra! hn
    rcases Nat.eq_zero_or_pos r with rfl | hr
    · have := key 0
      have h0 : (0 : ℝ) < c * a ^ 2 / s := by positivity
      simp at this; linarith
    have hr' : (0 : ℝ) < r := by exact_mod_cast hr
    have h1 : 1 < (c * a ^ 2 / s : ℝ) / r := (one_lt_div hr').2 hn
    obtain ⟨k, hk⟩ := pow_unbounded_of_one_lt 2 h1
    have h2 := key k
    have h3 : ((c * a ^ 2 / s : ℝ) / r) ^ (k + 1) ≤ 2 := by
      rw [div_pow, div_le_iff₀ (by positivity)]; exact h2
    have h4 := pow_le_pow_right₀ h1.le (Nat.le_succ k)
    exact absurd (hk.trans_le (h4.trans h3)) (lt_irrefl _)
  rw [div_le_iff₀ hs'] at this
  exact_mod_cast this

end MooreRank

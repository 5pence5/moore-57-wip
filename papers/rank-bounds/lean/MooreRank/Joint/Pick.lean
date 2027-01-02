import MooreRank.Joint.Chain
import MooreRank.Sign.Gram5
/-! # A basis of the lattice that spans many edges -/
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
namespace MooreRank
open Matrix Finset Equiv

/-- The Cauchy-Binet formula with weights, summed over all lists of columns. -/
theorem cauchy_binet {V : Type*} [Fintype V] [DecidableEq V] {m : ℕ} (X : Matrix (Fin m) V ℝ)
    (y : V → ℝ) : (m.factorial : ℝ) * (X * diagonal y * Xᵀ).det =
      ∑ f : Fin m → V, (X.submatrix id f).det ^ 2 * ∏ i, y (f i) := by
  have h1 : (X * diagonal y * Xᵀ).det =
      ∑ g : Fin m → V, (∏ i, X i (g i) * y (g i)) * (X.submatrix id g).det := by
    have h2 : X * diagonal y * Xᵀ = fun i => ∑ k, (X i k * y k) • (Xᵀ k) := by
      ext i j
      rw [Matrix.mul_apply, Finset.sum_apply]
      exact sum_congr rfl fun k _ => by rw [mul_diagonal]; rfl
    rw [h2]
    change detRowAlternating.toMultilinearMap _ = _
    rw [MultilinearMap.map_sum]
    refine sum_congr rfl fun g _ => ?_
    rw [MultilinearMap.map_smul_univ, smul_eq_mul, ← det_transpose (X.submatrix id g)]
    rfl
  have h3 : ∀ σ : Perm (Fin m), ∑ f : Fin m → V, ((Perm.sign σ : ℤ) : ℝ) *
      (∏ i, X (σ i) (f i)) * ((X.submatrix id f).det * ∏ i, y (f i)) =
        (X * diagonal y * Xᵀ).det := fun σ => by
    rw [h1, ← Equiv.sum_comp (σ.arrowCongr (Equiv.refl V)).symm]
    refine sum_congr rfl fun g _ => ?_
    have e1 : (σ.arrowCongr (Equiv.refl V)).symm g = g ∘ σ := by ext i; simp
    rw [e1]
    have e2 : (X.submatrix id (g ∘ σ)).det = ((Perm.sign σ : ℤ) : ℝ) * (X.submatrix id g).det := by
      have := det_permute' σ (X.submatrix id g)
      rw [← this]; rfl
    have e3 : ∏ i, X (σ i) ((g ∘ σ) i) = ∏ i, X i (g i) := Equiv.prod_comp σ fun i => X i (g i)
    have e4 : ∏ i, y ((g ∘ σ) i) = ∏ i, y (g i) := Equiv.prod_comp σ fun i => y (g i)
    have e5 : ((Perm.sign σ : ℤ) : ℝ) * ((Perm.sign σ : ℤ) : ℝ) = 1 := by
      rcases Int.units_eq_one_or (Perm.sign σ) with h | h <;> simp [h]
    rw [e2, e3, e4, prod_mul_distrib]
    linear_combination (∏ i, X i (g i)) * (X.submatrix id g).det * (∏ i, y (g i)) * e5
  calc (m.factorial : ℝ) * (X * diagonal y * Xᵀ).det =
      ∑ _σ : Perm (Fin m), (X * diagonal y * Xᵀ).det := by
        rw [sum_const, card_univ, Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul]
    _ = _ := by
        rw [← sum_congr rfl fun σ _ => h3 σ, sum_comm]
        refine sum_congr rfl fun f _ => ?_
        rw [← sum_mul, sq, mul_assoc, det_apply']
        rfl

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

noncomputable abbrev re {a b : Type*} (M : Matrix a b ℤ) : Matrix a b ℝ := M.map (Int.cast : ℤ → ℝ)

/-- deleting the columns listed by `t` -/
theorem det_delete {m k : ℕ} {X : Matrix (Fin m) V ℤ} {S : Matrix (Fin m) (Fin m) ℤ}
    (h2 : TT G = Xᵀ * S * X) (h3 : (X * Xᵀ) * S = (975 : ℤ) • 1) (t : Fin k → V)
    (ht : Function.Injective t) :
    (re X * diagonal (fun v => if ∃ i, t i = v then (0 : ℝ) else 1) * (re X)ᵀ).det =
      (re X * (re X)ᵀ).det * (1 - (1 / 975 : ℝ) • (re (TT G)).submatrix t t).det := by
  have e1 : re X * diagonal (fun v => if ∃ i, t i = v then (0 : ℝ) else 1) * (re X)ᵀ =
      re X * (re X)ᵀ - (re X).submatrix id t * ((re X).submatrix id t)ᵀ := by
    ext a b
    rw [Matrix.sub_apply, Matrix.mul_apply, Matrix.mul_apply, Matrix.mul_apply]
    have : ∑ j, (re X).submatrix id t a j * ((re X).submatrix id t)ᵀ j b =
        ∑ v, if ∃ i, t i = v then re X a v * re X b v else 0 := by
      rw [← sum_filter]
      have : univ.filter (fun v => ∃ i, t i = v) = univ.image t := by ext; simp
      rw [this, sum_image fun _ _ _ _ h => ht h]; rfl
    rw [this, ← sum_sub_distrib]
    refine sum_congr rfl fun v _ => ?_
    rw [mul_diagonal]
    by_cases h : ∃ i, t i = v <;> simp [h]
  have e2 : re X * (re X)ᵀ * ((1 / 975 : ℝ) • re S) = 1 := by
    have h := congrArg (fun M : Matrix (Fin m) (Fin m) ℤ => re M) h3
    simp only [re] at h
    rw [map_intCast_mul, map_intCast_mul, transpose_map] at h
    rw [Matrix.mul_smul, h]
    ext i j
    change (1 / 975 : ℝ) * (((975 : ℤ) * (1 : Matrix (Fin m) (Fin m) ℤ) i j : ℤ) : ℝ) = _
    rw [Int.cast_mul, Matrix.one_apply, Matrix.one_apply]
    by_cases h : i = j <;> simp [h]
  have e3 : re X * (re X)ᵀ - (re X).submatrix id t * ((re X).submatrix id t)ᵀ =
      (re X * (re X)ᵀ) * (1 + (-((1 / 975 : ℝ) • re S) * (re X).submatrix id t) *
        ((re X).submatrix id t)ᵀ) := by
    rw [Matrix.mul_add, Matrix.mul_one, Matrix.mul_assoc (-_), ← Matrix.mul_assoc _ (-_),
      Matrix.mul_neg, e2, Matrix.neg_mul, Matrix.one_mul, sub_eq_add_neg]
  rw [e1, e3, det_mul, det_one_add_mul_comm]
  congr 2
  have e4 : (re (TT G)).submatrix t t =
      ((re X).submatrix id t)ᵀ * re S * (re X).submatrix id t := by
    have h : re (TT G) = (re X)ᵀ * re S * re X := by
      simp only [re]; rw [h2, map_intCast_mul, map_intCast_mul, transpose_map]
    rw [h]; rfl
  rw [e4, sub_eq_add_neg, Matrix.neg_mul, Matrix.mul_neg, Matrix.smul_mul, Matrix.mul_smul,
    Matrix.mul_assoc]

/-- twice the number of edges spanned by a list -/
def ed (G : SimpleGraph V) [DecidableRel G.Adj] {m : ℕ} (f : Fin m → V) : ℕ :=
  (univ.filter fun x : V × V => G.Adj x.1 x.2 ∧ (∃ i, f i = x.1) ∧ ∃ i, f i = x.2).card

theorem pick (hG : Moore G 57) [Nonempty V] {m : ℕ} {X : Matrix (Fin m) V ℤ}
    {S : Matrix (Fin m) (Fin m) ℤ} (h2 : TT G = Xᵀ * S * X)
    (h3 : (X * Xᵀ) * S = (975 : ℤ) • 1) (hD : 0 < (X * Xᵀ).det) :
    ∃ f : Fin m → V, (X.submatrix id f).det ≠ 0 ∧ 39723 ≤ ed G f := by
  by_contra hcon
  push Not at hcon
  set D : ℝ := (re X * (re X)ᵀ).det with hDd
  have hD' : 0 < D := by
    have : D = (((X * Xᵀ).det : ℤ) : ℝ) := by
      rw [Int.cast_det, map_intCast_mul, transpose_map]
    rw [this]; exact_mod_cast hD
  set w : (Fin m → V) → ℝ := fun f => ((re X).submatrix id f).det ^ 2 with hw
  have hw0 : ∀ f, 0 ≤ w f := fun f => sq_nonneg _
  have hmf : (0 : ℝ) < m.factorial := by exact_mod_cast m.factorial_pos
  have s0 : ∑ f, w f = m.factorial * D := by
    have := cauchy_binet (re X) (fun _ => 1)
    simp only [prod_const_one, mul_one, diagonal_one, Matrix.mul_one] at this
    exact this.symm
  have sT : ∀ {k : ℕ} (t : Fin k → V), Function.Injective t →
      ∑ f, w f * (if ∀ i, ∀ j, t j ≠ f i then 1 else 0) =
        m.factorial * D * (1 - (1 / 975 : ℝ) • (re (TT G)).submatrix t t).det := fun t ht => by
    have := cauchy_binet (re X) (fun v => if ∃ i, t i = v then (0 : ℝ) else 1)
    rw [det_delete h2 h3 t ht, ← mul_assoc] at this
    rw [this]
    refine sum_congr rfl fun f _ => ?_
    congr 1
    by_cases h : ∀ i, ∀ j, t j ≠ f i
    · rw [ite_eq_left h, prod_eq_one]
      intro i _; rw [ite_eq_right]; rintro ⟨j, hj⟩; exact h i j hj
    · rw [ite_eq_right h]
      push Not at h
      obtain ⟨i, j, hj⟩ := h
      exact (prod_eq_zero (mem_univ i) (by rw [ite_eq_left ⟨j, hj⟩])).symm
  have s1 : ∀ p, ∑ f, w f * (if ∀ i, p ≠ f i then 1 else 0) = m.factorial * D * (519 / 975) :=
    fun p => by
      have := sT (fun _ : Fin 1 => p) (fun _ _ _ => Subsingleton.elim _ _)
      rw [det_unique] at this
      simp only [Matrix.sub_apply, Matrix.smul_apply, submatrix_apply, map_apply, TT_val,
        Matrix.one_apply_eq, G.irrefl, ite_true, ite_false, forall_const] at this
      rw [this]; norm_num
  have s2 : ∀ p q, G.Adj p q → ∑ f, w f * (if (∀ i, p ≠ f i) ∧ ∀ i, q ≠ f i then 1 else 0) =
      m.factorial * D * (265265 / 950625) := fun p q hpq => by
    have := sT ![p, q] (by
      intro x y h
      fin_cases x <;> fin_cases y <;> simp [hpq.ne, hpq.ne.symm] at h ⊢)
    rw [det_fin_two] at this
    simp only [Matrix.sub_apply, Matrix.smul_apply, submatrix_apply, map_apply, TT_val,
      Matrix.one_apply, cons_val_zero, cons_val_one, Fin.forall_fin_two, hpq, hpq.symm, hpq.ne,
      hpq.ne.symm, G.irrefl, ite_true, ite_false] at this
    have e : ∀ f : Fin m → V, ((∀ i, p ≠ f i) ∧ ∀ i, q ≠ f i) ↔ ∀ i, p ≠ f i ∧ q ≠ f i :=
      fun f => forall_and.symm
    simp only [e]
    rw [this]; norm_num
  have s3 : ∀ p q, G.Adj p q → ∑ f, w f * (if (∃ i, f i = p) ∧ ∃ i, f i = q then 1 else 0) =
      m.factorial * D * (203840 / 950625) := fun p q hpq => by
    have e : ∀ f : Fin m → V, (if (∃ i, f i = p) ∧ ∃ i, f i = q then (1 : ℝ) else 0) =
        1 - (if ∀ i, p ≠ f i then 1 else 0) - (if ∀ i, q ≠ f i then 1 else 0) +
          (if (∀ i, p ≠ f i) ∧ ∀ i, q ≠ f i then 1 else 0) := fun f => by
      have a1 : ∀ p, (∃ i, f i = p) ↔ ¬ ∀ i, p ≠ f i := fun p => by
        push Not; exact exists_congr fun i => eq_comm
      have a2 : ∀ (P Q : Prop) [Decidable P] [Decidable Q],
          (if ¬ P ∧ ¬ Q then (1 : ℝ) else 0) = 1 - (if P then 1 else 0) - (if Q then 1 else 0) +
            (if P ∧ Q then 1 else 0) := fun P Q _ _ => by
        by_cases h : P <;> by_cases h' : Q <;> simp [h, h']
      rw [← a2]
      exact if_congr (and_congr (a1 p) (a1 q)) rfl rfl
    simp only [e, mul_add, mul_sub, mul_one, sum_add_distrib, sum_sub_distrib]
    rw [s0, s1, s1, s2 p q hpq]; ring
  have s4 : ∑ f, w f * (ed G f : ℝ) = m.factorial * D * (185250 * (203840 / 950625)) := by
    have e : ∀ f : Fin m → V, (ed G f : ℝ) = ∑ x ∈ univ.filter (fun x : V × V => G.Adj x.1 x.2),
        if (∃ i, f i = x.1) ∧ ∃ i, f i = x.2 then (1 : ℝ) else 0 := fun f => by
      rw [sum_boole, filter_filter]; rfl
    simp only [e, mul_sum]
    rw [sum_comm, sum_congr rfl fun x hx => s3 x.1 x.2 (mem_filter.1 hx).2, sum_const,
      nsmul_eq_mul]
    have : (univ.filter fun x : V × V => G.Adj x.1 x.2).card = 185250 := by
      rw [card_filter, Fintype.sum_prod_type]
      have : ∀ p, (∑ q, if G.Adj p q then 1 else 0) = 57 := fun p => by
        have h := hG.regular p
        rw [← G.card_neighborFinset_eq_degree, G.neighborFinset_eq_filter] at h
        rw [← card_filter, h]
      simp only [this]; rw [sum_const, card_univ, hG.card]; rfl
    rw [this]; push_cast; ring
  have s5 : ∑ f, w f * (ed G f : ℝ) ≤ ∑ f, w f * 39722 := by
    refine sum_le_sum fun f _ => ?_
    by_cases h : (X.submatrix id f).det = 0
    · have : w f = 0 := by
        have h1 : ((re X).submatrix id f).det = (((X.submatrix id f).det : ℤ) : ℝ) := by
          rw [Int.cast_det]; rfl
        simp only [hw]; rw [h1, h]; simp
      rw [this, zero_mul, zero_mul]
    · refine mul_le_mul_of_nonneg_left ?_ (hw0 f)
      have := hcon f h
      exact_mod_cast Nat.lt_succ_iff.1 this
  rw [s4, ← sum_mul, s0] at s5
  have : 0 < (m.factorial : ℝ) * D := by positivity
  nlinarith

end MooreRank

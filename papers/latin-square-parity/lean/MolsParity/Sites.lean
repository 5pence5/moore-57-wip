import MolsParity.Sign
import MolsParity.Span

/-!
# Arrays with replaceable linear pieces

Both constructions in this development produce arrays that contain many disjoint copies of a
linear array. Each copy may use its own injective map `a`, and the copies change the parity vector
independently. This file proves that every parity vector then occurs.
-/

open Equiv Equiv.Perm Matrix

namespace MolsParity

/-! ### A spanning set over `F₂` -/

theorem exists_sum_of_span {V ι : Type*} [AddCommGroup V] [Module (ZMod 2) V]
    [FiniteDimensional (ZMod 2) V] [Fintype ι] {D : Set V} (h0 : (0 : V) ∈ D)
    (hD : Submodule.span (ZMod 2) D = ⊤) (hι : Module.finrank (ZMod 2) V ≤ Fintype.card ι)
    (v : V) : ∃ d : ι → V, (∀ t, d t ∈ D) ∧ ∑ t, d t = v := by
  classical
  obtain ⟨b, hbD, hbs, hbi⟩ := exists_linearIndependent (ZMod 2) D
  let B := Module.Basis.mk hbi (by rw [Subtype.range_coe, hbs, hD])
  have : Fintype b := FiniteDimensional.fintypeBasisIndex B
  rw [Module.finrank_eq_card_basis B] at hι
  obtain ⟨φ⟩ := Function.Embedding.nonempty_of_card_le hι
  refine ⟨Function.extend φ (fun i => B.repr v i • B i) 0, fun t => ?_, ?_⟩
  · by_cases ht : ∃ i, φ i = t
    · obtain ⟨i, rfl⟩ := ht
      rw [φ.injective.extend_apply]
      have h2 : ∀ z : ZMod 2, z = 0 ∨ z = 1 := by decide
      rcases h2 (B.repr v i) with h | h
      · rw [h, zero_smul]; exact h0
      · rw [h, one_smul, Module.Basis.mk_apply]; exact hbD i.2
    · rw [Function.extend_apply' _ _ _ ht]; exact h0
  · conv_rhs => rw [← B.sum_repr v]
    symm
    apply Finset.sum_of_injOn φ φ.injective.injOn (by simp)
    · intro t _ ht
      rw [Function.extend_apply' _ _ _ (by simpa using ht)]; rfl
    · intro i _
      rw [φ.injective.extend_apply]

/-! ### The arrays -/

section
variable {F Q ι S : Type*} [Field F] {k : ℕ}

/-- An array with fixed rows `Q` and, for each `t : ι`, a copy of the linear array `L(a t)`
whose symbols in column `i` are renamed by `g t i`. -/
def siteArray (B : Q → Fin k → S) (g : ι → Fin k → F → S) (a : ι → (Fin k ↪ F)) :
    Q ⊕ ι × (Fin 2 → F) → Fin k → S
  | .inl q, i => B q i
  | .inr (t, x), i => g t i (x 0 + a t i * x 1)

/-- The matrix of `(x, y) ↦ (x + a_i y, x + a_j y)`. -/
def pairGL (a : Fin k ↪ F) {i j : Fin k} (h : i ≠ j) : GL (Fin 2) F :=
  GeneralLinearGroup.mkOfDetNeZero !![1, a i; 1, a j] (by
    rw [det_fin_two_of, one_mul, mul_one, sub_ne_zero]
    exact fun h' => h (a.injective h').symm)

theorem pairGL_det (a : Fin k ↪ F) {i j : Fin k} (h : i ≠ j) :
    (pairGL a h : Matrix (Fin 2) (Fin 2) F).det = a j - a i := by
  change det !![1, a i; 1, a j] = _
  rw [det_fin_two_of]; ring

theorem pairGL_apply (a : Fin k ↪ F) {i j : Fin k} (h : i ≠ j) (x : Fin 2 → F) :
    glPerm (pairGL a h) x 0 = x 0 + a i * x 1 ∧ glPerm (pairGL a h) x 1 = x 0 + a j * x 1 := by
  change (!![1, a i; 1, a j] *ᵥ x) 0 = _ ∧ (!![1, a i; 1, a j] *ᵥ x) 1 = _
  constructor
  · change ∑ m, _ * x m = _
    rw [Fin.sum_univ_two]
    change 1 * x 0 + a i * x 1 = _
    rw [one_mul]
  · change ∑ m, _ * x m = _
    rw [Fin.sum_univ_two]
    change 1 * x 0 + a j * x 1 = _
    rw [one_mul]

variable [Fintype F] [DecidableEq F]

theorem par_pairGL (hF : ringChar F ≠ 2) (a : Fin k ↪ F) {i j : Fin k} (h : i ≠ j) :
    par (glPerm (pairGL a h)) = qr (a j - a i) := by
  unfold par qr
  rw [← pairGL_det a h, ← sign_glPerm hF]
  have h1 : ∀ z : ℤˣ, z = 1 ↔ (z : ℤ) = 1 := fun z => Units.val_eq_one.symm
  simp only [h1]

variable [Fintype Q] [DecidableEq Q] [Fintype ι] [DecidableEq ι] [Fintype S] [DecidableEq S]

/-- Changing the maps `a t` changes the parity vector by the sum of the separate changes. -/
theorem par_siteArray (hF : ringChar F ≠ 2) (B : Q → Fin k → S) (g : ι → Fin k → F → S)
    (hA : ∀ a : ι → (Fin k ↪ F), IsOA (siteArray B g a))
    (e : S × S ≃ Q ⊕ ι × (Fin 2 → F)) (a a₀ : ι → (Fin k ↪ F)) (p : Pairs k) :
    par (e.trans (Equiv.ofBijective _ (hA a p.1.1 p.1.2 p.2.ne))) =
      par (e.trans (Equiv.ofBijective _ (hA a₀ p.1.1 p.1.2 p.2.ne))) +
        ∑ t, (resVec (a t) - resVec (a₀ t)) p := by
  let hij : p.1.1 ≠ p.1.2 := p.2.ne
  let H : Perm (Q ⊕ ι × (Fin 2 → F)) := Equiv.sumCongr 1
    (prodCongrRight fun t => (glPerm (pairGL (a₀ t) hij))⁻¹ * glPerm (pairGL (a t) hij))
  have h1 : Equiv.ofBijective _ (hA a p.1.1 p.1.2 hij) =
      H.trans (Equiv.ofBijective _ (hA a₀ p.1.1 p.1.2 hij)) := by
    ext1 r
    rcases r with q | ⟨t, x⟩
    · rfl
    · let y := ((glPerm (pairGL (a₀ t) hij))⁻¹ * glPerm (pairGL (a t) hij)) x
      have hy : glPerm (pairGL (a₀ t) hij) y = glPerm (pairGL (a t) hij) x := by
        exact (glPerm (pairGL (a₀ t) hij)).apply_symm_apply _
      have h2 := pairGL_apply (a₀ t) hij y
      rw [hy] at h2
      have h3 := pairGL_apply (a t) hij x
      change (g t _ (x 0 + a t _ * x 1), g t _ (x 0 + a t _ * x 1)) =
        (g t _ (y 0 + a₀ t _ * y 1), g t _ (y 0 + a₀ t _ * y 1))
      rw [← h2.1, ← h2.2, ← h3.1, ← h3.2]
  have h4 : e.trans (Equiv.ofBijective _ (hA a p.1.1 p.1.2 hij)) =
      (e.symm.permCongr H).trans (e.trans (Equiv.ofBijective _ (hA a₀ p.1.1 p.1.2 hij))) := by
    rw [h1]; ext1 r; simp [Equiv.permCongr_apply]
  rw [h4, par_trans, par_permCongr, add_comm]
  congr 1
  rw [par_sumCongr, par_one, zero_add, par_prodCongrRight]
  refine Finset.sum_congr rfl fun t _ => ?_
  have h5 : ∀ σ : Perm (Fin 2 → F), par σ⁻¹ = par σ := fun σ => par_symm σ
  have h6 : ∀ x y : ZMod 2, x + y = y - x := by decide
  rw [par_mul, h5, par_pairGL hF, par_pairGL hF, h6]
  rfl

end

/-! ### Passing to `Fin n` -/

theorem exists_OA_of_array {R S : Type*} [Fintype R] [Fintype S] [DecidableEq R] [DecidableEq S]
    {k n : ℕ} (hn : Fintype.card S = n) (A : R → Fin k → S) (hA : IsOA A) (e : S × S ≃ R) :
    ∃ B : OA k n, ∀ p, B.parityVector p =
      par (e.trans (Equiv.ofBijective _ (hA p.1.1 p.1.2 p.2.ne))) := by
  let φ : S ≃ Fin n := Fintype.equivFinOfCardEq hn
  let Φ : S × S ≃ Fin n × Fin n := φ.prodCongr φ
  have hB : IsOA fun (r : Fin n × Fin n) i => φ (A (e (Φ.symm r)) i) := fun i j hij =>
    (Φ.symm.trans (e.trans ((Equiv.ofBijective _ (hA i j hij)).trans Φ))).bijective
  refine ⟨⟨_, hB⟩, fun p => ?_⟩
  rw [← par_permCongr Φ]
  unfold OA.parityVector
  congr 1
  exact Equiv.ext fun r => rfl

/-- **Main step.** If the array has at least `k choose 2` replaceable linear pieces, and
`k + 2 ≤ |F|`, then every vector is the parity vector of an orthogonal array of the same order. -/
theorem exists_parityVector {F Q ι S : Type*} [Field F] [Fintype F] [DecidableEq F]
    [Fintype Q] [DecidableEq Q] [Fintype ι] [DecidableEq ι] [Fintype S] [DecidableEq S]
    {k n : ℕ} (hF : ringChar F ≠ 2) (hk2 : 2 ≤ k) (hk : k + 2 ≤ Fintype.card F)
    (hn : Fintype.card S = n) (hι : Fintype.card (Pairs k) ≤ Fintype.card ι)
    (B : Q → Fin k → S) (g : ι → Fin k → F → S)
    (hA : ∀ a : ι → (Fin k ↪ F), IsOA (siteArray B g a)) (v : Pairs k → ZMod 2) :
    ∃ A : OA k n, A.parityVector = v := by
  obtain ⟨a₀⟩ : Nonempty (Fin k ↪ F) :=
    Function.Embedding.nonempty_of_card_le (by rw [Fintype.card_fin]; omega)
  let e : S × S ≃ Q ⊕ ι × (Fin 2 → F) :=
    (Equiv.ofBijective _ (hA (fun _ => a₀) ⟨0, by omega⟩ ⟨1, by omega⟩ (by simp))).symm
  let v₀ : Pairs k → ZMod 2 := fun p =>
    par (e.trans (Equiv.ofBijective _ (hA (fun _ => a₀) p.1.1 p.1.2 p.2.ne)))
  obtain ⟨d, hd, hdv⟩ := exists_sum_of_span (ι := ι) (D := Set.range
    fun a : Fin k ↪ F => resVec a - resVec a₀) ⟨a₀, sub_self _⟩ (span_resVec hF hk a₀)
    (by rw [Module.finrank_fintype_fun_eq_card]; exact hι) (v - v₀)
  choose a ha using hd
  obtain ⟨A, hAp⟩ := exists_OA_of_array hn _ (hA a) e
  refine ⟨A, funext fun p => ?_⟩
  rw [hAp, par_siteArray hF B g hA e a (fun _ => a₀), ← Finset.sum_apply]
  simp only [ha, hdv]
  simp [v₀]

end MolsParity

import GenMoore.NoFree
import Mathlib.GroupTheory.Sylow

/-! # Strongly regular graphs: no free symmetry of order `p r`

`A` is an integer matrix with constant row sum `k` and `(A - s)(A - t) = m J`. If a prime `p` divides
`k - s`, another prime `r` divides `k - t`, and neither divides `s - t`, then no permutation that commutes
with `A` has all its cycles of length `p r`. -/

set_option autoImplicit false

namespace GenMoore

open Matrix Finset Module Polynomial

variable {V : Type*} [Fintype V] [DecidableEq V] {A : Matrix V V ℤ} {k s t m : ℤ}

/-- Row sums `k` and `(A - s)(A - t) = m J`. -/
structure TwoValue (k s t m : ℤ) (A : Matrix V V ℤ) : Prop where
  row : ∀ x, ∑ y, A x y = k
  sq : ∀ x y, ∑ z, A x z * A z y = (s + t) * A x y - (if x = y then s * t else 0) + m

theorem TwoValue.act_sq {K : Type*} [Field K] (h : TwoValue k s t m A) (v : V → K) :
    act (aeval A ((X - C s) * (X - C t) : ℤ[X])) v = fun _ => (m : K) * ∑ y, v y := by
  have e : aeval A ((X - C s) * (X - C t) : ℤ[X]) = Matrix.of fun _ _ => m := by
    ext x y
    have h1 := h.sq x y
    have h2 : aeval A ((X - C s) * (X - C t) : ℤ[X]) =
        A * A - (s + t) • A + (s * t) • (1 : Matrix V V ℤ) := by
      simp only [map_mul, map_sub, aeval_X, aeval_C, Algebra.algebraMap_eq_smul_one]
      rw [sub_mul, mul_sub, mul_sub, smul_mul_assoc, smul_mul_assoc, one_mul, one_mul, mul_smul_comm, mul_one,
        smul_smul, add_smul]
      abel
    rw [h2, Matrix.add_apply, Matrix.sub_apply, Matrix.mul_apply, h1, smul_one_entry, Matrix.smul_apply,
      smul_eq_mul, Matrix.of_apply]
    split_ifs <;> ring
  rw [e]; funext x
  rw [act_apply, mul_sum]; rfl

theorem TwoValue.annih (h : TwoValue k s t m A) :
    aeval A ((X - C k) * ((X - C s) * (X - C t)) : ℤ[X]) = 0 := by
  have e : aeval A ((X - C s) * (X - C t) : ℤ[X]) = Matrix.of fun _ _ => m := by
    ext x y
    have h1 := congrFun (h.act_sq (K := ℚ) (Pi.single y 1)) x
    rw [act_apply] at h1
    simp [Pi.single_apply] at h1
    rw [Matrix.of_apply]; simpa using h1
  rw [map_mul, e]
  ext x y
  simp only [map_sub, aeval_X, aeval_C, Algebra.algebraMap_eq_smul_one, Matrix.mul_apply, Matrix.sub_apply,
    smul_one_entry, Matrix.of_apply, sub_mul, sum_sub_distrib, ← sum_mul, h.row]
  simp

theorem TwoValue.const (h : TwoValue k s t m A) (hs : k ≠ s) (ht : k ≠ t) {v : V → ℚ}
    (hv : act (aeval A (X - C k : ℤ[X])) v = 0) (x y : V) : v x = v y := by
  have h1 := h.act_sq v
  rw [act_linear, sub_eq_zero] at hv
  have h2 : act (aeval A ((X - C s) * (X - C t) : ℤ[X])) v = (((k : ℚ) - s) * (k - t)) • v := by
    have h3 : act (aeval A (X - C t : ℤ[X])) v = ((k : ℚ) - t) • v := by rw [act_linear, hv, ← sub_smul]
    have h4 : act (aeval A (X - C s : ℤ[X])) v = ((k : ℚ) - s) • v := by rw [act_linear, hv, ← sub_smul]
    rw [map_mul, act_mul, h3, map_smul, h4, smul_smul, mul_comm]
  rw [h2] at h1
  have h3 := congrFun h1 x
  have h4 := congrFun h1 y
  have h5 : (((k : ℚ) - s) * (k - t)) ≠ 0 :=
    mul_ne_zero (sub_ne_zero.2 (by exact_mod_cast hs)) (sub_ne_zero.2 (by exact_mod_cast ht))
  exact mul_left_cancel₀ h5 (h3.trans h4.symm)

/-- The value `k` adds one dimension. -/
theorem TwoValue.plus [Nonempty V] (h : TwoValue k s t m A) (hs : k ≠ s) (ht : k ≠ t) {τ : Equiv.Perm V}
    (hτ : ∀ x y, A (τ x) (τ y) = A x y) :
    finrank ℚ (sol ℚ (aeval A ((X - C k) * (X - C s) : ℤ[X])) τ) =
      1 + finrank ℚ (sol ℚ (aeval A (X - C s : ℤ[X])) τ) := by
  have hck' : ((k : ℚ) - s) ≠ 0 := by rw [sub_ne_zero]; exact_mod_cast hs
  have hm : ∀ v : V → ℚ, act (aeval A ((X - C k) * (X - C s) : ℤ[X])) v =
      act (aeval A (X - C k : ℤ[X])) (act (aeval A (X - C s : ℤ[X])) v) := fun v => by
    rw [map_mul, act_mul]
  have hm' : ∀ v : V → ℚ, act (aeval A ((X - C k) * (X - C s) : ℤ[X])) v =
      act (aeval A (X - C s : ℤ[X])) (act (aeval A (X - C k : ℤ[X])) v) := fun v => by
    rw [mul_comm, map_mul, act_mul]
  have hinv : ∀ c : ℤ, ∀ v ∈ twist ℚ τ 1, act (aeval A (X - C c : ℤ[X])) v ∈ twist ℚ τ 1 :=
    fun c v hv => by
      rw [act_linear]; exact Submodule.sub_mem _ (act_mem hτ hv) (Submodule.smul_mem _ _ hv)
  have hinf : sol ℚ (aeval A (X - C k : ℤ[X])) τ ⊓ sol ℚ (aeval A (X - C s : ℤ[X])) τ = ⊥ := by
    rw [eq_bot_iff]
    rintro v ⟨h1, h2⟩
    have h1' := (mem_sol.1 h1).1
    have h2' := (mem_sol.1 h2).1
    rw [act_linear, sub_eq_zero] at h1' h2'
    have h3 : ((k : ℚ) - s) • v = 0 := by rw [sub_smul, ← h1', ← h2', sub_self]
    exact (smul_eq_zero.1 h3).resolve_left hck'
  have hsup : sol ℚ (aeval A (X - C k : ℤ[X])) τ ⊔ sol ℚ (aeval A (X - C s : ℤ[X])) τ =
      sol ℚ (aeval A ((X - C k) * (X - C s) : ℤ[X])) τ := by
    refine le_antisymm (sup_le ?_ ?_) ?_
    · rintro v ⟨h1, h2⟩
      refine ⟨?_, h2⟩
      change act _ v = 0
      rw [hm', show act (aeval A (X - C k : ℤ[X])) v = 0 from h1, map_zero]
    · rintro v ⟨h1, h2⟩
      refine ⟨?_, h2⟩
      change act _ v = 0
      rw [hm, show act (aeval A (X - C s : ℤ[X])) v = 0 from h1, map_zero]
    · rintro v ⟨h1, h2⟩
      have h1' : act _ v = 0 := h1
      have e : v = ((k : ℚ) - s)⁻¹ • act (aeval A (X - C s : ℤ[X])) v +
          (-((k : ℚ) - s)⁻¹) • act (aeval A (X - C k : ℤ[X])) v := by
        rw [act_linear, act_linear, neg_smul, ← sub_eq_add_neg, ← smul_sub, sub_sub_sub_cancel_left,
          ← sub_smul, smul_smul, inv_mul_cancel₀ hck', one_smul]
      rw [e]
      refine Submodule.add_mem_sup (Submodule.smul_mem _ _ ⟨?_, hinv _ _ h2⟩)
        (Submodule.smul_mem _ _ ⟨?_, hinv _ _ h2⟩)
      · change act _ (act _ v) = 0; rw [← hm, h1']
      · change act _ (act _ v) = 0; rw [← hm', h1']
  have hone : finrank ℚ (sol ℚ (aeval A (X - C k : ℤ[X])) τ) = 1 := by
    obtain ⟨x₀⟩ := ‹Nonempty V›
    have m1 : (fun _ => (1 : ℚ)) ∈ sol ℚ (aeval A (X - C k : ℤ[X])) τ := by
      refine mem_sol.2 ⟨?_, fun _ => rfl⟩
      rw [act_linear, sub_eq_zero]; funext x
      have := congrArg (Int.cast : ℤ → ℚ) (h.row x)
      push_cast at this
      rw [act_apply]; simp [this]
    have ne : (⟨_, m1⟩ : sol ℚ (aeval A (X - C k : ℤ[X])) τ) ≠ 0 := fun h0 =>
      one_ne_zero (congrFun (congrArg Subtype.val h0) x₀)
    refine (finrank_eq_one_iff_of_ne_zero' _ ne).2 fun w => ⟨w.1 x₀, Subtype.ext (funext fun x => ?_)⟩
    have := h.const hs ht (mem_sol.1 w.2).1 x₀ x
    simpa using this
  have h4 := Submodule.finrank_sup_add_finrank_inf_eq (sol ℚ (aeval A (X - C k : ℤ[X])) τ)
    (sol ℚ (aeval A (X - C s : ℤ[X])) τ)
  rw [hinf, hsup, finrank_bot, hone, add_zero] at h4
  exact h4

/-- **No free symmetry of order `p r`.** -/
theorem TwoValue.no_free (h : TwoValue k s t m A) (hs : k ≠ s) (ht : k ≠ t) [Nonempty V] {p r : ℕ}
    (hp : p.Prime) (hr : r.Prime) (hps : (p : ℤ) ∣ k - s) (hrt : (r : ℤ) ∣ k - t)
    (hp' : ¬ (p : ℤ) ∣ s - t) (hr' : ¬ (r : ℤ) ∣ s - t)
    {σ : Equiv.Perm V} (hσ : Semiregular σ) (hA : ∀ x y, A (σ x) (σ y) = A x y)
    (ho : orderOf σ = p * r) : False := by
  have hAj : ∀ j x y, A ((σ ^ j) x) ((σ ^ j) y) = A x y := fun j => by
    induction j with
    | zero => intro x y; rfl
    | succ j ih => intro x y; rw [pow_succ', Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, hA, ih]
  have oσr : orderOf (σ ^ r) = p := by
    rw [orderOf_pow_of_dvd hr.ne_zero (ho ▸ dvd_mul_left r p), ho, Nat.mul_div_cancel _ hr.pos]
  have oσp : orderOf (σ ^ p) = r := by
    rw [orderOf_pow_of_dvd hp.ne_zero (ho ▸ dvd_mul_right p r), ho, Nat.mul_div_cancel_left _ hp.pos]
  have hpZ := Nat.prime_iff_prime_int.1 hp
  have hrZ := Nat.prime_iff_prime_int.1 hr
  have c1 : ¬ (p : ℤ) ∣ (t - k) * (t - s) := fun hd => by
    rcases hpZ.dvd_or_dvd hd with h1 | h1
    · exact hp' (by have := (h1.add hps).neg_right; rwa [show -(t - k + (k - s)) = s - t by ring] at this)
    · exact hp' (by have := h1.neg_right; rwa [neg_sub] at this)
  have c2 : ¬ (r : ℤ) ∣ (s - k) * (s - t) := fun hd => by
    rcases hrZ.dvd_or_dvd hd with h1 | h1
    · exact hr' (by have := h1.add hrt; rwa [show s - k + (k - t) = s - t by ring] at this)
    · exact hr' h1
  have atp : ∀ τ : Equiv.Perm V, Semiregular τ → (∀ x y, A (τ x) (τ y) = A x y) → p ∣ orderOf τ →
      1 + finrank ℚ (sol ℚ (aeval A (X - C s : ℤ[X])) (τ ^ p)) =
        p * (1 + finrank ℚ (sol ℚ (aeval A (X - C s : ℤ[X])) τ)) := fun τ h1 h2 h3 => by
    have h4 : ∀ x y, A ((τ ^ p) x) ((τ ^ p) y) = A x y := by
      have : ∀ j x y, A ((τ ^ j) x) ((τ ^ j) y) = A x y := fun j => by
        induction j with
        | zero => intro x y; rfl
        | succ j ih => intro x y; rw [pow_succ', Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, h2, ih]
      exact this p
    rw [← h.plus hs ht h4, ← h.plus hs ht h2]
    exact free_mult (P₀ := (X - C k) * (X - C s)) (P₁ := X - C t) (X := 1) (Y := -(X + C (t - k - s)))
      h1 h2 hp h3 c1 (by rw [mul_assoc]; exact h.annih)
      (by simp only [map_mul, map_sub]; ring)
  have atr : ∀ τ : Equiv.Perm V, Semiregular τ → (∀ x y, A (τ x) (τ y) = A x y) → r ∣ orderOf τ →
      finrank ℚ (sol ℚ (aeval A (X - C s : ℤ[X])) (τ ^ r)) =
        r * finrank ℚ (sol ℚ (aeval A (X - C s : ℤ[X])) τ) := fun τ h1 h2 h3 =>
    free_mult (P₀ := X - C s) (P₁ := (X - C k) * (X - C t)) (X := -(X + C (s - k - t))) (Y := 1)
      h1 h2 hr h3 c2 (by rw [← h.annih]; congr 1; ring)
      (by simp only [map_mul, map_sub]; ring)
  have e1 := atp _ (hσ.pow r) (hAj r) (by rw [oσr])
  have e2 := atr σ hσ hA (by rw [ho]; exact dvd_mul_left r p)
  have e3 := atr _ (hσ.pow p) (hAj p) (by rw [oσp])
  have e4 := atp σ hσ hA (by rw [ho]; exact dvd_mul_right p r)
  rw [← pow_mul, mul_comm r p] at e1
  rw [← pow_mul] at e3
  generalize finrank ℚ (sol ℚ (aeval A (X - C s : ℤ[X])) σ) = z at *
  generalize finrank ℚ (sol ℚ (aeval A (X - C s : ℤ[X])) (σ ^ (p * r))) = z1 at *
  generalize finrank ℚ (sol ℚ (aeval A (X - C s : ℤ[X])) (σ ^ p)) = z2 at *
  generalize finrank ℚ (sol ℚ (aeval A (X - C s : ℤ[X])) (σ ^ r)) = z3 at *
  subst e2; subst e3
  have h5 := hp.two_le
  have h6 := hr.two_le
  have e5 : ((p : ℤ) - 1) * (r - 1) = 0 := by
    have e1' : (1 : ℤ) + r * z2 = p * (1 + r * z) := by exact_mod_cast e1
    have e4' : (1 : ℤ) + z2 = p * (1 + z) := by exact_mod_cast e4
    linear_combination e1' - r * e4'
  rcases mul_eq_zero.1 e5 with h7 | h7 <;> omega

end GenMoore

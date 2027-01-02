import Mathlib

/-! Two rows `a`, `b` of a magic unitary on at least three points. If `a i * b j * a m * b i` and
`a i * b j * a i * b m` do not depend on `j` outside `{i, m}`, then the two rows commute. -/

open Finset

variable {A : Type*} [CStarAlgebra A] {ι : Type*} [Fintype ι] [DecidableEq ι]

structure Rows (a b : ι → A) (e : A) : Prop where
  sa : ∀ i, star (a i) = a i
  sb : ∀ i, star (b i) = b i
  ia : ∀ i, a i * a i = a i
  ib : ∀ i, b i * b i = b i
  oa : ∀ i j, i ≠ j → a i * a j = 0
  ab : ∀ i, a i * b i = 0
  ba : ∀ i, b i * a i = 0
  suma : ∑ i, a i = e
  sumb : ∑ i, b i = e
  ae : ∀ i, a i * e = a i
  eb : ∀ i, e * b i = b i
  card : 3 ≤ Fintype.card ι
  c1 : ∀ i m j j', i ≠ m → j ≠ i → j ≠ m → j' ≠ i → j' ≠ m →
    a i * b j * a m * b i = a i * b j' * a m * b i
  c2 : ∀ i m j j', i ≠ m → j ≠ i → j ≠ m → j' ≠ i → j' ≠ m →
    a i * b j * a i * b m = a i * b j' * a i * b m

theorem eq_zero_of_mul_star {T : A} (h : T * star T = 0) : T = 0 :=
  CStarRing.mul_star_self_eq_zero_iff.1 h

namespace Rows
variable {a b : ι → A} {e : A} (h : Rows a b e)
include h

/-- Split a sum over all indices at two of them, when the rest are equal. -/
theorem split (f : ι → A) (i m : ι) (him : i ≠ m) (k : A)
    (hk : ∀ j, j ≠ i → j ≠ m → f j = k) :
    ∑ j, f j = ((Fintype.card ι - 2 : ℕ) : ℂ) • k + (f i + f m) := by
  rw [← Finset.sum_sdiff (Finset.subset_univ ({i, m} : Finset ι)), Finset.sum_pair him]
  congr 1
  rw [Finset.sum_congr rfl (g := fun _ => k), Finset.sum_const, Finset.card_sdiff_of_subset
    (Finset.subset_univ _), Finset.card_univ, Finset.card_pair him, Nat.cast_smul_eq_nsmul]
  intro j hj
  simp only [mem_sdiff, mem_univ, true_and, mem_insert, mem_singleton, not_or] at hj
  exact hk j hj.1 hj.2

theorem c_ne : ((Fintype.card ι - 2 : ℕ) : ℂ) ≠ 0 := by
  have := h.card
  exact_mod_cast (show Fintype.card ι - 2 ≠ 0 by omega)

theorem F {i m j : ι} (im : i ≠ m) (ji : j ≠ i) (jm : j ≠ m) : a i * b j * a m * b i = 0 := by
  have h1 := h.split (fun t => a i * b t * a m * b i) i m im (a i * b j * a m * b i)
    (fun t t1 t2 => h.c1 i m t j im t1 t2 ji jm)
  have h2 : ∑ t, a i * b t * a m * b i = 0 := by
    rw [← Finset.sum_mul, ← Finset.sum_mul, ← Finset.mul_sum, h.sumb, h.ae, h.oa _ _ im, zero_mul]
  rw [h2] at h1
  have h3 : a i * b m * a m = 0 := by rw [mul_assoc, h.ba, mul_zero]
  simp only [h.ab, h3, zero_mul, add_zero] at h1
  exact (smul_eq_zero.1 h1.symm).resolve_left h.c_ne

theorem SS {s j m : ι} (js : j ≠ s) (ms : m ≠ s) (jm : j ≠ m) :
    ((Fintype.card ι - 2 : ℕ) : ℂ) • ((a s * b j * a s) * (a s * b m * a s))
      = a s * b m * a s - (a s * b m * a s) * (a s * b m * a s) := by
  have e1 : ∀ t, (a s * b t * a s) * (a s * b m * a s) = a s * b t * a s * b m * a s := by
    intro t; simp only [mul_assoc]; rw [← mul_assoc (a s) (a s), h.ia]
  have h1 := h.split (fun t => a s * b t * a s * b m * a s) s m ms.symm
    (a s * b j * a s * b m * a s)
    (fun t t1 t2 => by rw [h.c2 s m t j ms.symm t1 t2 js jm])
  have h2 : ∑ t, a s * b t * a s * b m * a s = a s * b m * a s := by
    rw [← Finset.sum_mul, ← Finset.sum_mul, ← Finset.sum_mul, ← Finset.mul_sum, h.sumb, h.ae, h.ia]
  simp only [h.ab, zero_mul, zero_add] at h1
  rw [h2] at h1
  rw [e1, e1, eq_sub_iff_add_eq, ← h1]

theorem starS (s j : ι) : star (a s * b j * a s) = a s * b j * a s := by
  simp only [star_mul, h.sa, h.sb, mul_assoc]

theorem X_star {s j m : ι} (js : j ≠ s) (ms : m ≠ s) (jm : j ≠ m) :
    star ((a s * b j * a s) * (a s * b m * a s)) = (a s * b j * a s) * (a s * b m * a s) := by
  have h1 := h.SS js ms jm
  have h2 := congrArg star h1
  rw [star_smul, star_sub, star_mul (a s * b m * a s) (a s * b m * a s), h.starS, ← h1] at h2
  simp only [Complex.star_def, Complex.conj_natCast] at h2
  have h3 := sub_eq_zero.2 h2
  rw [← smul_sub] at h3
  exact sub_eq_zero.1 ((smul_eq_zero.1 h3).resolve_left h.c_ne)

theorem SS_comm {s j m : ι} (js : j ≠ s) (ms : m ≠ s) (jm : j ≠ m) :
    (a s * b j * a s) * (a s * b m * a s) = (a s * b m * a s) * (a s * b j * a s) := by
  rw [← h.X_star js ms jm, star_mul, h.starS, h.starS]

theorem X_zero {s i j : ι} (is : i ≠ s) (js : j ≠ s) (ij : i ≠ j) :
    (a s * b i * a s) * (a s * b j * a s) = 0 := by
  have hX : ∀ k, k ≠ s → k ≠ j → (a s * b k * a s) * (a s * b j * a s)
      = (a s * b i * a s) * (a s * b j * a s) := by
    intro k ks kj
    have e1 := h.SS ks js kj
    rw [← h.SS is js ij] at e1
    have h3 := sub_eq_zero.2 e1
    rw [← smul_sub] at h3
    exact sub_eq_zero.1 ((smul_eq_zero.1 h3).resolve_left h.c_ne)
  set Sj := a s * b j * a s with hSj
  set X := (a s * b i * a s) * Sj with hXd
  have aX : a s * X = X := by
    rw [hXd]; simp only [mul_assoc]; rw [← mul_assoc (a s) (a s), h.ia]
  have z : ∀ k, k ≠ s → a k * b j * X = 0 := by
    intro k ks
    by_cases kj : k = j
    · rw [kj, h.ab, zero_mul]
    · rw [← hX k ks kj]
      have f := h.F ks (Ne.symm kj) js
      calc _ = (a k * b j * a s * b k) * (a s * Sj) := by simp only [mul_assoc]
        _ = 0 := by rw [f, zero_mul]
  have bX : b j * X = a s * b j * X := by
    have e1 : b j * X = ∑ k, a k * b j * X := by
      rw [← Finset.sum_mul, ← Finset.sum_mul, h.suma, h.eb]
    rw [e1, Finset.sum_eq_single s (fun k _ hk => z k hk) (fun hh => absurd (mem_univ s) hh)]
  have SX : Sj * X = a s * b j * X := by rw [hSj, mul_assoc (a s * b j), aX]
  have SSX : Sj * Sj * X = Sj * X := by
    calc Sj * Sj * X = a s * b j * (a s * (a s * b j * X)) := by
          rw [mul_assoc, SX, hSj]; simp only [mul_assoc]
      _ = a s * b j * (a s * b j * X) := by
          simp only [mul_assoc]; rw [← mul_assoc (a s) (a s), h.ia]
      _ = a s * (b j * b j) * X := by rw [← bX]; simp only [mul_assoc]
      _ = Sj * X := by rw [h.ib, SX]
  have e2 := congrArg (· * X) (h.SS is js ij)
  simp only [sub_mul, smul_mul_assoc] at e2
  rw [← hSj, SSX, sub_self] at e2
  have e3 := (smul_eq_zero.1 e2).resolve_left h.c_ne
  apply eq_zero_of_mul_star
  rw [hXd, hSj, h.X_star is js ij]
  exact e3

theorem comm (m j : ι) : a m * b j = b j * a m := by
  by_cases hmj : m = j
  · rw [hmj, h.ab, h.ba]
  obtain ⟨i, i1, i2⟩ : ∃ i, i ≠ m ∧ i ≠ j := by
    by_contra hc
    push Not at hc
    have h1 : (univ : Finset ι) ⊆ {m, j} := by
      intro t _
      by_cases t1 : t = m
      · simp [t1]
      · simp [hc t t1]
    have h2 := Finset.card_le_card h1
    have h3 := h.card
    rw [Finset.card_univ, Finset.card_pair hmj] at h2
    omega
  have key := h.SS i1 (Ne.symm hmj) i2
  rw [h.X_zero i1 (Ne.symm hmj) i2, smul_zero] at key
  have key2 := (sub_eq_zero.1 key.symm)
  have w : a m * b j - a m * b j * a m = 0 := by
    apply eq_zero_of_mul_star
    have : (a m * b j - a m * b j * a m) * star (a m * b j - a m * b j * a m)
        = a m * (b j * b j) * a m - (a m * b j * a m) * b j * a m
          - a m * b j * a m * b j * a m + a m * b j * (a m * a m) * b j * a m := by
      simp only [star_sub, star_mul, h.sa, h.sb, sub_mul, mul_sub, mul_assoc]; abel
    have k2 : a m * b j * a m * b j * a m = a m * b j * a m := by
      conv_rhs => rw [key2]
      simp only [mul_assoc]; rw [← mul_assoc (a m) (a m), h.ia]
    rw [this, h.ib, h.ia, k2]; abel
  have w1 := sub_eq_zero.1 w
  have w2 := congrArg star w1
  simp only [star_mul, h.sa, h.sb] at w2
  rw [w1, w2, mul_assoc]

end Rows

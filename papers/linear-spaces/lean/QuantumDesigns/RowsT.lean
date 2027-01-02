import QuantumDesigns.Basic

/-! Two rows `a`, `b` of a magic unitary, and a relation `T` on triples of positions that splits
the positions into lines. If `a i * b j * a l` is zero unless `T i j l`, and two words do not
depend on a position that moves along a line, then the rows commute. -/

open Finset

variable {A : Type*} [CStarAlgebra A] {ι : Type*} [Fintype ι]

theorem eq_zero_of_mul_star {T : A} (h : T * star T = 0) : T = 0 :=
  CStarRing.mul_star_self_eq_zero_iff.1 h

structure RowsT (T : ι → ι → ι → Prop) (a b : ι → A) : Prop where
  sa : ∀ i, star (a i) = a i
  sb : ∀ i, star (b i) = b i
  ia : ∀ i, a i * a i = a i
  ib : ∀ i, b i * b i = b i
  oa : ∀ i j, i ≠ j → a i * a j = 0
  ob : ∀ i j, i ≠ j → b i * b j = 0
  ab : ∀ i, a i * b i = 0
  ba : ∀ i, b i * a i = 0
  suma : ∑ i, a i = 1
  sumb : ∑ i, b i = 1
  ne : ∀ {i j l}, T i j l → i ≠ j ∧ j ≠ l ∧ i ≠ l
  s1 : ∀ {i j l}, T i j l → T j i l
  s2 : ∀ {i j l}, T i j l → T i l j
  tr : ∀ {i j l m}, T i j l → T i j m → l ≠ m → T i l m
  z : ∀ {i j l}, i ≠ l → a i * b j * a l ≠ 0 → T i j l
  c1 : ∀ {i m j j'}, T i m j → T i m j' → a i * b j * a m * b i = a i * b j' * a m * b i
  c2 : ∀ {i m j j'}, T i m j → T i m j' → a i * b j * a i * b m = a i * b j' * a i * b m

namespace RowsT
variable {T : ι → ι → ι → Prop} {a b : ι → A} (h : RowsT T a b)
include h

open Classical in
theorem c_ne {i m j : ι} (t : T i m j) : ((#{x | T i m x} : ℕ) : ℂ) ≠ 0 := by
  have : 0 < #{x | T i m x} := Finset.card_pos.2 ⟨j, by simpa using t⟩
  exact_mod_cast this.ne'

open Classical in
theorem F {i m j : ι} (t : T i m j) : a i * b j * a m * b i = 0 := by
  have im := (h.ne t).1
  have h2 : ∑ x, a i * b x * a m * b i = 0 := by
    rw [← Finset.sum_mul, ← Finset.sum_mul, ← Finset.mul_sum, h.sumb, mul_one, h.oa _ _ im, zero_mul]
  have h3 : ∑ x, a i * b x * a m * b i = ∑ x with T i m x, a i * b j * a m * b i := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun x _ => ?_
    split_ifs with hx
    · exact h.c1 hx t
    · by_contra hn
      exact hx (h.s2 (h.z im (fun h0 => hn (by rw [h0, zero_mul]))))
  rw [h2, Finset.sum_const, ← Nat.cast_smul_eq_nsmul ℂ] at h3
  exact (smul_eq_zero.1 h3.symm).resolve_left (h.c_ne t)

theorem starS (s j : ι) : star (a s * b j * a s) = a s * b j * a s := by
  simp only [star_mul, h.sa, h.sb, mul_assoc]

open Classical in
/-- The sum of `b` over a line through `s`, without `s`, is not changed by `a s` on the right. -/
theorem lineSum {s m : ι} (sm : s ≠ m) :
    a s * (b m + ∑ x with T s m x, b x) * a s = a s * (b m + ∑ x with T s m x, b x) := by
  set G := b m + ∑ x with T s m x, b x with hG
  have hG' : G = ∑ x, if x = m ∨ T s m x then b x else 0 := by
    have : ∀ x, (if x = m ∨ T s m x then b x else 0) =
        (if x = m then b x else 0) + (if T s m x then b x else 0) := by
      intro x
      by_cases h1 : x = m
      · subst h1
        have : ¬ T s x x := fun t => (h.ne t).2.1 rfl
        simp [this]
      · simp [h1]
    simp only [this, Finset.sum_add_distrib, Finset.sum_ite_eq', mem_univ, if_true]
    rw [hG, Finset.sum_filter]
  have key : ∀ l, l ≠ s → a s * G * a l = 0 := by
    intro l ls
    rw [hG', Finset.mul_sum, Finset.sum_mul]
    by_cases hl : l = m ∨ T s m l
    · have e : ∀ x, a s * (if x = m ∨ T s m x then b x else 0) * a l = a s * b x * a l := by
        intro x
        split_ifs with hx
        · rfl
        · rw [mul_zero, zero_mul]
          by_contra hn
          have t := h.z ls.symm (Ne.symm hn)
          rcases hl with rfl | hl
          · exact hx (.inr (h.s2 t))
          · by_cases hxm : x = m
            · exact hx (.inl hxm)
            · exact hx (.inr (h.s2 (h.tr (h.s2 t) (h.s2 hl) hxm)))
      simp only [e]
      rw [← Finset.sum_mul, ← Finset.mul_sum, h.sumb, mul_one, h.oa _ _ ls.symm]
    · apply Finset.sum_eq_zero
      intro x _
      split_ifs with hx
      · by_contra hn
        have t := h.z ls.symm hn
        apply hl
        by_cases hlm : l = m
        · exact .inl hlm
        rcases hx with rfl | hx
        · exact .inr t
        · exact .inr (h.s2 (h.tr t (h.s2 hx) hlm))
      · simp
  calc _ = ∑ l, a s * G * a l := (Finset.sum_eq_single s (fun l _ hl => key l hl) (by simp)).symm
    _ = _ := by rw [← Finset.mul_sum, h.suma, mul_one]

open Classical in
theorem SS {s j m : ι} (t : T s m j) :
    ((#{x | T s m x} : ℕ) : ℂ) • ((a s * b j * a s) * (a s * b m * a s))
      = a s * b m * a s - (a s * b m * a s) * (a s * b m * a s) := by
  have sm := (h.ne t).1
  have e1 : ∀ t, (a s * b t * a s) * (a s * b m * a s) = a s * b t * a s * b m * a s := by
    intro t; simp only [mul_assoc]; rw [← mul_assoc (a s) (a s), h.ia]
  have e2 := congrArg (· * (b m * a s)) (h.lineSum sm)
  have e3 : (b m + ∑ x with T s m x, b x) * b m = b m := by
    rw [add_mul, h.ib, Finset.sum_mul, Finset.sum_eq_zero, add_zero]
    intro x hx
    have : T s m x := by simpa using hx
    exact h.ob _ _ (h.ne this).2.1.symm
  have e4 : a s * (b m + ∑ x with T s m x, b x) * (b m * a s) = a s * b m * a s := by
    rw [mul_assoc (a s), ← mul_assoc _ (b m), e3, mul_assoc]
  rw [e4, mul_add, add_mul, add_mul, Finset.mul_sum, Finset.sum_mul, Finset.sum_mul] at e2
  rw [Finset.sum_congr rfl (g := fun _ => a s * b j * a s * b m * a s), Finset.sum_const,
    ← Nat.cast_smul_eq_nsmul ℂ] at e2
  · have e5 : a s * b m * a s * b m * a s = a s * b m * a s * (b m * a s) := by simp only [mul_assoc]
    rw [e1, e1, eq_sub_iff_add_eq, e5, add_comm]; exact e2
  · intro x hx
    have hx : T s m x := by simpa using hx
    rw [← mul_assoc, h.c2 hx t]

open Classical in
theorem X_star {s j m : ι} (t : T s m j) :
    star ((a s * b j * a s) * (a s * b m * a s)) = (a s * b j * a s) * (a s * b m * a s) := by
  have h1 := h.SS t
  have h2 := congrArg star h1
  rw [star_smul, star_sub, star_mul (a s * b m * a s) (a s * b m * a s), h.starS, ← h1] at h2
  simp only [Complex.star_def, Complex.conj_natCast] at h2
  have h3 := sub_eq_zero.2 h2
  rw [← smul_sub] at h3
  exact sub_eq_zero.1 ((smul_eq_zero.1 h3).resolve_left (h.c_ne t))

open Classical in
theorem X_zero {s i j : ι} (t : T s j i) : (a s * b i * a s) * (a s * b j * a s) = 0 := by
  have hX : ∀ k, T s j k → (a s * b k * a s) * (a s * b j * a s)
      = (a s * b i * a s) * (a s * b j * a s) := by
    intro k hk
    have e1 := h.SS hk
    rw [← h.SS t] at e1
    have h3 := sub_eq_zero.2 e1
    rw [← smul_sub] at h3
    exact sub_eq_zero.1 ((smul_eq_zero.1 h3).resolve_left (h.c_ne t))
  set Sj := a s * b j * a s with hSj
  set X := (a s * b i * a s) * Sj with hXd
  have aX : a s * X = X := by
    rw [hXd]; simp only [mul_assoc]; rw [← mul_assoc (a s) (a s), h.ia]
  have z : ∀ k, k ≠ s → a k * b j * X = 0 := by
    intro k ks
    by_contra hn
    have t2 : T k j s := h.z ks fun h0 => hn (by rw [← aX, ← mul_assoc, h0, zero_mul])
    have t3 : T s j k := h.s2 (h.s1 (h.s2 t2))
    apply hn
    rw [← hX k t3]
    have f := h.F (h.s2 t2)
    calc _ = (a k * b j * a s * b k) * (a s * Sj) := by simp only [mul_assoc]
      _ = 0 := by rw [f, zero_mul]
  have bX : b j * X = a s * b j * X := by
    have e1 : b j * X = ∑ k, a k * b j * X := by
      rw [← Finset.sum_mul, ← Finset.sum_mul, h.suma, one_mul]
    rw [e1, Finset.sum_eq_single s (fun k _ hk => z k hk) (fun hh => absurd (mem_univ s) hh)]
  have SX : Sj * X = a s * b j * X := by rw [hSj, mul_assoc (a s * b j), aX]
  have SSX : Sj * Sj * X = Sj * X := by
    calc Sj * Sj * X = a s * b j * (a s * (a s * b j * X)) := by
          rw [mul_assoc, SX, hSj]; simp only [mul_assoc]
      _ = a s * b j * (a s * b j * X) := by
          simp only [mul_assoc]; rw [← mul_assoc (a s) (a s), h.ia]
      _ = a s * (b j * b j) * X := by rw [← bX]; simp only [mul_assoc]
      _ = Sj * X := by rw [h.ib, SX]
  have e2 := congrArg (· * X) (h.SS t)
  simp only [sub_mul, smul_mul_assoc] at e2
  rw [← hSj, SSX, sub_self] at e2
  have e3 := (smul_eq_zero.1 e2).resolve_left (h.c_ne t)
  apply eq_zero_of_mul_star
  rw [hXd, hSj, h.X_star t]
  exact e3

theorem comm (m j : ι) : a m * b j = b j * a m := by
  classical
  by_cases hmj : m = j
  · rw [hmj, h.ab, h.ba]
  have w1 : a m * b j = a m * b j * a m := by
    by_cases hT : ∃ i, T m j i
    · obtain ⟨i, t⟩ := hT
      have key := h.SS t
      rw [h.X_zero t, smul_zero] at key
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
      exact sub_eq_zero.1 w
    · calc a m * b j = ∑ l, a m * b j * a l := by rw [← Finset.mul_sum, h.suma, mul_one]
        _ = _ := Finset.sum_eq_single m (fun l _ hl => by
            by_contra hn; exact hT ⟨l, h.z hl.symm hn⟩) (by simp)
  exact comm_of_triple (h.sa _) (h.sb _) w1

end RowsT

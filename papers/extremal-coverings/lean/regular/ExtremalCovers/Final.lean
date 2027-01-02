import ExtremalCovers.Level3

open Matrix Finset

set_option linter.unusedSectionVars false

namespace ExtremalCovers

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]

local notation "χ" => quadraticChar F

variable {c : F} {P₀ A₀ : M2 F}

local notation "q" => (Fintype.card F : ℤ)

/-- Two members of `X` perpendicular to the same two independent members are equal up to sign. -/
theorem common_perp (R : Ref c P₀ A₀) {A B C C' : M2 F} (hA : Unit2 c A) (hB : Unit2 c B)
    (hC : Unit2 c C) (hC' : Unit2 c C') (h1 : B ≠ A) (h2 : B ≠ -A)
    (a : A * C = -(C * A)) (b : B * C = -(C * B)) (a' : A * C' = -(C' * A))
    (b' : B * C' = -(C' * B)) : C' = C ∨ C' = -C := by
  have cm : ∀ D : M2 F, D * C = -(C * D) → D * C' = -(C' * D) → (C' * C) * D = D * (C' * C) := by
    intro D d d'
    rw [← mul_assoc D, d', neg_mul, mul_assoc C' D C, d]; simp [mul_assoc]
  obtain ⟨s, t, e⟩ := comm_form R.ns hA (cm A a a')
  obtain ⟨s', t', e'⟩ := comm_form R.ns hB (cm B b b')
  have tr : ∀ {D : M2 F} (_ : Unit2 c D) (x y : F), (zz D x y).trace = 2 * x := by
    intro D hD x y
    rw [zz, Matrix.trace_add, Matrix.trace_smul, Matrix.trace_smul, hD.1]
    simp [Matrix.trace_fin_two]; ring
  have ss : s = s' := by
    apply mul_left_cancel₀ R.h2
    rw [← tr hA s t, ← tr hB s' t', ← e, ← e']
  have tt : t • A = t' • B := by
    have := e.symm.trans e'
    rw [ss] at this; simpa [zz] using this
  have pm : ∀ {D E : M2 F} (_ : Unit2 c D) (_ : Unit2 c E) (x : F), E = x • D → E = D ∨ E = -D := by
    intro D E hD hE x h
    have hd := hE.2
    rw [h, Matrix.det_smul, hD.2, Fintype.card_fin] at hd
    have : x ^ 2 = 1 := mul_right_cancel₀ R.c0 (by rw [hd, one_mul])
    rcases mul_self_eq_one_iff.1 ((pow_two x).symm.trans this) with h' | h' <;> simp [h, h']
  have t0 : t' = 0 := by
    by_contra hne
    have : B = (t'⁻¹ * t) • A := by rw [mul_smul, tt, smul_smul, inv_mul_cancel₀ hne, one_smul]
    rcases pm hA hB _ this with h | h
    · exact h1 h
    · exact h2 h
  rw [t0] at e'
  have h3 : C' = (-(s' / c)) • C := by
    have h4 : C' * C * C = (-c) • C' := by rw [mul_assoc, sq_eq hC]; simp
    rw [e'] at h4
    have h5 : C' = (-c)⁻¹ • ((-c) • C') := by
      rw [smul_smul, inv_mul_cancel₀ (neg_ne_zero.2 R.c0), one_smul]
    rw [h5, ← h4]; simp [zz, smul_smul]; congr 1; field_simp
  exact pm hC hC' _ h3

/-- `X` has `q(q-1)` elements. -/
theorem card_X (hc : ∀ x : F, x * x ≠ -c) :
    Fintype.card (X c) = Fintype.card F * (Fintype.card F - 1) := by
  rw [← Fintype.card_units, ← Fintype.card_prod]
  have hd : ∀ I : X c, I.1 1 0 ≠ 0 := by
    intro I h0
    obtain ⟨_, h2⟩ := ent I.2
    apply hc (I.1 0 0); rw [h0] at h2; linear_combination -h2
  refine Fintype.card_congr
    { toFun := fun I => (I.1 0 0, Units.mk0 (I.1 1 0) (hd I))
      invFun := fun v => ⟨!![v.1, -(v.1 * v.1 + c) / v.2; v.2, -v.1], by
        constructor
        · simp [Matrix.trace_fin_two]
        · rw [Matrix.det_fin_two]; simp⟩
      left_inv := ?_
      right_inv := ?_ }
  · intro I
    obtain ⟨h1, h2⟩ := ent I.2
    apply Subtype.ext
    ext i j
    fin_cases i <;> fin_cases j
    · simp
    · simp; rw [div_eq_iff (hd I)]; linear_combination h2
    · simp
    · simp [h1]
  · rintro ⟨a, d⟩; ext <;> simp

def pmSetoid (c : F) : Setoid (X c) where
  r A B := B.1 = A.1 ∨ B.1 = -A.1
  iseqv :=
    { refl := fun _ => Or.inl rfl
      symm := by rintro A B (h | h) <;> simp [h]
      trans := by rintro A B C (h | h) (h' | h') <;> simp [h, h'] }

/-- The interior points of the conic: `X` up to sign. -/
abbrev V (c : F) := Quotient (pmSetoid c)

noncomputable instance (c : F) : Fintype (V c) := Fintype.ofFinite _
noncomputable instance (c : F) : DecidableEq (V c) := Classical.decEq _

theorem ne_neg (R : Ref c P₀ A₀) (A : X c) : A.1 ≠ -A.1 := by
  intro h
  have : (2 : F) • A.1 = 0 := by rw [two_smul]; nth_rw 2 [h]; simp
  have h0 := (smul_eq_zero.1 this).resolve_left R.h2
  have := A.2.2; rw [h0] at this; simp at this; exact R.c0 this.symm

def ng (A : X c) : X c := ⟨-A.1, neg_unit A.2⟩

theorem sum_V (R : Ref c P₀ A₀) (f : X c → ℤ) :
    ∑ A, f A = ∑ v : V c, (f v.out + f (ng v.out)) := by
  classical
  rw [← Finset.sum_fiberwise_of_maps_to (s := univ) (t := univ)
    (g := fun A : X c => (Quotient.mk (pmSetoid c) A : V c)) (fun _ _ => mem_univ _)]
  refine Finset.sum_congr rfl fun v _ => ?_
  have : (univ.filter fun A : X c => (Quotient.mk (pmSetoid c) A : V c) = v) = {v.out, ng v.out} := by
    ext A
    simp only [mem_filter, mem_univ, true_and, mem_insert, mem_singleton]
    constructor
    · intro h
      have h' : (Quotient.mk (pmSetoid c) v.out) = Quotient.mk (pmSetoid c) A := by
        rw [Quotient.out_eq, h]
      rcases Quotient.exact h' with h | h
      · left; exact Subtype.ext h
      · right; exact Subtype.ext h
    · intro h
      conv_rhs => rw [← Quotient.out_eq v]
      apply Quotient.sound
      rcases h with h | h
      · left; rw [h]
      · right; rw [h]; simp [ng]
  rw [this, Finset.sum_pair]
  intro h
  exact ne_neg R v.out (congrArg Subtype.val h)

/-- The signed incidence matrix on interior points. -/
noncomputable def S (c : F) (P₀ A₀ : M2 F) : Matrix (V c) (V c) ℤ :=
  fun i j => sgn P₀ A₀ i.out.1 j.out.1

theorem exists_ref (hF : ringChar F ≠ 2) : ∃ (c : F) (P₀ A₀ : M2 F), Ref c P₀ A₀ := by
  obtain ⟨n, hn⟩ := FiniteField.exists_nonsquare hF
  have n0 : n ≠ 0 := by rintro rfl; exact hn IsSquare.zero
  obtain ⟨x, y, h⟩ := exists_norm hF n0 n
  refine ⟨-n, !![0, n; 1, 0], !![x, -n * y; y, -x], hF, ?_, ?_, ?_, ?_⟩
  · intro z hz; exact hn ⟨z, by rw [hz, neg_neg]⟩
  · constructor <;> simp [Matrix.trace_fin_two, Matrix.det_fin_two]
  · constructor
    · simp [Matrix.trace_fin_two]
    · rw [Matrix.det_fin_two]; simp; linear_combination -h
  · ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two] <;> ring

theorem sgn_vals (R : Ref c P₀ A₀) {I J : M2 F} (hI : Unit2 c I) (hJ : Unit2 c J) :
    sgn P₀ A₀ I J = 0 ∨ sgn P₀ A₀ I J = 1 ∨ sgn P₀ A₀ I J = -1 := by
  by_cases h : I * J = -(J * I)
  · right; exact mul_self_eq_one_iff.1 (sgn_sq R hI hJ h)
  · left; exact sgn_zero R h

theorem sgn_ne_iff (R : Ref c P₀ A₀) {I J : M2 F} (hI : Unit2 c I) (hJ : Unit2 c J) :
    sgn P₀ A₀ I J ≠ 0 ↔ I * J = -(J * I) := by
  constructor
  · intro h; by_contra h'; exact h (sgn_zero R h')
  · intro h h0; have := sgn_sq R hI hJ h; rw [h0] at this; simp at this

theorem row_card (R : Ref c P₀ A₀) (i : V c) :
    2 * ((univ.filter fun j => S c P₀ A₀ i j ≠ 0).card : ℤ) = q + 1 := by
  classical
  rw [← card_perp R i.out.2, sum_V R, ← Finset.sum_boole, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  have h1 := sgn_ne_iff R i.out.2 j.out.2
  have h2 : i.out.1 * (ng j.out).1 = -((ng j.out).1 * i.out.1) ↔
      i.out.1 * j.out.1 = -(j.out.1 * i.out.1) := by
    simp [ng, neg_eq_iff_eq_neg]
  simp only [S, h1, h2]
  split_ifs <;> simp

theorem col_card (R : Ref c P₀ A₀) (i : V c) :
    2 * ((univ.filter fun j => S c P₀ A₀ j i ≠ 0).card : ℤ) = q + 1 := by
  rw [← row_card R i]
  have : (univ.filter fun j => S c P₀ A₀ j i ≠ 0) = univ.filter fun j => S c P₀ A₀ i j ≠ 0 := by
    refine Finset.filter_congr fun j _ => ?_
    rw [S, S, sgn_ne_iff R i.out.2 j.out.2, sgn_ne_iff R j.out.2 i.out.2]
    constructor <;> intro h <;> rw [h, neg_neg]
  rw [this]

theorem S_level3 (R : Ref c P₀ A₀) :
    S c P₀ A₀ * (S c P₀ A₀)ᵀ * S c P₀ A₀ = q • S c P₀ A₀ := by
  have cc : χ c * χ c = 1 := chi_mul_self R.c0
  ext i l
  have h := congrFun (congrFun (level3 R) i.out) l.out
  have h' : ∑ B : X c, (∑ A : X c, sgn P₀ A₀ i.out.1 A.1 * sgn P₀ A₀ B.1 A.1) * sgn P₀ A₀ B.1 l.out.1
      = 4 * q * sgn P₀ A₀ i.out.1 l.out.1 := h
  clear h
  have e : ∀ B : X c, (∑ A : X c, sgn P₀ A₀ i.out.1 A.1 * sgn P₀ A₀ B.1 A.1)
      = 2 * ∑ j : V c, sgn P₀ A₀ i.out.1 j.out.1 * sgn P₀ A₀ B.1 j.out.1 := by
    intro B
    rw [sum_V R, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [ng, sgn_neg_right R i.out.2, sgn_neg_right R B.2]
    linear_combination (sgn P₀ A₀ i.out.1 j.out.1 * sgn P₀ A₀ B.1 j.out.1) * cc
  rw [Finset.sum_congr rfl (fun B _ => by rw [e B]), sum_V R] at h'
  have e2 : ∀ k : V c,
      (2 * ∑ j : V c, sgn P₀ A₀ i.out.1 j.out.1 * sgn P₀ A₀ k.out.1 j.out.1)
          * sgn P₀ A₀ k.out.1 l.out.1
        + (2 * ∑ j : V c, sgn P₀ A₀ i.out.1 j.out.1 * sgn P₀ A₀ (ng k.out).1 j.out.1)
          * sgn P₀ A₀ (ng k.out).1 l.out.1
      = 4 * ((∑ j : V c, sgn P₀ A₀ i.out.1 j.out.1 * sgn P₀ A₀ k.out.1 j.out.1)
          * sgn P₀ A₀ k.out.1 l.out.1) := by
    intro k
    simp only [ng, sgn_neg_left R (Subtype.prop _), mul_left_comm _ (χ c), ← Finset.mul_sum]
    linear_combination (2 * (∑ j : V c, sgn P₀ A₀ i.out.1 j.out.1 * sgn P₀ A₀ k.out.1 j.out.1)
          * sgn P₀ A₀ k.out.1 l.out.1) * cc
  rw [Finset.sum_congr rfl (fun k _ => e2 k), ← Finset.mul_sum] at h'
  have g : (S c P₀ A₀ * (S c P₀ A₀)ᵀ * S c P₀ A₀) i l
      = ∑ k : V c, (∑ j : V c, sgn P₀ A₀ i.out.1 j.out.1 * sgn P₀ A₀ k.out.1 j.out.1)
          * sgn P₀ A₀ k.out.1 l.out.1 := rfl
  have g' : (q • S c P₀ A₀) i l = q * sgn P₀ A₀ i.out.1 l.out.1 := rfl
  rw [g, g']
  linarith

/-- **Theorem 3.** For every finite field of odd order `q` there is a `{0,1,-1}`-matrix `S` of
size `q(q-1)/2` with `(q+1)/2` nonzero entries in every row and column, in which two rows share at
most one nonzero column (so the bipartite graph of `S` is `(q+1)/2`-regular of girth at least 6),
and `S Sᵀ S = q S`: every singular value of `S` is `0` or `√q = √(2k-1)`. -/
theorem exists_level_three (F : Type) [Field F] [Fintype F] (hF : ringChar F ≠ 2) :
    ∃ (V : Type) (_ : Fintype V) (_ : DecidableEq V) (S : Matrix V V ℤ),
      2 * Fintype.card V = Fintype.card F * (Fintype.card F - 1) ∧
      (∀ i j, S i j = 0 ∨ S i j = 1 ∨ S i j = -1) ∧
      (∀ i, 2 * (univ.filter fun j => S i j ≠ 0).card = Fintype.card F + 1) ∧
      (∀ j, 2 * (univ.filter fun i => S i j ≠ 0).card = Fintype.card F + 1) ∧
      (∀ i i', i ≠ i' → (univ.filter fun j => S i j ≠ 0 ∧ S i' j ≠ 0).card ≤ 1) ∧
      S * Sᵀ * S = (Fintype.card F : ℤ) • S := by
  classical
  obtain ⟨c, P₀, A₀, R⟩ := exists_ref hF
  refine ⟨V c, inferInstance, inferInstance, S c P₀ A₀, ?_, ?_, ?_, ?_, ?_, S_level3 R⟩
  · rw [← card_X R.ns]
    have := sum_V R (fun _ => 1)
    simp at this
    have h : (2 * Fintype.card (V c) : ℤ) = Fintype.card (X c) := by rw [this]; ring
    exact_mod_cast h
  · intro i j; exact sgn_vals R i.out.2 j.out.2
  · intro i; exact_mod_cast row_card R i
  · intro i; exact_mod_cast col_card R i
  · intro i i' hne
    rw [Finset.card_le_one]
    intro j hj k hk
    simp only [mem_filter, mem_univ, true_and, S, sgn_ne_iff R (Subtype.prop _) (Subtype.prop _)]
      at hj hk
    have out_eq : ∀ u v : V c, (v.out.1 = u.out.1 ∨ v.out.1 = -u.out.1) → u = v := by
      intro u v h
      rw [← Quotient.out_eq u, ← Quotient.out_eq v]; exact Quotient.sound h
    apply out_eq
    exact common_perp R i.out.2 i'.out.2 j.out.2 k.out.2 (fun h => hne (out_eq _ _ (Or.inl h)))
      (fun h => hne (out_eq _ _ (Or.inr h))) hj.1 hj.2 hk.1 hk.2

end ExtremalCovers

#print axioms ExtremalCovers.exists_level_three

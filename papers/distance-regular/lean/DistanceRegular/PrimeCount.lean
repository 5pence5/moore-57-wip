import DistanceRegular.Cayley
/-! # Automorphisms of prime order with no fixed vertex: how many vertices are adjacent to their image -/
set_option linter.unusedSectionVars false
namespace DistanceRegular.Prime
open Matrix Polynomial Finset

/-- the equation `n m = (k - t)(k - r)` -/
theorem srg_param {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {n k l m : ℕ} (h : G.IsSRGWith n k l m) (hn : 0 < n) {r t : ℤ} (hs : r + t = (l : ℤ) - m)
    (hpr : r * t = (m : ℤ) - k) : (n : ℤ) * m = (k - t) * (k - r) := by
  obtain ⟨v0⟩ := Fintype.card_pos_iff.1 (h.card ▸ hn)
  have row := srg_row h
  have h1 : ∑ y, ∑ z, ad G v0 z * ad G z y = k * k := by
    rw [Finset.sum_comm]
    simp_rw [← Finset.mul_sum, row, ← Finset.sum_mul, row]
  simp_rw [srg_sq h, Finset.sum_add_distrib, ← Finset.mul_sum, row] at h1
  simp only [Finset.sum_ite_eq, Finset.mem_univ, ite_true, Finset.sum_const, Finset.card_univ,
    h.card, nsmul_eq_mul] at h1
  linear_combination h1 + k * hs - hpr

/-! ### A prime above `p` in the ring of all algebraic integers -/

abbrev S := integralClosure ℤ ℂ

theorem exists_reduction (p : ℕ) [hp : Fact p.Prime] :
    ∃ (F : Type) (_ : Field F) (_ : CharP F p), Nonempty (S →+* F) := by
  have h1 : Ideal.span {(p : S)} ≠ ⊤ := by
    intro h
    rw [Ideal.span_singleton_eq_top] at h
    obtain ⟨y, hy⟩ := h.exists_right_inv
    have h2 : (p : ℂ) * (y : ℂ) = 1 := by exact_mod_cast congrArg (Subtype.val) hy
    have hp0 : (p : ℂ) ≠ 0 := by exact_mod_cast hp.1.ne_zero
    have h3 : (y : ℂ) = algebraMap ℚ ℂ (1 / p) := by
      rw [eq_comm, map_div₀]; simp; field_simp; linear_combination -h2
    have h4 : IsIntegral ℤ (1 / p : ℚ) := by
      have := y.2
      change IsIntegral ℤ (y : ℂ) at this
      rw [h3] at this
      exact (isIntegral_algHom_iff (Algebra.ofId ℚ ℂ |>.restrictScalars ℤ) (algebraMap ℚ ℂ).injective).1 this
    obtain ⟨z, hz⟩ := IsIntegrallyClosed.isIntegral_iff.1 h4
    have h5 : (z : ℚ) * p = 1 := by
      have : (p : ℚ) ≠ 0 := by exact_mod_cast hp.1.ne_zero
      rw [show (z : ℚ) = 1 / p from hz]; field_simp
    have h6 : z * p = 1 := by exact_mod_cast h5
    have := Int.isUnit_iff.1 (IsUnit.of_mul_eq_one_right _ h6)
    have := hp.1.two_le
    omega
  obtain ⟨P, hP, hle⟩ := Ideal.exists_le_maximal _ h1
  let F := S ⧸ P
  let _ : Field F := Ideal.Quotient.field P
  refine ⟨F, inferInstance, ?_, ⟨Ideal.Quotient.mk P⟩⟩
  have h0 : ((p : ℕ) : F) = 0 := by
    have : Ideal.Quotient.mk P (p : S) = 0 :=
      Ideal.Quotient.eq_zero_iff_mem.2 (hle (Ideal.mem_span_singleton_self _))
    simpa using this
  exact (CharP.charP_iff_prime_eq_zero hp.1).2 h0

theorem root_exponents {F : Type*} [Field F] {a b : F} (hab : a ≠ b) {u v u' v' : ℕ}
    (h : ((X - C a) ^ u * (X - C b) ^ v : F[X]) = (X - C a) ^ u' * (X - C b) ^ v') : u = u' := by
  classical
  have := congrArg (fun f => f.rootMultiplicity a) h
  have ne : ∀ (c : F) (w : ℕ), ((X - C c) ^ w : F[X]) ≠ 0 := fun c w => pow_ne_zero _ (X_sub_C_ne_zero c)
  have e : ∀ w, ((X - C b) ^ w : F[X]).rootMultiplicity a = 0 := fun w =>
    rootMultiplicity_eq_zero (by simp [IsRoot, sub_eq_zero, hab])
  simp only [rootMultiplicity_mul (mul_ne_zero (ne _ _) (ne _ _)), rootMultiplicity_X_sub_C_pow,
    e, add_zero] at this
  exact this

/-- Complex matrices with entries algebraic integers, the same quadratic equation with integer roots
that stay distinct mod `p`, and equal reductions, have the same trace. -/
theorem trace_eq {n : Type*} [Fintype n] [DecidableEq n] {p : ℕ} {F : Type} [Field F] [CharP F p]
    (f : S →+* F) (N N' : Matrix n n S) (a b : ℤ) (hab : ¬ (p : ℤ) ∣ a - b)
    (h : N.map (algebraMap S ℂ) * N.map (algebraMap S ℂ) + ((a : ℂ) * b) • 1 =
      ((a : ℂ) + b) • N.map (algebraMap S ℂ))
    (h' : N'.map (algebraMap S ℂ) * N'.map (algebraMap S ℂ) + ((a : ℂ) * b) • 1 =
      ((a : ℂ) + b) • N'.map (algebraMap S ℂ))
    (hr : N.map f = N'.map f) :
    (N.map (algebraMap S ℂ)).trace = (N'.map (algebraMap S ℂ)).trace := by
  obtain ⟨u, v, h1, h2, h3⟩ := two_roots _ _ _ h
  obtain ⟨u', v', h1', h2', h3'⟩ := two_roots _ _ _ h'
  have key : ∀ (K : Matrix n n S) (c d : ℕ),
      (K.map (algebraMap S ℂ)).charpoly = (X - C (a : ℂ)) ^ c * (X - C (b : ℂ)) ^ d →
      (K.map f).charpoly = (X - C (a : F)) ^ c * (X - C (b : F)) ^ d := fun K c d hK => by
    have e : K.charpoly = (X - C (a : S)) ^ c * (X - C (b : S)) ^ d := by
      apply Polynomial.map_injective (algebraMap S ℂ) Subtype.val_injective
      rw [← Matrix.charpoly_map, hK]
      simp
    rw [Matrix.charpoly_map, e]; simp
  have e1 := key N u v h3
  have e2 := key N' u' v' h3'
  rw [hr, e2] at e1
  have huv := root_exponents (fun e => hab ?_) e1
  · have hv : v = v' := by omega
    rw [← h2, ← h2', huv, hv]
  · rw [← sub_eq_zero] at e
    exact (CharP.intCast_eq_zero_iff F p _).1 (by push_cast; exact e)

/-! ### Free actions -/
section action
variable {V : Type*} [Fintype V] [DecidableEq V] {H : Type} [AddCommGroup H] [Fintype H]
  [DecidableEq H] {s : H → V → V}

variable (s) in
/-- representatives of the orbits -/
def orb (h0 : ∀ v, s 0 v = v) (ha : ∀ i j v, s (i + j) v = s i (s j v)) : Setoid V where
  r x y := ∃ i, s i x = y
  iseqv := ⟨fun x => ⟨0, h0 x⟩, fun {x y} ⟨i, hi⟩ => ⟨-i, by rw [← hi, ← ha, neg_add_cancel, h0]⟩,
    fun {x y z} ⟨i, hi⟩ ⟨j, hj⟩ => ⟨j + i, by rw [ha, hi, hj]⟩⟩

/-- A free action splits the vertices as representatives times the group. -/
theorem exists_reps (h0 : ∀ v, s 0 v = v) (ha : ∀ i j v, s (i + j) v = s i (s j v))
    (hf : ∀ i v, s i v = v → i = 0) :
    ∃ R : Finset V, Function.Bijective fun q : H × R => s q.1 q.2 := by
  classical
  let E := orb s h0 ha
  have out : ∀ v, ∃ i, s i (Quotient.mk E v).out = v := fun v =>
    Quotient.exact (s := E) (Quotient.out_eq (Quotient.mk E v))
  refine ⟨univ.image fun q : Quotient E => q.out, ?_, fun v => ?_⟩
  · rintro ⟨i, x, hx⟩ ⟨j, y, hy⟩ e
    obtain ⟨q, -, rfl⟩ := mem_image.1 hx
    obtain ⟨q', -, rfl⟩ := mem_image.1 hy
    change s i q.out = s j q'.out at e
    have e' : s (-j + i) q.out = q'.out := by rw [ha, e, ← ha, neg_add_cancel, h0]
    have : q = q' := by
      rw [← Quotient.out_eq q, ← Quotient.out_eq q']; exact Quotient.sound ⟨_, e'⟩
    subst this
    have := hf _ _ e'
    rw [neg_add_eq_zero] at this
    simp [this]
  · obtain ⟨i, hi⟩ := out v
    exact ⟨(i, ⟨_, mem_image_of_mem _ (mem_univ _)⟩), hi⟩

/-- **The key lemma.** A finite abelian group acts freely; `M` is an invariant integer matrix with
two integer eigenvalues that differ mod `p`. Then `M` has trace zero along every element whose order
is divisible by `p` (stated as `e • i ≠ 0`, where the group has `p ^ c * e` elements). -/
theorem trace_zero_gen {p : ℕ} [hp : Fact p.Prime] {c e : ℕ} (hc : Fintype.card H = p ^ c * e)
    (h0 : ∀ v, s 0 v = v) (ha : ∀ i j v, s (i + j) v = s i (s j v))
    (hf : ∀ i v, s i v = v → i = 0) (M : Matrix V V ℤ) (hM : ∀ i x y, M (s i x) (s i y) = M x y)
    (a b : ℤ) (hab : ¬ (p : ℤ) ∣ a - b) (h : M * M + (a * b) • 1 = (a + b) • M)
    (i : H) (hi : e • i ≠ 0) : ∑ v, M v (s i v) = 0 := by
  classical
  obtain ⟨R, hR⟩ := exists_reps h0 ha hf
  have hsum : ∀ g : V → ℂ, ∑ v, g v = ∑ x : R, ∑ j, g (s j x) := fun g => by
    rw [← Equiv.sum_comp (Equiv.ofBijective _ hR), Fintype.sum_prod_type, sum_comm]; rfl
  obtain ⟨F, _, _, ⟨f⟩⟩ := exists_reduction p
  have hroot : ∀ (ψ : AddChar H ℂ) j, ψ j ^ (p ^ c * e) = 1 := fun ψ j => by
    rw [← AddChar.map_nsmul_eq_pow, ← hc, card_nsmul_eq_zero, AddChar.map_zero_eq_one]
  have hint : ∀ (ψ : AddChar H ℂ) j, IsIntegral ℤ (ψ j) := fun ψ j =>
    IsIntegral.of_pow (hc ▸ Fintype.card_pos) (by rw [hroot]; exact isIntegral_one)
  let w (ψ : AddChar H ℂ) (j : H) : S := ⟨ψ j, hint ψ j⟩
  have hw : ∀ ψ j, f (w (e • ψ) j) = 1 := fun ψ j => by
    have h1 : w (e • ψ) j ^ (p ^ c) = 1 := Subtype.ext (by
      have := hroot ψ j
      rw [mul_comm, pow_mul] at this
      simpa [w, AddChar.nsmul_apply] using this)
    have h2 : (f (w (e • ψ) j) - 1) ^ (p ^ c) = 0 := by
      rw [sub_pow_char_pow, ← map_pow, h1]; simp
    exact sub_eq_zero.1 (pow_eq_zero_iff (pow_pos hp.1.pos c).ne' |>.1 h2)
  have hww : ∀ φ ψ j, w (φ + ψ) j = w φ j * w ψ j := fun φ ψ j => Subtype.ext (by
    simp [w, AddChar.add_apply])
  let N (ψ : AddChar H ℂ) : Matrix R R S := fun x y => ∑ j, w ψ j * (M x (s j y) : S)
  have hN : ∀ ψ x y, (N ψ).map (algebraMap S ℂ) x y = ∑ j, ψ j * (M x (s j y) : ℂ) := fun ψ x y => by
    change algebraMap S ℂ (∑ j, w ψ j * (M x (s j y) : S)) = _
    simp only [map_sum, map_mul, map_intCast]; rfl
  have quad : ∀ ψ, (N ψ).map (algebraMap S ℂ) * (N ψ).map (algebraMap S ℂ) + ((a : ℂ) * b) • 1 =
      ((a : ℂ) + b) • (N ψ).map (algebraMap S ℂ) := fun ψ => by
    ext x y
    have e1 : ((N ψ).map (algebraMap S ℂ) * (N ψ).map (algebraMap S ℂ)) x y =
        ∑ l, ψ l * ((M * M) x (s l y) : ℂ) := by
      let m : V → V → ℂ := fun x y => (M x y : ℂ)
      have hm : ∀ i x y, m (s i x) (s i y) = m x y := fun i x y => by simp only [m, hM]
      have hmm : ∀ x y, (((M * M) x y : ℤ) : ℂ) = ∑ z, m x z * m z y := fun x y => by
        rw [Matrix.mul_apply]; push_cast; rfl
      have hNm : ∀ x y : R, (N ψ).map (algebraMap S ℂ) x y = ∑ j, ψ j * m x (s j y) := hN ψ
      rw [Matrix.mul_apply]
      simp_rw [hmm, hNm, hsum, mul_sum, sum_mul]
      conv_rhs => rw [sum_comm]
      refine sum_congr rfl fun z _ => ?_
      rw [sum_comm]
      conv_rhs => rw [sum_comm]
      refine sum_congr rfl fun i _ => ?_
      conv_rhs => rw [← Equiv.sum_comp (Equiv.addLeft i)]
      refine sum_congr rfl fun j _ => ?_
      simp only [Equiv.coe_addLeft]
      rw [ha, hm, AddChar.map_add_eq_mul]; ring
    have e2 : ((1 : Matrix R R ℂ) x y) = ∑ l, ψ l * ((1 : Matrix V V ℤ) x (s l y) : ℂ) := by
      rw [sum_eq_single 0]
      · rw [h0, AddChar.map_zero_eq_one]
        simp [Matrix.one_apply]
      · intro l _ hl
        rw [Matrix.one_apply_ne, Int.cast_zero, mul_zero]
        intro e
        have := @hR.1 (0, x) (l, y) (by simpa [h0] using e)
        exact hl (Prod.ext_iff.1 this).1.symm
      · simp
    simp only [Matrix.add_apply, Matrix.smul_apply, e1, e2, smul_eq_mul, hN, mul_sum,
      ← sum_add_distrib]
    refine sum_congr rfl fun l _ => ?_
    have := congrArg (Int.cast : ℤ → ℂ) (congrFun (congrFun h x) (s l y))
    simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul] at this
    push_cast at this
    linear_combination ψ l * this
  have red : ∀ φ ψ, (N (φ + e • ψ)).map f = (N φ).map f := fun φ ψ => by
    ext x y
    change f (∑ j, w (φ + e • ψ) j * (M x (s j y) : S)) = f (∑ j, w φ j * (M x (s j y) : S))
    simp only [map_sum, map_mul, hww, hw, mul_one]
  let T (j : H) : ℂ := ∑ x : R, (M x (s j x) : ℂ)
  have tr : ∀ φ ψ : AddChar H ℂ, ∑ j, (φ + e • ψ) j * T j = ∑ j, φ j * T j := fun φ ψ => by
    have e0 : ∀ ψ : AddChar H ℂ, ((N ψ).map (algebraMap S ℂ)).trace = ∑ j, ψ j * T j := fun ψ => by
      simp only [Matrix.trace, Matrix.diag, hN, T, mul_sum]; rw [sum_comm]
    have := trace_eq f (N (φ + e • ψ)) (N φ) a b hab (quad _) (quad _) (red φ ψ)
    rwa [e0, e0] at this
  have hT : T i = 0 := by
    have inv : ∑ φ : AddChar H ℂ, φ (-i) * ∑ j, φ j * T j = Fintype.card H * T i := by
      simp_rw [mul_sum, ← mul_assoc, ← AddChar.map_add_eq_mul]
      rw [sum_comm]
      simp_rw [← sum_mul, AddChar.sum_apply_eq_ite, neg_add_eq_zero, ite_mul, zero_mul]
      rw [sum_ite_eq]; simp
    obtain ⟨ψ, hψ⟩ := AddChar.exists_apply_ne_zero.2 (neg_ne_zero.2 hi)
    have h1 : ∑ φ : AddChar H ℂ, φ (-i) * ∑ j, φ j * T j =
        ψ (-(e • i)) * ∑ φ : AddChar H ℂ, φ (-i) * ∑ j, φ j * T j := by
      conv_lhs => rw [← Equiv.sum_comp (Equiv.addRight (e • ψ))]
      rw [mul_sum]
      refine sum_congr rfl fun φ _ => ?_
      simp only [Equiv.coe_addRight]
      rw [tr, AddChar.add_apply, AddChar.nsmul_apply, ← AddChar.map_nsmul_eq_pow, smul_neg]
      ring
    have h3 : (1 - ψ (-(e • i))) * (Fintype.card H * T i) = 0 := by rw [← inv]; linear_combination h1
    have h4 : (Fintype.card H : ℂ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
    exact ((mul_eq_zero.1 ((mul_eq_zero.1 h3).resolve_left (sub_ne_zero.2 (Ne.symm hψ)))).resolve_left h4)
  have h2 : ((∑ v, M v (s i v) : ℤ) : ℂ) = Fintype.card H * T i := by
    push_cast
    rw [hsum, sum_comm]
    have : ∀ j, ∑ x : R, (M (s j x) (s i (s j x)) : ℂ) = T i := fun j =>
      sum_congr rfl fun x _ => by rw [← ha, add_comm, ha, hM]
    exact (sum_congr rfl fun j _ => this j).trans (by simp)
  rw [hT, mul_zero] at h2
  exact_mod_cast h2

/-- The same for a finite abelian `p`-group and every nonidentity element. -/
theorem trace_zero {p : ℕ} [hp : Fact p.Prime] {c : ℕ} (hc : Fintype.card H = p ^ c)
    (h0 : ∀ v, s 0 v = v) (ha : ∀ i j v, s (i + j) v = s i (s j v))
    (hf : ∀ i v, s i v = v → i = 0) (M : Matrix V V ℤ) (hM : ∀ i x y, M (s i x) (s i y) = M x y)
    (a b : ℤ) (hab : ¬ (p : ℤ) ∣ a - b) (h : M * M + (a * b) • 1 = (a + b) • M)
    (i : H) (hi : i ≠ 0) : ∑ v, M v (s i v) = 0 :=
  trace_zero_gen (e := 1) (by rw [hc, mul_one]) h0 ha hf M hM a b hab h i (by rwa [one_smul])

/-- **Vertices adjacent to their image.** In a strongly regular graph with integer eigenvalues
`r`, `t`, let a finite abelian group act with no fixed vertices, where the prime `p` divides neither
`r - t` nor `k - t`. Then each element of order divisible by `p` sends exactly `k - r` vertices to
neighbours. -/
theorem count (G : SimpleGraph V) [DecidableRel G.Adj] {n k l m : ℕ} (h : G.IsSRGWith n k l m)
    (hn : 0 < n) {r t : ℤ} (hs : r + t = (l : ℤ) - m) (hpr : r * t = (m : ℤ) - k)
    {p : ℕ} [hp : Fact p.Prime] {c e : ℕ} (hc : Fintype.card H = p ^ c * e)
    (h0 : ∀ v, s 0 v = v) (ha : ∀ i j v, s (i + j) v = s i (s j v))
    (hf : ∀ i v, s i v = v → i = 0) (hG : ∀ i x y, G.Adj (s i x) (s i y) ↔ G.Adj x y)
    (h1 : ¬ (p : ℤ) ∣ r - t) (h2 : ¬ (p : ℤ) ∣ k - t) {i : H} (hi : e • i ≠ 0) :
    ∑ v, ad G v (s i v) = k - r := by
  have row := srg_row h
  have col : ∀ y, ∑ z, ad G z y = k := fun y => by
    rw [← row y]; exact Finset.sum_congr rfl fun z _ => ad_comm z y
  have hpar := srg_param h hn hs hpr
  set q : ℤ := k - t with hq
  have hinv : ∀ i x y, ad G (s i x) (s i y) = ad G x y := fun i x y => by
    unfold ad; exact if_congr (hG i x y) rfl rfl
  let M : Matrix V V ℤ := fun x y => q * ad G x y - m
  have hM : M * M + ((q * r) * (q * t)) • 1 = (q * r + q * t) • M := by
    ext x y
    have h6 : (M * M) x y = q ^ 2 * ∑ z, ad G x z * ad G z y - q * m * ∑ z, ad G x z
        - q * m * ∑ z, ad G z y + n * m ^ 2 := by
      rw [Matrix.mul_apply]
      simp only [M, Finset.mul_sum]
      rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib,
        show (n : ℤ) * m ^ 2 = ∑ _z : V, (m : ℤ) ^ 2 by simp [h.card], ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun z _ => by ring
    simp only [Matrix.add_apply, Matrix.smul_apply, h6, srg_sq h, row, col, Matrix.one_apply,
      smul_eq_mul, show M x y = q * ad G x y - m from rfl]
    have e1 : (n : ℤ) * m ^ 2 = q * (k - r) * m := by rw [← hpar]; ring
    rw [e1, ← hs, show (k : ℤ) - m = -(r * t) by linarith]
    split_ifs <;> rw [hq] <;> ring
  have hpp : Prime (p : ℤ) := Nat.prime_iff_prime_int.1 hp.1
  have key := trace_zero_gen hc h0 ha hf M (fun i x y => by simp only [M, hinv]) (q * r) (q * t)
    (fun hd => by
      rw [← mul_sub] at hd
      rcases hpp.dvd_or_dvd hd with e | e
      · exact h2 e
      · exact h1 e) hM i hi
  have e3 : ∑ v, M v (s i v) = q * ∑ v, ad G v (s i v) - n * m := by
    simp only [M]
    rw [Finset.sum_sub_distrib, Finset.mul_sum]; simp [h.card]
  rw [e3, hpar, ← mul_sub] at key
  have hq0 : q ≠ 0 := fun e => h2 (by rw [e]; exact dvd_zero _)
  linarith [(mul_eq_zero.1 key).resolve_left hq0]

end action

/-! ### Partial difference sets -/
section pds
variable {K : Type*} [Group K] [Fintype K] [DecidableEq K]

/-- **Conjugates in the difference set.** If the prime `p` divides the order of `h`, and `p` divides neither `r - t` nor
`k - t`, then `x h x⁻¹ ∈ D` for exactly `k - r` elements `x`. -/
theorem pds_count_gen {D : Finset K} {k l m : ℕ} (hD : IsPDS D k l m) {r t : ℤ}
    (hs : r + t = (l : ℤ) - m) (hpr : r * t = (m : ℤ) - k) {p : ℕ} [hp : Fact p.Prime]
    (h1 : ¬ (p : ℤ) ∣ r - t) (h2 : ¬ (p : ℤ) ∣ k - t) {g : K} (hg : p ∣ orderOf g) :
    (#{x : K | x * g * x⁻¹ ∈ D} : ℤ) = k - r := by
  have : NeZero (orderOf g) := ⟨(orderOf_pos g).ne'⟩
  have hgp : ∀ j : ℕ, g ^ (j % orderOf g) = g ^ j := fun j => pow_mod_orderOf g j
  obtain ⟨e, he⟩ := hg
  have hg1 : e • (1 : ZMod (orderOf g)) ≠ 0 := fun h => by
    rw [nsmul_one, ZMod.natCast_eq_zero_iff] at h
    have h0 := orderOf_pos g
    have h3 : 0 < e := Nat.pos_of_ne_zero fun h => by rw [he, h] at h0; simp at h0
    have := Nat.le_of_dvd h3 h
    have := hp.1.two_le
    nlinarith
  have : Fact (1 < orderOf g) := ⟨by
    by_contra h
    exact hg1 (by
      have h1 : orderOf g = 1 := by have := orderOf_pos g; omega
      have : Subsingleton (ZMod (orderOf g)) := by rw [h1]; infer_instance
      exact Subsingleton.elim _ _)⟩
  have := count (cayley D hD.one hD.inv) hD.srg Fintype.card_pos hs hpr (H := ZMod (orderOf g)) (c := 1) (e := e)
    (s := fun i x => x * g ^ (-i).val) (by rw [ZMod.card, pow_one, ← he]) (fun v => by simp)
    (fun i j v => by
      rw [mul_assoc, ← pow_add, neg_add, ZMod.val_add, hgp, add_comm])
    (fun i v e => by
      have e1 : g ^ (-i).val = 1 := by simpa using e
      have := orderOf_dvd_of_pow_eq_one e1
      have h3 := Nat.eq_zero_of_dvd_of_lt this (ZMod.val_lt _)
      rwa [ZMod.val_eq_zero, neg_eq_zero] at h3)
    (fun i x y => by
      change x * _ * (y * _)⁻¹ ∈ D ↔ x * y⁻¹ ∈ D
      simp [mul_assoc]) h1 h2 (i := (1 : ZMod (orderOf g))) hg1
  rw [← this, card_filter]
  push_cast
  refine sum_congr rfl fun x _ => ?_
  unfold ad
  refine if_congr ?_ rfl rfl
  change _ ↔ x * (x * g ^ (-(1 : ZMod (orderOf g))).val)⁻¹ ∈ D
  have e : (g ^ (-(1 : ZMod (orderOf g))).val)⁻¹ = g := by
    rw [inv_eq_iff_mul_eq_one]
    have e1 : ((-(1 : ZMod (orderOf g))).val + 1) % orderOf g = 0 := by
      have := ZMod.val_add (-(1 : ZMod (orderOf g))) 1
      rw [neg_add_cancel, ZMod.val_zero, ZMod.val_one] at this; exact this.symm
    rw [← pow_succ, ← hgp, e1, pow_zero]
  rw [_root_.mul_inv_rev, e, mul_assoc]

/-- The case of order exactly `p`. -/
theorem pds_count {D : Finset K} {k l m : ℕ} (hD : IsPDS D k l m) {r t : ℤ}
    (hs : r + t = (l : ℤ) - m) (hpr : r * t = (m : ℤ) - k) {p : ℕ} [Fact p.Prime]
    (h1 : ¬ (p : ℤ) ∣ r - t) (h2 : ¬ (p : ℤ) ∣ k - t) {g : K} (hg : orderOf g = p) :
    (#{x : K | x * g * x⁻¹ ∈ D} : ℤ) = k - r := pds_count_gen hD hs hpr h1 h2 hg.symm.dvd

/-- The centraliser of such an element has order dividing `k - r`. -/
theorem centralizer_dvd {D : Finset K} {k l m : ℕ} (hD : IsPDS D k l m) {r t : ℤ}
    (hs : r + t = (l : ℤ) - m) (hpr : r * t = (m : ℤ) - k) {p : ℕ} [hp : Fact p.Prime]
    (h1 : ¬ (p : ℤ) ∣ r - t) (h2 : ¬ (p : ℤ) ∣ k - t) {g : K} (hg : orderOf g = p) :
    (Nat.card (Subgroup.centralizer {g}) : ℤ) ∣ k - r := by
  classical
  rw [← pds_count hD hs hpr h1 h2 hg]
  rw [card_eq_sum_card_fiberwise (s := univ.filter fun x : K => x * g * x⁻¹ ∈ D)
    (f := fun x => x * g * x⁻¹) (t := D)
    (fun x hx => (mem_filter.1 (mem_coe.1 hx)).2), Int.natCast_dvd_natCast]
  refine dvd_sum fun d hd => ?_
  by_cases hx : ∃ x0, x0 * g * x0⁻¹ = d
  · obtain ⟨x0, hx0⟩ := hx
    refine dvd_of_eq ?_
    rw [Nat.card_eq_fintype_card, ← card_univ]
    refine card_bij (fun c _ => x0 * (c : K)) (fun c _ => ?_) (fun c _ c' _ e => ?_) fun x hx => ?_
    · have hc := Subgroup.mem_centralizer_singleton_iff.1 c.2
      have : x0 * (c : K) * g * (x0 * (c : K))⁻¹ = d := by
        rw [mul_assoc x0, hc, ← hx0]; group
      simp only [mem_filter, mem_univ, true_and]
      exact ⟨this ▸ hd, this⟩
    · exact Subtype.ext (mul_left_cancel e)
    · have hxd := (mem_filter.1 hx).2
      refine ⟨⟨x0⁻¹ * x, Subgroup.mem_centralizer_singleton_iff.2 ?_⟩, mem_univ _, by simp⟩
      have e : x * g = x0 * g * x0⁻¹ * x := by rw [hx0, ← hxd]; group
      change x0⁻¹ * x * g = g * (x0⁻¹ * x)
      rw [mul_assoc, e]; group
  · rw [filter_false_of_mem fun x _ e => hx ⟨x, e⟩]; simp

/-- **Centres.** If a group contains a regular partial difference set with integer eigenvalues
`r`, `t` and `0 < m < k`, `k + 1 < |K|`, then every prime dividing the order of the centre
divides `r - t`. -/
theorem centre {D : Finset K} {k l m : ℕ} (hD : IsPDS D k l m) (hm : 0 < m) (hmk : m < k)
    (hn : k + 1 < Fintype.card K) {r t : ℤ} (hs : r + t = (l : ℤ) - m) (hpr : r * t = (m : ℤ) - k)
    {p : ℕ} [hp : Fact p.Prime] (hZ : p ∣ Nat.card (Subgroup.center K)) : (p : ℤ) ∣ r - t := by
  by_contra h1
  obtain ⟨z, hz⟩ := exists_prime_orderOf_dvd_card' p hZ
  have hz' : orderOf (z : K) = p := by rw [← hz]; exact Subgroup.orderOf_coe z
  have hpar := srg_param hD.srg Fintype.card_pos hs hpr
  have main : ∀ r t : ℤ, r + t = (l : ℤ) - m → r * t = (m : ℤ) - k → ¬ (p : ℤ) ∣ r - t →
      ¬ (p : ℤ) ∣ k - t → (Fintype.card K : ℤ) * m = (k - t) * (k - r) → False := by
    intro r t hs hpr h1 h2 hpar
    have hc := pds_count hD hs hpr h1 h2 hz'
    have hcz : ∀ x : K, x * z * x⁻¹ = z := fun x => by
      rw [Subgroup.mem_center_iff.1 z.2 x]; group
    simp only [hcz] at hc
    by_cases hzD : (z : K) ∈ D
    · simp only [hzD, filter_true, card_univ] at hc
      rw [hc, mul_comm] at hpar
      have hkr : (k : ℤ) - r ≠ 0 := by rw [← hc]; have := Fintype.card_pos (α := K); omega
      have e1 : (m : ℤ) = k - t := mul_right_cancel₀ hkr hpar
      have e2 : t * (r + 1) = 0 := by linear_combination hpr + e1
      rcases mul_eq_zero.1 e2 with e | e
      · rw [e] at e1; omega
      · have : r = -1 := by linarith
        rw [this] at hc; omega
    · simp only [hzD, filter_false, card_empty] at hc
      rw [← hc] at hpar
      have : (Fintype.card K : ℤ) * m ≠ 0 :=
        mul_ne_zero (by have := Fintype.card_pos (α := K); omega) (by omega)
      exact this (by rw [hpar]; simp)
  have hp1 : ¬ (p : ℤ) ∣ t - r := fun e => h1 (by rw [← neg_sub]; exact (dvd_neg).2 e)
  by_cases h2 : (p : ℤ) ∣ k - t
  · exact main t r (by linarith) (by linarith) hp1
      (fun e => h1 (by have := dvd_sub h2 e; rwa [show (k : ℤ) - t - (k - r) = r - t by ring] at this))
      (by rw [hpar]; ring)
  · exact main r t hs hpr h1 h2 hpar

/-- **Nilpotent groups.** Under the same conditions, if the group is nilpotent then every prime
dividing its order divides `r - t`. -/
theorem nilpotent [Group.IsNilpotent K] {D : Finset K} {k l m : ℕ} (hD : IsPDS D k l m)
    (hm : 0 < m) (hmk : m < k) (hn : k + 1 < Fintype.card K) {r t : ℤ} (hs : r + t = (l : ℤ) - m)
    (hpr : r * t = (m : ℤ) - k) {p : ℕ} [hp : Fact p.Prime] (h : p ∣ Fintype.card K) :
    (p : ℤ) ∣ r - t :=
  centre hD hm hmk hn hs hpr
    (Group.IsNilpotent.prime_dvd_card_center (by rwa [Nat.card_eq_fintype_card]))

end pds
end DistanceRegular.Prime

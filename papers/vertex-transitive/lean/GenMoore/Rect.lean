import GenMoore.Conway
import GenMoore.Even

/-! # Symmetries of graphs with `λ = 0` and `μ = 2`

The degree is `t² + 1` and twice the number of vertices is `(t² - t + 2)(t² + t + 2)`. If each factor has a prime
divisor larger than `2 t`, no solvable group of symmetries is transitive on the vertices. -/

set_option autoImplicit false

namespace GenMoore

open Matrix Finset Polynomial

variable {V : Type*} [Fintype V] [DecidableEq V] {k : ℤ} {A : Matrix V V ℤ}

/-- The trace of an idempotent matrix is a natural number. -/
theorem trace_idem {E : Matrix V V ℝ} (h : E * E = E) : ∃ n : ℕ, trace E = n := by
  have h4 : IsIdempotentElem (toLin' E) := by
    unfold IsIdempotentElem
    rw [Module.End.mul_eq_comp, ← toLin'_mul, h]
  have h5 := (LinearMap.isProj_range_iff_isIdempotentElem (toLin' E)).2 h4
  exact ⟨_, by rw [← trace_toLin'_eq, h5.trace]⟩

/-- For `λ = 0`, `μ = 2` the degree is 0 or 1, or one more than a square. -/
theorem SRG.square (h : SRG k 0 2 A) (hk : 2 ≤ k) (x₀ : V) : IsSquare (k - 1) := by
  have hc := h.count x₀
  obtain ⟨N, hN⟩ : ∃ N : ℕ, N = Fintype.card V := ⟨_, rfl⟩
  rw [← hN] at hc
  have hNp : (0 : ℝ) < N := by
    rw [hN]; exact_mod_cast Fintype.card_pos_iff.2 ⟨x₀⟩
  have hcR : (k : ℝ) * k = k + 2 * (N - 1 - k) := by
    have : ((k * k : ℤ) : ℝ) = ((k + 0 * k + 2 * (N - 1 - k) : ℤ) : ℝ) := by rw [hc]
    push_cast at this; linarith
  have hkR : (2 : ℝ) ≤ k := by exact_mod_cast hk
  obtain ⟨s, hs⟩ : ∃ s : ℝ, s = Real.sqrt (k - 1) := ⟨_, rfl⟩
  have hs2 : s * s = k - 1 := by rw [hs]; exact Real.mul_self_sqrt (by linarith)
  have hs0 : s ≠ 0 := fun h0 => by rw [h0] at hs2; linarith
  obtain ⟨c, hc'⟩ : ∃ c : ℝ, c = (k + 1) / N := ⟨_, rfl⟩
  have hcN : c * N = k + 1 := by rw [hc']; field_simp
  have hi : (N : ℝ)⁻¹ * N = 1 := by field_simp
  let Q : Matrix V V ℝ := Matrix.of fun x y => (if x = y then 1 else 0) - (N : ℝ)⁻¹
  let F : Matrix V V ℝ := Matrix.of fun x y => (A x y : ℝ) + (if x = y then 1 else 0) - c
  have row : ∀ x, ∑ y, (A x y : ℝ) = k := fun x => by exact_mod_cast h.row x
  have row' : ∀ x, ∑ y, (A y x : ℝ) = k := fun x => by simp_rw [h.sym _ x]; exact row x
  have sq : ∀ x y, ∑ z, (A x z : ℝ) * A z y = if x = y then (k : ℝ) else 2 * (1 - A x y) := fun x y => by
    have := h.sq x y
    have h3 : ((∑ z, A x z * A z y : ℤ) : ℝ) = ((if x = y then k else 0 * A x y + 2 * (1 - A x y) : ℤ) : ℝ) := by rw [this]
    push_cast at h3; rw [h3]; split_ifs <;> ring
  have cN : ∑ _x : V, (1 : ℝ) = N := by rw [sum_const, card_univ, hN]; simp
  have QQ : Q * Q = Q := by
    ext x y
    rw [Matrix.mul_apply]
    have e : ∀ z, Q x z * Q z y = (if x = z then if z = y then 1 else 0 else 0) - (N : ℝ)⁻¹ * (if x = z then 1 else 0)
        - (N : ℝ)⁻¹ * (if z = y then 1 else 0) + (N : ℝ)⁻¹ * (N : ℝ)⁻¹ * 1 := fun z => by
      simp only [Q, Matrix.of_apply]; split_ifs <;> ring
    simp_rw [e, sum_add_distrib, sum_sub_distrib, ← mul_sum, cN, sum_ite_eq, sum_ite_eq', mem_univ, if_true]
    simp only [Q, Matrix.of_apply]
    linear_combination (N : ℝ)⁻¹ * hi
  have FQ : F * Q = F := by
    ext x y
    rw [Matrix.mul_apply]
    have e : ∀ z, F x z * Q z y = (if z = y then (A x z : ℝ) else 0) + (if x = z then if z = y then 1 else 0 else 0)
        - c * (if z = y then 1 else 0) - (N : ℝ)⁻¹ * A x z - (N : ℝ)⁻¹ * (if x = z then 1 else 0)
        + c * (N : ℝ)⁻¹ * 1 := fun z => by
      simp only [F, Q, Matrix.of_apply]; split_ifs <;> ring
    simp_rw [e, sum_add_distrib, sum_sub_distrib, sum_add_distrib, ← mul_sum, cN, row, sum_ite_eq, sum_ite_eq',
      mem_univ, if_true]
    simp only [F, Matrix.of_apply]
    linear_combination (N : ℝ)⁻¹ * hcN
  have QF : Q * F = F := by
    have e1 : Qᵀ = Q := by ext x y; simp only [Q, Matrix.transpose_apply, Matrix.of_apply, eq_comm]
    have e2 : Fᵀ = F := by ext x y; simp only [F, Matrix.transpose_apply, Matrix.of_apply, eq_comm, h.sym y x]
    have := congrArg Matrix.transpose FQ
    rwa [Matrix.transpose_mul, e1, e2] at this
  have FF : F * F = (s * s) • Q := by
    ext x y
    rw [Matrix.mul_apply]
    have e : ∀ z, F x z * F z y = (A x z : ℝ) * A z y + (if z = y then (A x z : ℝ) else 0)
        + (if x = z then (A z y : ℝ) else 0) + (if x = z then if z = y then 1 else 0 else 0)
        - c * A x z - c * A z y - c * (if x = z then 1 else 0) - c * (if z = y then 1 else 0) + c * c * 1 := fun z => by
      simp only [F, Matrix.of_apply]; split_ifs <;> ring
    simp_rw [e, sum_add_distrib, sum_sub_distrib, sum_add_distrib, ← mul_sum, cN, sq, row, row', sum_ite_eq,
      sum_ite_eq', mem_univ, if_true]
    rw [Matrix.smul_apply, smul_eq_mul, hs2]
    have e5 : c * (k + 1) = 2 + (k - 1) * (N : ℝ)⁻¹ := by
      rw [hc']; field_simp; linarith
    have e6 : c * c * N = c * (k + 1) := by rw [mul_assoc, hcN]
    simp only [Q, Matrix.of_apply]
    split_ifs with h3
    · rw [← h3, h.diag]; push_cast; linarith
    · linarith
  have idem : ∀ u : ℝ, u * u = 1 → ((2 : ℝ)⁻¹ • (Q + (u * s⁻¹) • F)) * ((2 : ℝ)⁻¹ • (Q + (u * s⁻¹) • F)) =
      (2 : ℝ)⁻¹ • (Q + (u * s⁻¹) • F) := fun u hu => by
    rw [Matrix.smul_mul, Matrix.mul_smul, add_mul, mul_add, mul_add, QQ, Matrix.mul_smul, Matrix.smul_mul, QF,
      Matrix.smul_mul, Matrix.mul_smul, FQ, FF, smul_smul, smul_smul, smul_smul]
    have : u * s⁻¹ * (u * s⁻¹) * (s * s) = 1 := by field_simp; linarith
    rw [this, one_smul]
    ext x y; simp only [Matrix.smul_apply, Matrix.add_apply, smul_eq_mul]; ring
  obtain ⟨n₁, h1⟩ := trace_idem (idem 1 (by norm_num))
  obtain ⟨n₂, h2⟩ := trace_idem (idem (-1) (by norm_num))
  have tF : trace F = N - (k + 1) := by
    have : trace F = ∑ x : V, (1 - c) * 1 := by
      rw [Matrix.trace]; refine sum_congr rfl fun x _ => ?_
      simp [F, h.diag]
    rw [this, ← mul_sum, cN]; linarith
  rw [trace_smul, trace_add, trace_smul, tF, smul_eq_mul, smul_eq_mul] at h1 h2
  have h3 : (N : ℝ) - (k + 1) = s * (n₁ - n₂) := by
    have : ((n₁ : ℝ) - n₂) = s⁻¹ * (N - (k + 1)) := by rw [← h1, ← h2]; ring
    rw [this]; field_simp
  have h4 : ((N : ℤ) - (k + 1)) ^ 2 = (k - 1) * ((n₁ : ℤ) - n₂) ^ 2 := by
    have : ((N : ℝ) - (k + 1)) ^ 2 = (k - 1) * ((n₁ : ℝ) - n₂) ^ 2 := by rw [h3, ← hs2]; ring
    exact_mod_cast this
  have h5 : (N : ℤ) - (k + 1) ≠ 0 := fun h0 => by nlinarith
  have h6 : ((n₁ : ℤ) - n₂) ≠ 0 := fun h0 => h5 (by rw [h0] at h4; simpa using h4)
  have h7 : ((n₁ : ℤ) - n₂) ∣ (N : ℤ) - (k + 1) :=
    (Int.pow_dvd_pow_iff two_ne_zero).1 ⟨k - 1, by rw [h4]; ring⟩
  obtain ⟨w, hw⟩ := h7
  refine ⟨w, ?_⟩
  have h8 : ((n₁ : ℤ) - n₂) ^ 2 * (k - 1 - w * w) = 0 := by rw [hw] at h4; linarith
  rcases mul_eq_zero.1 h8 with h9 | h9
  · exact absurd h9 (pow_ne_zero 2 h6)
  · linarith

section group

variable {G : Type*} [Group G] [Finite G] [MulAction G V] [FaithfulSMul G V]

/-- **No fixed vertices.** In degree `t² + 1`, a symmetry of prime order `q` has no fixed vertex if `q` divides the
number of vertices and `q > 2 t`. -/
theorem SRG.no_fixed {t : ℕ} (ht : 3 ≤ t) (h : SRG ((t : ℤ) ^ 2 + 1) 0 2 A)
    (hG : ∀ (g : G) x y, A (g • x) (g • y) = A x y) {q : ℕ} (hq : q.Prime) (hqt : 2 * t < q)
    (hqV : q ∣ Fintype.card V) (g : G) (v : V) (ho : orderOf g = q) : g • v ≠ v := by
  intro hv
  have ho' : orderOf (MulAction.toPerm g : Equiv.Perm V) = q := by rw [orderOf_toPerm, ho]
  obtain ⟨d, hd, hb⟩ := h.fixed (σ := MulAction.toPerm g) (fun x y => hG g x y) hq ho' (by exact_mod_cast hq.pos)
    (by exact_mod_cast (by omega : 2 < q)) le_rfl (v := v) hv
  obtain ⟨N, hN⟩ : ∃ N, N = Fintype.card {x : V // (MulAction.toPerm g : Equiv.Perm V) x = x} := ⟨_, rfl⟩
  have hc := hd.count ⟨v, hv⟩
  have hcV := h.count v
  have hd0 : 0 ≤ d := by
    rw [← hd.row ⟨v, hv⟩]; exact sum_nonneg fun w _ => by rcases hd.zo ⟨v, hv⟩ w with e | e <;> rw [e]; norm_num
  have hdsq : 2 ≤ d → IsSquare (d - 1) := fun h2 => hd.square h2 ⟨v, hv⟩
  rw [← hN] at hb hc
  have hqN : q ∣ N := by
    have : Fact q.Prime := ⟨hq⟩
    have h3 := Equiv.Perm.card_fixedPoints_modEq (f := (MulAction.toPerm g : V → V)) (p := q) (n := 1) (by
      rw [pow_one]; funext x
      change (MulAction.toPerm g : Equiv.Perm V)^[q] x = x
      rw [Equiv.Perm.iterate_eq_pow, ← ho', pow_orderOf_eq_one]; rfl)
    have h4 : Fintype.card (Function.fixedPoints (MulAction.toPerm g : V → V)) = N := by
      rw [hN]; exact Fintype.card_congr (Equiv.refl _)
    rw [h4] at h3
    exact (Nat.ModEq.dvd_iff h3 dvd_rfl).1 hqV
  have hlt : (N : ℤ) < Fintype.card V := by
    rw [hN]
    have h3 : ∃ x : V, ¬ (MulAction.toPerm g : Equiv.Perm V) x = x := by
      by_contra hn
      push Not at hn
      have : (MulAction.toPerm g : Equiv.Perm V) = 1 := Equiv.ext hn
      rw [this, orderOf_one] at ho'
      exact hq.one_lt.ne ho'
    obtain ⟨x, hx⟩ := h3
    exact_mod_cast Fintype.card_subtype_lt (p := fun x => (MulAction.toPerm g : Equiv.Perm V) x = x) hx
  have htZ : (3 : ℤ) ≤ t := by exact_mod_cast ht
  obtain ⟨T, hT⟩ : ∃ T : ℤ, T = t := ⟨_, rfl⟩
  rw [← hT] at hb hcV htZ
  have h2N : 2 * (N : ℤ) = d ^ 2 + d + 2 := by linarith
  have h2n : 2 * (Fintype.card V : ℤ) = (T ^ 2 + 1) ^ 2 + (T ^ 2 + 1) + 2 := by linarith
  have hdk : d < T ^ 2 + 1 := by
    by_contra hk
    nlinarith [not_lt.1 hk, sq_nonneg T]
  have hdT : d ≤ T := by
    have h5 : (T ^ 2 + 1 - d) * (d ^ 2 - T ^ 2) ≤ 0 := by nlinarith
    have h6 : d ^ 2 - T ^ 2 ≤ 0 := by
      by_contra h7
      nlinarith [mul_pos (sub_pos.2 hdk) (not_le.1 h7)]
    nlinarith
  have hqd : (q : ℤ) ∣ d ^ 2 + d + 2 := by rw [← h2N]; exact (Int.natCast_dvd_natCast.2 hqN).mul_left 2
  have hqT : 2 * T < q := by rw [hT]; exact_mod_cast hqt
  rcases lt_or_ge d 2 with h7 | h7
  · have := Int.le_of_dvd (by positivity) hqd
    have h8 : d = 0 ∨ d = 1 := by omega
    rcases h8 with rfl | rfl <;> norm_num at this <;> linarith
  · obtain ⟨s, hs⟩ := hdsq h7
    have h8 : d ^ 2 + d + 2 = (s ^ 2 - s + 2) * (s ^ 2 + s + 2) := by
      rw [show d = s * s + 1 by linarith]; ring
    rw [h8] at hqd
    have hs2 : s ^ 2 ≤ T - 1 := by nlinarith
    rcases Int.Prime.dvd_mul' hq hqd with h9 | h9 <;>
      have := Int.le_of_dvd (by nlinarith [sq_nonneg (s - 1), sq_nonneg (s + 1)]) h9 <;>
      nlinarith [sq_nonneg (s - 1), sq_nonneg (s + 1), sq_nonneg (s - 2), sq_nonneg (s + 2)]

/-- **The infinite family.** Let a strongly regular graph have degree `t² + 1`, `λ = 0` and `μ = 2`. Let
`t² - t + 2` have a prime divisor `p > 2 t`, and let `t² + t + 2` have a prime divisor `r > 2 t`. In a
vertex-transitive group of symmetries, a normal subgroup has order divisible by `p` exactly when it has order
divisible by `r`. The group is not solvable. -/
theorem SRG.rect {t : ℕ} (ht : 3 ≤ t) (h : SRG ((t : ℤ) ^ 2 + 1) 0 2 A) [Nonempty V]
    [MulAction.IsPretransitive G V] (hG : ∀ (g : G) x y, A (g • x) (g • y) = A x y) {p r : ℕ}
    (hp : p.Prime) (hr : r.Prime) (hpt : 2 * t < p) (hrt : 2 * t < r) (hpa : (p : ℤ) ∣ (t : ℤ) ^ 2 - t + 2)
    (hrb : (r : ℤ) ∣ (t : ℤ) ^ 2 + t + 2) :
    (∀ N : Subgroup G, N.Normal → (p ∣ Nat.card N ↔ r ∣ Nat.card N)) ∧ ¬ Group.IsSolvable G := by
  obtain ⟨v⟩ := ‹Nonempty V›
  have h2n : 2 * (Fintype.card V : ℤ) = ((t : ℤ) ^ 2 - t + 2) * ((t : ℤ) ^ 2 + t + 2) := by
    have := h.count v; linarith
  have htZ : (3 : ℤ) ≤ t := by exact_mod_cast ht
  have hptZ : 2 * (t : ℤ) < p := by exact_mod_cast hpt
  have hrtZ : 2 * (t : ℤ) < r := by exact_mod_cast hrt
  obtain ⟨T, hT⟩ : ∃ T : ℤ, T = t := ⟨_, rfl⟩
  simp only [← hT] at h h2n htZ hptZ hrtZ hpa hrb
  have n2T : ∀ q : ℕ, 2 * T < q → ¬ (q : ℤ) ∣ 2 * T := fun q hq hd => by
    have := Int.le_of_dvd (by linarith) hd; linarith
  have odd : ∀ q : ℕ, q.Prime → 2 * T < q → ¬ (q : ℤ) ∣ 2 := fun q _ hq hd => by
    have := Int.le_of_dvd (by norm_num) hd; linarith
  have pb : ¬ (p : ℤ) ∣ T ^ 2 + T + 2 := fun hd => n2T p hptZ (by have := dvd_sub hd hpa; ring_nf at this ⊢; exact this)
  have ra : ¬ (r : ℤ) ∣ T ^ 2 - T + 2 := fun hd => n2T r hrtZ (by have := dvd_sub hrb hd; ring_nf at this ⊢; exact this)
  have dvdV : ∀ q : ℕ, q.Prime → 2 * T < q → (q : ℤ) ∣ (T ^ 2 - T + 2) * (T ^ 2 + T + 2) → q ∣ Fintype.card V :=
    fun q hq h1 hd => by
      rw [← h2n] at hd
      exact_mod_cast (Int.Prime.dvd_mul' hq hd).resolve_left (odd q hq h1)
  have sqa : ∀ q : ℕ, q.Prime → 2 * T < q → ¬ ((q : ℤ) ∣ T ^ 2 - T + 2 ∧ (q : ℤ) ∣ T ^ 2 + T + 2) →
      ¬ q ^ 2 ∣ Fintype.card V := fun q hq h1 hn hd => by
    have hd' : (q : ℤ) ^ 2 ∣ (T ^ 2 - T + 2) * (T ^ 2 + T + 2) := by
      rw [← h2n]; exact (by exact_mod_cast hd : (q : ℤ) ^ 2 ∣ Fintype.card V).mul_left 2
    have hqp : Prime (q : ℤ) := Nat.prime_iff_prime_int.1 hq
    have hbig : T ^ 2 + T + 2 < (q : ℤ) ^ 2 := by nlinarith
    by_cases h3 : (q : ℤ) ∣ T ^ 2 - T + 2
    · have h4 := hqp.pow_dvd_of_dvd_mul_right 2 (fun h5 => hn ⟨h3, h5⟩) hd'
      have := Int.le_of_dvd (by nlinarith) h4; linarith
    · have h4 := hqp.pow_dvd_of_dvd_mul_left 2 h3 hd'
      have := Int.le_of_dvd (by nlinarith) h4; linarith
  have hpV := dvdV p hp hptZ (hpa.mul_right _)
  have hrV := dvdV r hr hrtZ (hrb.mul_left _)
  have hpr : p ≠ r := fun e => pb (e ▸ hrb)
  have hpo : ¬ (2 : ℤ) ∣ p := fun hd => by
    have := (Nat.prime_dvd_prime_iff_eq Nat.prime_two hp).1 (by exact_mod_cast hd); omega
  have hro : ¬ (2 : ℤ) ∣ r := fun hd => by
    have := (Nat.prime_dvd_prime_iff_eq Nat.prime_two hr).1 (by exact_mod_cast hd); omega
  have h1 : ¬ r ∣ p - 1 := fun ⟨j, hj⟩ => by
    have hj' : (p : ℤ) = r * j + 1 := by have := hp.pos; exact_mod_cast (by omega : p = r * j + 1)
    have hj2 : (2 : ℤ) ≤ j := by
      have : j ≠ 0 := fun e => by rw [e] at hj; have := hp.one_lt; omega
      have : j ≠ 1 := fun e => by rw [e] at hj'; omega
      omega
    obtain ⟨w, hw⟩ := hpa
    have hw0 : 0 < w := by by_contra hc; nlinarith
    have hpb : 4 * T < p := by nlinarith
    have hwT : w < T := by by_contra hc; nlinarith
    have hwe : (2 : ℤ) ∣ w := by
      have h3 : (2 : ℤ) ∣ p * w := by
        rw [← hw]
        rcases Int.even_or_odd' T with ⟨a, rfl | rfl⟩
        · exact ⟨2 * a ^ 2 - a + 1, by ring⟩
        · exact ⟨2 * a ^ 2 + a + 1, by ring⟩
      exact (Int.prime_two.dvd_or_dvd h3).resolve_left hpo
    have h4 : (r : ℤ) ∣ w + 2 * T := by
      have : w + 2 * T = (T ^ 2 + T + 2) - r * (j * w) := by rw [hj'] at hw; linear_combination -hw
      rw [this]; exact dvd_sub hrb (Dvd.intro _ rfl)
    obtain ⟨u, hu⟩ := h4
    have hu1 : u = 1 := by
      have a1 : 0 < u := by by_contra hc; nlinarith
      have a2 : u < 2 := by by_contra hc; nlinarith
      omega
    rw [hu1, mul_one] at hu
    exact hro (hu ▸ dvd_add hwe (Dvd.intro _ rfl))
  have h2 : ¬ p ∣ r - 1 := fun ⟨j, hj⟩ => by
    have hj' : (r : ℤ) = p * j + 1 := by have := hr.pos; exact_mod_cast (by omega : r = p * j + 1)
    have hj2 : (2 : ℤ) ≤ j := by
      have : j ≠ 0 := fun e => by rw [e] at hj; have := hr.one_lt; omega
      have : j ≠ 1 := fun e => by rw [e] at hj'; omega
      omega
    obtain ⟨u, hu⟩ := hrb
    have hu0 : 0 < u := by by_contra hc; nlinarith
    have hrb' : 4 * T < r := by nlinarith
    have huT : u < T := by by_contra hc; nlinarith
    have h4 : (p : ℤ) ∣ 2 * T - u := by
      have : 2 * T - u = p * (j * u) - (T ^ 2 - T + 2) := by rw [hj'] at hu; linear_combination hu
      rw [this]; exact dvd_sub (Dvd.intro _ rfl) hpa
    have := Int.le_of_dvd (by linarith) h4
    linarith
  rw [hT] at h
  refine (h.twoValue (s := (t : ℤ) - 1) (t := -(t : ℤ) - 1) (by ring) (by ring)).group ?_ ?_ hG hp hr hpr ?_ ?_ ?_ ?_
    hpV hrV (sqa p hp hptZ fun e => pb e.2) (sqa r hr hrtZ fun e => ra e.1) h1 h2
    (fun g v ho => h.no_fixed ht hG hp hpt hpV g v ho) (fun g v ho => h.no_fixed ht hG hr hrt hrV g v ho) <;>
    rw [← hT]
  · intro e; nlinarith
  · intro e; nlinarith
  · convert hpa using 1; ring
  · convert hrb using 1; ring
  · rw [show T - 1 - (-T - 1) = 2 * T by ring]; exact n2T p hptZ
  · rw [show T - 1 - (-T - 1) = 2 * T by ring]; exact n2T r hrtZ

end group

end GenMoore

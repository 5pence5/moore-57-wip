import GenMoore.FreeSRG
import GenMoore.Link

/-! # Symmetries of graphs with `λ = 1` and `μ = 2` -/

set_option autoImplicit false

namespace GenMoore

open Matrix Finset Polynomial

/-- The adjacency matrix of a strongly regular graph of degree `k`, in which adjacent vertices have `l` and
other pairs have `m` common neighbours. -/
structure SRG {V : Type*} [Fintype V] [DecidableEq V] (k l m : ℤ) (A : Matrix V V ℤ) : Prop where
  zo : ∀ x y, A x y = 0 ∨ A x y = 1
  sym : ∀ x y, A x y = A y x
  diag : ∀ x, A x x = 0
  row : ∀ x, ∑ y, A x y = k
  sq : ∀ x y, ∑ z, A x z * A z y = if x = y then k else l * A x y + m * (1 - A x y)

variable {V : Type*} [Fintype V] [DecidableEq V] {k l m : ℤ} {A : Matrix V V ℤ}

/-- The number of vertices, from counting walks of length 2. -/
theorem SRG.count (h : SRG k l m A) (x : V) :
    k * k = k + l * k + m * (Fintype.card V - 1 - k) := by
  have h1 : ∑ y, ∑ z, A x z * A z y = k * k := by
    rw [sum_comm]; simp_rw [← mul_sum, h.row]; rw [← sum_mul, h.row]
  rw [← h1]
  have h2 : ∀ y, ∑ z, A x z * A z y = (if x = y then k - m else 0) + (l - m) * A x y + m := fun y => by
    rw [h.sq]; split_ifs with h3
    · rw [← h3, h.diag]; ring
    · ring
  simp_rw [h2]
  rw [sum_add_distrib, sum_add_distrib, sum_ite_eq, ← mul_sum, h.row, sum_const, card_univ]
  simp; ring

theorem SRG.twoValue (h : SRG k l m A) {s t : ℤ} (h1 : s + t = l - m) (h2 : s * t = m - k) :
    TwoValue k s t m A := by
  refine ⟨h.row, fun x y => ?_⟩
  rw [h.sq, h1, h2]; split_ifs with h3
  · rw [← h3, h.diag]; ring
  · ring

/-- **Trace test.** If a prime `q` divides `(l - m)² + 4 (k - m)`, and `c` satisfies
`q ∣ 2 k - (l - m) - n c`, then `q ∣ n (-(l - m) - c)`. -/
theorem SRG.trace_test (h : SRG k l m A) {q : ℕ} (hq : q.Prime) {c : ℤ}
    (h1 : (q : ℤ) ∣ (l - m) ^ 2 + 4 * (k - m)) (h2 : (q : ℤ) ∣ 2 * k - (l - m) - Fintype.card V * c) :
    (q : ℤ) ∣ Fintype.card V * (-(l - m) - c) := by
  have : Fact q.Prime := ⟨hq⟩
  let D : Matrix V V ℤ := Matrix.of fun x y => 2 * A x y - (if x = y then l - m else 0) - c
  have hD : ∀ x y, ∑ z, D x z * D z y =
      (if x = y then (l - m) ^ 2 + 4 * (k - m) else 0) + (4 * m - 2 * c * (2 * k - (l - m)) +
        Fintype.card V * c ^ 2) := fun x y => by
    have e : ∀ z, D x z * D z y = 4 * (A x z * A z y) - 2 * (l - m) * (if x = z then A z y else 0) -
        2 * (l - m) * (if z = y then A x z else 0) + (l - m) ^ 2 * (if x = z then if z = y then 1 else 0 else 0) -
        2 * c * A x z - 2 * c * A y z + c * (l - m) * (if x = z then 1 else 0) +
        c * (l - m) * (if z = y then 1 else 0) + c ^ 2 := fun z => by
      simp only [D, Matrix.of_apply]; rw [h.sym y z]; split_ifs <;> ring
    simp_rw [e]
    simp only [sum_add_distrib, sum_sub_distrib, ← mul_sum, h.row, h.sq, sum_ite_eq, sum_ite_eq', mem_univ,
      if_true, sum_const, card_univ, nsmul_eq_mul]
    split_ifs with h3
    · rw [← h3, h.diag]; ring
    · ring
  let E : Matrix V V (ZMod q) := D.map (Int.castRingHom (ZMod q))
  have hE2 : ∀ x y, (E * E) x y = ((4 * m - 2 * c * (2 * k - (l - m)) + Fintype.card V * c ^ 2 : ℤ) : ZMod q) :=
    fun x y => by
      have h3 : (E * E) x y = ((∑ z, D x z * D z y : ℤ) : ZMod q) := by
        rw [Matrix.mul_apply]; push_cast; rfl
      rw [h3, hD]
      have h4 : (((l - m) ^ 2 + 4 * (k - m) : ℤ) : ZMod q) = 0 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ q).2 h1
      split_ifs
      · rw [Int.cast_add, h4, zero_add]
      · rw [zero_add]
  have hE1 : ∀ x, ∑ y, E x y = 0 := fun x => by
    have h3 : ∑ y, E x y = ((∑ y, D x y : ℤ) : ZMod q) := by push_cast; rfl
    rw [h3, ZMod.intCast_zmod_eq_zero_iff_dvd]
    have : ∑ y, D x y = 2 * k - (l - m) - Fintype.card V * c := by
      simp only [D, Matrix.of_apply, sum_sub_distrib, ← mul_sum, h.row, sum_ite_eq, mem_univ, if_true, sum_const,
        card_univ, nsmul_eq_mul]
    rw [this]; exact h2
  have hnil : IsNilpotent E := ⟨3, by
    ext x y
    have h3 : E ^ 3 = E * (E * E) := by rw [pow_succ', pow_two]
    rw [h3, Matrix.mul_apply]
    simp_rw [hE2]
    rw [← sum_mul, hE1, zero_mul, Matrix.zero_apply]⟩
  have h5 := (Matrix.isNilpotent_trace_of_isNilpotent hnil).eq_zero
  have h6 : E.trace = ((Fintype.card V * (-(l - m) - c) : ℤ) : ZMod q) := by
    have h7 : E.trace = ((∑ x, D x x : ℤ) : ZMod q) := by rw [Matrix.trace]; push_cast; rfl
    rw [h7]; congr 1
    simp only [D, Matrix.of_apply, h.diag, if_true, sum_const, card_univ, nsmul_eq_mul]; ring
  rw [h6, ZMod.intCast_zmod_eq_zero_iff_dvd] at h5
  exact h5

/-! ### The fixed vertices of a symmetry of prime order -/

variable {σ : Equiv.Perm V} {q : ℕ}

/-- A common neighbour of two fixed vertices is fixed, if there are fewer than `q` of them. -/
theorem SRG.common_fixed (h : SRG k l m A) (hσ : ∀ x y, A (σ x) (σ y) = A x y) (hq : q.Prime)
    (ho : orderOf σ = q) (hl : l < q) (hm : m < q) {x y z : V} (hxy : x ≠ y) (hx : σ x = x) (hy : σ y = y)
    (h1 : A x z = 1) (h2 : A z y = 1) : σ z = z := by
  by_contra hz
  have hxj : ∀ j : ℕ, (σ ^ j) x = x := fun j => by
    induction j with
    | zero => rfl
    | succ j ih => rw [pow_succ', Equiv.Perm.mul_apply, ih, hx]
  have hyj : ∀ j : ℕ, (σ ^ j) y = y := fun j => by
    induction j with
    | zero => rfl
    | succ j ih => rw [pow_succ', Equiv.Perm.mul_apply, ih, hy]
  have hA : ∀ (j : ℕ) u v, A ((σ ^ j) u) ((σ ^ j) v) = A u v := fun j => by
    induction j with
    | zero => intro u v; rfl
    | succ j ih => intro u v; rw [pow_succ', Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, hσ, ih]
  have hmin : Function.minimalPeriod σ z = q := by
    have h3 : Function.minimalPeriod σ z ∣ q := by
      refine Function.IsPeriodicPt.minimalPeriod_dvd ?_
      change σ^[q] z = z
      rw [Equiv.Perm.iterate_eq_pow, ← ho, pow_orderOf_eq_one]; rfl
    rcases (Nat.dvd_prime hq).1 h3 with h4 | h4
    · exact absurd (Function.minimalPeriod_eq_one_iff_isFixedPt.1 h4) hz
    · exact h4
  have hinj : Set.InjOn (fun j : ℕ => (σ ^ j) z) (range q : Set ℕ) := fun i hi j hj hij => by
    have hi' := mem_range.1 (mem_coe.1 hi)
    have hj' := mem_range.1 (mem_coe.1 hj)
    simp only [← Equiv.Perm.iterate_eq_pow] at hij
    exact (Function.iterate_injOn_Iio_minimalPeriod (f := σ) (x := z)) (by rw [Set.mem_Iio, hmin]; exact hi')
      (by rw [Set.mem_Iio, hmin]; exact hj') hij
  have h5 : (q : ℤ) ≤ ∑ z, A x z * A z y := by
    calc (q : ℤ) = ∑ w ∈ (range q).image (fun j : ℕ => (σ ^ j) z), 1 := by
          rw [sum_const, card_image_of_injOn hinj, card_range]; simp
      _ ≤ ∑ w ∈ (range q).image (fun j : ℕ => (σ ^ j) z), A x w * A w y := by
          refine sum_le_sum fun w hw => ?_
          obtain ⟨j, -, rfl⟩ := mem_image.1 hw
          have e1 := hA j x z
          have e2 := hA j z y
          rw [hxj] at e1; rw [hyj] at e2
          rw [e1, e2, h1, h2, one_mul]
      _ ≤ _ := sum_le_sum_of_subset_of_nonneg (subset_univ _) fun w _ _ => by
          rcases h.zo x w with e | e <;> rcases h.zo w y with e' | e' <;> rw [e, e'] <;> norm_num
  rw [h.sq, ite_eq_right hxy] at h5
  rcases h.zo x y with e | e <;> rw [e] at h5 <;> linarith

/-- **The fixed vertices form a smaller graph of the same kind**, for a symmetry of prime order larger than
`l` and `m`. Each other vertex has at most one neighbour among them. -/
theorem SRG.fixed (h : SRG k l m A) (hσ : ∀ x y, A (σ x) (σ y) = A x y) (hq : q.Prime)
    (ho : orderOf σ = q) (hl : l < q) (hm : m < q) (hm2 : 2 ≤ m) {v : V} (hv : σ v = v) :
    ∃ d : ℤ, SRG d l m (fun x y : {x // σ x = x} => A x y) ∧
      Fintype.card {x // σ x = x} * (k - d) ≤ Fintype.card V - Fintype.card {x // σ x = x} := by
  have tosub : ∀ f : V → ℤ, (∀ w, σ w ≠ w → f w = 0) → ∑ w : {x // σ x = x}, f w = ∑ w, f w := fun f hf => by
    rw [← Finset.sum_subtype (univ.filter fun w => σ w = w) (fun w => by simp) f]
    exact sum_subset (subset_univ _) fun w _ hw => hf w fun h1 => hw (by simp [h1])
  obtain ⟨D, hD⟩ : ∃ D : {x // σ x = x} → ℤ, ∀ x : {x // σ x = x}, ∑ y : {x // σ x = x}, A x y = D x := ⟨_, fun _ => rfl⟩
  have sq' : ∀ x y : {x // σ x = x}, ∑ w : {x // σ x = x}, A x w * A w y =
      (if x = y then D x - m else 0) + (l - m) * A x y + m := fun x y => by
    by_cases hxy : x = y
    · subst hxy
      rw [ite_eq_left rfl, h.diag, ← hD]
      have : ∀ w : {x // σ x = x}, A x w * A w x = A x w := fun w => by
        rw [h.sym w x]; rcases h.zo x w with e | e <;> rw [e] <;> norm_num
      rw [sum_congr rfl fun w _ => this w]; ring
    · have hxy' : (x : V) ≠ y := fun e => hxy (Subtype.ext e)
      rw [tosub (fun w => A x w * A w y) fun w hw => ?_, h.sq, ite_eq_right hxy', ite_eq_right hxy]
      · ring
      · rcases h.zo x w with e | e
        · rw [e, zero_mul]
        · rcases h.zo w y with e' | e'
          · rw [e', mul_zero]
          · exact absurd (h.common_fixed hσ hq ho hl hm hxy' x.2 y.2 e e') hw
  have reg : ∀ x z, D x = D z := fun x z => by
    have e1 : ∑ y : {x // σ x = x}, A x y * ∑ w : {x // σ x = x}, A y w * A w z =
        ∑ w : {x // σ x = x}, (∑ y : {x // σ x = x}, A x y * A y w) * A w z := by
      simp_rw [mul_sum, sum_mul]; rw [sum_comm]
      exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring
    simp_rw [sq'] at e1
    have e2 : ∀ y : {x // σ x = x}, A x y * ((if y = z then D y - m else 0) + (l - m) * A y z + m) =
        (if y = z then A x y * (D y - m) else 0) + (l - m) * (A x y * A y z) + m * A x y := fun y => by
      split_ifs <;> ring
    have e3 : ∀ w : {x // σ x = x}, ((if x = w then D x - m else 0) + (l - m) * A x w + m) * A w z =
        (if x = w then (D x - m) * A w z else 0) + (l - m) * (A x w * A w z) + m * A z w := fun y => by
      rw [h.sym z y]; split_ifs <;> ring
    simp_rw [e2, e3, sum_add_distrib, sum_ite_eq, sum_ite_eq', ← mul_sum, hD] at e1
    simp only [mem_univ, if_true] at e1
    have e4 : (D x - D z) * (m - A x z) = 0 := by linarith
    rcases mul_eq_zero.1 e4 with e5 | e5
    · linarith
    · rcases h.zo x z with e | e <;> rw [e] at e5 <;> linarith
  refine ⟨D ⟨v, hv⟩, ⟨fun x y => h.zo x y, fun x y => h.sym x y, fun x => h.diag x,
    fun x => by rw [hD]; exact reg _ _, fun x y => ?_⟩, ?_⟩
  · rw [sq' x y]; split_ifs with h3
    · rw [← h3, h.diag, reg x ⟨v, hv⟩]; ring
    · ring
  · -- count the edges that leave the fixed set
    have e1 : ∀ y : V, σ y ≠ y → ∑ x : {x // σ x = x}, A x y ≤ 1 := fun y hy => by
      by_contra hc
      have h2 : 1 < ∑ x : {x // σ x = x}, A x y := not_le.1 hc
      have h3 : ∃ x : {x // σ x = x}, A x y = 1 := by
        by_contra hn
        push Not at hn
        rw [sum_eq_zero fun (x : {x // σ x = x}) _ => (h.zo x y).resolve_right (hn x)] at h2
        norm_num at h2
      obtain ⟨x, hx⟩ := h3
      have h4 : ∃ z : {x // σ x = x}, z ≠ x ∧ A z y = 1 := by
        by_contra hn
        push Not at hn
        rw [sum_eq_single x (fun z _ hz => (h.zo z y).resolve_right (hn z hz)) (by simp), hx] at h2
        norm_num at h2
      obtain ⟨z, hz, hz1⟩ := h4
      exact hy (h.common_fixed hσ hq ho hl hm (fun e => hz (Subtype.ext e).symm) x.2 z.2 hx (by rw [h.sym]; exact hz1))
    have e2 : ∑ y ∈ univ.filter (fun y => ¬ σ y = y), ∑ x : {x // σ x = x}, A x y ≤
        ∑ y ∈ univ.filter (fun y => ¬ σ y = y), 1 :=
      sum_le_sum fun y hy => e1 y (mem_filter.1 hy).2
    have e3 : ∑ y ∈ univ.filter (fun y => ¬ σ y = y), ∑ x : {x // σ x = x}, A x y =
        Fintype.card {x // σ x = x} * (k - D ⟨v, hv⟩) := by
      rw [sum_comm]
      have : ∀ x : {x // σ x = x}, ∑ y ∈ univ.filter (fun y => ¬ σ y = y), A x y = k - D ⟨v, hv⟩ := fun x => by
        have e4 := sum_filter_add_sum_filter_not univ (fun y => σ y = y) (fun y => A x y)
        rw [h.row, Finset.sum_subtype (univ.filter fun w => σ w = w) (p := fun w => σ w = w) (fun w => by simp),
          hD, reg x ⟨v, hv⟩] at e4
        linarith
      rw [sum_congr rfl fun x _ => this x, sum_const, card_univ, nsmul_eq_mul]
    have e5 : (∑ y ∈ univ.filter (fun y => ¬ σ y = y), (1 : ℤ)) =
        Fintype.card V - Fintype.card {x // σ x = x} := by
      have e6 := card_filter_add_card_filter_not (s := (univ : Finset V)) (fun y => σ y = y)
      rw [card_univ] at e6
      rw [sum_const, nsmul_eq_mul, mul_one, Fintype.card_subtype]
      have : ((univ.filter fun y => σ y = y).card : ℤ) + (univ.filter fun y => ¬ σ y = y).card =
        Fintype.card V := by exact_mod_cast e6
      linarith
    rw [e3, e5] at e2
    exact e2

/-! ### The two large parameter sets -/

section group

variable {G : Type*} [Group G] [Finite G] [MulAction G V] [FaithfulSMul G V]

theorem perm_pow (g : G) (j : ℕ) (x : V) : ((MulAction.toPerm g : Equiv.Perm V) ^ j) x = g ^ j • x := by
  rw [← MulAction.toPermHom_apply, ← map_pow]; rfl

theorem orderOf_toPerm (g : G) : orderOf (MulAction.toPerm g : Equiv.Perm V) = orderOf g :=
  orderOf_injective (MulAction.toPermHom G V) MulAction.toPerm_injective g

/-- The group argument. Let `p` and `r` divide the number of vertices exactly once, let no symmetry of
order `p` or `r` fix a vertex, and let `s`, `t` be the two other eigenvalues, with `p ∣ k - s` and
`r ∣ k - t`. Then a normal subgroup of a transitive group has order divisible by `p` exactly when it has order
divisible by `r`, and the group is not solvable. -/
theorem TwoValue.group {k s t m : ℤ} (h : TwoValue k s t m A) (hs : k ≠ s) (ht : k ≠ t) [Nonempty V]
    [MulAction.IsPretransitive G V] (hG : ∀ (g : G) x y, A (g • x) (g • y) = A x y) {p r : ℕ}
    (hp : p.Prime) (hr : r.Prime) (hpr : p ≠ r) (hps : (p : ℤ) ∣ k - s) (hrt : (r : ℤ) ∣ k - t)
    (hp' : ¬ (p : ℤ) ∣ s - t) (hr' : ¬ (r : ℤ) ∣ s - t) (hpV : p ∣ Fintype.card V) (hrV : r ∣ Fintype.card V)
    (hpV2 : ¬ p ^ 2 ∣ Fintype.card V) (hrV2 : ¬ r ^ 2 ∣ Fintype.card V) (h1 : ¬ r ∣ p - 1) (h2 : ¬ p ∣ r - 1)
    (fp : ∀ (g : G) (v : V), orderOf g = p → g • v ≠ v) (fr : ∀ (g : G) (v : V), orderOf g = r → g • v ≠ v) :
    (∀ N : Subgroup G, N.Normal → (p ∣ Nat.card N ↔ r ∣ Nat.card N)) ∧ ¬ Group.IsSolvable G := by
  obtain ⟨v⟩ := ‹Nonempty V›
  have hcard : Nat.card G = Fintype.card V * Nat.card (MulAction.stabilizer G v) := by
    rw [← Subgroup.card_mul_index (MulAction.stabilizer G v), MulAction.index_stabilizer_of_transitive,
      Nat.card_eq_fintype_card (α := V), mul_comm]
  have hst : ∀ q : ℕ, q.Prime → (∀ (g : G) (v : V), orderOf g = q → g • v ≠ v) →
      ¬ q ∣ Nat.card (MulAction.stabilizer G v) := fun q hq hf hd => by
    have : Fact q.Prime := ⟨hq⟩
    obtain ⟨g, hg⟩ := exists_prime_orderOf_dvd_card' q hd
    exact hf g v (by rw [Subgroup.orderOf_coe, hg]) g.2
  have hsq : ∀ q : ℕ, q.Prime → ¬ q ^ 2 ∣ Fintype.card V → (∀ (g : G) (v : V), orderOf g = q → g • v ≠ v) →
      ¬ q ^ 2 ∣ Nat.card G := fun q hq h3 hf hd => by
    rw [hcard] at hd
    exact h3 (Nat.Coprime.dvd_of_dvd_mul_right (((Nat.Prime.coprime_iff_not_dvd hq).2 (hst q hq hf)).pow_left 2) hd)
  have hno : ∀ g : G, orderOf g ≠ p * r := fun g hg => by
    refine h.no_free (σ := MulAction.toPerm g) hs ht hp hr hps hrt hp' hr' (fun j x hx => ?_)
      (fun x y => hG g x y) (by rw [orderOf_toPerm, hg])
    rw [perm_pow] at hx
    have hone : g ^ j = 1 := by
      by_contra hne
      have ho : orderOf (g ^ j) ∣ p * r := by rw [← hg]; exact orderOf_pow_dvd j
      have ho1 : orderOf (g ^ j) ≠ 1 := fun h3 => hne (orderOf_eq_one_iff.1 h3)
      obtain ⟨q, hq, hqd⟩ := Nat.exists_prime_and_dvd ho1
      have hq' : orderOf ((g ^ j) ^ (orderOf (g ^ j) / q)) = q := orderOf_pow_orderOf_div (orderOf_pos _).ne' hqd
      have hfix : (g ^ j) ^ (orderOf (g ^ j) / q) • x = x := by
        have : g ^ j ∈ MulAction.stabilizer G x := hx
        exact pow_mem this _
      rcases (hq.dvd_mul.1 (hqd.trans ho)) with h3 | h3
      · rw [(Nat.prime_dvd_prime_iff_eq hq hp).1 h3] at hq' hfix; exact fp _ x hq' hfix
      · rw [(Nat.prime_dvd_prime_iff_eq hq hr).1 h3] at hq' hfix; exact fr _ x hq' hfix
    rw [← MulAction.toPermHom_apply, ← map_pow, hone, map_one]
  have hpG : p ∣ Nat.card G := hcard ▸ hpV.mul_right _
  have hrG : r ∣ Nat.card G := hcard ▸ hrV.mul_right _
  refine ⟨fun N hN => ⟨link hp hr hpr (hsq p hp hpV2 fp) hrG h1 hno N, link hr hp hpr.symm (hsq r hr hrV2 fr) hpG h2
    (fun g => by rw [mul_comm]; exact hno g) N⟩, not_solvable_of_link hp hr hpr (hsq p hp hpV2 fp)
      (hsq r hr hrV2 fr) hpG hrG h1 h2 hno⟩

/-- What a fixed vertex of a symmetry of prime order `q` forces when `l = 1` and `m = 2`. -/
theorem SRG.fixed_degree (h : SRG k 1 2 A) (hG : ∀ (g : G) x y, A (g • x) (g • y) = A x y) (hq : q.Prime)
    (hq2 : 2 < q) (hqV : q ∣ Fintype.card V) {g : G} (ho : orderOf g = q) {v : V} (hv : g • v = v) :
    ∃ (d : ℕ) (N : ℕ), (d : ℤ) < k ∧ 2 * N = d ^ 2 + 2 ∧ q ∣ N ∧ N * (k - d) ≤ Fintype.card V - N ∧
      ∀ l : ℕ, l.Prime → ∀ c : ℤ, (l : ℤ) ∣ 4 * d - 7 → (l : ℤ) ∣ 2 * d + 1 - N * c → (l : ℤ) ∣ N * (1 - c) := by
  classical
  have ho' : orderOf (MulAction.toPerm g : Equiv.Perm V) = q := by rw [orderOf_toPerm, ho]
  obtain ⟨d, hd, hb⟩ := h.fixed (σ := MulAction.toPerm g) (fun x y => hG g x y) hq ho' (by exact_mod_cast (by omega : 1 < q))
    (by exact_mod_cast hq2) le_rfl (v := v) hv
  obtain ⟨N, hN⟩ : ∃ N, N = Fintype.card {x : V // (MulAction.toPerm g : Equiv.Perm V) x = x} := ⟨_, rfl⟩
  have hc := hd.count ⟨v, hv⟩
  have hcV := h.count v
  have hd0 : 0 ≤ d := by
    rw [← hd.row ⟨v, hv⟩]; exact sum_nonneg fun w _ => by rcases hd.zo ⟨v, hv⟩ w with e | e <;> rw [e]; norm_num
  rw [← hN] at hb hc
  lift d to ℕ using hd0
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
      omega
    obtain ⟨x, hx⟩ := h3
    exact_mod_cast Fintype.card_subtype_lt (p := fun x => (MulAction.toPerm g : Equiv.Perm V) x = x) hx
  refine ⟨d, N, ?_, ?_, hqN, hb, fun l hl c h3 h4 => ?_⟩
  · by_contra hk
    have h5 : k ≤ d := not_lt.1 hk
    have h6 : 0 ≤ k := by
      rw [← h.row v]; exact sum_nonneg fun w _ => by rcases h.zo v w with e | e <;> rw [e]; norm_num
    nlinarith
  · have : (2 * N : ℤ) = d ^ 2 + 2 := by linarith
    exact_mod_cast this
  · have h5 := hd.trace_test hl (c := c) (by rw [show ((1 : ℤ) - 2) ^ 2 + 4 * (d - 2) = 4 * d - 7 by ring]; exact h3)
      (by rw [← hN, show 2 * (d : ℤ) - (1 - 2) - N * c = 2 * d + 1 - N * c by ring]; exact h4)
    rwa [← hN, show -((1 : ℤ) - 2) - c = 1 - c by ring] at h5

/-- **The graph on 6,273 vertices.** Let a strongly regular graph have degree 112, `λ = 1` and `μ = 2`. In a
vertex-transitive group of symmetries, a normal subgroup has order divisible by 17 exactly when it has order
divisible by 41. The group is not solvable. -/
theorem graph_6273 (h : SRG 112 1 2 A) [Nonempty V] [MulAction.IsPretransitive G V]
    (hG : ∀ (g : G) x y, A (g • x) (g • y) = A x y) :
    (∀ N : Subgroup G, N.Normal → (17 ∣ Nat.card N ↔ 41 ∣ Nat.card N)) ∧ ¬ Group.IsSolvable G := by
  obtain ⟨v⟩ := ‹Nonempty V›
  have hn : Fintype.card V = 6273 := by have := h.count v; have : (Fintype.card V : ℤ) = 6273 := by linarith
                                        exact_mod_cast this
  have key : ∀ q : ℕ, q = 17 ∨ q = 41 → ∀ (g : G) (v : V), orderOf g = q → g • v ≠ v := fun q hq g v ho hv => by
    obtain ⟨d, N, h1, h2, h3, h4, h5⟩ := h.fixed_degree hG (q := q) (by rcases hq with rfl | rfl <;> norm_num)
      (by omega) (by rw [hn]; rcases hq with rfl | rfl <;> norm_num) ho hv
    rw [hn] at h4
    have hd : d < 112 := by exact_mod_cast h1
    have h6 : d = 10 := by
      rcases hq with rfl | rfl <;> obtain ⟨M, rfl⟩ := h3 <;> interval_cases d <;> omega
    subst h6
    have h7 : N = 51 := by omega
    subst h7
    have := h5 11 (by norm_num) 3 (by norm_num) (by norm_num)
    norm_num at this
  exact (h.twoValue (s := 10) (t := -11) (by norm_num) (by norm_num)).group (by norm_num) (by norm_num) hG
    (p := 17) (r := 41) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by rw [hn]; norm_num) (by rw [hn]; norm_num) (by rw [hn]; norm_num) (by rw [hn]; norm_num)
    (by norm_num) (by norm_num) (key 17 (Or.inl rfl)) (key 41 (Or.inr rfl))

/-- **The graph on 494,019 vertices.** The same for degree 994, with the primes 107 and 19. -/
theorem graph_494019 (h : SRG 994 1 2 A) [Nonempty V] [MulAction.IsPretransitive G V]
    (hG : ∀ (g : G) x y, A (g • x) (g • y) = A x y) :
    (∀ N : Subgroup G, N.Normal → (107 ∣ Nat.card N ↔ 19 ∣ Nat.card N)) ∧ ¬ Group.IsSolvable G := by
  obtain ⟨v⟩ := ‹Nonempty V›
  have hn : Fintype.card V = 494019 := by have := h.count v; have : (Fintype.card V : ℤ) = 494019 := by linarith
                                          exact_mod_cast this
  have key : ∀ q : ℕ, q = 107 ∨ q = 19 → ∀ (g : G) (v : V), orderOf g = q → g • v ≠ v := fun q hq g v ho hv => by
    obtain ⟨d, N, h1, h2, h3, h4, h5⟩ := h.fixed_degree hG (q := q) (by rcases hq with rfl | rfl <;> norm_num)
      (by omega) (by rw [hn]; rcases hq with rfl | rfl <;> norm_num) ho hv
    rw [hn] at h4
    have hd : (d : ℤ) ≤ 993 := by linarith
    have h2' : (2 * N : ℤ) = d ^ 2 + 2 := by exact_mod_cast h2
    have hb : ((d : ℤ) ^ 2 + 2) * (995 - d) ≤ 988038 := by rw [← h2']; push_cast at h4; linarith
    have hd2 : d ≤ 32 := by
      by_contra hc
      have hc' : (33 : ℤ) ≤ d := by exact_mod_cast not_le.1 hc
      rcases le_or_gt (d : ℤ) 60 with c1 | c1
      · nlinarith [mul_le_mul (show (1091 : ℤ) ≤ (d : ℤ) ^ 2 + 2 by nlinarith) (show (935 : ℤ) ≤ 995 - d by linarith)
          (by norm_num) (by positivity)]
      rcases le_or_gt (d : ℤ) 703 with c2 | c2
      · nlinarith [mul_le_mul (show (3602 : ℤ) ≤ (d : ℤ) ^ 2 + 2 by nlinarith) (show (292 : ℤ) ≤ 995 - d by linarith)
          (by norm_num) (by positivity)]
      · nlinarith [mul_le_mul (show (494211 : ℤ) ≤ (d : ℤ) ^ 2 + 2 by nlinarith) (show (2 : ℤ) ≤ 995 - d by linarith)
          (by norm_num) (by positivity)]
    have h6 : d = 6 ∨ d = 32 := by
      rcases hq with rfl | rfl <;> obtain ⟨M, rfl⟩ := h3 <;> interval_cases d <;> omega
    rcases h6 with rfl | rfl
    · have h7 : N = 19 := by omega
      subst h7
      have := h5 17 (by norm_num) 15 (by norm_num) (by norm_num)
      norm_num at this
    · have h7 : N = 513 := by omega
      subst h7
      have := h5 11 (by norm_num) 3 (by norm_num) (by norm_num)
      norm_num at this
  exact (h.twoValue (s := 31) (t := -32) (by norm_num) (by norm_num)).group (by norm_num) (by norm_num) hG
    (p := 107) (r := 19) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by rw [hn]; norm_num) (by rw [hn]; norm_num) (by rw [hn]; norm_num) (by rw [hn]; norm_num)
    (by norm_num) (by norm_num) (key 107 (Or.inl rfl)) (key 19 (Or.inr rfl))

end group

end GenMoore





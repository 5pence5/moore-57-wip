import GenMoore.Rect

/-! # Large primes in the symmetry group, for `λ = 0` and `μ = 2`

Degree `t² + 1`. A prime larger than `2 t` divides the order of a vertex-transitive group at most once, and no such
prime `s` can be the characteristic of a group `PSL(2, s)` whose order is divisible by both chosen primes. -/

set_option autoImplicit false

namespace GenMoore

open Finset

variable {V : Type*} [Fintype V] [DecidableEq V] {A : Matrix V V ℤ}
variable {G : Type*} [Group G] [Finite G] [MulAction G V] [FaithfulSMul G V]

/-- A symmetry of prime order `s > 2 t` that fixes a vertex fixes no other, and `s ∣ t² + 1`. -/
theorem SRG.one_fixed {t : ℕ} (ht : 3 ≤ t) (h : SRG ((t : ℤ) ^ 2 + 1) 0 2 A)
    (hG : ∀ (g : G) x y, A (g • x) (g • y) = A x y) {s : ℕ} (hs : s.Prime) (hst : 2 * t < s)
    (g : G) (v : V) (ho : orderOf g = s) (hv : g • v = v) :
    (s : ℤ) ∣ (t : ℤ) ^ 2 + 1 ∧ ∀ w, g • w = w → w = v := by
  have ho' : orderOf (MulAction.toPerm g : Equiv.Perm V) = s := by rw [orderOf_toPerm, ho]
  obtain ⟨d, hd, hb⟩ := h.fixed (σ := MulAction.toPerm g) (fun x y => hG g x y) hs ho' (by exact_mod_cast hs.pos)
    (by exact_mod_cast (by omega : 2 < s)) le_rfl (v := v) hv
  obtain ⟨N, hN⟩ : ∃ N, N = Fintype.card {x : V // (MulAction.toPerm g : Equiv.Perm V) x = x} := ⟨_, rfl⟩
  have hc := hd.count ⟨v, hv⟩
  have hcV := h.count v
  have hd0 : 0 ≤ d := by
    rw [← hd.row ⟨v, hv⟩]; exact sum_nonneg fun w _ => by rcases hd.zo ⟨v, hv⟩ w with e | e <;> rw [e]; norm_num
  have hdsq : 2 ≤ d → IsSquare (d - 1) := fun h2 => hd.square h2 ⟨v, hv⟩
  rw [← hN] at hb hc
  have hsN : (s : ℤ) ∣ Fintype.card V - N := by
    have : Fact s.Prime := ⟨hs⟩
    have h3 := Equiv.Perm.card_fixedPoints_modEq (f := (MulAction.toPerm g : V → V)) (p := s) (n := 1) (by
      rw [pow_one]; funext x
      change (MulAction.toPerm g : Equiv.Perm V)^[s] x = x
      rw [Equiv.Perm.iterate_eq_pow, ← ho', pow_orderOf_eq_one]; rfl)
    have h4 : Fintype.card (Function.fixedPoints (MulAction.toPerm g : V → V)) = N := by
      rw [hN]; exact Fintype.card_congr (Equiv.refl _)
    rw [h4] at h3
    exact (Nat.modEq_iff_dvd.1 h3.symm)
  have hlt : (N : ℤ) < Fintype.card V := by
    rw [hN]
    have h3 : ∃ x : V, ¬ (MulAction.toPerm g : Equiv.Perm V) x = x := by
      by_contra hn
      push Not at hn
      have : (MulAction.toPerm g : Equiv.Perm V) = 1 := Equiv.ext hn
      rw [this, orderOf_one] at ho'
      exact hs.one_lt.ne ho'
    obtain ⟨x, hx⟩ := h3
    exact_mod_cast Fintype.card_subtype_lt (p := fun x => (MulAction.toPerm g : Equiv.Perm V) x = x) hx
  have htZ : (3 : ℤ) ≤ t := by exact_mod_cast ht
  have hsT : 2 * (t : ℤ) < s := by exact_mod_cast hst
  obtain ⟨T, hT⟩ : ∃ T : ℤ, T = t := ⟨_, rfl⟩
  rw [← hT] at hb hcV htZ hsT ⊢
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
  -- `s` divides `(k - d)(k + d + 1)`
  have hsp : Prime (s : ℤ) := Nat.prime_iff_prime_int.1 hs
  -- the moved neighbours of `v` fall into cycles of length `s`
  have hkd : (s : ℤ) ∣ T ^ 2 + 1 - d := by
    have : Fact s.Prime := ⟨hs⟩
    let B : Type _ := {x : V // A v x = 1}
    let τ : Equiv.Perm B := (MulAction.toPerm g : Equiv.Perm V).subtypePerm (fun x => by
      have := hG g v x; rw [hv] at this
      change A v (g • x) = 1 ↔ A v x = 1
      rw [this])
    have h3 := Equiv.Perm.card_fixedPoints_modEq (f := (τ : B → B)) (p := s) (n := 1) (by
      rw [pow_one]; funext x
      apply Subtype.ext
      have h7 : ∀ (m : ℕ) (y : B), ((τ^[m] y : B) : V) = ((MulAction.toPerm g : Equiv.Perm V) ^ m) y := fun m => by
        induction m with
        | zero => intro y; rfl
        | succ m ih => intro y; rw [Function.iterate_succ_apply', pow_succ', Equiv.Perm.mul_apply, ← ih]; rfl
      rw [h7, ← ho', pow_orderOf_eq_one]; rfl)
    have sumone : ∀ (W : Type _) [Fintype W] (f : W → ℤ), (∀ x, f x = 0 ∨ f x = 1) →
        ∑ x, f x = (univ.filter fun x => f x = 1).card := fun W _ f hf => by
      rw [card_filter]; push_cast
      exact sum_congr rfl fun x _ => by rcases hf x with e | e <;> simp [e]
    have h4 : (Fintype.card B : ℤ) = T ^ 2 + 1 := by
      rw [← hT] at h
      rw [← h.row v, sumone V (fun y => A v y) (h.zo v), Fintype.card_subtype]
    have h5 : (Fintype.card (Function.fixedPoints (τ : B → B)) : ℤ) = d := by
      rw [← hd.row ⟨v, hv⟩, sumone _ _ (hd.zo ⟨v, hv⟩), ← Fintype.card_subtype]
      congr 1
      refine Fintype.card_congr ⟨fun x => ⟨⟨x.1.1, congrArg Subtype.val x.2⟩, x.1.2⟩,
        fun x => ⟨⟨x.1.1, x.2⟩, Subtype.ext x.1.2⟩, fun x => rfl, fun x => rfl⟩
    have h6 := Nat.modEq_iff_dvd.1 h3.symm
    rwa [h4, h5] at h6
  have hdz : d = 0 := by
    by_contra hd1
    rcases lt_or_ge d 2 with h7 | h7
    · have h8 : d = 1 := by omega
      rw [h8] at hkd
      have h9 : (s : ℤ) ∣ T := hsp.dvd_of_dvd_pow (n := 2) (by simpa using hkd)
      have := Int.le_of_dvd (by linarith) h9
      linarith
    · obtain ⟨a, ha⟩ := hdsq h7
      have h8 : T ^ 2 + 1 - d = (T - |a|) * (T + |a|) := by
        have : |a| * |a| = d - 1 := by rw [abs_mul_abs_self, ha]
        linear_combination this
      have ha0 := abs_nonneg a
      have haT : |a| < T := by
        have : |a| * |a| = d - 1 := by rw [abs_mul_abs_self, ha]
        nlinarith
      rw [h8] at hkd
      rcases hsp.dvd_or_dvd hkd with h9 | h9
      · have := Int.le_of_dvd (by linarith) h9; linarith
      · have := Int.le_of_dvd (by linarith) h9; linarith
  subst hdz
  refine ⟨by simpa using hkd, fun w hw => ?_⟩
  have hN1 : Fintype.card {x : V // (MulAction.toPerm g : Equiv.Perm V) x = x} = 1 := by
    rw [← hN]; have : (N : ℤ) = 1 := by linarith
    exact_mod_cast this
  have := (Fintype.card_eq_one_iff_nonempty_unique.1 hN1).some
  exact congrArg Subtype.val (Subsingleton.elim (⟨w, hw⟩ : {x : V // (MulAction.toPerm g : Equiv.Perm V) x = x}) ⟨v, hv⟩)

theorem SRG.two_count {t : ℕ} (h : SRG ((t : ℤ) ^ 2 + 1) 0 2 A) (v : V) :
    2 * (Fintype.card V : ℤ) = ((t : ℤ) ^ 2 - t + 2) * ((t : ℤ) ^ 2 + t + 2) := by
  have := h.count v; linarith

/-- **Large primes divide the order at most once.** -/
theorem SRG.prime_once {t : ℕ} (ht : 3 ≤ t) (h : SRG ((t : ℤ) ^ 2 + 1) 0 2 A) [Nonempty V]
    [MulAction.IsPretransitive G V] (hG : ∀ (g : G) x y, A (g • x) (g • y) = A x y) {s : ℕ} (hs : s.Prime)
    (hst : 2 * t < s) :
    ¬ s ^ 2 ∣ Nat.card G ∧ (s ∣ Nat.card G → s ∣ Fintype.card V ∨ (s : ℤ) ∣ (t : ℤ) ^ 2 + 1) := by
  obtain ⟨v⟩ := ‹Nonempty V›
  have : Fact s.Prime := ⟨hs⟩
  have hsp : Prime (s : ℤ) := Nat.prime_iff_prime_int.1 hs
  have hcard : Nat.card G = Fintype.card V * Nat.card (MulAction.stabilizer G v) := by
    rw [← Subgroup.card_mul_index (MulAction.stabilizer G v), MulAction.index_stabilizer_of_transitive,
      Nat.card_eq_fintype_card (α := V), mul_comm]
  have h2n := h.two_count v
  have htZ : (3 : ℤ) ≤ t := by exact_mod_cast ht
  have hsT : 2 * (t : ℤ) < s := by exact_mod_cast hst
  have n2 : ∀ x : ℤ, 0 < x → x < s → ¬ (s : ℤ) ∣ x := fun x h1 h2 h3 => by have := Int.le_of_dvd h1 h3; linarith
  -- a prime that divides the order of a stabiliser
  have hstab : s ∣ Nat.card (MulAction.stabilizer G v) → (s : ℤ) ∣ (t : ℤ) ^ 2 + 1 := fun hd => by
    obtain ⟨g, hg⟩ := exists_prime_orderOf_dvd_card' s hd
    exact (h.one_fixed ht hG hs hst g v (by rw [Subgroup.orderOf_coe, hg]) g.2).1
  refine ⟨fun hsq => ?_, fun hd => ?_⟩
  · by_cases hd : s ∣ Nat.card (MulAction.stabilizer G v)
    · have hk := hstab hd
      have hnV : ¬ s ∣ Fintype.card V := fun hV => by
        have h3 : (s : ℤ) ∣ ((t : ℤ) ^ 2 - t + 2) * ((t : ℤ) ^ 2 + t + 2) := by
          rw [← h2n]; exact (Int.natCast_dvd_natCast.2 hV).mul_left 2
        rcases hsp.dvd_or_dvd h3 with h4 | h4
        · exact n2 (t - 1) (by linarith) (by linarith) (by have := dvd_sub hk h4; ring_nf at this ⊢; exact this)
        · exact n2 (t + 1) (by linarith) (by linarith) (by have := dvd_sub h4 hk; ring_nf at this ⊢; exact this)
      rw [hcard] at hsq
      have hsq' : s ^ 2 ∣ Nat.card (MulAction.stabilizer G v) :=
        Nat.Coprime.dvd_of_dvd_mul_left (((Nat.Prime.coprime_iff_not_dvd hs).2 hnV).pow_left 2) hsq
      -- a neighbour of `v`
      have hw : ∃ w, A v w = 1 := by
        by_contra hn
        push Not at hn
        have := h.row v
        rw [sum_eq_zero fun w _ => (h.zo v w).resolve_right (hn w)] at this
        nlinarith
      obtain ⟨w, hw⟩ := hw
      have hwv : w ≠ v := fun e => by rw [e, h.diag] at hw; norm_num at hw
      let S := MulAction.stabilizer G v
      have h5 : ¬ s ∣ Nat.card (MulAction.stabilizer S w) := fun h6 => by
        obtain ⟨g, hg⟩ := exists_prime_orderOf_dvd_card' s h6
        have h7 : orderOf ((g : S) : G) = s := by rw [Subgroup.orderOf_coe, Subgroup.orderOf_coe, hg]
        exact hwv ((h.one_fixed ht hG hs hst _ v h7 (g : S).2).2 w g.2)
      have h6 : Nat.card S = Nat.card (MulAction.orbit S w) * Nat.card (MulAction.stabilizer S w) := by
        rw [← Nat.card_prod]; exact (Nat.card_congr (MulAction.orbitProdStabilizerEquivGroup S w)).symm
      have h7 : s ^ 2 ∣ Nat.card (MulAction.orbit S w) := by
        have : s ^ 2 ∣ Nat.card S := hsq'
        rw [h6] at this
        exact Nat.Coprime.dvd_of_dvd_mul_right (((Nat.Prime.coprime_iff_not_dvd hs).2 h5).pow_left 2) this
      have h8 : (Nat.card (MulAction.orbit S w) : ℤ) ≤ (t : ℤ) ^ 2 + 1 := by
        classical
        have e1 : (t : ℤ) ^ 2 + 1 = (univ.filter fun y => A v y = 1).card := by
          rw [← h.row v, card_filter]; push_cast
          exact sum_congr rfl fun x _ => by rcases h.zo v x with e | e <;> simp [e]
        have : Nat.card (MulAction.orbit S w) ≤ Nat.card (univ.filter fun y => A v y = 1 : Finset V) := by
          refine Nat.card_le_card_of_injective (fun x => ⟨x.1, ?_⟩) (fun x y hxy => Subtype.ext (by
            have h12 := congrArg (fun z : (univ.filter fun y => A v y = 1 : Finset V) => (z : V)) hxy
            exact h12))
          obtain ⟨g, hg⟩ := x.2
          rw [mem_filter]
          refine ⟨mem_univ _, ?_⟩
          have h9 := hG (g : G) v w
          rw [show (g : G) • v = v from g.2] at h9
          rw [← hg]; change A v ((g : G) • w) = 1
          rw [h9, hw]
        rw [e1]
        rw [Nat.card_eq_fintype_card (α := (univ.filter fun y => A v y = 1 : Finset V)), Fintype.card_coe] at this
        exact_mod_cast this
      have : Nonempty (MulAction.orbit S w) := ⟨⟨w, MulAction.mem_orbit_self w⟩⟩
      have h9 : s ^ 2 ≤ Nat.card (MulAction.orbit S w) := Nat.le_of_dvd Nat.card_pos h7
      have h10 : (s : ℤ) ^ 2 ≤ Nat.card (MulAction.orbit S w) := by exact_mod_cast h9
      nlinarith
    · rw [hcard] at hsq
      have h3 : s ^ 2 ∣ Fintype.card V :=
        Nat.Coprime.dvd_of_dvd_mul_right (((Nat.Prime.coprime_iff_not_dvd hs).2 hd).pow_left 2) hsq
      have h4 : (s : ℤ) ^ 2 ∣ ((t : ℤ) ^ 2 - t + 2) * ((t : ℤ) ^ 2 + t + 2) := by
        rw [← h2n]; exact (by exact_mod_cast h3 : (s : ℤ) ^ 2 ∣ Fintype.card V).mul_left 2
      by_cases h5 : (s : ℤ) ∣ (t : ℤ) ^ 2 - t + 2
      · have h6 : ¬ (s : ℤ) ∣ (t : ℤ) ^ 2 + t + 2 := fun h7 =>
          n2 (2 * t) (by linarith) hsT (by have := dvd_sub h7 h5; ring_nf at this ⊢; exact this)
        have := Int.le_of_dvd (by nlinarith) (hsp.pow_dvd_of_dvd_mul_right 2 h6 h4)
        nlinarith
      · have := Int.le_of_dvd (by nlinarith) (hsp.pow_dvd_of_dvd_mul_left 2 h5 h4)
        nlinarith
  · rw [hcard] at hd
    exact (hs.dvd_mul.1 hd).imp id hstab

/-- **No group `PSL(2, s)`.** Let `p` and `r` be the two primes of `SRG.rect`. If a prime `s > 2 t` divides the order of
the group, then `p r` does not divide `s (s² - 1)`. -/
theorem SRG.no_psl {t : ℕ} (ht : 3 ≤ t) (h : SRG ((t : ℤ) ^ 2 + 1) 0 2 A) [Nonempty V]
    [MulAction.IsPretransitive G V] (hG : ∀ (g : G) x y, A (g • x) (g • y) = A x y) {p r s : ℕ}
    (hp : p.Prime) (hr : r.Prime) (hs : s.Prime) (hpt : 2 * t < p) (hrt : 2 * t < r) (hst : 2 * t < s)
    (hpa : (p : ℤ) ∣ (t : ℤ) ^ 2 - t + 2) (hrb : (r : ℤ) ∣ (t : ℤ) ^ 2 + t + 2) (hsG : s ∣ Nat.card G) :
    ¬ (p * r : ℤ) ∣ s * ((s : ℤ) ^ 2 - 1) := by
  intro hd
  obtain ⟨v⟩ := ‹Nonempty V›
  have h2n := h.two_count v
  have hpp : Prime (p : ℤ) := Nat.prime_iff_prime_int.1 hp
  have hrp : Prime (r : ℤ) := Nat.prime_iff_prime_int.1 hr
  have hsp : Prime (s : ℤ) := Nat.prime_iff_prime_int.1 hs
  have hsum := (h.prime_once ht hG hs hst).2 hsG
  have htZ : (3 : ℤ) ≤ t := by exact_mod_cast ht
  have hpT : 2 * (t : ℤ) < p := by exact_mod_cast hpt
  have hrT : 2 * (t : ℤ) < r := by exact_mod_cast hrt
  have hsT : 2 * (t : ℤ) < s := by exact_mod_cast hst
  have podd : p % 2 = 1 := hp.eq_two_or_odd.resolve_left (by omega)
  have rodd : r % 2 = 1 := hr.eq_two_or_odd.resolve_left (by omega)
  have inj : ∀ a b : ℕ, a.Prime → b.Prime → (a : ℤ) ∣ b → a = b := fun a b ha hb hab =>
    (Nat.prime_dvd_prime_iff_eq ha hb).1 (by exact_mod_cast hab)
  have even : ∀ x : ℤ, (2 : ℤ) ∣ x ^ 2 + x := fun x => by
    rcases Int.even_or_odd' x with ⟨a, rfl | rfl⟩
    · exact ⟨2 * a ^ 2 + a, by ring⟩
    · exact ⟨2 * a ^ 2 + 3 * a + 1, by ring⟩
  obtain ⟨T, hT⟩ : ∃ T : ℤ, T = t := ⟨_, rfl⟩
  simp only [← hT] at h2n htZ hpT hrT hsT hpa hrb hsum
  have hpd : (p : ℤ) ∣ s * ((s - 1) * (s + 1)) := by
    rw [show (s : ℤ) * ((s - 1) * (s + 1)) = s * ((s : ℤ) ^ 2 - 1) by ring]; exact (Dvd.intro _ rfl).trans hd
  have hrd : (r : ℤ) ∣ s * ((s - 1) * (s + 1)) := by
    rw [show (s : ℤ) * ((s - 1) * (s + 1)) = s * ((s : ℤ) ^ 2 - 1) by ring]; exact (Dvd.intro_left _ rfl).trans hd
  have small : ∀ (q : ℕ) (x : ℤ), 2 * T < q → (q : ℤ) ∣ x → |x| < 2 * T → x = 0 := fun q x h1 h2 h3 =>
    Int.eq_zero_of_abs_lt_dvd h2 (by linarith)
  have hpr : (p : ℤ) ≠ r := fun e => by
    have h3 := dvd_sub hrb (e ▸ hpa)
    have := small r (2 * T) hrT (by ring_nf at h3 ⊢; exact h3)
    have h4 := Int.le_of_dvd (by linarith) (show (r : ℤ) ∣ 2 * T by ring_nf at h3 ⊢; exact h3)
    linarith
  rcases hsum with hV | hk
  · have h3 : (s : ℤ) ∣ (T ^ 2 - T + 2) * (T ^ 2 + T + 2) := by
      rw [← h2n]; exact (Int.natCast_dvd_natCast.2 hV).mul_left 2
    rcases hsp.dvd_or_dvd h3 with ha | hb
    · -- `s` divides the first factor, so look at `r ∣ s ± 1`
      obtain ⟨w, hw⟩ := ha
      have hw0 : 0 < w := by by_contra hc; nlinarith
      have hwT : w < T := by by_contra hc; nlinarith
      have hwe : (2 : ℤ) ∣ s * w := by rw [← hw, show T ^ 2 - T + 2 = (T ^ 2 + T) + 2 * (1 - T) by ring]; exact dvd_add (even T) (Dvd.intro _ rfl)
      have sodd : ¬ (2 : ℤ) ∣ s := fun h5 => by
        have := inj 2 s Nat.prime_two hs (by exact_mod_cast h5); omega
      have hwe' := (Int.prime_two.dvd_or_dvd hwe).resolve_left sodd
      rcases hrp.dvd_or_dvd hrd with h5 | h5
      · -- `r = s` divides both factors
        have e := inj r s hr hs h5
        have h6 := dvd_sub hrb (show (r : ℤ) ∣ T ^ 2 - T + 2 by rw [hw, e]; exact Dvd.intro _ rfl)
        have h4 := Int.le_of_dvd (by linarith) (show (r : ℤ) ∣ 2 * T by ring_nf at h6 ⊢; exact h6)
        linarith
      rcases hrp.dvd_or_dvd h5 with h6 | h6
      · have h7 : (r : ℤ) ∣ w + 2 * T := by
          have : w + 2 * T = (T ^ 2 + T + 2) - (s - 1) * w := by linear_combination -hw
          rw [this]; exact dvd_sub hrb (h6.mul_right _)
        obtain ⟨j, hj⟩ := h7
        have : j = 1 := by
          have a1 : 0 < j := by by_contra hc; nlinarith
          have a2 : j < 2 := by by_contra hc; nlinarith
          omega
        rw [this, mul_one] at hj
        have h8 : (2 : ℤ) ∣ r := hj ▸ dvd_add hwe' (Dvd.intro _ rfl)
        omega
      · have h7 : (r : ℤ) ∣ 2 * T - w := by
          have : 2 * T - w = (T ^ 2 + T + 2) - (s + 1) * w := by linear_combination -hw
          rw [this]; exact dvd_sub hrb (h6.mul_right _)
        have := Int.le_of_dvd (by linarith) h7
        linarith
    · obtain ⟨u, hu⟩ := hb
      have hu0 : 0 < u := by by_contra hc; nlinarith
      have huT : u < T := by by_contra hc; nlinarith
      have hue : (2 : ℤ) ∣ s * u := by rw [← hu]; exact dvd_add (even T) (Dvd.intro 1 rfl)
      have sodd : ¬ (2 : ℤ) ∣ s := fun h5 => by
        have := inj 2 s Nat.prime_two hs (by exact_mod_cast h5); omega
      have hue' := (Int.prime_two.dvd_or_dvd hue).resolve_left sodd
      rcases hpp.dvd_or_dvd hpd with h5 | h5
      · have e := inj p s hp hs h5
        have h6 := dvd_sub (show (p : ℤ) ∣ T ^ 2 + T + 2 by rw [hu, e]; exact Dvd.intro _ rfl) hpa
        have h4 := Int.le_of_dvd (by linarith) (show (p : ℤ) ∣ 2 * T by ring_nf at h6 ⊢; exact h6)
        linarith
      rcases hpp.dvd_or_dvd h5 with h6 | h6
      · have h7 : (p : ℤ) ∣ 2 * T - u := by
          have : 2 * T - u = (s - 1) * u - (T ^ 2 - T + 2) := by linear_combination hu
          rw [this]; exact dvd_sub (h6.mul_right _) hpa
        have := Int.le_of_dvd (by linarith) h7
        linarith
      · have h7 : (p : ℤ) ∣ u + 2 * T := by
          have : u + 2 * T = (s + 1) * u - (T ^ 2 - T + 2) := by linear_combination hu
          rw [this]; exact dvd_sub (h6.mul_right _) hpa
        obtain ⟨j, hj⟩ := h7
        have : j = 1 := by
          have a1 : 0 < j := by by_contra hc; nlinarith
          have a2 : j < 2 := by by_contra hc; nlinarith
          omega
        rw [this, mul_one] at hj
        have h8 : (2 : ℤ) ∣ p := hj ▸ dvd_add hue' (Dvd.intro _ rfl)
        omega
  · obtain ⟨x, hx⟩ := hk
    have hx0 : 0 < x := by by_contra hc; nlinarith
    have hxT : x < T - 1 := by by_contra hc; nlinarith
    rcases hpp.dvd_or_dvd hpd with h5 | h5
    · have e := inj p s hp hs h5
      have h6 := dvd_sub (show (p : ℤ) ∣ T ^ 2 + 1 by rw [hx, e]; exact Dvd.intro _ rfl) hpa
      have h4 := Int.le_of_dvd (by linarith) (show (p : ℤ) ∣ T - 1 by ring_nf at h6 ⊢; exact h6)
      linarith
    rcases hpp.dvd_or_dvd h5 with h6 | h6
    · have h7 : (p : ℤ) ∣ T - 1 - x := by
        have : T - 1 - x = (s - 1) * x - (T ^ 2 - T + 2) := by linear_combination hx
        rw [this]; exact dvd_sub (h6.mul_right _) hpa
      have := Int.le_of_dvd (by linarith) h7
      linarith
    · have h7 : (p : ℤ) ∣ T - 1 + x := by
        have : T - 1 + x = (s + 1) * x - (T ^ 2 - T + 2) := by linear_combination hx
        rw [this]; exact dvd_sub (h6.mul_right _) hpa
      have := Int.le_of_dvd (by linarith) h7
      linarith

end GenMoore

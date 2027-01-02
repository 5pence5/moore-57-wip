import GenMoore.Solv
import Mathlib.GroupTheory.Perm.Cycle.Type

/-! # Two primes that always occur together

If a finite group has Sylow subgroups of prime order `p` and `r` and no element of order `p r`, and neither
prime divides the other minus one, then a normal subgroup has order divisible by `p` exactly when it has order
divisible by `r`. So `p` and `r` divide the order of one chief factor, which is then not abelian. -/

set_option autoImplicit false

namespace GenMoore

variable {Γ : Type*} [Group Γ] [Finite Γ]

theorem link {p r : ℕ} (hp : p.Prime) (hr : r.Prime) (hpr : p ≠ r) (hp2 : ¬ p ^ 2 ∣ Nat.card Γ)
    (hrΓ : r ∣ Nat.card Γ) (h1 : ¬ r ∣ p - 1) (hno : ∀ g : Γ, orderOf g ≠ p * r) (N : Subgroup Γ) [N.Normal]
    (hpN : p ∣ Nat.card N) : r ∣ Nat.card N := by
  by_contra hrN
  have : Fact p.Prime := ⟨hp⟩
  have : Fact r.Prime := ⟨hr⟩
  obtain ⟨P⟩ : Nonempty (Sylow p N) := inferInstance
  have hPc : Nat.card (P : Subgroup N) = p := by
    obtain ⟨n, hn⟩ := IsPGroup.iff_card.1 P.isPGroup'
    have h3 : Nat.card (P : Subgroup N) ∣ Nat.card Γ :=
      (Subgroup.card_subgroup_dvd_card _).trans (Subgroup.card_subgroup_dvd_card N)
    have h4 : p ∣ Nat.card (P : Subgroup N) := P.dvd_card_of_dvd_card hpN
    rw [hn] at h3 h4 ⊢
    rcases n with _ | _ | n
    · rw [pow_zero] at h4; exact absurd (Nat.dvd_one.1 h4) hp.ne_one
    · rw [zero_add, pow_one]
    · exact absurd ((pow_dvd_pow p (by omega)).trans h3) hp2
  let Q : Subgroup Γ := (P : Subgroup N).map N.subtype
  have hQc : Nat.card Q = p := by
    rw [← hPc]; exact Subgroup.card_map_of_injective N.subtype_injective
  have hsup : Subgroup.normalizer (Q : Set Γ) ⊔ N = ⊤ := Sylow.normalizer_sup_eq_top P
  have hrn : r ∣ Nat.card (Subgroup.normalizer (Q : Set Γ)) := by
    have h5 : Nat.card Γ ∣ Nat.card (Subgroup.normalizer (Q : Set Γ)) * Nat.card N := by
      have h8 := Subgroup.relIndex_sup_right (Subgroup.normalizer (Q : Set Γ)) N
      rw [hsup, Subgroup.relIndex_top_right] at h8
      rw [← Subgroup.card_mul_index N, h8, mul_comm]
      exact Nat.mul_dvd_mul_right (Subgroup.relIndex_dvd_card _ _) _
    exact (hr.dvd_mul.1 (hrΓ.trans h5)).resolve_right hrN
  obtain ⟨g, hg⟩ := exists_prime_orderOf_dvd_card' r hrn
  let Q' : Subgroup (Subgroup.normalizer (Q : Set Γ)) := Q.subgroupOf _
  have hQ'c : Nat.card Q' = p := by
    rw [← hQc]
    exact Nat.card_congr (Subgroup.subgroupOfEquivOfLe Subgroup.le_normalizer).toEquiv
  obtain ⟨x, hx⟩ := exists_prime_orderOf_dvd_card' (G := Q') p (by rw [hQ'c])
  have hcomm := commute_of_orders (q := r) Q' (IsPGroup.of_card (n := 1) (by rw [hQ'c, pow_one]))
    (fun a b hab hb hmod => by
      rw [hQ'c] at hab
      have ha : a = 1 := Nat.pow_right_injective hp.two_le (by simpa using hab)
      have hb0 : b = 0 := by omega
      rw [ha, hb0, pow_one, pow_zero] at hmod
      exact h1 ((Nat.modEq_iff_dvd' hp.one_le).1 hmod.symm))
    (g := g) (by rw [← hg]; exact pow_orderOf_eq_one g) x.2
  have hox : orderOf (x : Subgroup.normalizer (Q : Set Γ)) = p := by rw [Subgroup.orderOf_coe, hx]
  have h9 := (show Commute (x : Subgroup.normalizer (Q : Set Γ)) g from hcomm.symm).orderOf_mul_eq_mul_orderOf_of_coprime
    (by rw [hox, hg]; exact (Nat.coprime_primes hp hr).2 hpr)
  rw [hox, hg, ← Subgroup.orderOf_coe] at h9
  exact hno _ h9

/-- Such a group is not solvable. -/
theorem not_solvable_of_link {p r : ℕ} (hp : p.Prime) (hr : r.Prime) (hpr : p ≠ r)
    (hp2 : ¬ p ^ 2 ∣ Nat.card Γ) (hr2 : ¬ r ^ 2 ∣ Nat.card Γ) (hpΓ : p ∣ Nat.card Γ) (hrΓ : r ∣ Nat.card Γ)
    (h1 : ¬ r ∣ p - 1) (h2 : ¬ p ∣ r - 1) (hno : ∀ g : Γ, orderOf g ≠ p * r) : ¬ Group.IsSolvable Γ := by
  intro hs
  have key : ∀ n, p ∣ Nat.card (Subgroup.derivedSeries Γ n) := fun n => by
    induction n with
    | zero => rw [Subgroup.derivedSeries_zero, Subgroup.card_top]; exact hpΓ
    | succ n ih =>
      by_contra hpn
      have hrn : ¬ r ∣ Nat.card (Subgroup.derivedSeries Γ (n + 1)) := fun h3 =>
        hpn (link hr hp hpr.symm hr2 hpΓ h2 (fun g => by rw [mul_comm]; exact hno g) _ h3)
      have ih' := link hp hr hpr hp2 hrΓ h1 hno _ ih
      obtain ⟨D, hD⟩ : ∃ D, D = Subgroup.derivedSeries Γ n := ⟨_, rfl⟩
      rw [Subgroup.derivedSeries_succ, ← hD] at hpn hrn
      rw [← hD] at ih ih'
      have hc : Nat.card (commutator D) = Nat.card (⁅D, D⁆ : Subgroup Γ) := by
        rw [← Subgroup.map_subtype_commutator, Subgroup.card_map_of_injective D.subtype_injective]
      have hm : Nat.card D = Nat.card (Group.Abelianization D) * Nat.card (commutator D) :=
        Subgroup.card_eq_card_quotient_mul_card_subgroup _
      rw [hm, hc] at ih ih'
      have : Finite (Group.Abelianization D) := inferInstanceAs (Finite (D ⧸ commutator D))
      have : Fact p.Prime := ⟨hp⟩
      have : Fact r.Prime := ⟨hr⟩
      obtain ⟨x, hx⟩ := exists_prime_orderOf_dvd_card' (G := Group.Abelianization D) p ((hp.dvd_mul.1 ih).resolve_right hpn)
      obtain ⟨y, hy⟩ := exists_prime_orderOf_dvd_card' (G := Group.Abelianization D) r ((hr.dvd_mul.1 ih').resolve_right hrn)
      have h9 := (Commute.all x y).orderOf_mul_eq_mul_orderOf_of_coprime
        (by rw [hx, hy]; exact (Nat.coprime_primes hp hr).2 hpr)
      rw [hx, hy] at h9
      obtain ⟨g, hg⟩ := QuotientGroup.mk_surjective (x * y)
      have h10 : p * r ∣ orderOf g := by
        rw [← h9, ← hg]; exact orderOf_map_dvd (QuotientGroup.mk' _) g
      have h11 := orderOf_pow_orderOf_div (orderOf_pos g).ne' h10
      rw [← Subgroup.orderOf_coe] at h11
      exact hno _ h11
  obtain ⟨n, hn⟩ := hs
  have := key n
  rw [hn, Subgroup.card_bot] at this
  exact hp.ne_one (Nat.dvd_one.1 this)

end GenMoore

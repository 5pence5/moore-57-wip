import PetersenParity.Pentagon
/-! # The two-colouring of a Moore graph of degree `k ≡ 1 (mod 4)` (Theorem 8.1) -/
set_option linter.unusedSectionVars false
namespace PetersenParity
open Equiv Equiv.Perm
variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj] {k : ℕ}

theorem usq (x : ℤˣ) : x * x = 1 := Int.units_mul_self x

/-- Pairing `(u,v)` with `(v,u)`. -/
theorem prod_ordered {K : Type*} [Fintype K] [LinearOrder K] (F : K → K → ℤˣ)
    (hd : ∀ a, F a a = 1) :
    ∏ p : K × K with p.1 < p.2, F p.1 p.2 * F p.2 p.1 = ∏ a, ∏ b, F a b := by
  rw [← Fintype.prod_prod_type', Finset.prod_mul_distrib,
    ← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun p : K × K => p.1 < p.2)]
  congr 1
  have h1 : ∏ p : K × K with p.1 < p.2, F p.2 p.1 = ∏ p : K × K with p.2 < p.1, F p.1 p.2 :=
    Finset.prod_bij (fun p _ => (p.2, p.1)) (by simp) (by
      rintro ⟨a, b⟩ _ ⟨c, d⟩ _ h
      simp only [Prod.mk.injEq] at h ⊢; exact ⟨h.2, h.1⟩)
      (by rintro ⟨a, b⟩ h; exact ⟨(b, a), by simpa using h, rfl⟩) (by simp)
  rw [h1]
  refine Finset.prod_subset ?_ ?_
  · rintro ⟨a, b⟩ h
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h ⊢; exact not_lt.2 h.le
  · rintro ⟨a, b⟩ h h'
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at h h'
    have : a = b := le_antisymm h' h
    subst this; exact hd a

namespace Moore
variable (hG : Moore G k)
include hG

theorem units_pow_odd (hk : Odd k) (x : ℤˣ) : x ^ k = x := by
  obtain ⟨m, rfl⟩ := hk
  rw [pow_succ, pow_mul, Int.units_sq, one_pow, one_mul]

theorem nbr_card (v : V) : (Finset.univ.filter fun w => G.Adj v w).card = k := by
  have : (Finset.univ.filter fun w => G.Adj v w) = G.neighborFinset v := by ext; simp
  rw [this, G.card_neighborFinset_eq_degree, hG.regular v]

/-- Walks of length two from `v` that do not return reach each far vertex once. -/
theorem prod_two_steps (v : V) (F : V → ℤˣ) :
    ∏ w with G.Adj v w, ∏ x with G.Adj w x ∧ x ≠ v, F x = ∏ x with Far G v x, F x := by
  rw [Finset.prod_sigma']
  refine Finset.prod_bij (fun p _ => p.2) ?_ ?_ ?_ (fun _ _ => rfl)
  · rintro ⟨w, x⟩ h
    simp only [Finset.mem_sigma, Finset.mem_filter, Finset.mem_univ, true_and] at h ⊢
    exact hG.far h.2.2.symm h.1.symm h.2.1
  · rintro ⟨w, x⟩ h ⟨w', x'⟩ h' (rfl : x = x')
    simp only [Finset.mem_sigma, Finset.mem_filter, Finset.mem_univ, true_and] at h h'
    obtain rfl := hG.uniq h.2.2.symm h.1.symm h.2.1 h'.1.symm h'.2.1
    rfl
  · intro x hx
    have hx : Far G v x := by simpa using hx
    have h := hG.cn_spec hx
    exact ⟨⟨hG.cn v x, x⟩, by simpa using ⟨h.1.symm, h.2, hx.1.symm⟩, rfl⟩

theorem prod_g (v : V) : ∏ w with G.Adj v w, hG.g v w = 1 := by
  have h := prod_symm_eq_one (K := V)
    (fun a b => if G.Adj v a ∧ G.Adj v b ∧ b ≠ a then hG.s a b else 1)
    (fun a b => by
      rw [hG.s_symm a b]
      congr 1
      exact propext ⟨fun h => ⟨h.2.1, h.1, h.2.2.symm⟩, fun h => ⟨h.2.1, h.1, h.2.2.symm⟩⟩)
    (fun a => by simp)
  rw [← h, Finset.prod_filter]
  refine Finset.prod_congr rfl fun a _ => ?_
  by_cases ha : G.Adj v a
  · rw [ite_eq_left ha, g, Finset.prod_filter]
    exact Finset.prod_congr rfl fun b _ => by simp [ha]
  · simp [ha]

theorem q_eq (v : V) : hG.q v = ∏ w with G.Adj v w, hG.c v w := by
  simp only [c]
  rw [Finset.prod_mul_distrib, hG.prod_g, one_mul]
  exact (hG.prod_two_steps v (fun x => hG.s v x)).symm

/-- **Theorem 7.3**, second statement. -/
theorem exists_h [Nonempty V] {n : ℕ} (hk : k = 2 * n + 1) :
    ∃ h : V → ℤˣ, ∀ u v, G.Adj u v → hG.c u v = -(-1) ^ n * (h u * h v) := by
  classical
  obtain ⟨r⟩ := ‹Nonempty V›
  set e : ℤˣ := -(-1) ^ n with he
  let h : V → ℤˣ := fun v => if v = r then 1 else if G.Adj r v then e * hG.c r v else
    hG.c r (hG.cn r v) * hG.c (hG.cn r v) v
  have h0 : h r = 1 := by simp [h]
  have h1 : ∀ v, G.Adj r v → h v = e * hG.c r v := fun v hv => by simp [h, hv, hv.ne']
  have h2 : ∀ v, Far G r v → h v = hG.c r (hG.cn r v) * hG.c (hG.cn r v) v := fun v hv => by
    simp [h, hv.1.symm, hv.2]
  have near : ∀ u v, G.Adj u v → G.Adj r u → v ≠ r → hG.c u v = e * (h u * h v) := by
    intro u v huv hu hv
    have hf := hG.far hv.symm hu.symm huv
    rw [h1 u hu, h2 v hf, hG.cn_eq hf.1 hu.symm huv]
    rw [show e * (e * hG.c r u * (hG.c r u * hG.c u v)) =
      (e * e) * (hG.c r u * hG.c r u) * hG.c u v by ac_rfl, usq, usq, one_mul, one_mul]
  refine ⟨h, fun u v huv => ?_⟩
  by_cases hur : u = r
  · subst hur; rw [h0, h1 v huv, one_mul, ← mul_assoc, usq, one_mul]
  by_cases hvr : v = r
  · subst hvr; rw [h0, h1 u huv.symm, mul_one, ← mul_assoc, usq, one_mul, hG.c_symm]
  by_cases hu : G.Adj r u
  · exact near u v huv hu hvr
  by_cases hv : G.Adj r v
  · rw [hG.c_symm, near v u huv.symm hv hur, mul_comm (h v)]
  have fu : Far G r u := ⟨Ne.symm hur, hu⟩
  have fv : Far G r v := ⟨Ne.symm hvr, hv⟩
  have cu := hG.cn_spec fu; have cv := hG.cn_spec fv
  rw [h2 u fu, h2 v fv]
  set p := hG.cn r u; set t := hG.cn r v
  have hpt : p ≠ t := by intro e; rw [← e] at cv; exact hG.tri cu.2 huv cv.2.symm
  have := hG.pentagon hk cu.1.symm cu.2 huv cv.2.symm cv.1 hpt fv.1 hur
    (fun e => hu (e ▸ cv.1.symm))
  rw [← he] at this
  rw [← this, hG.c_symm v t, hG.c_symm t r]
  rw [show hG.c r p * hG.c p u * hG.c u v * hG.c t v * hG.c r t *
      (hG.c r p * hG.c p u * (hG.c r t * hG.c t v)) =
      (hG.c r p * hG.c r p) * (hG.c p u * hG.c p u) * (hG.c t v * hG.c t v) *
      (hG.c r t * hG.c r t) * hG.c u v by ac_rfl]
  simp only [usq, one_mul]

/-- `S(u,v)`, the product of `s(u,z) s(v,z)` over the vertices `z` far from both ends. -/
noncomputable def S (u v : V) : ℤˣ := ∏ z with Far G u z ∧ Far G v z, hG.s u z * hG.s v z

theorem q_split' {u v : V} (h : G.Adj u v) :
    hG.q v = (∏ z with Far G u z ∧ Far G v z, hG.s v z) * hG.g u v := by
  rw [q, g, ← Finset.prod_filter_mul_prod_filter_not _ (fun z => Far G u z)]
  congr 1
  · refine Finset.prod_congr ?_ fun _ _ => rfl
    ext w; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; exact and_comm
  · refine Finset.prod_congr ?_ (fun _ _ => rfl)
    ext w
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨h1, h2⟩
      refine ⟨?_, h1.1.symm⟩
      by_contra h3
      exact h2 ⟨by rintro rfl; exact h1.2 h.symm, h3⟩
    · rintro ⟨h1, h2⟩
      exact ⟨hG.far h2.symm h h1, fun h => h.2 h1⟩

/-- **(8.1)** -/
theorem S_eq {u v : V} (h : G.Adj u v) : hG.S u v = hG.q u * hG.q v * hG.c u v := by
  have h1 := hG.q_split' h
  have h2 := hG.q_split' h.symm
  have h3 : (Finset.univ.filter fun z => Far G v z ∧ Far G u z) =
      Finset.univ.filter fun z => Far G u z ∧ Far G v z := by ext; simp [and_comm]
  rw [h3] at h2
  rw [S, Finset.prod_mul_distrib, h1, h2, c]
  generalize (∏ z with Far G u z ∧ Far G v z, hG.s u z) = A
  generalize (∏ z with Far G u z ∧ Far G v z, hG.s v z) = B
  rw [show A * hG.g v u * (B * hG.g u v) * (hG.g u v * hG.g v u) =
    A * B * (hG.g u v * hG.g u v) * (hG.g v u * hG.g v u) by ac_rfl, usq, usq, mul_one, mul_one]

theorem S_saturated (hk : Odd k) {u v : V} (h : G.Adj u v) (hI : InvolutiveAt G u v) :
    hG.S u v = 1 := by
  obtain ⟨n, hn⟩ := hk
  rw [S_eq hG h, c, hG.shared hn hI h, usq]

theorem card_V (hne : Nonempty V) : Fintype.card V = k ^ 2 + 1 := by
  obtain ⟨v⟩ := hne
  have h1 : Fintype.card V = ((Finset.univ.filter fun w => G.Adj v w).card) +
      (Finset.univ.filter fun x => Far G v x).card + 1 := by
    have h3 : (Finset.univ : Finset V) = insert v ((Finset.univ.filter fun w => G.Adj v w) ∪
        (Finset.univ.filter fun x => Far G v x)) := by
      ext x; simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_union, Finset.mem_filter,
        true_and, true_iff]; tauto
    have h4 := congrArg Finset.card h3
    rw [Finset.card_univ, Finset.card_insert_of_notMem (by simp),
      Finset.card_union_of_disjoint] at h4
    · exact h4
    · rw [Finset.disjoint_left]; intro x hx hx'
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx hx'; exact hx'.2 hx
  have h2 : (Finset.univ.filter fun x => Far G v x).card = k * (k - 1) := by
    have : ((Finset.univ.filter fun w => G.Adj v w).sigma
        (fun w => Finset.univ.filter fun x => G.Adj w x ∧ x ≠ v)).card = k * (k - 1) := by
      rw [Finset.card_sigma, Finset.sum_congr rfl (g := fun _ => k - 1)]
      · rw [Finset.sum_const, hG.nbr_card, smul_eq_mul]
      · intro w hw
        have hw : G.Adj v w := by simpa using hw
        have : (Finset.univ.filter fun x => G.Adj w x ∧ x ≠ v) =
            (Finset.univ.filter fun x => G.Adj w x).erase v := by ext; simp [and_comm]
        rw [this, Finset.card_erase_of_mem (by simpa using hw.symm), hG.nbr_card]
    rw [← this]; symm
    refine Finset.card_bij (fun p _ => p.2) ?_ ?_ ?_
    · rintro ⟨w, x⟩ h
      simp only [Finset.mem_sigma, Finset.mem_filter, Finset.mem_univ, true_and] at h ⊢
      exact hG.far h.2.2.symm h.1.symm h.2.1
    · rintro ⟨w, x⟩ h ⟨w', x'⟩ h' (rfl : x = x')
      simp only [Finset.mem_sigma, Finset.mem_filter, Finset.mem_univ, true_and] at h h'
      obtain rfl := hG.uniq h.2.2.symm h.1.symm h.2.1 h'.1.symm h'.2.1
      rfl
    · intro x hx
      have hx : Far G v x := by simpa using hx
      have h := hG.cn_spec hx
      exact ⟨⟨hG.cn v x, x⟩, by simpa using ⟨h.1.symm, h.2, hx.1.symm⟩, rfl⟩
  rw [h1, h2, hG.nbr_card]
  rcases k with _ | k
  · simp
  · simp only [Nat.add_sub_cancel]; ring

/-- The product of all the signs `h_v` is `-1` when `ε = 1`. -/
theorem prod_h (hk : Odd k) (hne : Nonempty V) {h : V → ℤˣ}
    (hh : ∀ u v, G.Adj u v → hG.c u v = -(h u * h v)) : ∏ v, h v = -1 := by
  let e := Fintype.equivFin V
  let _ : LinearOrder V := LinearOrder.lift' e e.injective
  have a1 := prod_ordered (fun u v => if G.Adj u v then hG.g u v else 1) (fun a => by simp)
  have a2 := prod_ordered (fun u v => if G.Adj u v then h u else 1) (fun a => by simp)
  have b1 : ∏ u, ∏ v, (if G.Adj u v then hG.g u v else 1) = 1 :=
    Finset.prod_eq_one fun u _ => by rw [← Finset.prod_filter]; exact hG.prod_g u
  have b2 : ∏ u, ∏ v, (if G.Adj u v then h u else 1) = ∏ v, h v :=
    Finset.prod_congr rfl fun u _ => by
      rw [← Finset.prod_filter, Finset.prod_const, hG.nbr_card, hG.units_pow_odd hk]
  let E := Finset.univ.filter fun p : V × V => p.1 < p.2 ∧ G.Adj p.1 p.2
  have cE : 2 * E.card = k * (k ^ 2 + 1) := by
    have t1 : (Finset.univ.filter fun p : V × V => G.Adj p.1 p.2).card = k * (k ^ 2 + 1) := by
      rw [← Finset.univ_product_univ, Finset.card_filter, Finset.sum_product]
      simp only [← Finset.card_filter, hG.nbr_card, Finset.sum_const, Finset.card_univ,
        hG.card_V hne, smul_eq_mul]; ring
    have t2 : (Finset.univ.filter fun p : V × V => G.Adj p.1 p.2) =
        E ∪ E.image Prod.swap := by
      ext ⟨a, b⟩
      simp only [E, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union,
        Finset.mem_image, Prod.exists, Prod.swap_prod_mk, Prod.mk.injEq]
      constructor
      · intro hab
        rcases lt_or_gt_of_ne hab.ne with h | h
        · exact Or.inl ⟨h, hab⟩
        · exact Or.inr ⟨b, a, ⟨h, hab.symm⟩, rfl, rfl⟩
      · rintro (h | ⟨c, d, h, rfl, rfl⟩)
        · exact h.2
        · exact h.2.symm
    rw [← t1, t2, Finset.card_union_of_disjoint, Finset.card_image_of_injective _ Prod.swap_injective]
    · ring
    · rw [Finset.disjoint_left]
      rintro ⟨a, b⟩ h h'
      simp only [E, Finset.mem_filter, Finset.mem_univ, true_and, 
        Finset.mem_image, Prod.exists, Prod.swap_prod_mk, Prod.mk.injEq] at h h'
      obtain ⟨c, d, h', rfl, rfl⟩ := h'
      exact lt_asymm h.1 h'.1
  have oE : Odd E.card := by
    obtain ⟨m, hm⟩ := hk
    have : k * (k ^ 2 + 1) = 2 * (2 * (2 * m ^ 3 + 3 * m ^ 2 + 2 * m) + 1) := by rw [hm]; ring
    exact ⟨2 * m ^ 3 + 3 * m ^ 2 + 2 * m, by omega⟩
  have key : ∏ p : V × V with p.1 < p.2, ((if G.Adj p.1 p.2 then hG.g p.1 p.2 else 1) *
      (if G.Adj p.2 p.1 then hG.g p.2 p.1 else 1)) =
      (-1) ^ E.card * ∏ p : V × V with p.1 < p.2, ((if G.Adj p.1 p.2 then h p.1 else 1) *
      (if G.Adj p.2 p.1 then h p.2 else 1)) := by
    have : (-1 : ℤˣ) ^ E.card =
        ∏ p : V × V with p.1 < p.2, (if G.Adj p.1 p.2 then (-1 : ℤˣ) else 1) := by
      rw [← Finset.prod_filter, Finset.prod_const, Finset.filter_filter]
    rw [this, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun p _ => ?_
    by_cases hp : G.Adj p.1 p.2
    · simp only [hp, hp.symm, ite_true]
      rw [← neg_eq_neg_one_mul]; exact hh _ _ hp
    · have hp' : ¬ G.Adj p.2 p.1 := fun h => hp h.symm
      simp only [hp, hp', ite_false, mul_one]
  rw [a1, a2, b1, b2, oE.neg_one_pow] at key
  have := congrArg (fun z => -z) key
  simpa using this.symm

/-- **Theorem 8.1** in terms of signs. -/
theorem exists_phi [hne : Nonempty V] (hk : k % 4 = 1) : ∃ φ : V → ℤˣ,
    (∀ u v, G.Adj u v → hG.S u v = -(φ u * φ v)) ∧
    (∀ v, ∏ w with G.Adj v w, φ w = -φ v) ∧ ∏ v, φ v = -1 := by
  have hodd : Odd k := Nat.odd_iff.2 (by omega)
  obtain ⟨n, hn⟩ : ∃ n, k = 2 * (2 * n) + 1 := ⟨k / 4, by omega⟩
  obtain ⟨h, hh⟩ := hG.exists_h hn
  have hh : ∀ u v, G.Adj u v → hG.c u v = -(h u * h v) := by
    intro u v huv; rw [hh u v huv, pow_mul]; simp
  have H := hG.prod_h hodd hne hh
  have hq : ∀ v, hG.q v = -(h v * ∏ w with G.Adj v w, h w) := by
    intro v
    rw [hG.q_eq, Finset.prod_congr rfl (g := fun w => (-h v) * h w)]
    · rw [Finset.prod_mul_distrib, Finset.prod_const, hG.nbr_card, hG.units_pow_odd hodd]; simp
    · intro w hw; rw [hh v w (by simpa using hw)]; simp
  have hφ : ∀ v, hG.q v * h v = -∏ w with G.Adj v w, h w := by
    intro v
    rw [hq, show -(h v * ∏ w with G.Adj v w, h w) * h v =
      (h v * h v) * -(∏ w with G.Adj v w, h w) by rw [neg_mul, mul_neg]; congr 1; ac_rfl, usq,
      one_mul]
  refine ⟨fun v => hG.q v * h v, ?_, ?_, ?_⟩
  · intro u v huv
    rw [hG.S_eq huv, hh u v huv, mul_neg]; beta_reduce; congr 1; ac_rfl
  · intro v
    simp only [hφ]
    have e1 : ∀ w ∈ Finset.univ.filter (fun w => G.Adj v w), -∏ x with G.Adj w x, h x =
        (-h v) * ∏ x with G.Adj w x ∧ x ≠ v, h x := by
      intro w hw
      have hw : G.Adj v w := by simpa using hw
      rw [← Finset.mul_prod_erase _ _ (show v ∈ Finset.univ.filter (fun x => G.Adj w x) by
        simpa using hw.symm), neg_mul]
      congr 2
      refine Finset.prod_congr ?_ fun _ _ => rfl
      ext x; simp [and_comm]
    rw [Finset.prod_congr rfl e1, Finset.prod_mul_distrib, Finset.prod_const, hG.nbr_card,
      hG.units_pow_odd hodd, hG.prod_two_steps]
    have e2 : ∏ x, h x = h v * (∏ w with G.Adj v w, h w) * ∏ x with Far G v x, h x := by
      rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ v), mul_assoc,
        ← Finset.prod_filter_mul_prod_filter_not _ (fun w => G.Adj v w)]
      congr 2
      · refine Finset.prod_congr ?_ fun _ _ => rfl
        ext x; simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, and_true, true_and]
        exact ⟨fun h => h.2, fun h => ⟨h.ne', h⟩⟩
      · refine Finset.prod_congr ?_ fun _ _ => rfl
        ext x; simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, and_true, true_and]
        exact ⟨fun h => ⟨h.1.symm, h.2⟩, fun h => ⟨h.1.symm, h.2⟩⟩
    rw [H] at e2
    generalize (∏ w with G.Adj v w, h w) = A at *
    generalize (∏ x with Far G v x, h x) = B at *
    generalize h v = C at *
    clear * - e2
    revert A B C; decide
  · simp only [hφ]
    rw [Finset.prod_congr rfl (g := fun v => (-1) * ∏ w with G.Adj v w, h w) (fun v _ => by simp),
      Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, hG.card_V hne]
    have h1 : Even (k ^ 2 + 1) := by
      obtain ⟨m, hm⟩ := hodd; exact ⟨2 * m ^ 2 + 2 * m + 1, by rw [hm]; ring⟩
    rw [h1.neg_one_pow, one_mul]
    simp only [Finset.prod_filter]
    rw [Finset.prod_comm, ← H]
    refine Finset.prod_congr rfl fun u _ => ?_
    simp only [G.adj_comm _ u]
    rw [← Finset.prod_filter, Finset.prod_const, hG.nbr_card, hG.units_pow_odd hodd]

end Moore

/-- **Theorem 8.1**, and the first half of Theorem 1.4 (1). Let `G` be `k`-regular on `k² + 1`
vertices with girth at least five and `k ≡ 1 (mod 4)`, for example `k = 57`. There is a set `A` of
vertices, of odd size, such that every vertex has an odd number of neighbours on the other side
of the partition into `A` and its complement, and every saturated edge joins the two sides. -/
theorem theorem_8_1 (G : SimpleGraph V) [DecidableRel G.Adj] (k : ℕ)
    (hreg : G.IsRegularOfDegree k) (hcard : Fintype.card V = k ^ 2 + 1) (hgirth : 5 ≤ G.egirth)
    (hk : k % 4 = 1) : ∃ A : Finset V, Odd A.card ∧
      (∀ v, Odd (Finset.univ.filter fun w => G.Adj v w ∧ ¬ (w ∈ A ↔ v ∈ A)).card) ∧
      ∀ u v, G.Adj u v → InvolutiveAt G u v → ¬ (u ∈ A ↔ v ∈ A) := by
  have hG := Moore.of_girth hreg hcard hgirth
  have : Nonempty V := Fintype.card_pos_iff.1 (by omega)
  obtain ⟨φ, h1, h2, h3⟩ := hG.exists_phi hk
  let A := Finset.univ.filter fun v => φ v = -1
  have hA : ∀ v, v ∈ A ↔ φ v = -1 := fun v => by simp [A]
  have neg_odd : ∀ m : ℕ, (-1 : ℤˣ) ^ m = -1 → Odd m := by
    intro m hm
    rcases Nat.even_or_odd m with h | h
    · rw [h.neg_one_pow] at hm; exact absurd hm (by decide)
    · exact h
  have prodA : ∀ (T : Finset V) (ψ : V → ℤˣ), ∏ v ∈ T, ψ v = (-1) ^ (T.filter fun v => ψ v = -1).card := by
    intro T ψ
    rw [← Finset.prod_const, Finset.prod_filter]
    refine Finset.prod_congr rfl fun v _ => ?_
    rcases Int.units_eq_one_or (ψ v) with h | h <;> simp [h]
  have pair : ∀ x y : ℤˣ, (x * y = -1) ↔ ¬ (x = -1 ↔ y = -1) := by decide
  refine ⟨A, neg_odd _ ((prodA _ φ).symm.trans h3), fun v => neg_odd _ ?_, fun u v huv hI => ?_⟩
  · have hodd : Odd k := Nat.odd_iff.2 (by omega)
    have : ∏ w with G.Adj v w, (φ w * φ v) = -1 := by
      rw [Finset.prod_mul_distrib, h2, Finset.prod_const, hG.nbr_card, hG.units_pow_odd hodd,
        neg_mul, usq]
    rw [prodA, Finset.filter_filter] at this
    simpa only [hA, pair] using this
  · have h := h1 u v huv
    rw [hG.S_saturated (Nat.odd_iff.2 (by omega)) huv hI] at h
    rw [hA, hA, ← pair]
    have := congrArg (fun z => -z) h
    simpa using this.symm

end PetersenParity

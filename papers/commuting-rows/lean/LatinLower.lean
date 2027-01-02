import NearGroup
import LatinPrime
/-! # The least number of pairs of rows of a Latin square that do not commute: lower bounds

The rows of a Latin square of order `m`, as permutations of the columns, form a set `S` of `m` permutations
no two of which agree anywhere. -/
open Finset Equiv
set_option linter.unusedSectionVars false
namespace NearGroup

/-- What peeling off the busiest row `q` times yields. -/
def pl (m : ℕ) : ℕ → ℕ
  | 0 => 0
  | q + 1 => pl m q + (m - 2 * q + 5) / 6

/-- Search for a stopping point `Q` that works for order `m`, part size `β` and target `T`. -/
def ok (lo m β T : ℕ) : Bool := (List.range ((m + 1) / 2 + 1)).any fun Q =>
  decide (T ≤ pl m Q) && (List.range Q).all fun q => decide (q < lo) || decide (T ≤ q * (m - q - β))

theorem of_ok {lo m β T : ℕ} (h : ok lo m β T = true) :
    ∃ Q, 2 * Q ≤ m + 1 ∧ T ≤ pl m Q ∧ ∀ q < Q, lo ≤ q → T ≤ q * (m - q - β) := by
  simp only [ok, List.any_eq_true, List.mem_range, Bool.and_eq_true, decide_eq_true_eq,
    List.all_eq_true, Bool.or_eq_true] at h
  obtain ⟨Q, h1, h2, h3⟩ := h
  exact ⟨Q, by omega, h2, fun q hq h => (h3 q hq).resolve_left (by omega)⟩

theorem small_even : ∀ m < 22, (m = 8 ∨ m = 12 ∨ 16 ≤ m) → 2 ∣ m → ok 3 m (m / 2) (m - 4 + m % 4 / 2) = true := by
  decide +kernel

theorem small_odd : ∀ m < 64, ∀ p < 8, (m = 21 ∧ p = 3 ∨ 27 ≤ m) ∧ ¬ 2 ∣ m ∧ 3 ≤ p ∧ p ∣ m →
    ok 3 m (m / p) (2 * (m - 2 - m / p) + 1) = true := by decide +kernel

open scoped Classical
variable {X : Type*} [Fintype X]

/-- Ordered pairs of members of `S` that do not commute (twice the number of unordered pairs). -/
noncomputable def np (S : Finset (Perm X)) : ℕ := ((S ×ˢ S).filter fun p => ¬ Commute p.1 p.2).card

/-- How many members of `S` fail to commute with `e`. -/
noncomputable def fl (S : Finset (Perm X)) (e : Perm X) : ℕ := (S.filter fun v => ¬ Commute e v).card

theorem fl_mono {S T : Finset (Perm X)} (h : S ⊆ T) (e : Perm X) : fl S e ≤ fl T e :=
  card_le_card (filter_subset_filter _ h)

theorem np_erase (S : Finset (Perm X)) {c : Perm X} (hc : c ∈ S) :
    np (S.erase c) + 2 * fl S c ≤ np S := by
  unfold fl
  set F := S.filter fun d => ¬ Commute c d
  have i1 : (F.image fun d => (c, d)).card = F.card :=
    card_image_of_injective _ fun _ _ e => (Prod.mk.inj e).2
  have i2 : (F.image fun d => (d, c)).card = F.card :=
    card_image_of_injective _ fun _ _ e => (Prod.mk.inj e).1
  have d1 : Disjoint (F.image fun d => (c, d)) (F.image fun d => (d, c)) := by
    rw [disjoint_left]
    intro p hp hq
    obtain ⟨d, hd, rfl⟩ := mem_image.1 hp
    obtain ⟨e, he, h⟩ := mem_image.1 hq
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
    exact (mem_filter.1 hd).2 (Commute.refl _)
  have d2 : Disjoint (((S.erase c) ×ˢ (S.erase c)).filter fun p => ¬ Commute p.1 p.2)
      ((F.image fun d => (c, d)) ∪ (F.image fun d => (d, c))) := by
    rw [disjoint_left]
    intro p hp hq
    have h1 := mem_product.1 (mem_filter.1 hp).1
    rcases mem_union.1 hq with h | h <;> obtain ⟨d, -, rfl⟩ := mem_image.1 h
    · simp at h1
    · simp at h1
  have sub : ((((S.erase c) ×ˢ (S.erase c)).filter fun p => ¬ Commute p.1 p.2) ∪
      ((F.image fun d => (c, d)) ∪ (F.image fun d => (d, c)))) ⊆
      ((S ×ˢ S).filter fun p => ¬ Commute p.1 p.2) := by
    intro p hp
    rcases mem_union.1 hp with h | h
    · obtain ⟨h1, h2⟩ := mem_filter.1 h
      have h1 := mem_product.1 h1
      exact mem_filter.2 ⟨mem_product.2 ⟨mem_of_mem_erase h1.1, mem_of_mem_erase h1.2⟩, h2⟩
    · rcases mem_union.1 h with h | h <;> obtain ⟨d, hd, rfl⟩ := mem_image.1 h <;>
        obtain ⟨d1, d2⟩ := mem_filter.1 hd
      · exact mem_filter.2 ⟨mem_product.2 ⟨hc, d1⟩, d2⟩
      · exact mem_filter.2 ⟨mem_product.2 ⟨d1, hc⟩, fun e => d2 e.symm⟩
  have := card_le_card sub
  rw [card_union_of_disjoint d2, card_union_of_disjoint d1, i1, i2] at this
  unfold np
  omega

/-- If every member of `U` fails with at least `k` members of `M`, count these failures. -/
theorem np_out (M : Finset (Perm X)) (k : ℕ) (U : Finset (Perm X)) (hU : Disjoint M U)
    (hk : ∀ e ∈ U, k ≤ fl M e) : 2 * (U.card * k) ≤ np (M ∪ U) := by
  induction U using Finset.induction_on with
  | empty => simp
  | insert e U he ih =>
    have hd := disjoint_insert_right.1 hU
    have i := ih hd.2 fun e h => hk e (mem_insert_of_mem h)
    have m : e ∈ M ∪ insert e U := by simp
    have er : (M ∪ insert e U).erase e = M ∪ U := by
      rw [union_insert, erase_insert]; simp [hd.1, he]
    have := np_erase _ m
    rw [er] at this
    have f := (hk e (mem_insert_self _ _)).trans (fl_mono (subset_union_left (s₂ := insert e U)) e)
    rw [card_insert_of_notMem he]
    nlinarith

theorem busy_row {S : Finset (Perm X)} (h : Sharp S) (D : ℕ) (hS : Fintype.card X + 6 * D < 2 * S.card)
    (hn : ¬ ∀ u ∈ S, ∀ v ∈ S, Commute u v) : ∃ c ∈ S, D + 1 ≤ fl S c := by
  by_contra hh
  push Not at hh
  exact hn (commute_all h D (fun u hu => Nat.lt_succ_iff.1 (hh u hu)) hS)

section Large
variable {T : Finset (Perm X)} (h : Sharp T) (hT : Fintype.card X < 2 * T.card)
  (hc : ∀ u ∈ T, ∀ v ∈ T, Commute u v)
include h hT hc

/-- The members of the group of `T` that commute with a row `e` form a group whose order is a proper
divisor of the number of points. -/
theorem stab (x : X) {e : Perm X} (he : ∃ t ∈ T, ¬ Commute e t) :
    ∃ B : Subgroup (Perm X), (∀ g, g ∈ B ↔ g ∈ grp T ∧ Commute e g) ∧
      Nat.card B ∣ Fintype.card X ∧ Nat.card B < Fintype.card X := by
  have hcard := grp_card h hT hc x
  have mem : ∀ g, g ∈ grp T ⊓ Subgroup.centralizer {e} ↔ g ∈ grp T ∧ Commute e g := fun g => by
    rw [Subgroup.mem_inf, Subgroup.mem_centralizer_iff]
    simp [Commute, SemiconjBy]
  refine ⟨grp T ⊓ Subgroup.centralizer {e}, mem, ?_, ?_⟩
  · rw [← hcard]; exact Subgroup.card_dvd_of_le inf_le_left
  · rw [← hcard]
    refine lt_of_le_of_ne (Subgroup.card_le_of_le inf_le_left) fun hh => ?_
    have := Subgroup.eq_of_le_of_card_ge (inf_le_left : grp T ⊓ Subgroup.centralizer {e} ≤ _) hh.ge
    obtain ⟨t, ht, hn⟩ := he
    exact hn ((mem t).1 (this.ge (Subgroup.subset_closure ht))).2
end Large

theorem com_le {T : Finset (Perm X)} {e : Perm X} {B : Subgroup (Perm X)}
    (hB : ∀ g, g ∈ B ↔ g ∈ grp T ∧ Commute e g) (A : Finset (Perm X)) (hA : ∀ a ∈ A, a ∈ B)
    (hd : Disjoint T A) : (T.filter fun t => Commute e t).card + A.card ≤ Nat.card B := by
  have dis : Disjoint (T.filter fun t => Commute e t) A := disjoint_of_subset_left (filter_subset _ _) hd
  rw [← card_union_of_disjoint dis, ← Nat.card_eq_finsetCard]
  refine Nat.card_le_card_of_injective (fun t => (⟨t.1, ?_⟩ : B)) ?_
  · rcases mem_union.1 t.2 with h | h
    · obtain ⟨h1, h2⟩ := mem_filter.1 h
      exact (hB _).2 ⟨Subgroup.subset_closure h1, h2⟩
    · exact hA _ h
  · intro a b e
    exact Subtype.ext (congrArg (fun z : B => (z : Perm X)) e)

theorem fl_add (T : Finset (Perm X)) (e : Perm X) :
    (T.filter fun t => Commute e t).card + fl T e = T.card := card_filter_add_card_filter_not _

/-- The largest proper divisor. -/
abbrev big (m : ℕ) : ℕ := m / m.minFac

theorem le_big {d m : ℕ} (hm : 0 < m) (h : d ∣ m) (hd : d < m) : d ≤ big m := by
  obtain ⟨k, rfl⟩ := h
  have hk : k ≠ 1 := by rintro rfl; simp at hd
  have hd0 : 0 < d := Nat.pos_of_mul_pos_right hm
  rw [Nat.le_div_iff_mul_le (Nat.minFac_pos _)]
  have : (d * k).minFac ≤ k := Nat.minFac_le_of_dvd
    (by have : k ≠ 0 := by rintro rfl; simp at hm
        omega) (Dvd.intro_left d rfl)
  exact Nat.mul_le_mul_left d this

theorem big_half {m : ℕ} (hm : 0 < m) : 2 * big m ≤ m ∨ m = 1 := by
  by_cases h : m = 1
  · exact Or.inr h
  have e : big m * m.minFac = m := Nat.div_mul_cancel (Nat.minFac_dvd m)
  have := (Nat.minFac_prime h).two_le
  left; nlinarith

theorem four_dvd {m : ℕ} (h : 2 ∣ big m) (hm : 0 < m) : 4 ∣ m := by
  have e : big m * m.minFac = m := Nat.div_mul_cancel (Nat.minFac_dvd m)
  have h2 : 2 ∣ m := e ▸ h.mul_right _
  rw [(Nat.minFac_eq_two_iff m).2 h2] at e
  omega

/-- **Two rows outside a commuting part.** -/
theorem two_out {T : Finset (Perm X)} {e f : Perm X} (hef : e ≠ f) (he : e ∉ T) (hf : f ∉ T)
    (h : Sharp (insert e (insert f T))) (hm : T.card + 2 = Fintype.card X) (h4 : 4 < Fintype.card X)
    (hc : ∀ u ∈ T, ∀ v ∈ T, Commute u v) (ne : ∃ t ∈ T, ¬ Commute e t) (nf : ∃ t ∈ T, ¬ Commute f t) :
    ¬ (Fintype.card X).Prime ∧
    2 * (Fintype.card X - 2 - big (Fintype.card X)) + (if 4 ∣ Fintype.card X then 0 else 1) ≤
      fl T e + fl T f + (if Commute e f then 0 else 1) := by
  set m := Fintype.card X with hmdef
  have hX : Nonempty X := Fintype.card_pos_iff.1 (by omega)
  obtain ⟨x0⟩ := hX
  have hs : Sharp T := h.mono fun t ht => mem_insert_of_mem (mem_insert_of_mem ht)
  have hT : Fintype.card X < 2 * T.card := by omega
  have tr := grp_trans hs hT hc
  have fr := fun {g : Perm X} (hg : g ∈ grp T) {x : X} => grp_free hs hT hc hg (x := x)
  have cm := fun {g k : Perm X} (hg : g ∈ grp T) (hk : k ∈ grp T) (x : X) =>
    congrArg (fun p : Perm X => p x) (grp_comm hc hg hk).eq
  simp only [Perm.coe_mul, Function.comp_apply] at cm
  -- the two missing members of the group
  have gc : (univ.filter fun g => g ∈ grp T).card = m := by
    rw [hmdef, ← grp_card hs hT hc x0, Nat.card_eq_fintype_card, Fintype.card_subtype]
  have hsub : T ⊆ univ.filter fun g => g ∈ grp T := fun t ht =>
    mem_filter.2 ⟨mem_univ _, Subgroup.subset_closure ht⟩
  have c2 : ((univ.filter fun g => g ∈ grp T) \ T).card = 2 := by
    rw [card_sdiff_of_subset hsub, gc]; omega
  obtain ⟨a, b, hab, hE⟩ := card_eq_two.1 c2
  have ab : ∀ g, g ∈ grp T → g ∉ T → g = a ∨ g = b := fun g h1 h2 => by
    have : g ∈ (univ.filter fun g => g ∈ grp T) \ T := by simp [h1, h2]
    rw [hE] at this; simpa using this
  have ha : a ∈ grp T ∧ a ∉ T := by
    have : a ∈ (univ.filter fun g => g ∈ grp T) \ T := by rw [hE]; simp
    simpa using this
  have hb : b ∈ grp T ∧ b ∉ T := by
    have : b ∈ (univ.filter fun g => g ∈ grp T) \ T := by rw [hE]; simp
    simpa using this
  have abx : ∀ x, a x ≠ b x := fun x hh => hab (by
    have := fr (mul_mem (inv_mem hb.1) ha.1) (x := x) (by simp [hh])
    exact (inv_mul_eq_one.1 this).symm)
  have row : ∀ r ∈ insert e (insert f T), r ∉ T → ∀ x, r x = a x ∨ r x = b x := fun r hr hrT x => by
    obtain ⟨g, hg, hgx⟩ := tr x (r x)
    have : g ∉ T := fun hgT => hrT (by
      rw [← h g (mem_insert_of_mem (mem_insert_of_mem hgT)) r hr x hgx]; exact hgT)
    rcases ab g hg this with rfl | rfl
    · exact Or.inl hgx.symm
    · exact Or.inr hgx.symm
  have re := row e (mem_insert_self _ _) he
  have rf' := row f (mem_insert_of_mem (mem_insert_self _ _)) hf
  have efx : ∀ x, e x ≠ f x := fun x hh =>
    hef (h e (mem_insert_self _ _) f (mem_insert_of_mem (mem_insert_self _ _)) x hh)
  have E1 : ∀ x, e x = a x → f x = b x := fun x hx => (rf' x).resolve_left fun hh => efx x (hx.trans hh.symm)
  have E2 : ∀ x, e x ≠ a x → e x = b x ∧ f x = a x := fun x hx => by
    have h1 := (re x).resolve_left hx
    exact ⟨h1, (rf' x).resolve_right fun hh => efx x (h1.trans hh.symm)⟩
  set u := b⁻¹ * a with hu
  have uG : u ∈ grp T := mul_mem (inv_mem hb.1) ha.1
  have bu : ∀ x, b (u x) = a x := fun x => by simp [hu]
  have u1 : u ≠ 1 := fun hh => hab (inv_mul_eq_one.1 hh).symm
  have ux : ∀ x, u x ≠ x := fun x hh => u1 (fr uG hh)
  have P1 : ∀ x, e x = a x → e (u x) = a (u x) := fun x hx => by
    by_contra hh
    exact ux x (e.injective (((E2 _ hh).1.trans (bu x)).trans hx.symm))
  have P2 : ∀ x, e x ≠ a x → e (u x) ≠ a (u x) := fun x hx hh =>
    ux x (f.injective (((E1 _ hh).trans (bu x)).trans (E2 x hx).2.symm))
  have inv_com : ∀ g ∈ grp T, (∀ x, e x = a x ↔ e (g x) = a (g x)) → Commute e g ∧ Commute f g := by
    intro g hg hP
    constructor
    · refine Perm.ext fun x => ?_
      simp only [Perm.coe_mul, Function.comp_apply]
      by_cases hx : e x = a x
      · rw [(hP x).1 hx, hx, cm ha.1 hg]
      · rw [(E2 _ (fun hh => hx ((hP x).2 hh))).1, (E2 _ hx).1, cm hb.1 hg]
    · refine Perm.ext fun x => ?_
      simp only [Perm.coe_mul, Function.comp_apply]
      by_cases hx : e x = a x
      · rw [E1 _ ((hP x).1 hx), E1 _ hx, cm hb.1 hg]
      · rw [(E2 _ (fun hh => hx ((hP x).2 hh))).2, (E2 _ hx).2, cm ha.1 hg]
  have cu := inv_com u uG fun x => ⟨P1 x, fun hh => by by_contra hx; exact P2 x hx hh⟩
  obtain ⟨B, hB, dB, lB⟩ := stab hs hT hc x0 ne
  obtain ⟨B', hB', dB', lB'⟩ := stab hs hT hc x0 nf
  have m0 : 0 < m := by omega
  have b1 := le_big m0 dB lB
  have b2 := le_big m0 dB' lB'
  have uB : u ∈ B := (hB u).2 ⟨uG, cu.1⟩
  have uB' : u ∈ B' := (hB' u).2 ⟨uG, cu.2⟩
  have k1 := com_le hB ∅ (by simp) (by simp)
  have k2 := com_le hB' ∅ (by simp) (by simp)
  rw [card_empty] at k1 k2
  have s1 := fl_add T e
  have s2 := fl_add T f
  refine ⟨fun hp => ?_, ?_⟩
  · rcases (Nat.dvd_prime hp).1 dB with h1 | h1
    · have := (Subgroup.card_eq_one.1 h1) ▸ uB
      exact u1 (Subgroup.mem_bot.1 this)
    · omega
  by_cases hcom : Commute e f
  swap
  · rw [ite_eq_right hcom]; split_ifs <;> omega
  rw [ite_eq_left hcom]
  by_cases h4m : 4 ∣ m
  · rw [ite_eq_left h4m]; omega
  rw [ite_eq_right h4m]
  have cx : ∀ x, e (f x) = f (e x) := fun x => congrArg (fun p : Perm X => p x) hcom.eq
  by_cases hP : ∀ x, e x = a x ↔ e (a x) = a (a x)
  · -- both missing members commute with `e`
    have ca := (inv_com a ha.1 hP).1
    have eb : b = a * u⁻¹ := by simp [hu]
    have cb : Commute e b := by rw [eb]; exact ca.mul_right cu.1.inv_right
    have := com_le hB {a, b} (by
      intro g hg
      rcases mem_insert.1 hg with rfl | hg
      · exact (hB _).2 ⟨ha.1, ca⟩
      · rw [mem_singleton.1 hg]; exact (hB _).2 ⟨hb.1, cb⟩) (by
      simp [ha.2, hb.2])
    rw [card_pair hab] at this
    omega
  · -- the difference has order two
    have key : ∃ x, a (a x) = b (b x) := by
      push Not at hP
      obtain ⟨x, hx⟩ := hP
      have ba : ∀ x, a x = u (b x) := fun x => by rw [← cm hb.1 uG, bu]
      rcases hx with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · refine ⟨x, ?_⟩
        have n : e (b x) ≠ a (b x) := fun hh => h2 (by rw [ba x]; exact P1 _ hh)
        have := cx x
        rw [E1 x h1, (E2 _ n).1, h1, (E2 _ h2).2] at this
        exact this.symm
      · refine ⟨x, ?_⟩
        have n : e (b x) = a (b x) := by
          by_contra hh; exact P2 _ hh (by rw [← ba x]; exact h2)
        have := cx x
        rw [(E2 x h1).2, h2, (E2 x h1).1, E1 _ n] at this
        exact this
    obtain ⟨x, hx⟩ := key
    have uu : u * u = 1 := fr (mul_mem uG uG) (x := x) (by
      have : b (b (u (u x))) = b (b x) := by
        rw [cm hb.1 uG (u x), bu, ← hx, bu]
      exact b.injective (b.injective this))
    have od : orderOf u = 2 := orderOf_eq_prime (by rw [pow_two, uu]) u1
    have ev : ∀ {B : Subgroup (Perm X)}, u ∈ B → 2 ∣ Nat.card B := fun hu => by
      rw [← od]; exact Subgroup.orderOf_dvd_natCard _ hu
    have n1 : Nat.card B ≠ big m := fun hh => h4m (four_dvd (hh ▸ ev uB) m0)
    have b3 := big_half m0
    omega

/-- With a prime number of points, coordinates in which the group of `T` acts by shifts. -/
theorem coord {T : Finset (Perm X)} (h : Sharp T) (hT : Fintype.card X < 2 * T.card)
    (hc : ∀ u ∈ T, ∀ v ∈ T, Commute u v) (hp : (Fintype.card X).Prime) (x0 : X) :
    ∃ φ : X ≃ ZMod (Fintype.card X), ∀ g ∈ grp T, ∃ s, ∀ x, φ (g x) = φ x + s := by
  have : Fact (Fintype.card X).Prime := ⟨hp⟩
  have cG := grp_card h hT hc x0
  have cyc : IsCyclic (grp T) := isCyclic_of_prime_card cG
  let θ : grp T ≃* Multiplicative (ZMod (Fintype.card X)) :=
    mulEquivOfCyclicCardEq (by rw [cG, Nat.card_eq_fintype_card, Fintype.card_multiplicative, ZMod.card])
  let o : grp T ≃ X := Equiv.ofBijective (fun g : grp T => (g : Perm X) x0) ⟨by
    intro g k e
    have e : (g : Perm X) x0 = (k : Perm X) x0 := e
    have : ((k : Perm X)⁻¹ * g) = 1 :=
      grp_free h hT hc (mul_mem (inv_mem k.2) g.2) (x := x0) (by simp [e])
    exact Subtype.ext (inv_mul_eq_one.1 this).symm, fun y => by
    obtain ⟨g, hg, e⟩ := grp_trans h hT hc x0 y
    exact ⟨⟨g, hg⟩, e⟩⟩
  refine ⟨o.symm.trans (θ.toEquiv.trans Multiplicative.toAdd), fun g hg => ⟨Multiplicative.toAdd (θ ⟨g, hg⟩), ?_⟩⟩
  intro x
  obtain ⟨k, rfl⟩ := o.surjective x
  have : g (o k) = o (⟨g, hg⟩ * k) := rfl
  rw [this]
  simp [add_comm]

/-- Of three rows outside a commuting part that contains the identity, no two commute. -/
theorem three_pair {S T : Finset (Perm X)} (h : Sharp S) (hTS : T ⊆ S) (hm : T.card + 3 = Fintype.card X)
    (h7 : 7 ≤ Fintype.card X) (hp : (Fintype.card X).Prime) (hc : ∀ u ∈ T, ∀ v ∈ T, Commute u v)
    (h1 : (1 : Perm X) ∈ T) (out : ∀ e ∈ S, e ∉ T → ∃ t ∈ T, ¬ Commute e t) {e f g : Perm X}
    (eS : e ∈ S) (fS : f ∈ S) (gS : g ∈ S) (eT : e ∉ T) (fT : f ∉ T) (gT : g ∉ T)
    (ef : e ≠ f) (eg : e ≠ g) (fg : f ≠ g) : ¬ Commute e f := by
  intro com
  have : Fact (Fintype.card X).Prime := ⟨hp⟩
  obtain ⟨x0⟩ : Nonempty X := Fintype.card_pos_iff.1 (by omega)
  have hs := h.mono hTS
  have hT : Fintype.card X < 2 * T.card := by omega
  obtain ⟨φ, hφ⟩ := coord hs hT hc hp x0
  have gc : (univ.filter fun g => g ∈ grp T).card = Fintype.card X := by
    rw [← grp_card hs hT hc x0, Nat.card_eq_fintype_card, Fintype.card_subtype]
  have hsub : T ⊆ univ.filter fun g => g ∈ grp T := fun t ht =>
    mem_filter.2 ⟨mem_univ _, Subgroup.subset_closure ht⟩
  have c3 : ((univ.filter fun g => g ∈ grp T) \ T).card = 3 := by
    rw [card_sdiff_of_subset hsub, gc]; omega
  obtain ⟨a, b, c, ab, ac, bc, hE⟩ := card_eq_three.1 c3
  have mem : ∀ k, k = a ∨ k = b ∨ k = c ↔ k ∈ grp T ∧ k ∉ T := fun k => by
    have : k ∈ (univ.filter fun g => g ∈ grp T) \ T ↔ k ∈ ({a, b, c} : Finset (Perm X)) := by rw [hE]
    simpa using this.symm
  obtain ⟨aG, aT⟩ := (mem a).1 (by simp)
  obtain ⟨bG, bT⟩ := (mem b).1 (by simp)
  obtain ⟨cG, cT⟩ := (mem c).1 (by simp)
  obtain ⟨sa, ha⟩ := hφ a aG
  obtain ⟨sb, hb⟩ := hφ b bG
  obtain ⟨sc, hc'⟩ := hφ c cG
  have nz : ∀ k ∉ T, ∀ s, (∀ x, φ (k x) = φ x + s) → s ≠ 0 := fun k kT s hk h0 => kT (by
    have : k = 1 := Perm.ext fun x => φ.injective (by rw [hk, h0, add_zero]; rfl)
    rwa [this])
  have nd : ∀ k l : Perm X, k ≠ l → ∀ s t, (∀ x, φ (k x) = φ x + s) → (∀ x, φ (l x) = φ x + t) → s ≠ t :=
    fun k l kl s t hk hl h0 => kl (Perm.ext fun x => φ.injective (by rw [hk, hl, h0]))
  let w : Perm X → ZMod (Fintype.card X) → ZMod (Fintype.card X) := fun r x => φ (r (φ.symm x))
  have inj : ∀ r, Function.Injective (w r) := fun r x y hxy => by simpa [w] using hxy
  have near : ∀ r ∈ S, r ∉ T → ∀ x, w r x = x + sa ∨ w r x = x + sb ∨ w r x = x + sc := by
    intro r rS rT x
    obtain ⟨k, hk, hkx⟩ := grp_trans hs hT hc (φ.symm x) (r (φ.symm x))
    have : k ∉ T := fun kT => rT (by rw [← h k (hTS kT) r rS _ hkx]; exact kT)
    have e1 : w r x = φ (k (φ.symm x)) := by rw [hkx]
    rcases (mem k).2 ⟨hk, this⟩ with rfl | rfl | rfl
    · left; rw [e1, ha]; simp
    · right; left; rw [e1, hb]; simp
    · right; right; rw [e1, hc']; simp
  have ns : ∀ r ∈ S, r ∉ T → NotShift (w r) := by
    intro r rS rT s
    by_contra hh
    push Not at hh
    obtain ⟨t, ht, hn⟩ := out r rS rT
    obtain ⟨st, hst⟩ := hφ t (Subgroup.subset_closure ht)
    have hr : ∀ x, φ (r x) = φ x + s := fun x => by have := hh (φ x); simpa [w] using this
    exact hn (Perm.ext fun x => φ.injective (by
      simp only [Perm.coe_mul, Function.comp_apply]; rw [hr, hst, hst, hr]; ring))
  have dif : ∀ r ∈ S, ∀ q ∈ S, r ≠ q → ∀ x, w r x ≠ w q x := fun r rS q qS rq x hx =>
    rq (h r rS q qS (φ.symm x) (φ.injective hx))
  exact no_comm (by omega) (nz a aT _ ha) (nz b bT _ hb) (nz c cT _ hc') (nd a b ab _ _ ha hb)
    (nd a c ac _ _ ha hc') (nd b c bc _ _ hb hc') (inj e) (inj f) (inj g) (near e eS eT) (near f fS fT)
    (near g gS gT) (ns e eS eT) (ns f fS fT) (ns g gS gT) (dif e eS f fS ef) (dif e eS g gS eg)
    (dif f fS g gS fg) (fun x => by
      have := congrArg (fun q : Perm X => q (φ.symm x)) com.eq
      simp only [Perm.coe_mul, Function.comp_apply] at this
      simp [w, this])

theorem fl_step {S T : Finset (Perm X)} {e : Perm X} (U : Finset (Perm X)) (hTS : T ⊆ S) (hU : U ⊆ S)
    (hd : Disjoint T U) (hn : ∀ f ∈ U, ¬ Commute e f) : fl T e + U.card ≤ fl S e := by
  unfold fl
  rw [← card_union_of_disjoint (disjoint_of_subset_left (filter_subset _ _) hd)]
  refine card_le_card fun t ht => ?_
  rcases mem_union.1 ht with h | h
  · exact mem_filter.2 ⟨hTS (mem_filter.1 h).1, (mem_filter.1 h).2⟩
  · exact mem_filter.2 ⟨hU h, hn t h⟩

/-- **Three rows outside a commuting part, prime order.** -/
theorem three_out {S T : Finset (Perm X)} (h : Sharp S) (hTS : T ⊆ S) (hm : T.card + 3 = Fintype.card X)
    (hS : S.card = Fintype.card X)
    (h7 : 7 ≤ Fintype.card X) (hp : (Fintype.card X).Prime) (hc : ∀ u ∈ T, ∀ v ∈ T, Commute u v)
    (out : ∀ e ∈ S, e ∉ T → ∃ t ∈ T, ¬ Commute e t) : 2 * (3 * Fintype.card X - 9) ≤ np S := by
  obtain ⟨x0⟩ : Nonempty X := Fintype.card_pos_iff.1 (by omega)
  have hs := h.mono hTS
  have hT : Fintype.card X < 2 * T.card := by omega
  have c3 : (S \ T).card = 3 := by rw [card_sdiff_of_subset hTS]; omega
  obtain ⟨e, f, g, ef, eg, fg, hE⟩ := card_eq_three.1 c3
  have mem : ∀ k, k = e ∨ k = f ∨ k = g → k ∈ S ∧ k ∉ T := fun k hk => by
    have : k ∈ S \ T := by rw [hE]; simpa using hk
    simpa using this
  obtain ⟨eS, eT⟩ := mem e (by simp)
  obtain ⟨fS, fT⟩ := mem f (by simp)
  obtain ⟨gS, gT⟩ := mem g (by simp)
  have trv : ∀ r ∈ S, r ∉ T → ∃ B : Subgroup (Perm X), (∀ g, g ∈ B ↔ g ∈ grp T ∧ Commute r g) ∧
      Nat.card B = 1 := fun r rS rT => by
    obtain ⟨B, hB, dB, lB⟩ := stab hs hT hc x0 (out r rS rT)
    exact ⟨B, hB, ((Nat.dvd_prime hp).1 dB).resolve_right (by omega)⟩
  have n1 := np_erase S eS
  have fS' := mem_erase.2 ⟨ef.symm, fS⟩
  have gS' := mem_erase.2 ⟨fg.symm, mem_erase.2 ⟨eg.symm, gS⟩⟩
  have n2 := np_erase _ fS'
  have n3 := np_erase _ gS'
  have T1 : T ⊆ S.erase e := fun t ht => mem_erase.2 ⟨fun hh => eT (hh ▸ ht), hTS ht⟩
  have T2 : T ⊆ (S.erase e).erase f := fun t ht => mem_erase.2 ⟨fun hh => fT (hh ▸ ht), T1 ht⟩
  by_cases h1 : (1 : Perm X) ∈ T
  · have low : ∀ r ∈ S, r ∉ T → T.card - 1 ≤ fl T r := fun r rS rT => by
      obtain ⟨B, hB, cB⟩ := trv r rS rT
      have k1 := com_le hB ∅ (by simp) (by simp)
      have := fl_add T r
      rw [card_empty] at k1; omega
    have P := fun {e f g : Perm X} => three_pair (e := e) (f := f) (g := g) h hTS hm h7 hp hc h1 out
    have a1 := fl_step (e := e) {f, g} hTS (by intro t ht; simp at ht; rcases ht with rfl | rfl <;> assumption)
      (by simp [fT, gT]) (by
        intro t ht; simp at ht; rcases ht with rfl | rfl
        · exact P eS fS gS eT fT gT ef eg fg
        · exact P eS gS fS eT gT fT eg ef fg.symm)
    have a2 := fl_step (e := f) {g} T1 (by
      intro t ht; rw [mem_singleton.1 ht]; exact mem_erase.2 ⟨eg.symm, gS⟩) (by simp [gT]) (by
        intro t ht; rw [mem_singleton.1 ht]; exact P fS gS eS fT gT eT fg ef.symm eg.symm)
    have a3 := fl_mono T2 g
    have l1 := low e eS eT
    have l2 := low f fS fT
    have l3 := low g gS gT
    rw [card_pair fg] at a1
    rw [card_singleton] at a2
    omega
  · have low : ∀ r ∈ S, r ∉ T → T.card ≤ fl T r := fun r rS rT => by
      obtain ⟨B, hB, cB⟩ := trv r rS rT
      have k1 := com_le hB {1} (by intro a ha; rw [mem_singleton.1 ha]; exact one_mem _) (by simpa using h1)
      have := fl_add T r
      rw [card_singleton] at k1; omega
    have a1 := fl_mono hTS e
    have a2 := fl_mono T1 f
    have a3 := fl_mono T2 g
    have l1 := low e eS eT
    have l2 := low f fS fT
    have l3 := low g gS gT
    omega

/-- A commuting set of rows that cannot be made larger, and not all rows, leaves many failing pairs. -/
theorem stop_row {S : Finset (Perm X)} (h : Sharp S) (hm : S.card = Fintype.card X) (h4 : 4 < S.card)
    (hn : ¬ ∀ u ∈ S, ∀ v ∈ S, Commute u v) {A : Finset (Perm X)} (hAS : A ⊆ S)
    (hA : ∀ u ∈ A, ∀ v ∈ A, Commute u v) (Q T : ℕ) (hQ : S.card < A.card + Q) (h2Q : 2 * Q ≤ S.card + 1)
    (h3 : ∀ q, 3 ≤ q → q < Q → T ≤ q * (S.card - q - big S.card) ∨
      ∀ M ⊆ S, M.card + q = S.card → (∀ u ∈ M, ∀ v ∈ M, Commute u v) →
        (∀ e ∈ S, e ∉ M → ∃ t ∈ M, ¬ Commute e t) → 2 * T ≤ np S)
    (h2 : S.card.Prime ∨ T ≤ 2 * (S.card - 2 - big S.card) + (if 4 ∣ S.card then 0 else 1)) :
    2 * T ≤ np S := by
  have hX : Nonempty X := Fintype.card_pos_iff.1 (by omega)
  obtain ⟨x0⟩ := hX
  obtain ⟨M, hAM, hM⟩ := (Set.toFinite {M : Finset (Perm X) | M ⊆ S ∧ ∀ c ∈ M, ∀ d ∈ M,
    Commute c d}).exists_le_maximal (show A ∈ {M : Finset (Perm X) | M ⊆ S ∧ ∀ c ∈ M, ∀ d ∈ M,
    Commute c d} from ⟨hAS, hA⟩)
  obtain ⟨hMS, hMc⟩ := hM.prop
  have c1 := card_le_card hAM
  have c2 := card_le_card hMS
  have hs := h.mono hMS
  have hT : Fintype.card X < 2 * M.card := by omega
  have out : ∀ e ∈ S, e ∉ M → ∃ t ∈ M, ¬ Commute e t := by
    intro e heS he
    by_contra hh
    push Not at hh
    refine he (hM.le_of_ge (y := insert e M) ⟨insert_subset heS hMS, ?_⟩ (subset_insert e M)
      (mem_insert_self e M))
    intro c hc d hd
    rcases mem_insert.1 hc with rfl | hc1 <;> rcases mem_insert.1 hd with rfl | hd1
    · exact Commute.refl _
    · exact hh d hd1
    · exact (hh c hc1).symm
    · exact hMc c hc1 d hd1
  have hU : (S \ M).card + M.card = S.card := card_sdiff_add_card_eq_card hMS
  have hun : M ∪ S \ M = S := union_sdiff_of_subset hMS
  have hk : ∀ e ∈ S \ M, M.card - big S.card ≤ fl M e := by
    intro e he
    obtain ⟨h1, h2⟩ := mem_sdiff.1 he
    obtain ⟨B, hB, dB, lB⟩ := stab hs hT hMc x0 (out e h1 h2)
    have b1 := le_big (by omega) dB lB
    have k1 := com_le hB ∅ (by simp) (by simp)
    have := fl_add M e
    rw [hm]; rw [card_empty] at k1; omega
  obtain h0 | h0 | h0 | h0 : (S \ M).card = 0 ∨ (S \ M).card = 1 ∨ (S \ M).card = 2 ∨
      3 ≤ (S \ M).card := by omega
  · rw [card_eq_zero, sdiff_eq_empty_iff_subset] at h0
    exact absurd (fun u hu v hv => hMc u (h0 hu) v (h0 hv)) hn
  · -- one row cannot be outside alone
    exfalso
    obtain ⟨e, hE⟩ := card_eq_one.1 h0
    have he := mem_sdiff.1 (hE ▸ mem_singleton_self e : e ∈ S \ M)
    have gc : (univ.filter fun g => g ∈ grp M).card = Fintype.card X := by
      rw [← grp_card hs hT hMc x0, Nat.card_eq_fintype_card, Fintype.card_subtype]
    have hsub : M ⊆ univ.filter fun g => g ∈ grp M := fun t ht =>
      mem_filter.2 ⟨mem_univ _, Subgroup.subset_closure ht⟩
    have c2 : ((univ.filter fun g => g ∈ grp M) \ M).card = 1 := by
      rw [card_sdiff_of_subset hsub, gc]; omega
    obtain ⟨a, hG⟩ := card_eq_one.1 c2
    have ha : a ∈ grp M ∧ a ∉ M := by
      have : a ∈ (univ.filter fun g => g ∈ grp M) \ M := by rw [hG]; simp
      simpa using this
    have : e = a := Perm.ext fun x => by
      obtain ⟨g, hg, hgx⟩ := grp_trans hs hT hMc x (e x)
      have n : g ∉ M := fun hgM => he.2 (by rw [← h g (hMS hgM) e he.1 x hgx]; exact hgM)
      have : g ∈ (univ.filter fun g => g ∈ grp M) \ M := by simp [hg, n]
      rw [hG, mem_singleton] at this
      rw [← this, hgx]
    obtain ⟨t, ht, hn⟩ := out e he.1 he.2
    exact hn (this ▸ grp_comm hMc ha.1 (Subgroup.subset_closure ht))
  · obtain ⟨e, f, hef, hE⟩ := card_eq_two.1 h0
    have he := mem_sdiff.1 (hE ▸ mem_insert_self e {f} : e ∈ S \ M)
    have hf := mem_sdiff.1 (hE ▸ mem_insert_of_mem (mem_singleton_self f) : f ∈ S \ M)
    have hS : insert e (insert f M) = S := by
      rw [← hun, hE]; ext; simp
    have key := two_out hef he.2 hf.2 (hS ▸ h) (by omega) (by omega) hMc (out e he.1 he.2)
      (out f hf.1 hf.2)
    rw [← hm] at key
    have h2 := h2.resolve_left key.1
    have n1 := np_erase S he.1
    have n2 := np_erase (S.erase e) (mem_erase.2 ⟨hef.symm, hf.1⟩)
    have f2 : fl M f ≤ fl (S.erase e) f := fl_mono (fun t ht => mem_erase.2
      ⟨fun hh => he.2 (by rw [← hh]; exact ht), hMS ht⟩) f
    have f1 : fl M e + (if Commute e f then 0 else 1) ≤ fl S e := by
      split_ifs with hc
      · exact fl_mono hMS e
      · unfold fl
        rw [← card_insert_of_notMem (a := f) (s := M.filter fun v => ¬ Commute e v) (by simp [hf.2])]
        refine card_le_card fun t ht => ?_
        rcases mem_insert.1 ht with rfl | ht
        · exact mem_filter.2 ⟨hf.1, hc⟩
        · exact mem_filter.2 ⟨hMS (mem_filter.1 ht).1, (mem_filter.1 ht).2⟩
    omega
  · have := np_out M _ (S \ M) disjoint_sdiff hk
    rw [hun] at this
    obtain this | this := h3 _ h0 (by omega)
    swap
    · exact this M hMS (by omega) hMc out
    have e : S.card - (S \ M).card = M.card := by omega
    rw [e] at this
    omega

/-- **The counting step.** -/
theorem latin_core {S : Finset (Perm X)} (h : Sharp S) (hm : S.card = Fintype.card X) (h4 : 4 < S.card)
    (hn : ¬ ∀ u ∈ S, ∀ v ∈ S, Commute u v) (Q T : ℕ) (h2Q : 2 * Q ≤ S.card + 1) (hp : T ≤ pl S.card Q)
    (h3 : ∀ q, 3 ≤ q → q < Q → T ≤ q * (S.card - q - big S.card) ∨
      ∀ M ⊆ S, M.card + q = S.card → (∀ u ∈ M, ∀ v ∈ M, Commute u v) →
        (∀ e ∈ S, e ∉ M → ∃ t ∈ M, ¬ Commute e t) → 2 * T ≤ np S)
    (h2 : S.card.Prime ∨ T ≤ 2 * (S.card - 2 - big S.card) + (if 4 ∣ S.card then 0 else 1)) :
    2 * T ≤ np S := by
  by_contra hlt
  have step : ∀ q ≤ Q, ∃ A ⊆ S, A.card + q = S.card ∧ np A + 2 * pl S.card q ≤ np S := by
    intro q
    induction q with
    | zero => exact fun _ => ⟨S, Subset.rfl, rfl, by simp [pl]⟩
    | succ q ih =>
      intro hq
      obtain ⟨A, hAS, h1, h2'⟩ := ih (by omega)
      have hA : ¬ ∀ c ∈ A, ∀ d ∈ A, Commute c d := fun hA =>
        hlt (stop_row h hm h4 hn hAS hA Q T (by omega) h2Q h3 h2)
      obtain ⟨c, hc, hd⟩ := busy_row (h.mono hAS) ((S.card - 2 * q + 5) / 6 - 1) (by omega) hA
      refine ⟨A.erase c, (erase_subset _ _).trans hAS, by
        rw [card_erase_of_mem hc]; have := card_pos.2 ⟨c, hc⟩; omega, ?_⟩
      have := np_erase A hc
      simp only [pl]
      omega
  obtain ⟨A, -, -, h'⟩ := step Q le_rfl
  omega

theorem pl_ge (m : ℕ) : ∀ q, 2 * q ≤ m → q * m ≤ 6 * pl m q + q * (q - 1)
  | 0, _ => by simp
  | q + 1, hq => by
    have := pl_ge m q (by omega)
    simp only [pl]
    have e : q * (q - 1) + 2 * q = (q + 1) * q := by
      cases q with
      | zero => rfl
      | succ q => simp; ring
    have : m ≤ 6 * ((m - 2 * q + 5) / 6) + 2 * q := by omega
    simp only [Nat.add_sub_cancel]
    nlinarith

theorem big_even {m : ℕ} (h : 2 ∣ m) : big m = m / 2 := by
  unfold big; rw [(Nat.minFac_eq_two_iff m).2 h]

/-- The value for orders that are not prime. -/
def least (m : ℕ) : ℕ := 2 * (m - 2 - big m) + (if 4 ∣ m then 0 else 1)

/-- **Lower bound, even order.** -/
theorem even_lower {S : Finset (Perm X)} (h : Sharp S) (hm : S.card = Fintype.card X) (h16 : S.card = 8 ∨ S.card = 12 ∨ 16 ≤ S.card)
    (he : 2 ∣ S.card) (hn : ¬ ∀ u ∈ S, ∀ v ∈ S, Commute u v) : 2 * least S.card ≤ np S := by
  have hb := big_even he
  have hT : least S.card = S.card - 4 + S.card % 4 / 2 := by
    unfold least; rw [hb]; split_ifs <;> omega
  by_cases hs : S.card < 22
  · obtain ⟨Q, h1, h2, h3⟩ := of_ok (small_even _ hs h16 he)
    refine latin_core h hm (by omega) hn Q _ h1 (hT ▸ h2) ?_ (Or.inr le_rfl)
    intro q a b; rw [hb, hT]; exact Or.inl (h3 q b a)
  · have := pl_ge S.card 9 (by omega)
    refine latin_core h hm (by omega) hn 9 _ (by omega) (by omega) ?_ (Or.inr le_rfl)
    intro q a b; left; rw [hb, hT]; interval_cases q <;> omega

/-- **Lower bound, odd order that is not prime.** -/
theorem odd_lower {S : Finset (Perm X)} (h : Sharp S) (hm : S.card = Fintype.card X) (h27 : S.card = 21 ∨ 27 ≤ S.card)
    (he : ¬ 2 ∣ S.card) (hp : ¬ S.card.Prime) (hn : ¬ ∀ u ∈ S, ∀ v ∈ S, Commute u v) :
    2 * least S.card ≤ np S := by
  set m := S.card
  have h4 : ¬ 4 ∣ m := fun h => he (dvd_trans (by norm_num) h)
  have e : big m * m.minFac = m := Nat.div_mul_cancel (Nat.minFac_dvd m)
  have pp : m.minFac.Prime := Nat.minFac_prime (by omega)
  have p2 : m.minFac ≠ 2 := fun h => he ((Nat.minFac_eq_two_iff m).1 h)
  have p3 : 3 ≤ m.minFac := by have := pp.two_le; omega
  have sq : m.minFac ^ 2 ≤ m := Nat.minFac_sq_le_self (by omega) hp
  have hT : least m = 2 * (m - 2 - big m) + 1 := by unfold least; rw [ite_eq_right h4]
  rw [hT]
  by_cases hs : m < 64
  · obtain ⟨Q, h1, h2, h3⟩ := of_ok (small_odd m hs m.minFac (by nlinarith) ⟨h27.imp_left fun h => ⟨h, by rw [h]; norm_num⟩, he, p3,
      Nat.minFac_dvd m⟩)
    exact latin_core h hm (by omega) hn Q _ h1 h2 (fun q a b => Or.inl (h3 q b a))
      (Or.inr (by rw [ite_eq_right h4]))
  · have b3 : 3 * big m ≤ m := by nlinarith
    have := pl_ge m 15 (by omega)
    refine latin_core h hm (by omega) hn 15 _ (by omega) ?_ ?_ (Or.inr (by rw [ite_eq_right h4]))
    · change 2 * (m - 2 - big m) + 1 ≤ pl m 15
      generalize big m = B at *; omega
    · intro q a b
      left
      change 2 * (m - 2 - big m) + 1 ≤ q * (m - q - big m)
      generalize big m = B at *
      interval_cases q <;> omega

end NearGroup

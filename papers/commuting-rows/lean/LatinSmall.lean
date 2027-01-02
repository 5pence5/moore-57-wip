import LatinLower
/-! # Small orders and prime orders

A row that is not the identity and fails with few others generates a group without fixed points, and the
rows that commute with one or two such rows all commute. -/
open Finset Equiv
set_option linter.unusedSectionVars false
namespace NearGroup

theorem two_primes : ∀ m ∈ [6, 9, 10, 14, 15, 25], ∀ l < 26, ∀ k < 26,
    l ∣ m ∧ 1 < k ∧ k ∣ l ∧ k < l → l = m := by decide +kernel

/-- The counting for the six small orders: `a`, `b` are the numbers of failures of the two rows. -/
theorem semi_arith {m β T N a : ℕ} (hs : (m = 6 ∧ β = 3 ∧ T = 3) ∨ (m = 9 ∧ β = 3 ∧ T = 9) ∨
    (m = 10 ∧ β = 5 ∧ T = 7) ∨ (m = 14 ∧ β = 7 ∧ T = 11) ∨ (m = 15 ∧ β = 5 ∧ T = 17) ∨
    (m = 25 ∧ β = 5 ∧ T = 37)) (hN : N + 2 ≤ 2 * T) (ha : (m - 1) * a ≤ N) :
    a + β < m ∧ 2 * a < m ∧ (∀ q, 3 ≤ q → q < a + 1 → T ≤ q * (m - q - β)) ∧
      ∀ b n, m - a - β ≤ n → n ≤ m - 1 → n * b + (m - 1 - n) * a ≤ N → 2 * (a + b) < m ∧
        (m = 9 ∧ a = 2 ∨ ∀ q, 3 ≤ q → q < a + b + 1 → T ≤ q * (m - q - β)) := by
  rcases hs with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ |
    ⟨rfl, rfl, rfl⟩
  all_goals
    norm_num at ha
    have a3 : a ≤ 3 := by omega
    refine ⟨by omega, by omega, fun q q3 qa => ?_, fun b n n1 n2 hb => ?_⟩
    · have : q = 3 := by omega
      subst this; omega
    · have b3 : b ≤ 3 := by
        by_contra hh
        have : n * 4 ≤ n * b := Nat.mul_le_mul_left _ (by omega)
        interval_cases a <;> omega
      refine ⟨by interval_cases a <;> interval_cases b <;> omega, ?_⟩
      by_cases h9 : a = 2
      · first
        | exact Or.inl ⟨rfl, h9⟩
        | refine Or.inr fun q q3 qQ => ?_
          have : q ≤ 6 := by omega
          interval_cases q <;> interval_cases a <;> interval_cases b <;> omega
      · refine Or.inr fun q q3 qQ => ?_
        have : q ≤ 6 := by omega
        interval_cases q <;> interval_cases a <;> interval_cases b <;> omega

open scoped Classical
variable {X : Type*} [Fintype X]

theorem free_dvd (K : Subgroup (Perm X)) (hK : ∀ g ∈ K, ∀ x, g x = x → g = 1) :
    Nat.card K ∣ Fintype.card X := by
  have st : ∀ x : X, MulAction.stabilizer K x = ⊥ := fun x => by
    rw [eq_bot_iff]
    intro g hg
    have : (g : Perm X) x = x := hg
    exact Subgroup.mem_bot.2 (Subtype.ext (hK g g.2 x this))
  have e := MulAction.selfEquivOrbitsQuotientProd st
  rw [← Nat.card_eq_fintype_card, Nat.card_congr e, Nat.card_prod]
  exact dvd_mul_left _ _

/-- The rows of `S` that commute with all of `C`. -/
noncomputable def cen (S C : Finset (Perm X)) : Finset (Perm X) := S.filter fun s => ∀ c ∈ C, Commute c s

section Full
variable {S C : Finset (Perm X)} (h : Sharp S) (hC : C ⊆ cen S C) (hl : Fintype.card X < 2 * (cen S C).card)
include h hC hl

theorem cl_com {g : Perm X} (hg : g ∈ Subgroup.closure (C : Set (Perm X))) :
    ∀ t ∈ cen S C, Commute g t := by
  have : Subgroup.closure (C : Set (Perm X)) ≤ Subgroup.centralizer (cen S C : Set (Perm X)) :=
    (Subgroup.closure_le _).2 fun c hc => Subgroup.mem_centralizer_iff.2 fun t ht =>
      ((mem_filter.1 ht).2 c hc).eq.symm
  intro t ht
  exact (Subgroup.mem_centralizer_iff.1 (this hg) t ht).symm

theorem cl_free : ∀ g ∈ Subgroup.closure (C : Set (Perm X)), ∀ x, g x = x → g = 1 := fun g hg x hx =>
  rigid (h.mono (filter_subset _ _)) hl (cl_com h hC hl hg) hx

theorem cl_full (hK : Nat.card (Subgroup.closure (C : Set (Perm X))) = Fintype.card X) :
    ∀ u ∈ cen S C, ∀ v ∈ cen S C, Commute u v := by
  set K := Subgroup.closure (C : Set (Perm X)) with hKd
  have fr := cl_free h hC hl
  have com := fun {g : Perm X} (hg : g ∈ K) => cl_com h hC hl hg
  have ab : ∀ g ∈ K, ∀ k ∈ K, Commute k g := fun g hg => by
    have : K ≤ Subgroup.centralizer {g} := (Subgroup.closure_le _).2 fun c hc =>
      Subgroup.mem_centralizer_iff.2 fun t ht => by
        rw [Set.mem_singleton_iff.1 ht]; exact (com hg c (hC hc)).eq
    exact fun k hk => (Subgroup.mem_centralizer_iff.1 (this hk) g rfl).symm
  intro u hu v hv
  suffices u ∈ K from com this v hv
  rcases isEmpty_or_nonempty X with hX | ⟨⟨x⟩⟩
  · rw [Subsingleton.elim u 1]; exact one_mem _
  have inj : Function.Injective fun g : K => (g : Perm X) x := fun g k e => by
    have e : (g : Perm X) x = (k : Perm X) x := e
    have := fr _ (mul_mem (inv_mem k.2) g.2) x (by simp [e])
    exact Subtype.ext (inv_mul_eq_one.1 this).symm
  have bij := (Nat.bijective_iff_injective_and_card _).2 ⟨inj, by rw [hK, Nat.card_eq_fintype_card]⟩
  obtain ⟨k, hk⟩ := bij.2 (u x)
  have hk : (k : Perm X) x = u x := hk
  let T : Finset (Perm X) := univ.filter fun g => g ∈ K
  have cT : T.card = Fintype.card X := by
    rw [← hK, Nat.card_eq_fintype_card, Fintype.card_subtype]
  have sT : Sharp T := fun g hg l hl y e => by
    have := fr _ (mul_mem (inv_mem (mem_filter.1 hl).2) (mem_filter.1 hg).2) y (by simp [e])
    exact (inv_mul_eq_one.1 this).symm
  have pos : 0 < Fintype.card X := Fintype.card_pos_iff.2 ⟨x⟩
  have := rigid sT (by omega) (w := (k : Perm X)⁻¹ * u) (fun t ht =>
    (ab t (mem_filter.1 ht).2 _ (inv_mem k.2)).mul_left (com (mem_filter.1 ht).2 u hu).symm)
    (x := x) (by simp [← hk])
  rw [← inv_mul_eq_one.1 this]
  exact k.2
end Full

theorem np_sum (S : Finset (Perm X)) : np S = ∑ r ∈ S, fl S r := by
  unfold np fl
  rw [card_filter, sum_product]
  exact sum_congr rfl fun r _ => by rw [card_filter]

/-- A row with the fewest failures among the rows that are not the identity. -/
theorem min_row {S : Finset (Perm X)} (h2 : 2 ≤ S.card) :
    ∃ c ∈ S, c ≠ 1 ∧ (∀ r ∈ S, r ≠ 1 → fl S c ≤ fl S r) ∧ (S.card - 1) * fl S c ≤ np S := by
  have ce := pred_card_le_card_erase (s := S) (a := (1 : Perm X))
  obtain ⟨c, hc, hm⟩ := (S.erase 1).exists_min_image (fl S) (card_pos.1 (by omega))
  obtain ⟨c1, cS⟩ := mem_erase.1 hc
  refine ⟨c, cS, c1, fun r hr h1 => hm r (mem_erase.2 ⟨h1, hr⟩), ?_⟩
  rw [np_sum]
  calc (S.card - 1) * fl S c ≤ (S.erase 1).card * fl S c := Nat.mul_le_mul_right _ ce
    _ = ∑ _r ∈ S.erase 1, fl S c := by rw [sum_const, smul_eq_mul]
    _ ≤ ∑ r ∈ S.erase 1, fl S r := sum_le_sum hm
    _ ≤ _ := sum_le_sum_of_subset (erase_subset _ _)

theorem cen_one (S : Finset (Perm X)) (c : Perm X) : (cen S {c}).card + fl S c = S.card := by
  have : cen S {c} = S.filter fun t => Commute c t := by unfold cen; simp
  rw [this]; exact fl_add S c

/-- **Lower bound, prime order.** -/
theorem prime_lower {S : Finset (Perm X)} (h : Sharp S) (hm : S.card = Fintype.card X) (h5 : 5 ≤ S.card)
    (hp : S.card.Prime) (hn : ¬ ∀ u ∈ S, ∀ v ∈ S, Commute u v) : 2 * (3 * S.card - 9) ≤ np S := by
  by_contra hlt
  obtain ⟨c, cS, c1, -, hs⟩ := min_row (S := S) (by omega)
  have cc := cen_one S c
  have n6 : S.card ≠ 6 := fun h => by rw [h] at hp; norm_num at hp
  have n8 : S.card ≠ 8 := fun h => by rw [h] at hp; norm_num at hp
  have n9 : S.card ≠ 9 := fun h => by rw [h] at hp; norm_num at hp
  have n10 : S.card ≠ 10 := fun h => by rw [h] at hp; norm_num at hp
  have a5 : fl S c ≤ 5 := by
    by_contra hh
    have : (S.card - 1) * 6 ≤ (S.card - 1) * fl S c := Nat.mul_le_mul_left _ (by omega)
    omega
  have a2 : 2 * fl S c < S.card ∧ (S.card = 5 → fl S c ≤ 2) := by
    generalize fl S c = a at *
    interval_cases a <;> omega
  have hC : ({c} : Finset (Perm X)) ⊆ cen S {c} := by
    intro t ht; rw [mem_singleton.1 ht]
    exact mem_filter.2 ⟨cS, by simp⟩
  have hl : Fintype.card X < 2 * (cen S {c}).card := by omega
  have dK := free_dvd _ (cl_free h hC hl)
  rw [← hm] at dK
  have K1 : Nat.card (Subgroup.closure (({c} : Finset (Perm X)) : Set (Perm X))) ≠ 1 := fun h1 => by
    have := Subgroup.card_eq_one.1 h1 ▸ Subgroup.subset_closure (by simp : c ∈ (({c} : Finset (Perm X)) : Set _))
    exact c1 (Subgroup.mem_bot.1 this)
  have hA := cl_full h hC hl (((Nat.dvd_prime hp).1 dK).resolve_left K1 |>.trans hm)
  have hb : big S.card = 1 := by unfold big; rw [hp.minFac_eq, Nat.div_self hp.pos]
  refine hlt (stop_row (A := cen S {c}) h hm (by omega) hn (filter_subset _ _) hA (fl S c + 1) _ (by omega) (by omega) ?_
    (Or.inl hp))
  intro q q3 qQ
  rcases (by omega : q = 3 ∨ 4 ≤ q) with rfl | h4
  · right
    intro M hMS hMc hMcom out
    have := three_out h hMS (by omega) hm (by omega) (hm ▸ hp) hMcom out
    rwa [← hm] at this
  · left; rw [hb]
    have : q = 4 ∨ q = 5 := by omega
    rcases this with rfl | rfl <;> omega

/-- **Two rows are enough** when the order is a product of two primes. -/
theorem two_step {S : Finset (Perm X)} (h : Sharp S) (hm : S.card = Fintype.card X) (h2 : 2 ≤ S.card)
    (hk : ∀ k l, 1 < k → k ∣ l → k < l → l ∣ S.card → l = S.card)
    (hR : ∀ a, (S.card - 1) * a ≤ np S → a + big S.card < S.card ∧ 2 * a < S.card ∧
      ∀ b n, S.card - a - big S.card ≤ n → n ≤ S.card - 1 →
      n * b + (S.card - 1 - n) * a ≤ np S → 2 * (a + b) < S.card) :
    ∃ A ⊆ S, (∀ u ∈ A, ∀ v ∈ A, Commute u v) ∧ ∃ a b, S.card ≤ A.card + a + b ∧
      (∀ r ∈ S, r ≠ 1 → a ≤ fl S r) ∧ (S.card - 1) * a ≤ np S ∧
      (b = 0 ∨ ∃ n, S.card - a - big S.card ≤ n ∧ n ≤ S.card - 1 ∧
        n * b + (S.card - 1 - n) * a ≤ np S) := by
  obtain ⟨c, cS, c1, hmin, hs⟩ := min_row h2
  obtain ⟨r1, r2, r3⟩ := hR _ hs
  have cc := cen_one S c
  have hC : ({c} : Finset (Perm X)) ⊆ cen S {c} := by
    intro t ht; rw [mem_singleton.1 ht]
    exact mem_filter.2 ⟨cS, by simp⟩
  have hl : Fintype.card X < 2 * (cen S {c}).card := by omega
  have dK := free_dvd _ (cl_free h hC hl)
  rw [← hm] at dK
  set K := Subgroup.closure (({c} : Finset (Perm X)) : Set (Perm X)) with hKd
  have cK : c ∈ K := Subgroup.subset_closure (by simp)
  have K1 : Nat.card K ≠ 1 := fun h1 => c1 (Subgroup.mem_bot.1 (Subgroup.card_eq_one.1 h1 ▸ cK))
  have Kle := Nat.le_of_dvd (by omega) dK
  have Kpos : 0 < Nat.card K := Nat.pos_of_dvd_of_pos dK (by omega)
  by_cases hfull : Nat.card K = S.card
  · exact ⟨cen S {c}, filter_subset _ _, cl_full h hC hl (hfull.trans hm), fl S c, 0, by omega, hmin, hs,
      Or.inl rfl⟩
  have Kb := le_big (by omega) dK (by omega)
  let N := (cen S {c}).filter fun t => t ∉ K
  have cN : S.card - fl S c - big S.card ≤ N.card := by
    have e := card_filter_add_card_filter_not (s := cen S {c}) (fun t => t ∈ K)
    have : ((cen S {c}).filter fun t => t ∈ K).card ≤ Nat.card K := by
      rw [← Nat.card_eq_finsetCard]
      exact Nat.card_le_card_of_injective (fun t => (⟨t.1, (mem_filter.1 t.2).2⟩ : K))
        fun a b e => Subtype.ext (congrArg (fun z : K => (z : Perm X)) e)
    have : N.card = ((cen S {c}).filter fun t => ¬ t ∈ K).card := rfl
    omega
  obtain ⟨d, dN, dmin⟩ := N.exists_min_image (fl S) (card_pos.1 (by omega))
  obtain ⟨dA, dK'⟩ := mem_filter.1 dN
  obtain ⟨dS, dc⟩ := mem_filter.1 dA
  have dc : Commute c d := dc c (by simp)
  have NS : N ⊆ S.erase 1 := fun t ht => mem_erase.2
    ⟨fun e => (mem_filter.1 ht).2 (e ▸ one_mem _), (mem_filter.1 (mem_filter.1 ht).1).1⟩
  have ce := pred_card_le_card_erase (s := S) (a := (1 : Perm X))
  have c0 : N.card ≤ S.card - 1 := by
    have := card_le_card NS
    by_cases h1 : (1 : Perm X) ∈ S
    · rwa [card_erase_of_mem h1] at this
    · have : N ⊆ S.erase c := fun t ht => mem_erase.2
        ⟨fun e => (mem_filter.1 ht).2 (e ▸ cK), (mem_erase.1 (NS ht)).2⟩
      have := card_le_card this
      rwa [card_erase_of_mem cS] at this
  have tot : N.card * fl S d + (S.card - 1 - N.card) * fl S c ≤ np S := by
    have e1 := card_sdiff_add_card_eq_card NS
    calc _ ≤ N.card * fl S d + ((S.erase 1) \ N).card * fl S c :=
          Nat.add_le_add_left (Nat.mul_le_mul_right _ (by omega)) _
      _ = ∑ _r ∈ N, fl S d + ∑ _r ∈ (S.erase 1) \ N, fl S c := by simp [sum_const]
      _ ≤ ∑ r ∈ N, fl S r + ∑ r ∈ (S.erase 1) \ N, fl S r := Nat.add_le_add (sum_le_sum dmin)
          (sum_le_sum fun r hr => by
            obtain ⟨a1, a2⟩ := mem_erase.1 (mem_sdiff.1 hr).1
            exact hmin r a2 a1)
      _ = ∑ r ∈ S.erase 1, fl S r := by rw [add_comm, sum_sdiff NS]
      _ ≤ _ := by rw [np_sum]; exact sum_le_sum_of_subset (erase_subset _ _)
  have big2 := r3 _ _ cN c0 tot
  have cA : S.card ≤ (cen S {c, d}).card + fl S c + fl S d := by
    have cov : S ⊆ cen S {c, d} ∪ ((S.filter fun v => ¬ Commute c v) ∪ (S.filter fun v => ¬ Commute d v)) := by
      intro v hv
      simp only [cen, mem_union, mem_filter, hv, true_and, mem_insert, mem_singleton, forall_eq_or_imp, forall_eq]
      tauto
    have a0 := card_le_card cov
    have a1 := card_union_le (cen S {c, d}) ((S.filter fun v => ¬ Commute c v) ∪ (S.filter fun v => ¬ Commute d v))
    have a2 := card_union_le (S.filter fun v => ¬ Commute c v) (S.filter fun v => ¬ Commute d v)
    unfold fl; omega
  have hC2 : ({c, d} : Finset (Perm X)) ⊆ cen S {c, d} := by
    intro t ht
    simp only [mem_insert, mem_singleton] at ht
    rcases ht with rfl | rfl
    · exact mem_filter.2 ⟨cS, by simp [dc.symm]⟩
    · exact mem_filter.2 ⟨dS, by simp [dc]⟩
  have hl2 : Fintype.card X < 2 * (cen S {c, d}).card := by omega
  have dL := free_dvd _ (cl_free h hC2 hl2)
  rw [← hm] at dL
  set L := Subgroup.closure (({c, d} : Finset (Perm X)) : Set (Perm X)) with hLd
  have KL : K ≤ L := Subgroup.closure_mono (by simp)
  have lt : Nat.card K < Nat.card L := by
    refine lt_of_le_of_ne (Subgroup.card_le_of_le KL) fun e => ?_
    have := Subgroup.eq_of_le_of_card_ge KL e.ge
    exact dK' (this ▸ Subgroup.subset_closure (by simp))
  have full := hk _ _ (by omega) (Subgroup.card_dvd_of_le KL) lt dL
  exact ⟨cen S {c, d}, filter_subset _ _, cl_full h hC2 hl2 (full.trans hm), fl S c, fl S d, cA, hmin, hs,
    Or.inr ⟨N.card, cN, c0, tot⟩⟩

theorem np_even (S : Finset (Perm X)) : 2 ∣ np S := by
  rw [← ZMod.natCast_eq_zero_iff]
  unfold np
  rw [card_eq_sum_ones, Nat.cast_sum]
  refine sum_involution (fun p _ => p.swap) (fun _ _ => by decide) (fun p hp _ e => ?_) (fun p hp => ?_)
    (fun p _ => Prod.swap_swap p)
  · have : p.2 = p.1 := congrArg Prod.fst e
    exact (mem_filter.1 hp).2 (this ▸ Commute.refl _)
  · obtain ⟨h1, h2⟩ := mem_filter.1 hp
    obtain ⟨h3, h4⟩ := mem_product.1 h1
    exact mem_filter.2 ⟨mem_product.2 ⟨h4, h3⟩, fun h => h2 h.symm⟩

/-- On nine points, two rows that do not commute fail with at least five others between them: otherwise
the group they generate has no fixed points, so its order divides nine and it is abelian. -/
theorem nine_pair {S : Finset (Perm X)} (h : Sharp S) (hm : S.card = Fintype.card X) (h9 : S.card = 9)
    {u v : Perm X} (hn : ¬ Commute u v) : 5 ≤ fl S u + fl S v := by
  by_contra hlt
  have cA : S.card ≤ (cen S {u, v}).card + fl S u + fl S v := by
    have cov : S ⊆ cen S {u, v} ∪ ((S.filter fun w => ¬ Commute u w) ∪ (S.filter fun w => ¬ Commute v w)) := by
      intro w hw
      simp only [cen, mem_union, mem_filter, hw, true_and, mem_insert, mem_singleton, forall_eq_or_imp, forall_eq]
      tauto
    have a0 := card_le_card cov
    have a1 := card_union_le (cen S {u, v}) ((S.filter fun w => ¬ Commute u w) ∪ (S.filter fun w => ¬ Commute v w))
    have a2 := card_union_le (S.filter fun w => ¬ Commute u w) (S.filter fun w => ¬ Commute v w)
    unfold fl; omega
  set K := Subgroup.closure (({u, v} : Finset (Perm X)) : Set (Perm X)) with hK
  have uK : u ∈ K := Subgroup.subset_closure (by simp)
  have vK : v ∈ K := Subgroup.subset_closure (by simp)
  have com : K ≤ Subgroup.centralizer (cen S {u, v} : Set (Perm X)) :=
    (Subgroup.closure_le _).2 fun c hc => Subgroup.mem_centralizer_iff.2 fun t ht =>
      ((mem_filter.1 ht).2 c hc).eq.symm
  have big : Fintype.card X < 2 * (cen S {u, v}).card := by omega
  have dK := free_dvd K fun g hg x hx => rigid (h.mono (filter_subset _ _)) big
    (fun t ht => (Subgroup.mem_centralizer_iff.1 (com hg) t ht).symm) hx
  rw [← hm, h9, show 9 = 3 ^ 2 by rfl] at dK
  obtain ⟨j, j2, hj⟩ := (Nat.dvd_prime_pow Nat.prime_three).1 dK
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  have ab : ∀ a b : K, a * b = b * a := by
    interval_cases j
    · have := (Nat.card_eq_one_iff_unique.1 (hj.trans (pow_zero 3))).1
      exact fun a b => Subsingleton.elim _ _
    · have := isCyclic_of_prime_card (hj.trans (pow_one 3))
      exact fun a b => (IsCyclic.commGroup (α := K)).mul_comm a b
    · exact (IsPGroup.commGroupOfCardEqPrimeSq hj).mul_comm
  exact hn (congrArg Subtype.val (ab ⟨u, uK⟩ ⟨v, vK⟩))

/-- **Lower bound, the six small orders that are a product of two primes.** -/
theorem semi_lower {S : Finset (Perm X)} (h : Sharp S) (hm : S.card = Fintype.card X)
    (hs : S.card = 6 ∨ S.card = 9 ∨ S.card = 10 ∨ S.card = 14 ∨ S.card = 15 ∨ S.card = 25)
    (hn : ¬ ∀ u ∈ S, ∀ v ∈ S, Commute u v) : 2 * least S.card ≤ np S := by
  by_contra hlt
  have ev := np_even S
  have hk : ∀ k l, 1 < k → k ∣ l → k < l → l ∣ S.card → l = S.card := by
    intro k l k1 kl kl' lS
    have le := Nat.le_of_dvd (by omega) lS
    exact two_primes _ (by simpa using hs) l (by omega) k (by omega) ⟨lS, k1, kl, kl'⟩
  have b6 : big 6 = 3 ∧ big 9 = 3 ∧ big 10 = 5 ∧ big 14 = 7 ∧ big 15 = 5 ∧ big 25 = 5 := by
    unfold big; norm_num
  have l6 : least 6 = 3 ∧ least 9 = 9 ∧ least 10 = 7 ∧ least 14 = 11 ∧ least 15 = 17 ∧ least 25 = 37 := by
    unfold least; norm_num [b6]
  obtain ⟨b1, b2, b3, b4, b5, b7⟩ := b6
  obtain ⟨l1, l2, l3, l4, l5, l7⟩ := l6
  have hs' : (S.card = 6 ∧ big S.card = 3 ∧ least S.card = 3) ∨ (S.card = 9 ∧ big S.card = 3 ∧ least S.card = 9) ∨
    (S.card = 10 ∧ big S.card = 5 ∧ least S.card = 7) ∨ (S.card = 14 ∧ big S.card = 7 ∧ least S.card = 11) ∨
    (S.card = 15 ∧ big S.card = 5 ∧ least S.card = 17) ∨ (S.card = 25 ∧ big S.card = 5 ∧ least S.card = 37) := by
    rcases hs with e | e | e | e | e | e <;> rw [e] <;> simp [*]
  have key := fun {a : ℕ} => semi_arith (a := a) hs' (show np S + 2 ≤ 2 * least S.card by omega)
  obtain ⟨A, hAS, hA, a, b, cA, hmin, ha, hb⟩ := two_step h hm (by omega) hk fun a ha =>
    ⟨(key ha).1, (key ha).2.1, fun b n n1 n2 hb => ((key ha).2.2.2 b n n1 n2 hb).1⟩
  -- the one tight case: nine points and every row failing with exactly two others
  by_cases h9 : S.card = 9 ∧ a = 2
  · obtain ⟨h9, rfl⟩ := h9
    push Not at hn
    obtain ⟨u, hu, v, hv, huv⟩ := hn
    have five := nine_pair h hm h9 huv
    have u1 : u ≠ 1 := fun e => huv (e ▸ Commute.one_left v)
    have v1 : v ≠ 1 := fun e => huv (e ▸ Commute.one_right u)
    have uv : u ≠ v := fun e => huv (e ▸ Commute.refl u)
    have ce := pred_card_le_card_erase (s := S) (a := (1 : Perm X))
    have sub : ({u, v} : Finset (Perm X)) ⊆ S.erase 1 := by
      intro t ht
      simp only [mem_insert, mem_singleton] at ht
      rcases ht with rfl | rfl
      · exact mem_erase.2 ⟨u1, hu⟩
      · exact mem_erase.2 ⟨v1, hv⟩
    have c2 := card_sdiff_add_card_eq_card sub
    rw [card_pair uv] at c2
    have s1 : ((S.erase 1) \ {u, v}).card * 2 ≤ ∑ r ∈ (S.erase 1) \ {u, v}, fl S r := by
      rw [← smul_eq_mul, ← sum_const]
      exact sum_le_sum fun r hr => by
        obtain ⟨a1, a2⟩ := mem_erase.1 (mem_sdiff.1 hr).1
        exact hmin r a2 a1
    have s2 := sum_sdiff (f := fl S) sub
    rw [sum_pair uv] at s2
    have s3 : ∑ r ∈ S.erase 1, fl S r ≤ np S := by
      rw [np_sum]; exact sum_le_sum_of_subset (erase_subset _ _)
    rw [h9, l2] at hlt
    omega
  have ab : 2 * (a + b) < S.card ∧ ∀ q, 3 ≤ q → q < a + b + 1 → least S.card ≤ q * (S.card - q - big S.card) := by
    obtain ⟨-, k1, k2, k3⟩ := key ha
    rcases hb with rfl | ⟨n, n1, n2, hb⟩
    · exact ⟨k1, k2⟩
    · obtain ⟨h1, h2⟩ := k3 b n n1 n2 hb
      exact ⟨h1, h2.resolve_left h9⟩
  have h4 : 4 < S.card := by clear hb; omega
  have q1 : S.card < A.card + (a + b + 1) := by clear hb; omega
  have q2 : 2 * (a + b + 1) ≤ S.card + 1 := by have := ab.1; clear hb; omega
  exact hlt (stop_row h hm h4 hn hAS hA (a + b + 1) _ q1 q2
    (fun q q3 qQ => Or.inl (ab.2 q q3 qQ)) (Or.inr le_rfl))
end NearGroup

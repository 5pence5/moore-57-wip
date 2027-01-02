import MetricDimension.Polarity

/-! Graphs without 4-cycles, of diameter at most three and with large degrees, that are resolved by
few vertices: random halves of polarity graphs. The random choice is written as a count of sets. -/

open Finset

set_option linter.unusedSectionVars false

namespace MetricDimension

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Sets whose members in `D` are determined by the rest: a share of at most `2^(-|D|)`. -/
lemma count_det (D : Finset V) (B : Finset (Finset V))
    (h : ∀ K ∈ B, ∀ K' ∈ B, K \ D = K' \ D → K = K') : B.card * 2 ^ D.card ≤ 2 ^ Fintype.card V := by
  have : B.card ≤ (univ \ D).powerset.card :=
    Finset.card_le_card_of_injOn (· \ D)
      (fun K _ => mem_coe.mpr (mem_powerset.mpr (sdiff_subset_sdiff (subset_univ _) le_rfl))) h
  rw [card_powerset] at this
  calc _ ≤ 2 ^ (univ \ D).card * 2 ^ D.card := Nat.mul_le_mul_right _ this
    _ = _ := by rw [← pow_add, Finset.card_sdiff_add_card_eq_card (subset_univ D), card_univ]

/-- Few sets meet `N` in at most `j` vertices. -/
lemma count_small (N : Finset V) (j : ℕ) :
    ((univ.filter fun K : Finset V => (K ∩ N).card ≤ j).card : ℚ) * 3 ^ N.card
      ≤ 3 ^ j * 2 ^ N.card * 2 ^ Fintype.card V := by
  let f : V → ℚ := fun v => if v ∈ N then 1 / 3 else 1
  have e1 : ∏ v, (1 + f v) = ∑ K : Finset V, ∏ v ∈ K, f v := by
    rw [Finset.prod_one_add, Finset.powerset_univ]
  have e2 : ∀ K : Finset V, ∏ v ∈ K, f v = (1 / 3) ^ (K ∩ N).card := fun K => by
    simp only [f]
    rw [Finset.prod_ite, Finset.prod_const, Finset.prod_const_one, mul_one, Finset.filter_mem_eq_inter]
  have e3 : ∏ v, (1 + f v) = (4 / 3) ^ N.card * 2 ^ (univ \ N).card := by
    rw [← Finset.prod_sdiff (subset_univ N), mul_comm]
    congr 1
    · rw [Finset.prod_congr rfl fun v hv => show 1 + f v = 4 / 3 by simp [f, hv]; norm_num]; simp [div_pow]
    · rw [Finset.prod_congr rfl fun v hv => show 1 + f v = 2 by
        simp [f, (mem_sdiff.mp hv).2]; norm_num]; simp
  have e4 : ((univ.filter fun K : Finset V => (K ∩ N).card ≤ j).card : ℚ) * (1 / 3) ^ j
      ≤ ∑ K : Finset V, ∏ v ∈ K, f v := by
    calc _ = ∑ K ∈ univ.filter fun K : Finset V => (K ∩ N).card ≤ j, (1 / 3 : ℚ) ^ j := by simp
      _ ≤ ∑ K ∈ univ.filter fun K : Finset V => (K ∩ N).card ≤ j, ∏ v ∈ K, f v :=
          Finset.sum_le_sum fun K hK => by
            rw [e2]
            exact pow_le_pow_of_le_one (by norm_num) (by norm_num) (mem_filter.mp hK).2
      _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (subset_univ _) fun K _ _ => by
            rw [e2]; positivity
  rw [← e1, e3] at e4
  have e5 : (2 : ℚ) ^ Fintype.card V = 2 ^ (univ \ N).card * 2 ^ N.card := by
    rw [← pow_add, Finset.card_sdiff_add_card_eq_card (subset_univ N), card_univ]
  rw [e5]
  have h3 : (0 : ℚ) < 3 ^ j := by positivity
  have hN : (0 : ℚ) < 3 ^ N.card := by positivity
  rw [div_pow, one_pow, mul_one_div, div_le_iff₀ h3, div_pow, show (4 : ℚ) = 2 * 2 by norm_num, mul_pow,
    div_mul_eq_mul_div, div_mul_eq_mul_div, le_div_iff₀ hN] at e4
  linarith

/-- Few sets contain none of the pairs `{u, w u}`, `u ∈ I`, if these pairs are disjoint. -/
lemma count_pairs (w : V → V) (I : Finset V) (inj : Set.InjOn w I) (out : ∀ u ∈ I, ∀ v ∈ I, w u ≠ v) :
    (univ.filter fun K : Finset V => ∀ u ∈ I, ¬ (u ∈ K ∧ w u ∈ K)).card * 4 ^ I.card
      ≤ 3 ^ I.card * 2 ^ Fintype.card V := by
  induction I using Finset.induction_on with
  | empty => simp
  | insert i I hi ih =>
    have ih := ih (inj.mono (by simp)) fun u hu v hv => out u (mem_insert_of_mem hu) v (mem_insert_of_mem hv)
    let S := univ.filter fun K : Finset V => ∀ u ∈ I, ¬ (u ∈ K ∧ w u ∈ K)
    have split := Finset.card_filter_add_card_filter_not (s := S) fun K : Finset V => i ∈ K ∧ w i ∈ K
    have e : (univ.filter fun K : Finset V => ∀ u ∈ insert i I, ¬ (u ∈ K ∧ w u ∈ K))
        = S.filter fun K => ¬ (i ∈ K ∧ w i ∈ K) := by
      ext K; simp only [S, mem_filter, mem_univ, true_and, mem_insert, forall_eq_or_imp]; tauto
    -- each set in `S` gives one that contains the pair, at most four to one
    have four : S.card ≤ 4 * (S.filter fun K => i ∈ K ∧ w i ∈ K).card := by
      refine Finset.card_le_mul_card_image_of_maps_to (f := fun K => insert i (insert (w i) K)) ?_ 4 ?_
      · intro K hK
        refine mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _, fun u hu h => ?_⟩, by simp, by simp⟩
        have a1 : u ≠ i := fun e => hi (e ▸ hu)
        have a2 : u ≠ w i := fun e => out i (mem_insert_self _ _) u (mem_insert_of_mem hu) e.symm
        have a3 : w u ≠ i := out u (mem_insert_of_mem hu) i (mem_insert_self _ _)
        have a4 : w u ≠ w i := fun e => a1 (inj (by simp [hu]) (by simp) e)
        simp only [mem_insert, a1, a2, a3, a4, false_or] at h
        exact (mem_filter.mp hK).2 u hu h
      · intro T _
        have : (S.filter fun K => insert i (insert (w i) K) = T).card
            ≤ (univ : Finset (Bool × Bool)).card := by
          refine Finset.card_le_card_of_injOn (fun K => (decide (i ∈ K), decide (w i ∈ K)))
            (fun _ _ => mem_coe.mpr (mem_univ _)) fun K hK K' hK' hh => ?_
          have h1 := (mem_filter.mp hK).2
          have h2 := (mem_filter.mp hK').2
          simp only [Prod.mk.injEq, decide_eq_decide] at hh
          ext v
          by_cases v1 : v = i
          · rw [v1]; exact hh.1
          by_cases v2 : v = w i
          · rw [v2]; exact hh.2
          have := congrArg (v ∈ ·) (h1.trans h2.symm)
          simpa [v1, v2] using this
        simpa using this
    rw [e, card_insert_of_notMem hi, pow_succ, pow_succ]
    change S.card * _ ≤ _ at ih
    nlinarith [Nat.mul_le_mul_right (4 ^ I.card) (show 4 * (S.filter fun K => ¬ (i ∈ K ∧ w i ∈ K)).card
      ≤ 3 * S.card by omega)]

section
variable {r : V → V → Prop} [DecidableRel r] {q : ℕ}

/-- The sets for which `x` and `y` may have equal distances to `A`. -/
lemma Polar.count_bad (h : Polar r q) {A : Finset V} (arc : ∀ u, (A.filter (r u)).card ≤ 2)
    {x y : V} (xy : x ≠ y) (z : V) (xz : r x z) (yz : r y z) (f g : V → V)
    (B : Finset (Finset V))
    (hB : ∀ K ∈ B, ∀ p ∈ A, p ≠ z → ¬ r z p → (r x (f p) ∧ r p (f p)) ∧ (r y (g p) ∧ r p (g p)) ∧
      (f p ∈ K ∪ A ↔ g p ∈ K ∪ A)) : ∃ d, A.card ≤ 2 * d + 7 ∧ B.card * 2 ^ d ≤ 2 ^ Fintype.card V := by
  rcases B.eq_empty_or_nonempty with rfl | ⟨K0, hK0⟩
  · exact ⟨A.card, by omega, by simp⟩
  let A' := A.filter fun p => p ≠ z ∧ ¬ r z p
  have mA : ∀ p ∈ A', p ∈ A ∧ p ≠ z ∧ ¬ r z p := fun p hp => mem_filter.mp hp
  have hf := fun p (hp : p ∈ A') => hB K0 hK0 p (mA p hp).1 (mA p hp).2.1 (mA p hp).2.2
  let D := A'.image f \ A
  refine ⟨D.card, ?_, count_det D B ?_⟩
  · have c1 : A.card ≤ A'.card + 3 := by
      have : A ⊆ A' ∪ insert z (A.filter (r z)) := fun p hp => by
        simp only [A', mem_union, mem_filter, mem_insert]; tauto
      have := (card_le_card this).trans (card_union_le _ _)
      have := Finset.card_insert_le z (A.filter (r z))
      have := arc z
      omega
    have c2 : A'.card ≤ 2 * (A'.image f).card :=
      Finset.card_le_mul_card_image _ 2 fun u _ => (card_le_card fun p hp => by
        obtain ⟨p1, p2⟩ := mem_filter.mp hp
        exact mem_filter.mpr ⟨(mA p p1).1, p2 ▸ h.symm _ _ (hf p p1).1.2⟩).trans (arc u)
    have c3 : (A'.image f).card ≤ D.card + 2 := by
      have : A'.image f ⊆ D ∪ A.filter (r x) := fun u hu => by
        by_cases uA : u ∈ A
        · obtain ⟨p, hp, rfl⟩ := mem_image.mp hu
          exact mem_union_right _ (mem_filter.mpr ⟨uA, (hf p hp).1.1⟩)
        · exact mem_union_left _ (mem_sdiff.mpr ⟨hu, uA⟩)
      have := (card_le_card this).trans (card_union_le _ _)
      have := arc x
      omega
    omega
  · intro K hK K' hK' e
    have off : ∀ v, v ∉ D → (v ∈ K ↔ v ∈ K') := fun v hv => by
      have := congrArg (v ∈ ·) e
      simpa [hv] using this
    ext v
    by_cases hv : v ∈ D
    · obtain ⟨hv1, hv2⟩ := mem_sdiff.mp hv
      obtain ⟨p, hp, rfl⟩ := mem_image.mp hv1
      obtain ⟨⟨a1, a2⟩, ⟨b1, b2⟩, c⟩ := hB K hK p (mA p hp).1 (mA p hp).2.1 (mA p hp).2.2
      obtain ⟨-, -, c'⟩ := hB K' hK' p (mA p hp).1 (mA p hp).2.1 (mA p hp).2.2
      have gD : g p ∉ D := fun hg => by
        obtain ⟨p', hp', e'⟩ := mem_image.mp (mem_sdiff.mp hg).1
        have := (hf p' hp').1.1
        rw [e'] at this
        have : g p = z := h.uniq xy this b1 xz yz
        exact (mA p hp).2.2 (h.symm _ _ (this ▸ b2))
      have := off _ gD
      simp only [mem_union, hv2, or_false] at c c'
      rw [c, c', this]
    · exact off v hv

end

lemma dist_two_iff {W : Type*} {H : SimpleGraph W} {x y : W} (xy : x ≠ y) (na : ¬ H.Adj x y) :
    H.dist x y = 2 ↔ ∃ z, H.Adj x z ∧ H.Adj y z := by
  constructor
  · intro e
    obtain ⟨p, hp⟩ := (SimpleGraph.Reachable.of_dist_ne_zero (by omega : H.dist x y ≠ 0)).exists_walk_length_eq_dist
    rw [e] at hp
    match p, hp with
    | .cons h1 (.cons h2 .nil), _ => exact ⟨_, h1, h2.symm⟩
  · rintro ⟨z, h1, h2⟩
    have le : H.dist x y ≤ 2 := H.dist_le (.cons h1 (.cons h2.symm .nil))
    have hr : H.Reachable x y := ⟨.cons h1 (.cons h2.symm .nil)⟩
    have n0 : H.dist x y ≠ 0 := fun e => xy (hr.dist_eq_zero_iff.mp e)
    have n1 : H.dist x y ≠ 1 := fun e => na (SimpleGraph.dist_eq_one_iff_adj.mp e)
    omega

/-- Arithmetic: the three kinds of bad sets do not fill everything. -/
lemma half_numbers {q : ℕ} (hq : 97 ≤ q) :
    256 * (q + 1) ^ 8 * 16 ^ q ≤ 27 ^ q ∧ 4 * (q + 1) ^ 4 * 3 ^ (q - 1) ≤ 4 ^ (q - 1) := by
  induction q, hq using Nat.le_induction with
  | base => constructor <;> norm_num
  | succ q hq ih =>
    obtain ⟨i1, i2⟩ := ih
    obtain ⟨s, rfl⟩ := Nat.exists_eq_add_of_le hq
    constructor
    · have : 16 * (97 + s + 1 + 1) ^ 8 ≤ 27 * (97 + s + 1) ^ 8 := by
        have a : 16 * (97 + s + 1 + 1) ≤ 17 * (97 + s + 1) := by omega
        have b := Nat.pow_le_pow_left a 8
        rw [mul_pow, mul_pow] at b
        have c : 16 * 17 ^ 8 ≤ 27 * 16 ^ 8 := by norm_num
        have : 16 ^ 8 * (16 * (97 + s + 1 + 1) ^ 8) ≤ 16 ^ 8 * (27 * (97 + s + 1) ^ 8) := by
          calc _ = 16 * (16 ^ 8 * (97 + s + 1 + 1) ^ 8) := by ring
            _ ≤ 16 * (17 ^ 8 * (97 + s + 1) ^ 8) := Nat.mul_le_mul_left _ b
            _ = (16 * 17 ^ 8) * (97 + s + 1) ^ 8 := by ring
            _ ≤ (27 * 16 ^ 8) * (97 + s + 1) ^ 8 := Nat.mul_le_mul_right _ c
            _ = _ := by ring
        exact Nat.le_of_mul_le_mul_left this (by norm_num)
      calc _ = 256 * (16 * (97 + s + 1 + 1) ^ 8) * 16 ^ (97 + s) := by ring
        _ ≤ 256 * (27 * (97 + s + 1) ^ 8) * 16 ^ (97 + s) := by gcongr
        _ = 27 * (256 * (97 + s + 1) ^ 8 * 16 ^ (97 + s)) := by ring
        _ ≤ 27 * 27 ^ (97 + s) := Nat.mul_le_mul_left _ i1
        _ = _ := by ring
    · have : 3 * (97 + s + 1 + 1) ^ 4 ≤ 4 * (97 + s + 1) ^ 4 := by
        have a : 16 * (97 + s + 1 + 1) ≤ 17 * (97 + s + 1) := by omega
        have b := Nat.pow_le_pow_left a 4
        rw [mul_pow, mul_pow] at b
        have : 16 ^ 4 * (3 * (97 + s + 1 + 1) ^ 4) ≤ 16 ^ 4 * (4 * (97 + s + 1) ^ 4) := by
          calc _ = 3 * (16 ^ 4 * (97 + s + 1 + 1) ^ 4) := by ring
            _ ≤ 3 * (17 ^ 4 * (97 + s + 1) ^ 4) := Nat.mul_le_mul_left _ b
            _ = (3 * 17 ^ 4) * (97 + s + 1) ^ 4 := by ring
            _ ≤ (4 * 16 ^ 4) * (97 + s + 1) ^ 4 := Nat.mul_le_mul_right _ (by norm_num)
            _ = _ := by ring
        exact Nat.le_of_mul_le_mul_left this (by norm_num)
      rw [show 97 + s - 1 = 96 + s by omega] at i2
      rw [show 97 + s + 1 - 1 = 96 + s + 1 by omega, pow_succ, pow_succ]
      calc _ = 4 * (3 * (97 + s + 1 + 1) ^ 4) * 3 ^ (96 + s) := by ring
        _ ≤ 4 * (4 * (97 + s + 1) ^ 4) * 3 ^ (96 + s) := by gcongr
        _ = 4 * (97 + s + 1) ^ 4 * 3 ^ (96 + s) * 4 := by ring
        _ ≤ _ := Nat.mul_le_mul_right _ i2

/-- **Theorem.** A polarity graph of a plane of order `q ≥ 97`, with a set `A` of vertices of which at
most two are on any line, has an induced subgraph that contains `A`, has all degrees at least `q / 4`,
diameter at most three, no 4-cycles, and in which the distances to `A` determine every vertex, if
`4 (q + 1) ^ 8 ≤ 2 ^ (|A| - 7)`. -/
theorem Polar.exists_half {r : V → V → Prop} [DecidableRel r] {q : ℕ} (h : Polar r q) (hq : 97 ≤ q)
    {A : Finset V} (arc : ∀ u, (A.filter (r u)).card ≤ 2) (hA : 4 * (q + 1) ^ 8 ≤ 2 ^ (A.card - 7)) :
    ∃ W : Finset V, A ⊆ W ∧
      let H : SimpleGraph {v // v ∈ W} := (relGraph r h.symm).comap Subtype.val
      (∀ x y z w, x ≠ y → H.Adj x z → H.Adj y z → H.Adj x w → H.Adj y w → z = w) ∧
      (∀ x, q ≤ 4 * (univ.filter fun y => H.Adj x y).card) ∧
      (∀ x y, H.Reachable x y ∧ H.dist x y ≤ 3) ∧
      Resolves H (univ.filter fun v : {v // v ∈ W} => v.val ∈ A) := by
  classical
  have meet : ∀ x y : V, ∃ z, x ≠ y → r x z ∧ r y z := fun x y => by
    by_cases e : x = y
    · exact ⟨x, fun k => (k e).elim⟩
    · obtain ⟨z, hz⟩ := h.ex e; exact ⟨z, fun _ => hz⟩
  choose mt hmt using meet
  let n := Fintype.card V
  have cV : n < (q + 1) ^ 2 := by simp only [n]; rw [h.card]; nlinarith
  obtain ⟨num1, num2⟩ := half_numbers hq
  -- sets for which `x` and `y` are not told apart
  let B1 : V × V → Finset (Finset V) := fun p => univ.filter fun K => p.1 ≠ p.2 ∧
    ∀ a ∈ A, a ≠ mt p.1 p.2 → ¬ r (mt p.1 p.2) a →
      (r p.1 (mt p.1 a) ∧ r a (mt p.1 a)) ∧ (r p.2 (mt p.2 a) ∧ r a (mt p.2 a)) ∧
      (mt p.1 a ∈ K ∪ A ↔ mt p.2 a ∈ K ∪ A)
  let j := (q - 1) / 4
  have hN : ∀ x, ∃ N ⊆ (univ.filter (r x)).erase x, N.card = q := fun x =>
    Finset.exists_subset_card_eq (by
      have := Finset.pred_card_le_card_erase (s := univ.filter (r x)) (a := x)
      rw [h.deg] at this; omega)
  choose N hN1 hN2 using hN
  let B2 : V → Finset (Finset V) := fun x => univ.filter fun K => (K ∩ N x).card ≤ j
  have hI : ∀ x y, ∃ I ⊆ ((univ.filter (r x)).erase x).erase (mt x y), I.card = q - 1 := fun x y =>
    Finset.exists_subset_card_eq (by
      have a := Finset.pred_card_le_card_erase (s := univ.filter (r x)) (a := x)
      have b := Finset.pred_card_le_card_erase (s := (univ.filter (r x)).erase x) (a := mt x y)
      rw [h.deg] at a; omega)
  choose I hI1 hI2 using hI
  let B3 : V × V → Finset (Finset V) := fun p => univ.filter fun K => p.1 ≠ p.2 ∧ ¬ r p.1 p.2 ∧
    ∀ u ∈ I p.1 p.2, ¬ (u ∈ K ∧ mt u p.2 ∈ K)
  have q1 : (0 : ℚ) < (q + 1) ^ 4 := by positivity
  have b1 : ∀ p, ((B1 p).card : ℚ) ≤ 2 ^ n / (2 * (q + 1) ^ 4) := fun p => by
    rw [le_div_iff₀ (by positivity)]
    by_cases e : p.1 = p.2
    · have : B1 p = ∅ := by simp [B1, e]
      rw [this]; simp
    obtain ⟨d, d1, d2⟩ := h.count_bad arc e (mt p.1 p.2) (hmt _ _ e).1 (hmt _ _ e).2
      (mt p.1) (mt p.2) (B1 p) fun K hK => (mem_filter.mp hK).2.2
    have : (2 * (q + 1) ^ 4) ^ 2 ≤ (2 ^ d) ^ 2 := by
      calc _ = 4 * (q + 1) ^ 8 := by ring
        _ ≤ 2 ^ (A.card - 7) := hA
        _ ≤ 2 ^ (d * 2) := Nat.pow_le_pow_right (by norm_num) (by omega)
        _ = _ := pow_mul _ _ _
    have := (Nat.pow_le_pow_iff_left (by norm_num)).mp this
    exact_mod_cast (Nat.mul_le_mul_left _ this).trans d2
  have b2 : ∀ x, 4 * n * (B2 x).card ≤ 2 ^ n := fun x => by
    have c := count_small (N x) j
    rw [hN2] at c
    have c : (B2 x).card * 3 ^ q ≤ 3 ^ j * 2 ^ q * 2 ^ n := by exact_mod_cast c
    refine (Nat.pow_le_pow_iff_left (show 4 ≠ 0 by norm_num)).mp ?_
    refine Nat.le_of_mul_le_mul_right (c := 81 ^ q) ?_ (by positivity)
    have e81 : (81 : ℕ) ^ q = (3 ^ q) ^ 4 := by rw [← pow_mul, mul_comm, pow_mul]; norm_num
    have e16 : (16 : ℕ) ^ q = (2 ^ q) ^ 4 := by rw [← pow_mul, mul_comm, pow_mul]; norm_num
    have e27 : (81 : ℕ) ^ q = 3 ^ q * 27 ^ q := by rw [← mul_pow]; norm_num
    have hj : (3 ^ j) ^ 4 ≤ 3 ^ q := by
      rw [← pow_mul]; exact Nat.pow_le_pow_right (by norm_num) (by omega)
    calc (4 * n * (B2 x).card) ^ 4 * 81 ^ q = 256 * n ^ 4 * ((B2 x).card * 3 ^ q) ^ 4 := by
          rw [e81]; ring
      _ ≤ 256 * ((q + 1) ^ 2) ^ 4 * (3 ^ j * 2 ^ q * 2 ^ n) ^ 4 := by gcongr
      _ = 256 * (q + 1) ^ 8 * 16 ^ q * (3 ^ j) ^ 4 * (2 ^ n) ^ 4 := by rw [e16]; ring
      _ ≤ 27 ^ q * 3 ^ q * (2 ^ n) ^ 4 := by gcongr
      _ = _ := by rw [e27]; ring
  have b3 : ∀ p, 4 * n ^ 2 * (B3 p).card ≤ 2 ^ n := fun p => by
    by_cases e : p.1 ≠ p.2 ∧ ¬ r p.1 p.2
    swap
    · have : B3 p = ∅ := Finset.filter_eq_empty_iff.mpr fun K _ hK => e ⟨hK.1, hK.2.1⟩
      rw [this]; simp
    obtain ⟨xy, nr⟩ := e
    have mI : ∀ u ∈ I p.1 p.2, u ≠ mt p.1 p.2 ∧ u ≠ p.1 ∧ r p.1 u := fun u hu => by
      simpa using hI1 _ _ hu
    have uy : ∀ u ∈ I p.1 p.2, u ≠ p.2 := fun u hu k => nr (k ▸ (mI u hu).2.2)
    have c := count_pairs (fun u => mt u p.2) (I p.1 p.2) (fun u hu v hv (k : mt u p.2 = mt v p.2) => by
        have a := hmt _ _ (uy u hu)
        have b := hmt _ _ (uy v hv)
        rw [← k] at b
        refine h.uniq (x := p.1) (y := mt u p.2) (fun e => nr ?_) (mI u hu).2.2 (h.symm _ _ a.1)
          (mI v hv).2.2 (h.symm _ _ b.1)
        exact h.symm _ _ (e ▸ a.2)) fun u hu v hv k => by
      have a := hmt _ _ (uy u hu)
      rw [k] at a
      exact (mI v hv).1 (h.uniq xy (mI v hv).2.2 a.2 (hmt _ _ xy).1 (hmt _ _ xy).2)
    rw [hI2] at c
    have le : (B3 p).card ≤ _ := Finset.card_le_card (fun K hK =>
      mem_filter.mpr ⟨mem_univ K, (mem_filter.mp hK).2.2.2⟩ :
        B3 p ⊆ univ.filter fun K => ∀ u ∈ I p.1 p.2, ¬ (u ∈ K ∧ mt u p.2 ∈ K))
    refine Nat.le_of_mul_le_mul_right (c := 4 ^ (q - 1)) ?_ (by positivity)
    calc _ = 4 * n ^ 2 * ((B3 p).card * 4 ^ (q - 1)) := by ring
      _ ≤ 4 * ((q + 1) ^ 2) ^ 2 * (3 ^ (q - 1) * 2 ^ n) := by
          exact Nat.mul_le_mul (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left cV.le 2))
            ((Nat.mul_le_mul_right _ le).trans c)
      _ = 4 * (q + 1) ^ 4 * 3 ^ (q - 1) * 2 ^ n := by ring
      _ ≤ 4 ^ (q - 1) * 2 ^ n := Nat.mul_le_mul_right _ num2
      _ = _ := mul_comm _ _
  -- some set is in none of the three families
  obtain ⟨K, hK⟩ : ∃ K : Finset V, K ∉ univ.biUnion B1 ∪ (univ.biUnion B2 ∪ univ.biUnion B3) := by
    by_contra hall
    push Not at hall
    have full : (2 : ℚ) ^ n ≤ ((univ.biUnion B1).card + ((univ.biUnion B2).card + (univ.biUnion B3).card) : ℚ) := by
      have a : (univ : Finset (Finset V)).card ≤ _ := Finset.card_le_card fun K _ => hall K
      have b := a.trans ((card_union_le _ _).trans (Nat.add_le_add_left (card_union_le _ _) _))
      rw [card_univ, Fintype.card_finset] at b
      exact_mod_cast b
    have n0 : (0 : ℚ) < n := by
      have : 0 < n := by simp only [n]; rw [h.card]; positivity
      exact_mod_cast this
    have s1 : ((univ.biUnion B1).card : ℚ) < 2 ^ n / 2 := by
      calc ((univ.biUnion B1).card : ℚ) ≤ ∑ p, ((B1 p).card : ℚ) := by exact_mod_cast card_biUnion_le
        _ ≤ ∑ _p : V × V, (2 ^ n / (2 * (q + 1) ^ 4) : ℚ) := Finset.sum_le_sum fun p _ => b1 p
        _ = (n * n : ℚ) * (2 ^ n / (2 * (q + 1) ^ 4)) := by simp [n]
        _ < ((q + 1) ^ 2 * (q + 1) ^ 2) * (2 ^ n / (2 * (q + 1) ^ 4)) := by
            have : (n : ℚ) < (q + 1) ^ 2 := by exact_mod_cast cV
            have p0 : (0 : ℚ) < 2 ^ n / (2 * (q + 1) ^ 4) := by positivity
            exact mul_lt_mul_of_pos_right (by nlinarith) p0
        _ = _ := by field_simp
    have s2 : ((univ.biUnion B2).card : ℚ) ≤ 2 ^ n / 4 := by
      calc ((univ.biUnion B2).card : ℚ) ≤ ∑ p, ((B2 p).card : ℚ) := by exact_mod_cast card_biUnion_le
        _ ≤ ∑ _p : V, (2 ^ n / (4 * n) : ℚ) := Finset.sum_le_sum fun p _ => by
            rw [le_div_iff₀ (by positivity), mul_comm]; exact_mod_cast b2 p
        _ = n * (2 ^ n / (4 * n) : ℚ) := by simp [n]
        _ = _ := by field_simp
    have s3 : ((univ.biUnion B3).card : ℚ) ≤ 2 ^ n / 4 := by
      calc ((univ.biUnion B3).card : ℚ) ≤ ∑ p, ((B3 p).card : ℚ) := by exact_mod_cast card_biUnion_le
        _ ≤ ∑ _p : V × V, (2 ^ n / (4 * n ^ 2) : ℚ) := Finset.sum_le_sum fun p _ => by
            rw [le_div_iff₀ (by positivity), mul_comm]; exact_mod_cast b3 p
        _ = (n * n : ℚ) * (2 ^ n / (4 * n ^ 2) : ℚ) := by simp [n]
        _ = _ := by field_simp
    linarith
  simp only [mem_union, mem_biUnion, mem_univ, true_and, not_or, not_exists] at hK
  obtain ⟨k1, k2, k3⟩ := hK
  let W := K ∪ A
  refine ⟨W, subset_union_right, ?_⟩
  intro H
  have adj : ∀ x y : {v // v ∈ W}, H.Adj x y ↔ x.1 ≠ y.1 ∧ r x.1 y.1 := fun x y => Iff.rfl
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro x y z w xy a b c d
    exact Subtype.ext (h.uniq (fun e => xy (Subtype.ext e)) a.2 b.2 c.2 d.2)
  · intro x
    have a : j < (K ∩ N x.1).card := by
      have := k2 x.1
      simpa [B2] using this
    have b : (K ∩ N x.1).card ≤ (univ.filter fun y => H.Adj x y).card := by
      rw [← Finset.card_map (Function.Embedding.subtype (· ∈ W)) (s := univ.filter fun y => H.Adj x y)]
      refine Finset.card_le_card fun v hv => ?_
      obtain ⟨v1, v2⟩ := mem_inter.mp hv
      obtain ⟨v3, v4⟩ := mem_erase.mp (hN1 _ v2)
      exact mem_map.mpr ⟨⟨v, mem_union_left _ v1⟩, mem_filter.mpr ⟨mem_univ _,
        (adj _ _).mpr ⟨v3.symm, (mem_filter.mp v4).2⟩⟩, rfl⟩
    omega
  · intro x y
    by_cases xy : x = y
    · subst xy; exact ⟨.rfl, by simp⟩
    have xy' : x.1 ≠ y.1 := fun e => xy (Subtype.ext e)
    by_cases a : r x.1 y.1
    · have ha : H.Adj x y := ⟨xy', a⟩
      exact ⟨ha.reachable, by rw [SimpleGraph.dist_eq_one_iff_adj.mpr ha]; omega⟩
    have := k3 (x.1, y.1)
    simp only [B3, mem_filter, mem_univ, true_and, not_and, not_forall, not_not] at this
    obtain ⟨u, hu, u1, u2⟩ := this xy' a
    have mu : u ≠ mt x.1 y.1 ∧ u ≠ x.1 ∧ r x.1 u := by simpa using hI1 _ _ hu
    have uy : u ≠ y.1 := fun k => a (k ▸ mu.2.2)
    have hw := hmt _ _ uy
    let u' : {v // v ∈ W} := ⟨u, mem_union_left _ u1⟩
    let w' : {v // v ∈ W} := ⟨mt u y.1, mem_union_left _ u2⟩
    have nu : ¬ r y.1 u := fun k => mu.1 (h.uniq xy' mu.2.2 k (hmt _ _ xy').1 (hmt _ _ xy').2)
    have e1 : H.Adj x u' := ⟨mu.2.1.symm, mu.2.2⟩
    have e2 : H.Adj u' w' := ⟨fun k => nu (by have := hw.2; rwa [← show u = mt u y.1 from k] at this), hw.1⟩
    have e3 : H.Adj w' y := ⟨fun k => nu (h.symm _ _ (by
      have := hw.1; rwa [show mt u y.1 = y.1 from k] at this)), h.symm _ _ hw.2⟩
    let p : H.Walk x y := .cons e1 (.cons e2 (.cons e3 .nil))
    exact ⟨⟨p⟩, H.dist_le p⟩
  · intro x y hxy
    by_contra ne
    have ne' : x.1 ≠ y.1 := fun e => ne (Subtype.ext e)
    have conn : ∀ x y, H.Reachable x y := fun x y => by
      by_cases xy : x = y
      · subst xy; exact .rfl
      have xy' : x.1 ≠ y.1 := fun e => xy (Subtype.ext e)
      by_cases a : r x.1 y.1
      · exact SimpleGraph.Adj.reachable (G := H) ⟨xy', a⟩
      have := k3 (x.1, y.1)
      simp only [B3, mem_filter, mem_univ, true_and, not_and, not_forall, not_not] at this
      obtain ⟨u, hu, u1, u2⟩ := this xy' a
      have mu : u ≠ mt x.1 y.1 ∧ u ≠ x.1 ∧ r x.1 u := by simpa using hI1 _ _ hu
      have uy : u ≠ y.1 := fun k => a (k ▸ mu.2.2)
      have hw := hmt _ _ uy
      have nu : ¬ r y.1 u := fun k => mu.1 (h.uniq xy' mu.2.2 k (hmt _ _ xy').1 (hmt _ _ xy').2)
      have e1 : H.Adj x ⟨u, mem_union_left _ u1⟩ := ⟨mu.2.1.symm, mu.2.2⟩
      have e2 : H.Adj ⟨u, mem_union_left _ u1⟩ ⟨mt u y.1, mem_union_left _ u2⟩ :=
        ⟨fun k => nu (by have := hw.2; rwa [← show u = mt u y.1 from k] at this), hw.1⟩
      have e3 : H.Adj ⟨mt u y.1, mem_union_left _ u2⟩ y := ⟨fun k => nu (h.symm _ _ (by
        have := hw.1; rwa [show mt u y.1 = y.1 from k] at this)), h.symm _ _ hw.2⟩
      exact e1.reachable.trans (e2.reachable.trans e3.reachable)
    have pt : ∀ a (ha : a ∈ A), ∃ a' : {v // v ∈ W}, a'.1 = a ∧ H.dist x a' = H.dist y a' := fun a ha =>
      ⟨⟨a, mem_union_right _ ha⟩, rfl, hxy _ (by simp [ha])⟩
    have nA : ∀ u v : {v // v ∈ W}, u ≠ v → (∀ a (ha : a ∈ A), ∃ a' : {v // v ∈ W}, a'.1 = a ∧
        H.dist u a' = H.dist v a') → u.1 ∉ A := fun u v uv hh hu => by
      obtain ⟨a', a1, a2⟩ := hh _ hu
      have : a' = u := Subtype.ext a1
      subst this
      rw [SimpleGraph.dist_self] at a2
      exact uv ((conn _ _).dist_eq_zero_iff.mp a2.symm).symm
    have xA := nA x y ne pt
    have yA := nA y x (Ne.symm ne) fun a ha => by
      obtain ⟨a', a1, a2⟩ := pt a ha; exact ⟨a', a1, a2.symm⟩
    have foot : ∀ (u : {v // v ∈ W}) (a : {v // v ∈ W}), u.1 ≠ a.1 → ¬ r u.1 a.1 →
        (H.dist u a = 2 ↔ mt u.1 a.1 ∈ W) := fun u a ua nr => by
      rw [dist_two_iff (fun e => ua (congrArg _ e)) fun e : H.Adj u a => nr e.2]
      have hm := hmt _ _ ua
      constructor
      · rintro ⟨z, z1, z2⟩
        rw [h.uniq ua hm.1 hm.2 z1.2 z2.2]; exact z.2
      · intro hz
        refine ⟨⟨_, hz⟩, ⟨fun e => nr (h.symm _ _ ?_), hm.1⟩, ⟨fun e => nr ?_, hm.2⟩⟩
        · have := hm.2; rwa [← show u.1 = mt u.1 a.1 from e] at this
        · have := hm.1; rwa [← show a.1 = mt u.1 a.1 from e] at this
    refine k1 (x.1, y.1) (mem_filter.mpr ⟨mem_univ _, ne', fun a ha az nz => ?_⟩)
    obtain ⟨a', rfl, da⟩ := pt a ha
    have xa : x.1 ≠ a'.1 := fun e => xA (e ▸ ha)
    have ya : y.1 ≠ a'.1 := fun e => yA (e ▸ ha)
    have iff1 : r x.1 a'.1 ↔ r y.1 a'.1 := by
      have a1 : H.Adj x a' ↔ H.Adj y a' := by
        rw [← SimpleGraph.dist_eq_one_iff_adj, ← SimpleGraph.dist_eq_one_iff_adj, da]
      exact ⟨fun k => (a1.mp ⟨xa, k⟩).2, fun k => (a1.mpr ⟨ya, k⟩).2⟩
    have nx : ¬ r x.1 a'.1 := fun k =>
      az (h.uniq ne' k (iff1.mp k) (hmt _ _ ne').1 (hmt _ _ ne').2)
    exact ⟨hmt _ _ xa, hmt _ _ ya, by rw [← foot x a' xa nx, ← foot y a' ya (fun k => nx (iff1.mpr k)), da]⟩

end MetricDimension

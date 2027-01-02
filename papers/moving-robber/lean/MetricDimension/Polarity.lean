import MetricDimension.Polar

/-! The metric dimension of polarity graphs of projective planes. -/

open Finset

set_option linter.unusedSectionVars false

namespace MetricDimension

variable {V : Type*} [Fintype V] [DecidableEq V]

section
variable {r : V → V → Prop} [DecidableRel r] {q : ℕ}

namespace Polar

/-- **Baer.** A polarity has an absolute point. -/
theorem absolute (h : Polar r q) (hq : 2 ≤ q) : ∃ a, r a a := by
  by_contra hno
  push Not at hno
  obtain ⟨p, hp, hpq⟩ := Nat.exists_prime_and_dvd (show q ≠ 1 by omega)
  have : Fact p.Prime := ⟨hp⟩
  have q0 : (q : ZMod p) = 0 := (ZMod.natCast_eq_zero_iff _ _).mpr hpq
  let A : Matrix V V (ZMod p) := fun x y => if r x y then 1 else 0
  let J : Matrix V V (ZMod p) := fun _ _ => 1
  have hA2 : A * A = J := by
    ext x y
    have e : (A * A) x y = ((univ.filter fun z => r x z ∧ r y z).card : ZMod p) := by
      rw [Matrix.mul_apply, Finset.card_filter, Nat.cast_sum]
      refine Finset.sum_congr rfl fun z _ => ?_
      have : r z y ↔ r y z := ⟨h.symm _ _, h.symm _ _⟩
      by_cases a : r x z <;> by_cases b : r y z <;> simp [A, a, b, this]
    rw [e]
    by_cases hxy : x = y
    · subst hxy
      simp only [and_self, h.deg]; simp [J, q0]
    · rw [h.meet x y hxy]; simp [J]
  have hJA : J * A = J := by
    ext x y
    have e : (J * A) x y = ((univ.filter fun v => r v y).card : ZMod p) := by
      rw [Matrix.mul_apply, Finset.card_filter, Nat.cast_sum]
      refine Finset.sum_congr rfl fun v _ => ?_
      by_cases k : r v y <;> simp [J, A, k]
    rw [e, h.deg']; simp [J, q0]
  have hpow : ∀ n, A ^ (n + 2) = J := by
    intro n
    induction n with
    | zero => rw [zero_add, pow_two, hA2]
    | succ n ih => rw [show n + 1 + 2 = (n + 2) + 1 by ring, pow_succ, ih, hJA]
  have t1 := ZMod.trace_pow_card A
  obtain ⟨m, rfl⟩ : ∃ m, p = m + 2 := ⟨p - 2, by have := hp.two_le; omega⟩
  rw [hpow] at t1
  have t2 : A.trace = 0 := by
    rw [Matrix.trace]; exact Finset.sum_eq_zero fun x _ => by
      change (if r x x then (1 : ZMod (m + 2)) else 0) = 0
      simp [hno]
  have t3 : J.trace = 1 := by
    have : J.trace = ∑ _x : V, (1 : ZMod (m + 2)) := rfl
    rw [this, Finset.sum_const, Finset.card_univ, h.card]; simp [q0]
  rw [t2, t3, zero_pow (by omega)] at t1
  exact one_ne_zero t1

/-- The two lines of an absolute point `a` and another point `b` on its line, without `a` and `b`. -/
def pairSet (r : V → V → Prop) [DecidableRel r] (a b : V) : Finset V :=
  ((univ.filter (r a) ∪ univ.filter (r b)).erase a).erase b

variable (h : Polar r q)
include h

lemma b_not {a b : V} (ha : r a a) (hab : r a b) (hne : b ≠ a) : ¬ r b b := fun hb =>
  hne (h.uniq (Ne.symm hne) hab hb ha (h.symm _ _ hab))

lemma card_pairSet {a b : V} (ha : r a a) (hab : r a b) (hne : b ≠ a) :
    (pairSet r a b).card = 2 * q - 1 := by
  have e := Finset.card_union_add_card_inter (univ.filter (r a)) (univ.filter (r b))
  have e2 : (univ.filter (r a) ∩ univ.filter (r b)).card = 1 := by
    rw [← h.meet a b (Ne.symm hne), Finset.filter_and]
  rw [h.deg, h.deg, e2] at e
  rw [pairSet, Finset.card_erase_of_mem, Finset.card_erase_of_mem]
  · omega
  · simp [ha]
  · simp [hne, hab]

lemma sep_pairSet (hq : 2 ≤ q) {a b : V} (ha : r a a) (hab : r a b) (hne : b ≠ a) :
    Sep r (pairSet r a b) := by
  have hba := h.symm _ _ hab
  have hbb := h.b_not ha hab hne
  have mem : ∀ v, v ∈ pairSet r a b ↔ v ≠ b ∧ v ≠ a ∧ (r a v ∨ r b v) := fun v => by simp [pairSet]
  have both : ∀ v, r a v → r b v → v = a := fun v h1 h2 => h.uniq (Ne.symm hne) h1 h2 ha hba
  have cell : ∀ v, v ≠ a → v ≠ b → v ∉ pairSet r a b → ∃ i m, r a i ∧ r b m ∧ r v i ∧ r v m ∧
      i ∈ pairSet r a b ∧ m ∈ pairSet r a b ∧ i ≠ m := by
    intro v va vb hv
    have n1 : ¬ r a v := fun e => hv ((mem v).mpr ⟨vb, va, .inl e⟩)
    have n2 : ¬ r b v := fun e => hv ((mem v).mpr ⟨vb, va, .inr e⟩)
    obtain ⟨i, i1, i2⟩ := h.ex (Ne.symm va)
    obtain ⟨m, m1, m2⟩ := h.ex (Ne.symm vb)
    have ia : i ≠ a := fun e => n1 (h.symm _ _ (e ▸ i2))
    have ib : i ≠ b := fun e => n2 (h.symm _ _ (e ▸ i2))
    have ma : m ≠ a := fun e => n1 (h.symm _ _ (e ▸ m2))
    have mb : m ≠ b := fun e => hbb (e ▸ m1)
    exact ⟨i, m, i1, m1, i2, m2, (mem i).mpr ⟨ib, ia, .inl i1⟩, (mem m).mpr ⟨mb, ma, .inr m1⟩,
      fun e => ia (both i i1 (e ▸ m1))⟩
  have tr : ∀ u v, pcode r (pairSet r a b) u = pcode r (pairSet r a b) v → ∀ s ∈ pairSet r a b,
      r u s → r v s := fun u v he s hs k => by
    have : s ∈ pcode r (pairSet r a b) v := he ▸ mem_filter.mpr ⟨hs, k⟩
    exact (mem_filter.mp this).2
  have aux : ∀ v, v ≠ a → v ≠ b → v ∉ pairSet r a b →
      pcode r (pairSet r a b) v ≠ pcode r (pairSet r a b) a ∧
      pcode r (pairSet r a b) v ≠ pcode r (pairSet r a b) b := by
    intro v va vb hv
    obtain ⟨i, m, i1, m1, i2, m2, i3, m3, _⟩ := cell v va vb hv
    exact ⟨fun e => ((mem m).mp m3).2.1 (both m (tr v a e m m3 m2) m1),
      fun e => ((mem i).mp i3).2.1 (both i i1 (tr v b e i i3 i2))⟩
  have ab : pcode r (pairSet r a b) a ≠ pcode r (pairSet r a b) b := fun e => by
    obtain ⟨i, hi, hi2⟩ := Finset.exists_mem_notMem_of_card_lt_card
      (by rw [h.deg]; exact lt_of_le_of_lt Finset.card_le_two (by omega) :
        ({a, b} : Finset V).card < (univ.filter (r a)).card)
    simp only [mem_filter, mem_univ, true_and, mem_insert, mem_singleton, not_or] at hi hi2
    exact hi2.1 (both i hi (tr a b e i ((mem i).mpr ⟨hi2.2, hi2.1, .inl hi⟩) hi))
  intro u hu v hv he
  by_cases ua : u = a
  · by_cases va : v = a
    · rw [ua, va]
    by_cases vb : v = b
    · subst ua vb; exact (ab he).elim
    · subst ua; exact ((aux v va vb hv).1 he.symm).elim
  by_cases ub : u = b
  · by_cases vb : v = b
    · rw [ub, vb]
    by_cases va : v = a
    · subst ub va; exact (ab he.symm).elim
    · subst ub; exact ((aux v va vb hv).2 he.symm).elim
  by_cases va : v = a
  · subst va; exact ((aux u ua ub hu).1 he).elim
  by_cases vb : v = b
  · subst vb; exact ((aux u ua ub hu).2 he).elim
  obtain ⟨i, m, i1, m1, i2, m2, i3, m3, him⟩ := cell u ua ub hu
  exact h.uniq him (h.symm _ _ i2) (h.symm _ _ m2) (h.symm _ _ (tr u v he i i3 i2))
    (h.symm _ _ (tr u v he m m3 m2))

/-- One more point of the second line can be left out. -/
lemma sep_erase (hq : 3 ≤ q) {a b j : V} (ha : r a a) (hab : r a b) (hne : b ≠ a) (hbj : r b j)
    (hja : j ≠ a) : Sep r ((pairSet r a b).erase j) := by
  have hba := h.symm _ _ hab
  have hbb := h.b_not ha hab hne
  have hjb : j ≠ b := fun e => hbb (e ▸ hbj)
  set T := (pairSet r a b).erase j with hT
  have mem : ∀ v, v ∈ T ↔ v ≠ j ∧ v ≠ b ∧ v ≠ a ∧ (r a v ∨ r b v) := fun v => by simp [hT, pairSet]
  have both : ∀ v, r a v → r b v → v = a := fun v h1 h2 => h.uniq (Ne.symm hne) h1 h2 ha hba
  have tr : ∀ u v, pcode r T u = pcode r T v → ∀ s ∈ T, r u s → r v s := fun u v he s hs k => by
    have : s ∈ pcode r T v := he ▸ mem_filter.mpr ⟨hs, k⟩
    exact (mem_filter.mp this).2
  -- a line other than that of `a`, `b` contains at most one point of each of the two lines
  have two : ∀ c : V, ∀ d e : V, (c = a ∧ d = b ∨ c = b ∧ d = a) → e = a ∨ e = j →
      ∃ s ∈ T, ∃ t ∈ T, s ≠ t ∧ r c s ∧ r c t := by
    intro c d e hcd _
    have cbig : 1 < ((univ.filter (r c)) ∩ T).card := by
      have hsub : univ.filter (r c) ⊆ ((univ.filter (r c)) ∩ T) ∪ (if c = a then {a, b} else {a, j}) := by
        intro v hv
        simp only [mem_filter, mem_univ, true_and] at hv
        simp only [mem_union, mem_inter, mem_filter, mem_univ, true_and, mem]
        rcases hcd with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · simp only [ite_true, mem_insert, mem_singleton]
          by_cases k1 : v = c
          · exact .inr (.inl k1)
          by_cases k2 : v = d
          · exact .inr (.inr k2)
          · exact .inl ⟨hv, fun e => k1 (both v hv (e ▸ hbj)), k2, k1, .inl hv⟩
        · simp only [hne, ite_false, mem_insert, mem_singleton]
          by_cases k1 : v = d
          · exact .inr (.inl k1)
          by_cases k2 : v = j
          · exact .inr (.inr k2)
          · exact .inl ⟨hv, k2, fun e => hbb (e ▸ hv), k1, .inr hv⟩
      have c1 := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
      have c2 : (if c = a then ({a, b} : Finset V) else {a, j}).card ≤ 2 := by
        split_ifs <;> exact Finset.card_le_two
      rw [h.deg] at c1
      omega
    obtain ⟨s, hs, t, ht, hst⟩ := Finset.one_lt_card.mp cbig
    simp only [mem_inter, mem_filter, mem_univ, true_and] at hs ht
    exact ⟨s, hs.2, t, ht.2, hst, hs.1, ht.1⟩
  have spec : ∀ c : V, (c = a ∨ c = b) → ∀ v, pcode r T c = pcode r T v → c = v := by
    intro c hc v he
    obtain ⟨s, hs, t, ht, hst, cs, ct⟩ := two c (if c = a then b else a) a
      (by rcases hc with rfl | rfl <;> simp [hne]) (.inl rfl)
    exact h.uniq hst (h.symm _ _ cs) (h.symm _ _ ct) (h.symm _ _ (tr c v he s hs cs))
      (h.symm _ _ (tr c v he t ht ct))
  intro u hu v hv he
  by_cases uab : u = a ∨ u = b
  · exact spec u uab v he
  by_cases vab : v = a ∨ v = b
  · exact (spec v vab u he.symm).symm
  rw [not_or] at uab vab
  have half : ∀ w, w ∉ T → ¬ (w = a ∨ w = b) → ∃ i m, r a i ∧ r b m ∧ r w i ∧ r w m ∧ i ≠ a ∧ m ≠ a ∧
      (i = b → w = j) ∧ i ≠ j ∧ m ≠ b := by
    intro w hw hwab
    rw [not_or] at hwab
    have n1 : ¬ r a w := fun e => hw ((mem w).mpr
      ⟨fun k => hwab.1 (both w e (k ▸ hbj)), hwab.2, hwab.1, .inl e⟩)
    obtain ⟨i, i1, i2⟩ := h.ex (Ne.symm hwab.1)
    obtain ⟨m, m1, m2⟩ := h.ex (Ne.symm hwab.2)
    have ia : i ≠ a := fun e => n1 (h.symm _ _ (e ▸ i2))
    refine ⟨i, m, i1, m1, i2, m2, ia, fun e => n1 (h.symm _ _ (e ▸ m2)), fun e => ?_,
      fun e => ia (both i i1 (e ▸ hbj)), fun e => hbb (e ▸ m1)⟩
    by_contra k
    exact hw ((mem w).mpr ⟨k, hwab.2, hwab.1, .inr (h.symm _ _ (e ▸ i2))⟩)
  obtain ⟨i, m, i1, m1, i2, m2, ia, ma, ij, inj, mb⟩ := half u hu (not_or.mpr uab)
  obtain ⟨i', m', i1', m1', i2', m2', ia', ma', ij', inj', mb'⟩ := half v hv (not_or.mpr vab)
  have hi : i = i' := by
    by_cases k : i = b
    · by_cases k' : i' = b
      · rw [k, k']
      · exact (h.uniq uab.1 (tr v u he.symm i' ((mem i').mpr ⟨inj', k', ia', .inl i1'⟩) i2') i1' i2 i1).symm
    · exact h.uniq vab.1 (tr u v he i ((mem i).mpr ⟨inj, k, ia, .inl i1⟩) i2) i1 i2' i1'
  have hm : m = m' := by
    by_cases k : m = j
    · by_cases k' : m' = j
      · rw [k, k']
      · exact (h.uniq uab.2 (tr v u he.symm m' ((mem m').mpr ⟨k', mb', ma', .inr m1'⟩) m2') m1' m2 m1).symm
    · exact h.uniq vab.2 (tr u v he m ((mem m).mpr ⟨k, mb, ma, .inr m1⟩) m2) m1 m2' m1'
  have him : i ≠ m := fun e => ia (both i i1 (e ▸ m1))
  exact h.uniq him (h.symm _ _ i2) (h.symm _ _ m2) (h.symm _ _ (hi ▸ i2')) (h.symm _ _ (hm ▸ m2'))

lemma other (hq : 2 ≤ q) (x a : V) (b : V) : ∃ y, r x y ∧ y ≠ a ∧ y ≠ b := by
  obtain ⟨i, hi, hi2⟩ := Finset.exists_mem_notMem_of_card_lt_card
    (by rw [h.deg]; exact lt_of_le_of_lt Finset.card_le_two (by omega) :
      ({a, b} : Finset V).card < (univ.filter (r x)).card)
  simp only [mem_filter, mem_univ, true_and, mem_insert, mem_singleton, not_or] at hi hi2
  exact ⟨i, hi, hi2.1, hi2.2⟩

theorem upper (hq : 3 ≤ q) : ∃ S : Finset V, S.card = 2 * q - 2 ∧ Sep r S := by
  obtain ⟨a, ha⟩ := h.absolute (by omega)
  obtain ⟨b, hab, hba, -⟩ := h.other (by omega) a a a
  obtain ⟨j, hbj, hja, -⟩ := h.other (by omega) b a a
  refine ⟨_, ?_, h.sep_erase hq ha hab hba hbj hja⟩
  have hjb : j ≠ b := fun e => h.b_not ha hab hba (e ▸ hbj)
  rw [Finset.card_erase_of_mem (by simp [pairSet, hjb, hja, hbj]), h.card_pairSet ha hab hba]; omega

theorem upper_two (hq : 2 ≤ q) : ∃ S : Finset V, S.card = 2 * q - 1 ∧ Sep r S := by
  obtain ⟨a, ha⟩ := h.absolute hq
  obtain ⟨b, hab, hba, -⟩ := h.other hq a a a
  exact ⟨_, h.card_pairSet ha hab hba, h.sep_pairSet hq ha hab hba⟩

end Polar

/-- The graph of a symmetric relation, without loops. -/
def relGraph (r : V → V → Prop) (hs : ∀ x y, r x y → r y x) : SimpleGraph V where
  Adj x y := x ≠ y ∧ r x y
  symm := ⟨fun _ _ k => ⟨k.1.symm, hs _ _ k.2⟩⟩
  loopless := ⟨fun _ k => k.1 rfl⟩

instance (hs : ∀ x y, r x y → r y x) : DecidableRel (relGraph r hs).Adj := fun x y =>
  inferInstanceAs (Decidable (x ≠ y ∧ r x y))

lemma Polar.diamTwo (h : Polar r q) : DiamTwo (relGraph r h.symm) := by
  intro x y hxy hn
  obtain ⟨z, h1, h2⟩ := h.ex hxy
  have zx : x ≠ z := fun e => hn ⟨hxy, h.symm _ _ (e ▸ h2)⟩
  have zy : y ≠ z := fun e => hn ⟨hxy, e ▸ h1⟩
  exact ⟨z, ⟨zx, h1⟩, ⟨zy, h2⟩⟩

lemma code_rel (hs : ∀ x y, r x y → r y x) {S : Finset V} {v : V} (hv : v ∉ S) :
    code (relGraph r hs) S v = pcode r S v := by
  ext s
  simp only [code, pcode, mem_filter]
  exact and_congr_right fun k => ⟨fun e => e.2, fun e => ⟨fun e' => hv (e' ▸ k), e⟩⟩

lemma Polar.resolves_iff (h : Polar r q) (S : Finset V) :
    Resolves (relGraph r h.symm) S ↔ Sep r S := by
  constructor
  · intro hS u hu v hv he
    exact code_inj h.diamTwo hS hu hv (by rw [code_rel _ hu, code_rel _ hv, he])
  · intro hS u v huv
    by_contra hne
    have pos : ∀ x y : V, x ≠ y → (relGraph r h.symm).dist x y ≠ 0 := fun x y hxy => by
      by_cases e : (relGraph r h.symm).Adj x y
      · rw [SimpleGraph.dist_eq_one_iff_adj.mpr e]; omega
      · rw [dist_eq_two h.diamTwo hxy e]; omega
    have hu : u ∉ S := fun k => by
      have := huv u k; rw [SimpleGraph.dist_self] at this; exact pos v u (Ne.symm hne) this.symm
    have hv : v ∉ S := fun k => by
      have := huv v k; rw [SimpleGraph.dist_self] at this; exact pos u v hne this
    refine hne (hS u hu v hv ?_)
    rw [← code_rel h.symm hu, ← code_rel h.symm hv]
    ext s
    simp only [code, mem_filter]
    refine and_congr_right fun k => ?_
    rw [← SimpleGraph.dist_eq_one_iff_adj, ← SimpleGraph.dist_eq_one_iff_adj, huv s k]

/-- A bound for every order. -/
theorem Polar.lower_all (h : Polar r q) {S : Finset V} (hS : Sep r S) :
    2 * q ≤ S.card + 3 ∧ (q ≤ 3 → 2 * q ≤ S.card + 2) := by
  have dg : ∀ v, (relGraph r h.symm).degree v ≤ q + 1 := fun v => by
    rw [← h.deg v, ← SimpleGraph.card_neighborFinset_eq_degree]
    exact Finset.card_le_card fun x hx => by
      simp only [SimpleGraph.mem_neighborFinset] at hx; simpa using hx.2
  have b := resolving_bound (by omega) dg h.diamTwo S ((h.resolves_iff S).mpr hS)
  rw [h.card] at b
  push_cast at b
  have q0 : (0 : ℤ) ≤ q := by positivity
  constructor
  · by_contra hlt
    obtain ⟨t, ht⟩ : ∃ t : ℕ, 2 * q = S.card + 4 + t := ⟨2 * q - (S.card + 4), by omega⟩
    have hs : (S.card : ℤ) = 2 * q - 4 - t := by
      have : (2 * q : ℤ) = S.card + 4 + t := by exact_mod_cast ht
      linarith
    rw [hs] at b
    have t0 : (0 : ℤ) ≤ t := by positivity
    nlinarith [mul_nonneg t0 (sq_nonneg (q : ℤ)), sq_nonneg (t : ℤ), mul_nonneg t0 q0]
  · intro hq3
    by_contra hlt
    have : S.card ≤ 3 := by omega
    interval_cases q <;> interval_cases hh : S.card <;> omega

theorem Polar.lower_fano (h : Polar r 2) {S : Finset V} (hS : Sep r S) : 3 ≤ S.card := by
  have inj : (univ \ S).card ≤ S.powerset.card :=
    Finset.card_le_card_of_injOn (pcode r S)
      (fun v _ => Finset.mem_coe.mpr (Finset.mem_powerset.mpr (Finset.filter_subset _ _))) fun u hu v hv he =>
        hS u (by simpa using hu) v (by simpa using hv) he
  have e := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ S)
  rw [Finset.card_univ, h.card] at e
  rw [Finset.card_powerset] at inj
  by_contra hlt
  have : S.card ≤ 2 := by omega
  interval_cases hh : S.card <;> omega

end

/-! ### Statements for Mathlib's projective planes -/

section Plane
open Configuration
variable {P L : Type*} [Membership P L] [ProjectivePlane P L] [Fintype P] [Fintype L]
  [DecidableEq P] [DecidableEq L] [∀ (p : P) (l : L), Decidable (p ∈ l)]

/-- A polarity: a bijection from points to lines that reverses incidence. -/
def IsPolarity (π : P ≃ L) : Prop := ∀ x y, x ∈ π y ↔ y ∈ π x

/-- The polarity graph: different points `x`, `y` with `x` on the line of `y`. -/
def polarityGraph (π : P ≃ L) (hπ : IsPolarity π) : SimpleGraph P :=
  relGraph (fun x y => x ∈ π y) fun x y k => (hπ x y).mp k

lemma IsPolarity.polar {π : P ≃ L} (hπ : IsPolarity π) :
    Polar (fun x y => x ∈ π y) (ProjectivePlane.order P L) where
  symm x y k := (hπ x y).mp k
  deg x := by
    have e := ProjectivePlane.pointCount_eq (P := P) (π x)
    rw [pointCount, Nat.card_eq_fintype_card, Fintype.card_subtype] at e
    rw [← e]; congr 1; ext y; simp only [mem_filter, mem_univ, true_and]; exact hπ x y
  meet x y hxy := by
    obtain ⟨z, ⟨h1, h2⟩, h3⟩ := HasPoints.existsUnique_point P L (π x) (π y) (π.injective.ne hxy)
    refine Finset.card_eq_one.mpr ⟨z, ?_⟩
    ext w; simp only [mem_filter, mem_univ, true_and, mem_singleton]
    exact ⟨fun k => h3 w ⟨(hπ x w).mp k.1, (hπ y w).mp k.2⟩,
      fun k => by subst k; exact ⟨(hπ w x).mp h1, (hπ w y).mp h2⟩⟩
  card := ProjectivePlane.card_points P L

/-- The sizes of resolving sets. -/
def resolvingSizes (G : SimpleGraph P) : Set ℕ := {s | ∃ S : Finset P, S.card = s ∧ Resolves G S}

/-- **Theorem.** A polarity graph of a projective plane of order `q`, with `q = 3` or `q ≥ 11`, has
metric dimension `2q - 2`. -/
theorem polarity_dimension (π : P ≃ L) (hπ : IsPolarity π)
    (hq : ProjectivePlane.order P L = 3 ∨ 11 ≤ ProjectivePlane.order P L) :
    IsLeast (resolvingSizes (polarityGraph π hπ)) (2 * ProjectivePlane.order P L - 2) := by
  have h := hπ.polar
  constructor
  · obtain ⟨S, h1, h2⟩ := h.upper (by omega)
    exact ⟨S, h1, (h.resolves_iff S).mpr h2⟩
  · rintro s ⟨S, rfl, hS⟩
    have hS := (h.resolves_iff S).mp hS
    rcases hq with hq | hq
    · have := (h.lower_all hS).2 (by omega); omega
    · exact h.lower hq hS

/-- For a plane of order 2 the value is 3. -/
theorem polarity_dimension_two (π : P ≃ L) (hπ : IsPolarity π)
    (hq : ProjectivePlane.order P L = 2) : IsLeast (resolvingSizes (polarityGraph π hπ)) 3 := by
  have h := hπ.polar
  rw [hq] at h
  constructor
  · obtain ⟨S, h1, h2⟩ := h.upper_two le_rfl
    exact ⟨S, h1, (h.resolves_iff S).mpr h2⟩
  · rintro s ⟨S, rfl, hS⟩
    exact h.lower_fano ((h.resolves_iff S).mp hS)

/-- For every order `q ≥ 3` the value is `2q - 3` or `2q - 2`. -/
theorem polarity_dimension_bounds (π : P ≃ L) (hπ : IsPolarity π)
    (hq : 3 ≤ ProjectivePlane.order P L) :
    2 * ProjectivePlane.order P L - 2 ∈ resolvingSizes (polarityGraph π hπ) ∧
    ∀ s ∈ resolvingSizes (polarityGraph π hπ), 2 * ProjectivePlane.order P L - 3 ≤ s := by
  have h := hπ.polar
  constructor
  · obtain ⟨S, h1, h2⟩ := h.upper hq
    exact ⟨S, h1, (h.resolves_iff S).mpr h2⟩
  · rintro s ⟨S, rfl, hS⟩
    have := (h.lower_all ((h.resolves_iff S).mp hS)).1; omega

/-- `A` and `B` together resolve the incidence graph of the plane: the points outside `A` lie on
different sets of lines of `B`, and the lines outside `B` contain different sets of points of `A`. -/
def ResolvesPlane (A : Finset P) (B : Finset L) : Prop :=
  (∀ x ∉ A, ∀ y ∉ A, B.filter (x ∈ ·) = B.filter (y ∈ ·) → x = y) ∧
  ∀ l ∉ B, ∀ m ∉ B, A.filter (· ∈ l) = A.filter (· ∈ m) → l = m

/-- A lower bound for resolving sets of the plane gives half of it for the polarity graph. -/
theorem double_bound (π : P ≃ L) (hπ : IsPolarity π) {m : ℕ}
    (H : ∀ (A : Finset P) (B : Finset L), ResolvesPlane A B → m ≤ A.card + B.card)
    {S : Finset P} (hS : Resolves (polarityGraph π hπ) S) : m ≤ 2 * S.card := by
  have h := hπ.polar
  have hS := (h.resolves_iff S).mp hS
  have key := H S (S.map π.toEmbedding) ⟨?_, ?_⟩
  · rw [Finset.card_map] at key; omega
  · intro x hx y hy he
    refine hS x hx y hy ?_
    ext s
    have := congrArg (π s ∈ ·) he
    simpa [pcode] using this
  · intro l hl n hn he
    obtain ⟨x, rfl⟩ := π.surjective l
    obtain ⟨y, rfl⟩ := π.surjective n
    congr 1
    refine hS x (by simpa using hl) y (by simpa using hn) ?_
    ext s
    have := congrArg (s ∈ ·) he
    simp only [mem_filter, eq_iff_iff] at this
    simp only [pcode, mem_filter]
    rw [hπ x s, hπ y s]; exact this

/-- The orders 5 to 10, from the theorem of Héger, Szilárd and Takáts that a plane of order
`q ≥ 8` has metric dimension `4q - 4` (and 23, 15 for `q = 7, 5`). That theorem is the hypothesis
`H`; it is not proved here. -/
theorem polarity_dimension_of (π : P ≃ L) (hπ : IsPolarity π) (hq : 3 ≤ ProjectivePlane.order P L)
    (H : ∀ (A : Finset P) (B : Finset L), ResolvesPlane A B →
      4 * ProjectivePlane.order P L - 5 ≤ A.card + B.card) :
    IsLeast (resolvingSizes (polarityGraph π hπ)) (2 * ProjectivePlane.order P L - 2) := by
  refine ⟨(polarity_dimension_bounds π hπ hq).1, ?_⟩
  rintro s ⟨S, rfl, hS⟩
  have := double_bound π hπ H hS
  omega

end Plane

end MetricDimension

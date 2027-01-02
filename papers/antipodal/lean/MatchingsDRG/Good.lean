import MatchingsDRG.Miss

/-!
# Every cut of a cover that leaves `c` classes has at least `k + c - 2` vertices
-/

open Finset

set_option linter.unusedSectionVars false

namespace MatchingsDRG

variable {V I C : Type*} [Fintype V] [DecidableEq V] [Fintype I] [DecidableEq I]
  [Fintype C] [DecidableEq C]
variable {G : SimpleGraph V} {φ : V → I} {r μ : ℕ} {S : Finset V} {p : V → C}

/-- Six numbers of the smallest case. -/
lemma six_arith (t a : Fin 6 → ℕ) (q : ∀ i, (2 * t i + a i = 8 ∧ a i = 2) ∨
    (2 * t i + a i = 9 ∧ (a i = 1 ∨ a i = 5)) ∨ 10 ≤ 2 * t i + a i)
    (ht : ∑ i, t i ≤ 18) (ha : ∑ i, a i = 13) : False := by
  have h8 : ∀ i, 8 ≤ 2 * t i + a i := fun i => by have := q i; omega
  have hs : ∑ i, (2 * t i + a i) ≤ 49 := by rw [sum_add_distrib, ← mul_sum]; omega
  -- every value is at most nine, and at most one is nine
  have h9 : ∀ i, a i = 2 := by
    by_contra hne
    push Not at hne
    obtain ⟨i, hi⟩ := hne
    have hq := q i
    have h1 : ∑ j ∈ univ.erase i, (2 * t j + a j) + (2 * t i + a i) ≤ 49 := by
      rw [sum_erase_add _ _ (mem_univ i)]; exact hs
    have h2 : ∑ j ∈ univ.erase i, 8 ≤ ∑ j ∈ univ.erase i, (2 * t j + a j) :=
      sum_le_sum fun j _ => h8 j
    simp only [sum_const, card_erase_of_mem (mem_univ i), card_univ, Fintype.card_fin,
      smul_eq_mul] at h2
    have h3 : ∀ j ∈ univ.erase i, a j = 2 := by
      intro j hj
      have h4 := sum_erase_add (univ.erase i) (fun j => 2 * t j + a j) hj
      have h5 : ∑ k ∈ (univ.erase i).erase j, 8 ≤ ∑ k ∈ (univ.erase i).erase j, (2 * t k + a k) :=
        sum_le_sum fun k _ => h8 k
      simp only [sum_const, card_erase_of_mem hj, card_erase_of_mem (mem_univ i), card_univ,
        Fintype.card_fin, smul_eq_mul] at h5
      have := q j
      omega
    have h6 := sum_erase_add univ a (mem_univ i)
    rw [sum_congr rfl h3, ha] at h6
    simp only [sum_const, card_erase_of_mem (mem_univ i), card_univ, Fintype.card_fin,
      smul_eq_mul] at h6
    omega
  simp [h9] at ha

namespace IsCover
variable (h : IsCover G φ r μ)
include h

/-- With fibres of size three, two adjacent vertices have a common neighbour. -/
lemma three (hr : r = 3) (hn : 3 ≤ Fintype.card I) : 2 * μ + 3 ≤ Fintype.card I := by
  have h0 := h.rmu_le (by omega) (by omega)
  by_contra hlt
  have hnμ : Fintype.card I = 2 * μ + 2 := by subst hr; omega
  obtain ⟨i, j, hij⟩ := Fintype.exists_pair_of_one_lt_card (by omega : 1 < Fintype.card I)
  obtain ⟨x, hx⟩ : ∃ x, φ x = i := by
    obtain ⟨u, hu⟩ := card_pos.1 (by rw [h.fibre i]; omega : 0 < (univ.filter fun v => φ v = i).card)
    exact ⟨u, by simpa using hu⟩
  have hs := h.nb_spec (u := x) (j := j) (by rw [hx]; exact hij.symm)
  set y := h.nb x j
  have hxy := hs.2
  have hL := h.agr_adj hxy
  have hL2 : (h.agr x y).card = 2 := by subst hr; omega
  have hxm : φ x ∈ h.agr x y := by rw [mem_agr, nb_self, h.nb_eq hxy.symm]
  have hym : φ y ∈ h.agr x y := by rw [mem_agr, nb_self, h.nb_eq hxy]
  have hLe : ({φ x, φ y} : Finset I) = h.agr x y := by
    apply eq_of_subset_of_card_le
    · intro k hk; simp only [mem_insert, mem_singleton] at hk
      rcases hk with rfl | rfl <;> assumption
    · rw [hL2, card_pair (h.ne hxy)]
  obtain ⟨k, hk⟩ : ∃ k, k ∉ ({φ x, φ y} : Finset I) := by
    by_contra hall; push Not at hall
    have h1 : (univ : Finset I) ⊆ {φ x, φ y} := fun k _ => hall k
    have h2 := (card_le_card h1).trans card_le_two
    rw [card_univ] at h2; omega
  obtain ⟨w, hw, hwn⟩ : ∃ w ∈ univ.filter (fun v => φ v = k), w ∉ ({h.nb x k, h.nb y k} : Finset V) := by
    apply exists_mem_notMem_of_card_lt_card
    exact lt_of_le_of_lt card_le_two (by rw [h.fibre k]; omega)
  have hw : φ w = k := by simpa using hw
  simp only [mem_insert, mem_singleton, not_or] at hk hwn
  have hwx : ¬ G.Adj w x := fun ha => hwn.1 (by rw [← hw]; exact (h.nb_eq ha.symm).symm)
  have hwy : ¬ G.Adj w y := fun ha => hwn.2 (by rw [← hw]; exact (h.nb_eq ha.symm).symm)
  have h1 := h.agr_card (u := w) (v := x) (by rw [hw]; exact hk.1) hwx
  have h2 := h.agr_card (u := w) (v := y) (by rw [hw]; exact hk.2) hwy
  have hdis : Disjoint (h.agr w x) (h.agr w y) := by
    rw [disjoint_left]
    intro l hl hl'
    rw [mem_agr] at hl hl'
    have hm : l ∈ h.agr x y := by rw [mem_agr, ← hl, hl']
    rw [← hLe] at hm
    simp only [mem_insert, mem_singleton] at hm
    rcases hm with rfl | rfl
    · rw [nb_self] at hl
      exact hwx ((h.adj_iff).2 ⟨by rw [hw]; exact hk.1, hl⟩)
    · rw [nb_self] at hl'
      exact hwy ((h.adj_iff).2 ⟨by rw [hw]; exact hk.2, hl'⟩)
  have hsub : h.agr w x ∪ h.agr w y ⊆ univ \ {φ x, φ y, φ w} := by
    intro l hl
    simp only [mem_union, mem_agr] at hl
    simp only [mem_sdiff, mem_univ, true_and, mem_insert, mem_singleton, not_or]
    refine ⟨?_, ?_, ?_⟩
    · rintro rfl
      rcases hl with hl | hl
      · rw [nb_self] at hl
        exact hwx ((h.adj_iff).2 ⟨by rw [hw]; exact hk.1, hl⟩)
      · rw [h.nb_eq hxy.symm] at hl
        exact hwx ((h.adj_iff).2 ⟨by rw [hw]; exact hk.1, hl⟩)
    · rintro rfl
      rcases hl with hl | hl
      · rw [h.nb_eq hxy] at hl
        exact hwy ((h.adj_iff).2 ⟨by rw [hw]; exact hk.2, hl⟩)
      · rw [nb_self] at hl
        exact hwy ((h.adj_iff).2 ⟨by rw [hw]; exact hk.2, hl⟩)
    · rintro rfl
      rw [nb_self, hw] at hl
      rcases hl with hl | hl
      · exact hwn.1 hl
      · exact hwn.2 hl
  have h3 := card_le_card hsub
  rw [card_union_of_disjoint hdis, h1, h2, card_univ_sdiff, card_insert_of_notMem,
    card_pair (by rw [hw]; exact Ne.symm hk.2)] at h3
  · omega
  · simp only [mem_insert, mem_singleton, not_or]
    exact ⟨h.ne hxy, by rw [hw]; exact Ne.symm hk.1⟩

variable (hS : IsCut G S p)
include hS

/-- A suitable vertex in each class. -/
lemma exists_rep (hμ : 1 ≤ μ) (hr : 2 ≤ r) (hm : (missed φ S).card ≤ 1)
    (hs : Fintype.card I ≤ S.card) (c : C) :
    ∃ u, (u ∉ S ∧ p u = c) ∧ Fintype.card I ≤ h.tt S u + size S p c ∧
      Fintype.card V + 1 ≤ h.tt S u * (r - 1) + S.card + size S p c + (r - 1) := by
  by_cases hh : ∃ u, (u ∉ S ∧ p u = c) ∧ ∃ y ∈ S, φ y = φ u
  · obtain ⟨u, ⟨hu, rfl⟩, hy⟩ := hh
    exact ⟨u, ⟨hu, rfl⟩, h.tt_size hS hu, h.tt_far' hS hμ hu hy⟩
  · push Not at hh
    obtain ⟨u, hu, hc⟩ := hS.surj c
    refine ⟨u, ⟨hu, hc⟩, hc ▸ h.tt_size hS hu, ?_⟩
    have hmi : ∀ v, v ∉ S → p v = c → φ v ∈ missed φ S := fun v hv hvc =>
      mem_missed.2 (hh v ⟨hv, hvc⟩)
    have h1 : Fintype.card I ≤ h.tt S u + 1 := by
      have h2 := card_filter_add_card_filter_not (s := (univ : Finset I)) (fun i => h.nb u i ∈ S)
      have h3 : (univ.filter fun i => h.nb u i ∉ S) ⊆ {φ u} := by
        intro i hi
        have hi : h.nb u i ∉ S := by simpa using hi
        have h4 := hmi _ hi ((h.p_nb hS hu hi).trans hc)
        rw [h.φ_nb] at h4
        rw [mem_singleton]
        exact card_le_one.1 hm i h4 _ (hmi u hu hc)
      have h5 := card_le_card h3
      rw [card_singleton] at h5
      rw [card_univ] at h2
      unfold tt; omega
    have h6 := h.size_pos hS c
    rw [h.card_V]
    obtain ⟨R, rfl⟩ := Nat.exists_eq_add_of_le hr
    have h7 := Nat.mul_le_mul_right (2 + R - 1) h1
    have e1 : 2 + R - 1 = R + 1 := by omega
    rw [e1] at h7 ⊢
    nlinarith

lemma two_nbrs {u v w : V} (hv : v ∉ S) (hw : w ∉ S) (hu : u ∉ S)
    (huv : G.Adj u v) (huw : G.Adj u w) (hvw : v ≠ w) : h.tt S u + 3 ≤ Fintype.card I := by
  have h2 := card_filter_add_card_filter_not (s := (univ : Finset I)) (fun i => h.nb u i ∈ S)
  have h3 : ({φ u, φ v, φ w} : Finset I) ⊆ univ.filter fun i => h.nb u i ∉ S := by
    intro i hi
    simp only [mem_insert, mem_singleton] at hi
    simp only [mem_filter, mem_univ, true_and]
    rcases hi with rfl | rfl | rfl
    · rwa [nb_self]
    · rwa [h.nb_eq huv]
    · rwa [h.nb_eq huw]
  have h5 := card_le_card h3
  have hne : φ v ≠ φ w := fun e => hvw (by rw [← h.nb_eq huv, e, h.nb_eq huw])
  rw [card_insert_of_notMem (by simp [h.ne huv, h.ne huw]), card_pair hne] at h5
  rw [card_univ] at h2
  unfold tt; omega

/-- A class of three vertices cannot be joined inside by exactly one edge at each vertex. -/
lemma class_three {c : C} (hsz : size S p c = 3) (hdeg : ∀ u, u ∉ S → p u = c →
    Fintype.card I ≤ h.tt S u + 2) : ∃ u, (u ∉ S ∧ p u = c) ∧ Fintype.card I ≤ h.tt S u + 1 := by
  by_contra hno
  push Not at hno
  have nbr : ∀ u, u ∉ S → p u = c → ∃ v, v ∉ S ∧ p v = c ∧ G.Adj u v := by
    intro u hu hc
    have h1 := hno u ⟨hu, hc⟩
    have h2 := card_filter_add_card_filter_not (s := (univ : Finset I)) (fun i => h.nb u i ∈ S)
    rw [card_univ] at h2
    unfold tt at h1
    obtain ⟨i, hi, hne⟩ := exists_mem_ne
      (by omega : 1 < (univ.filter fun i => h.nb u i ∉ S).card) (φ u)
    have hi : h.nb u i ∉ S := by simpa using hi
    exact ⟨h.nb u i, hi, (h.p_nb hS hu hi).trans hc, (h.nb_spec hne).2⟩
  obtain ⟨x, hx, hxc⟩ := hS.surj c
  obtain ⟨y, hy, hyc, hxy⟩ := nbr x hx hxc
  obtain ⟨z, hz, hzn⟩ : ∃ z ∈ univ.filter (fun v => v ∉ S ∧ p v = c), z ∉ ({x, y} : Finset V) := by
    apply exists_mem_notMem_of_card_lt_card
    unfold size at hsz; rw [hsz]; exact lt_of_le_of_lt card_le_two (by omega)
  simp only [mem_filter, mem_univ, true_and] at hz
  simp only [mem_insert, mem_singleton, not_or] at hzn
  obtain ⟨w, hw, hwc, hzw⟩ := nbr z hz.1 hz.2
  have hall : ∀ v, v ∉ S → p v = c → v = x ∨ v = y ∨ v = z := by
    intro v hv hvc
    by_contra hn
    push Not at hn
    have h1 : ({v, x, y, z} : Finset V) ⊆ univ.filter fun v => v ∉ S ∧ p v = c := by
      intro a ha
      simp only [mem_insert, mem_singleton] at ha
      simp only [mem_filter, mem_univ, true_and]
      rcases ha with rfl | rfl | rfl | rfl
      exacts [⟨hv, hvc⟩, ⟨hx, hxc⟩, ⟨hy, hyc⟩, hz]
    have h2 := card_le_card h1
    unfold size at hsz
    rw [hsz, card_insert_of_notMem (by simp [hn]), card_insert_of_notMem
      (by simp [hxy.ne, Ne.symm hzn.1]), card_pair (Ne.symm hzn.2)] at h2
    omega
  rcases hall w hw hwc with rfl | rfl | rfl
  · have := h.two_nbrs hS hy hz.1 hx hxy hzw.symm (Ne.symm hzn.2)
    have := hdeg _ hx hxc; omega
  · have := h.two_nbrs hS hx hz.1 hy hxy.symm hzw.symm (Ne.symm hzn.1)
    have := hdeg _ hy hyc; omega
  · exact G.loopless.irrefl _ hzw

set_option maxHeartbeats 800000 in
/-- **Cuts that miss at most one fibre**, fibres of size at least three. -/
theorem large (hμ : 1 ≤ μ) (hr : 3 ≤ r) (hn : 3 ≤ Fintype.card I) (hc : 4 ≤ Fintype.card C)
    (hm : (missed φ S).card ≤ 1) (hs : Fintype.card I ≤ S.card) :
    Fintype.card I + Fintype.card C ≤ S.card + 3 := by
  by_contra hlt
  push Not at hlt
  obtain ⟨e, he⟩ := Nat.exists_eq_add_of_le hs
  obtain ⟨R, rfl⟩ : ∃ R, r = R + 1 := ⟨r - 1, by omega⟩
  have hV := h.card_V
  have hsum := sum_size (S := S) (p := p)
  have hrm := h.rmu_le (by omega) (by omega)
  have hR1 : R + 1 - 1 = R := by omega
  rw [hR1] at hrm
  have hsz1 : Fintype.card C ≤ ∑ c, size S p c := by
    rw [← card_univ, card_eq_sum_ones]; exact sum_le_sum fun c _ => h.size_pos hS c
  have hRn : R + 2 ≤ Fintype.card I := by nlinarith
  have hVe : Fintype.card V = R * Fintype.card I + Fintype.card I := by rw [hV]; ring
  have hsum' : ∑ c, size S p c + e = R * Fintype.card I := by omega
  -- numbers from any choice of representatives
  have numbers : ∀ u : C → V, (∀ c, u c ∉ S ∧ p (u c) = c) →
      (∀ c, Fintype.card I ≤ h.tt S (u c) + size S p c ∧
        Fintype.card V + 1 ≤ h.tt S (u c) * R + S.card + size S p c + R) →
      (R = 3 ∧ Fintype.card I = 5 ∧ Fintype.card C = 6) ∨
      (R = 4 ∧ Fintype.card I = 6 ∧ Fintype.card C = 8) := by
    intro u hu hb
    by_contra hx
    push Not at hx
    have hp := h.pairs' hS u hu
    have b1 := sum_le_sum fun c (_ : c ∈ univ) => (hb c).1
    have b2 := sum_le_sum fun c (_ : c ∈ univ) => (hb c).2
    simp only [sum_add_distrib, sum_const, card_univ, smul_eq_mul, ← sum_mul] at b1 b2
    rw [he] at hp b2
    refine Numeric.counting (R := R) (n := Fintype.card I) (c := Fintype.card C) (e := e) (μ := μ)
      (T := ∑ c, h.tt S (u c)) (by omega) hRn hrm ?_ hc (by omega) (by omega) ?_ ?_ hp.1 hp.2
      (fun a => hx.1 a.1 a.2.1 a.2.2) (fun a => hx.2 a.1 a.2.1 a.2.2)
    · intro hR2; exact h.three (by omega) hn
    · obtain ⟨n', hn'⟩ := Nat.exists_eq_add_of_le (by omega : 1 ≤ Fintype.card I)
      rw [hn'] at b1 hsum' ⊢
      rw [show 1 + n' - 1 = n' by omega]
      nlinarith
    · obtain ⟨n', hn'⟩ := Nat.exists_eq_add_of_le (by omega : 1 ≤ Fintype.card I)
      rw [hVe] at b2
      rw [hn'] at b2 hsum' ⊢
      rw [show 1 + n' - 1 = n' by omega]
      nlinarith
  choose u hu1 hu2 using fun c => h.exists_rep hS hμ (by omega) hm hs c
  rw [hR1] at hu2
  have hspec := numbers u hu1 hu2
  have hm0 : missed φ S = ∅ := by
    rw [← not_nonempty_iff_eq_empty]
    rintro ⟨i, hi⟩
    have := h.card_le_r hS hi
    omega
  have hhit : ∀ v, ∃ y ∈ S, φ y = φ v := by
    intro v
    have : φ v ∉ missed φ S := by rw [hm0]; simp
    rw [mem_missed] at this; push Not at this; exact this
  have hall : ∀ v, v ∉ S → Fintype.card I ≤ h.tt S v + size S p (p v) ∧
      Fintype.card V + 1 ≤ h.tt S v * R + S.card + size S p (p v) + R := by
    intro v hv
    have := h.tt_far' hS hμ hv (hhit v)
    rw [hR1] at this
    exact ⟨h.tt_size hS hv, this⟩
  rcases hspec with ⟨rfl, hn5, hc6⟩ | ⟨rfl, hn6, hc8⟩
  · -- fibres of size four, `n = 5`, six classes
    obtain rfl : μ = 1 := by omega
    have hrep : ∀ c, ∃ v, (v ∉ S ∧ p v = c) ∧ (5 ≤ h.tt S v + size S p c ∧
        21 ≤ h.tt S v * 3 + (5 + e) + size S p c + 3) ∧ (size S p c = 3 → 4 ≤ h.tt S v) := by
      intro c
      by_cases h3 : size S p c = 3
      · obtain ⟨v, ⟨hv, rfl⟩, hv2⟩ := h.class_three hS h3 (by
          intro v hv hvc
          have := (hall v hv).2
          rw [hvc] at this; omega)
        have := hall v hv
        exact ⟨v, ⟨hv, rfl⟩, by omega, by omega⟩
      · obtain ⟨v, hv, rfl⟩ := hS.surj c
        have := hall v hv
        exact ⟨v, ⟨hv, rfl⟩, by omega, fun h => absurd h h3⟩
    choose w hw1 hw2 hw3 using hrep
    have hp := (h.pairs' hS w hw1).2 2
    rw [hc6, he, hn5] at hp
    rw [hn5] at hsum'
    have eqv := Fintype.equivFinOfCardEq hc6
    rw [← eqv.symm.sum_comp, Fin.sum_univ_six] at hp hsum'
    have q8 : ∀ c, 8 ≤ 2 * h.tt S (w c) + size S p c := by
      intro c; have := hw2 c; have := h.size_pos hS c; omega
    have s8 := sum_le_sum fun k (_ : k ∈ (univ : Finset (Fin 6))) => q8 (eqv.symm k)
    simp only [sum_add_distrib, sum_const, card_univ, smul_eq_mul, ← mul_sum, Fintype.card_fin,
      Fin.sum_univ_six] at s8
    have he2 : e = 2 := by omega
    have q : ∀ c, (2 * h.tt S (w c) + size S p c = 8 ∧ size S p c = 2) ∨
        (2 * h.tt S (w c) + size S p c = 9 ∧ (size S p c = 1 ∨ size S p c = 5)) ∨
        10 ≤ 2 * h.tt S (w c) + size S p c := by
      intro c
      have := hw2 c
      have := hw3 c
      have := h.size_pos hS c
      omega
    refine six_arith (fun k => h.tt S (w (eqv.symm k))) (fun k => size S p (eqv.symm k))
      (fun k => q (eqv.symm k)) ?_ ?_
    · rw [Fin.sum_univ_six]; omega
    · rw [Fin.sum_univ_six]; omega
  · -- fibres of size five, `n = 6`, eight classes
    obtain rfl : μ = 1 := by omega
    have hb : ∀ c, 14 ≤ 3 * h.tt S (u c) + size S p c := by
      intro c; have := hu2 c; omega
    have b := sum_le_sum fun c (_ : c ∈ univ) => hb c
    simp only [sum_add_distrib, sum_const, card_univ, smul_eq_mul, ← mul_sum] at b
    have hp := (h.pairs' hS u hu1).2 3
    rw [hc8, he, hn6] at hp
    rw [hc8] at b
    rw [hn6] at hsum'
    omega

/-- **Cuts that meet every fibre**, fibres of size two (the Taylor graphs). -/
theorem two (hr : r = 2) (hlam : μ + 3 ≤ Fintype.card I)
    (hc : 4 ≤ Fintype.card C) (hm : missed φ S = ∅) :
    Fintype.card I + Fintype.card C ≤ S.card + 3 := by
  subst hr
  by_contra hlt
  push Not at hlt
  have hhit : ∀ v, ∃ y ∈ S, φ y = φ v := by
    intro v
    have : φ v ∉ missed φ S := by rw [hm]; simp
    rw [mem_missed] at this; push Not at this; exact this
  have hV := h.card_V
  have hsum := sum_size (S := S) (p := p)
  rw [hV] at hsum
  -- two vertices of a fibre other than a third one are equal
  have other : ∀ a b z, φ a = φ z → φ b = φ z → a ≠ z → b ≠ z → a = b := by
    intro a b z ha hb haz hbz
    by_contra hab
    have h1 : ({a, b, z} : Finset V) ⊆ univ.filter fun v => φ v = φ z := by
      intro v hv
      simp only [mem_insert, mem_singleton] at hv
      rcases hv with rfl | rfl | rfl <;> simp [ha, hb]
    have h2 := card_le_card h1
    rw [h.fibre, card_insert_of_notMem (by simp [hab, haz]), card_pair hbz] at h2
    omega
  have one : ∀ u v, u ∉ S → v ∉ S → φ u = φ v → u = v := by
    intro u v hu hv huv
    obtain ⟨y, hy, hyv⟩ := hhit v
    exact other u v y (huv.trans hyv.symm) hyv.symm (fun e => hu (e ▸ hy)) (fun e => hv (e ▸ hy))
  have avoid : ∀ x z, φ x ≠ φ z → ¬ G.Adj x z → h.nb x (φ z) ≠ z := fun x z hf ha e =>
    ha ((h.adj_iff).2 ⟨hf, e⟩)
  set W := univ.filter fun v => v ∉ S with hW
  have memW : ∀ v, v ∈ W ↔ v ∉ S := by intro v; simp [W]
  have hWc : W.card + S.card = Fintype.card I * 2 := by
    have : W = Sᶜ := by ext; simp [W]
    rw [this, card_compl_add_card, hV]
  have hWinj : Set.InjOn φ (W : Set V) := fun u hu v hv e =>
    one u v ((memW u).1 hu) ((memW v).1 hv) e
  have hcW : Fintype.card C ≤ W.card := by
    have : Fintype.card C ≤ ∑ c, size S p c := by
      rw [← card_univ, card_eq_sum_ones]; exact sum_le_sum fun c _ => h.size_pos hS c
    omega
  by_cases hedge : ∃ x y, x ∉ S ∧ y ∉ S ∧ G.Adj x y
  · obtain ⟨x, y, hx, hy, hxy⟩ := hedge
    have hpxy := hS.closed x y hx hy hxy
    obtain ⟨b, hb⟩ : ∃ b, b ∉ ({p x} : Finset C) := by
      by_contra hall; push Not at hall
      have h1 := card_le_card (fun k _ => hall k : (univ : Finset C) ⊆ {p x})
      rw [card_univ, card_singleton] at h1; omega
    obtain ⟨d, hd⟩ : ∃ d, d ∉ ({p x, b} : Finset C) := by
      by_contra hall; push Not at hall
      have h1 := (card_le_card (fun k _ => hall k : (univ : Finset C) ⊆ {p x, b})).trans card_le_two
      rw [card_univ] at h1; omega
    simp only [mem_insert, mem_singleton, not_or] at hb hd
    obtain ⟨u, hu, hub⟩ := hS.surj b
    obtain ⟨v, hv, hvd⟩ := hS.surj d
    have huv : p u ≠ p v := by rw [hub, hvd]; exact Ne.symm hd.2
    -- the two other classes
    have h1 : (W.filter fun z => p z ≠ b ∧ p z ≠ d).card ≤ μ := by
      have hfuv : φ u ≠ φ v := fun e => huv (by rw [one u v hu hv e])
      rw [← h.agr_cut hS hu hv huv hfuv] 
      refine card_le_card_of_injOn φ ?_ (hWinj.mono (coe_subset.2 (filter_subset _ _)))
      intro z hz
      simp only [coe_filter, memW, Set.mem_ofPred_eq] at hz
      obtain ⟨hzS, hzb, hzd⟩ := hz
      have hzu : φ u ≠ φ z := fun e => hzb (by rw [← one u z hu hzS e, hub])
      have hzv : φ v ≠ φ z := fun e => hzd (by rw [← one v z hv hzS e, hvd])
      rw [mem_coe, mem_agr]
      refine other _ _ z (by simp) (by simp) (avoid u z hzu ?_) (avoid v z hzv ?_)
      · intro ha; exact hzb ((hS.closed u z hu hzS ha).symm.trans hub)
      · intro ha; exact hzd ((hS.closed v z hv hzS ha).symm.trans hvd)
    -- the class with an edge
    have h2 : (W.filter fun z => p z ≠ p x).card + 2 ≤ (h.agr x y).card := by
      have e1 : ((W.filter fun z => p z ≠ p x).image φ ∪ {φ x, φ y}) ⊆ h.agr x y := by
        intro i hi
        simp only [mem_union, mem_image, mem_filter, memW, mem_insert, mem_singleton] at hi
        rw [mem_agr]
        rcases hi with ⟨z, ⟨hzS, hzx⟩, rfl⟩ | rfl | rfl
        · have hfx : φ x ≠ φ z := fun e => hzx (by rw [one x z hx hzS e])
          have hfy : φ y ≠ φ z := fun e => hzx (by rw [← one y z hy hzS e, hpxy])
          refine other _ _ z (by simp) (by simp) (avoid x z hfx ?_) (avoid y z hfy ?_)
          · intro ha; exact hzx (hS.closed x z hx hzS ha).symm
          · intro ha; exact hzx ((hS.closed y z hy hzS ha).symm.trans hpxy.symm)
        · rw [nb_self, h.nb_eq hxy.symm]
        · rw [nb_self, h.nb_eq hxy]
      have e2 := card_le_card e1
      rw [card_union_of_disjoint, card_image_of_injOn (hWinj.mono (coe_subset.2 (filter_subset _ _))),
        card_pair (h.ne hxy)] at e2
      · exact e2
      · rw [disjoint_left]
        intro i hi hi'
        simp only [mem_image, mem_filter, memW] at hi
        obtain ⟨z, ⟨hzS, hzx⟩, rfl⟩ := hi
        simp only [mem_insert, mem_singleton] at hi'
        rcases hi' with e | e
        · exact hzx (by rw [one z x hzS hx e])
        · exact hzx (by rw [one z y hzS hy e, hpxy])
    have h3 := h.agr_adj hxy
    have h4 : ∀ c, (W.filter fun z => p z = c).card = size S p c := by
      intro c; unfold size; rw [hW, filter_filter]
    have h5 := card_filter_add_card_filter_not (s := W) (fun z => p z = p x)
    rw [h4] at h5
    have h6 : W.card ≤ (W.filter fun z => p z ≠ b ∧ p z ≠ d).card + size S p b + size S p d := by
      rw [← h4, ← h4, add_assoc]
      refine le_trans (card_le_card ?_) ((card_union_le _ _).trans
        (Nat.add_le_add_left (card_union_le _ _) _))
      intro z hz
      simp only [mem_union, mem_filter]
      tauto
    have h7 : size S p (p x) + size S p b + size S p d + Fintype.card C ≤ W.card + 3 := by
      have e1 : ∑ c, size S p c = W.card := by omega
      have e2 : ∑ c ∈ univ \ {p x, b, d}, size S p c + ∑ c ∈ {p x, b, d}, size S p c = W.card := by
        rw [sum_sdiff (subset_univ _), e1]
      have hc3 : ({p x, b, d} : Finset C).card = 3 := by
        rw [card_insert_of_notMem (by simp [Ne.symm hb, Ne.symm hd.1]), card_pair (Ne.symm hd.2)]
      have e3 : (univ \ ({p x, b, d} : Finset C)).card ≤ ∑ c ∈ univ \ {p x, b, d}, size S p c := by
        rw [card_eq_sum_ones]; exact sum_le_sum fun c _ => h.size_pos hS c
      rw [card_univ_sdiff, hc3] at e3
      rw [sum_insert (by simp [Ne.symm hb, Ne.symm hd.1]), sum_pair (Ne.symm hd.2)] at e2
      omega
    simp only [ne_eq] at *
    omega
  · -- no edges at all outside `S`
    push Not at hedge
    obtain ⟨x, hx⟩ := card_pos.1 (by omega : 0 < W.card)
    have hxS := (memW x).1 hx
    obtain ⟨x', hx', hxf⟩ := hhit x
    have hxx : x ≠ x' := fun e => hxS (e ▸ hx')
    have hz' : ∀ z ∈ W.erase x, φ z ≠ φ x ∧ h.nb x' (φ z) = z := by
      intro z hz
      have hzS := (memW z).1 (mem_of_mem_erase hz)
      have hne : φ z ≠ φ x := fun e => ne_of_mem_erase hz (one z x hzS hxS e)
      refine ⟨hne, ?_⟩
      have h1 := avoid x z hne.symm (hedge x z hxS hzS)
      by_contra h2
      exact hxx (h.nb_inj hxf.symm (other _ _ z (by simp) (by simp) h1 h2))
    have hadj : ∀ z ∈ W.erase x, G.Adj x' z := fun z hz =>
      (h.adj_iff).2 ⟨by rw [hxf]; exact (hz' z hz).1.symm, (hz' z hz).2⟩
    obtain ⟨l, hl⟩ : ∃ l, Fintype.card I = μ + 3 + l := Nat.exists_eq_add_of_le hlam
    set Q := univ \ W.image φ with hQ
    have hQc : Q.card + W.card = Fintype.card I := by
      rw [hQ, card_univ_sdiff, card_image_of_injOn hWinj]
      have := card_le_univ (W.image φ)
      rw [card_image_of_injOn hWinj] at this
      omega
    have adjcount : ∀ q, G.Adj x' q → ((h.agr x' q) \ {φ x', φ q}).card = l + 1 := by
      intro q hq
      have h1 := h.agr_adj hq
      rw [card_sdiff_of_subset, card_pair (h.ne hq)]
      · omega
      · intro i hi
        simp only [mem_insert, mem_singleton] at hi
        rw [mem_agr]
        rcases hi with rfl | rfl
        · rw [nb_self, h.nb_eq hq.symm]
        · rw [nb_self, h.nb_eq hq]
    have h1 : ∑ z ∈ W.erase x, ((h.agr x' z) \ {φ x', φ z}).card = (W.erase x).card * (l + 1) :=
      sum_const_nat fun z hz => adjcount z (hadj z hz)
    have h2 : ∑ z ∈ W.erase x, ((h.agr x' z) \ {φ x', φ z}).card ≤
        ∑ i ∈ Q, ((W.erase x).filter fun z => h.nb x' i = h.nb z i).card := by
      simp only [card_filter _ (W.erase x)]
      rw [sum_comm]
      refine sum_le_sum fun z hz => ?_
      rw [← card_filter]
      refine card_le_card fun i hi => ?_
      simp only [mem_sdiff, mem_agr, mem_insert, mem_singleton, not_or] at hi
      obtain ⟨hi1, hi2, hi3⟩ := hi
      have hzS := (memW z).1 (mem_of_mem_erase hz)
      refine mem_filter.2 ⟨?_, hi1⟩
      rw [hQ, mem_sdiff]
      refine ⟨mem_univ _, fun hiW => ?_⟩
      obtain ⟨w, hw, rfl⟩ := mem_image.1 hiW
      have hwx : w ≠ x := fun e => hi2 (by rw [e, hxf])
      have h3 := (hz' w (mem_erase.2 ⟨hwx, hw⟩)).2
      rw [h3] at hi1
      exact hedge z w hzS ((memW w).1 hw) ((h.adj_iff).2 ⟨Ne.symm hi3, hi1.symm⟩)
    have h3 : ∀ i ∈ Q, ((W.erase x).filter fun z => h.nb x' i = h.nb z i).card ≤ l + 1 := by
      intro i hi
      rw [hQ, mem_sdiff] at hi
      have hix : i ≠ φ x' := fun e => hi.2 (mem_image.2 ⟨x, hx, by rw [e, hxf]⟩)
      have hq := (h.nb_spec hix).2
      rw [← adjcount _ hq]
      refine card_le_card_of_injOn φ ?_ (hWinj.mono ?_)
      · intro z hz
        simp only [coe_filter, Set.mem_ofPred_eq] at hz
        obtain ⟨hz1, hz2⟩ := hz
        have h4 := hz' z hz1
        simp only [coe_sdiff, Set.mem_sdiff, mem_coe, mem_agr, mem_insert, mem_singleton, not_or,
          h.φ_nb]
        refine ⟨?_, by rw [hxf]; exact h4.1, fun e => hi.2 ?_⟩
        · rw [h4.2, hz2, h.nb_nb]
        · exact mem_image.2 ⟨z, mem_of_mem_erase hz1, e⟩
      · intro z hz
        simp only [coe_filter, Set.mem_ofPred_eq] at hz
        exact mem_of_mem_erase hz.1
    have h4 := sum_le_card_nsmul _ _ _ h3
    rw [h1] at h2
    have h5 := h2.trans h4
    rw [smul_eq_mul] at h5
    have h6 := Nat.le_of_mul_le_mul_right h5 (by omega)
    rw [card_erase_of_mem hx] at h6
    omega

/-- **Every cut is large.** In a cover that is not bipartite, a set `S` whose removal leaves `c ≥ 2`
classes has at least `k + c - 2` vertices, where `k = n - 1` is the degree. -/
theorem good (hμ : 1 ≤ μ) (hr : 2 ≤ r) (hn : 3 ≤ Fintype.card I)
    (hbip : r = 2 → μ + 3 ≤ Fintype.card I) (hc : 2 ≤ Fintype.card C) :
    Fintype.card I + Fintype.card C ≤ S.card + 3 := by
  by_cases hm : 2 ≤ (missed φ S).card
  · exact h.miss hS hμ hc hm
  have h1 := card_hit (φ := φ) (S := S)
  have h2 := card_image_le (s := S) (f := φ)
  by_cases hc2 : Fintype.card C = 2
  · omega
  have hs : Fintype.card I ≤ S.card := by
    by_cases hm1 : (missed φ S).card = 1
    · exact h.miss_one hS hμ (by omega) hr (by omega) hm1
    · omega
  by_cases hc3 : Fintype.card C = 3
  · omega
  by_cases hr2 : r = 2
  · refine h.two hS hr2 (hbip hr2) (by omega) ?_
    rw [← not_nonempty_iff_eq_empty]
    rintro ⟨i, hi⟩
    have := h.card_le_r hS hi
    omega
  · exact h.large hS hμ (by omega) hn (by omega) (by omega) hs

end IsCover
end MatchingsDRG

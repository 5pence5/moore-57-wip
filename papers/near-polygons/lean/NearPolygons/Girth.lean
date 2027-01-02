import NearPolygons.Diameter

/-!
# The girth problem

A graph of large minimum degree, girth at least `2k` and few vertices above the bipartite Moore bound is
regular, connected and bipartite. The proof that it is bipartite is a count at one vertex.
-/

open Finset Polynomial Matrix

namespace NearPolygons

/-- **The count.** In a finite graph on `S` with all degrees at most `d`, degree sum `d e`, in which the
two ends of every edge have degree sum at least `d`, where `d` is large: one end of every edge has degree
exactly `d` and the other less than `d / 2`. -/
lemma count_edges {V : Type*} [DecidableEq V] (S : Finset V) (a : V → V → Prop) [DecidableRel a]
    (hs : ∀ x y, a x y → a y x) (r : V → ℕ) (hr : ∀ x ∈ S, r x = (S.filter fun y => a x y).card) {d e : ℕ}
    (hd : 20 * (e + 1) ^ 2 ≤ d) (h1 : ∀ x ∈ S, r x ≤ d) (h2 : ∑ x ∈ S, r x = d * e)
    (h3 : ∀ x ∈ S, ∀ y ∈ S, a x y → d ≤ r x + r y) :
    ∀ x ∈ S, ∀ y ∈ S, a x y → (r x = d ∧ 2 * r y < d) ∨ (r y = d ∧ 2 * r x < d) := by
  set B := S.filter fun x => d ≤ 2 * r x with hB
  set L := S.filter fun x => ¬ d ≤ 2 * r x with hL
  have hd0 : 0 < d := by nlinarith
  -- degrees at least `d / 2` are at least `d - 2 e`
  have big : ∀ x ∈ B, d ≤ r x + 2 * e := by
    intro x hx
    obtain ⟨hxS, hx2⟩ := mem_filter.1 hx
    have a1 : ∑ y ∈ S.filter (fun y => a x y), (d - r x) ≤ ∑ y ∈ S, r y := by
      refine (sum_le_sum fun y hy => ?_).trans (sum_le_sum_of_subset (filter_subset _ _))
      have := h3 x hxS y (mem_filter.1 hy).1 (mem_filter.1 hy).2
      omega
    rw [sum_const, ← hr x hxS, smul_eq_mul, h2] at a1
    by_contra hcon
    push Not at hcon
    have h4 : 2 * e + 1 ≤ d - r x := by omega
    have h5 : r x * (2 * e + 1) ≤ d * e := (Nat.mul_le_mul_left _ h4).trans a1
    nlinarith
  have hpair : ∑ x ∈ L, r x + ((B ×ˢ B).filter fun p => a p.1 p.2).card = ∑ x ∈ B, r x := by
    have hsplit : ∀ x ∈ S, r x = (B.filter fun y => a x y).card + (L.filter fun y => a x y).card := by
      intro x hx
      rw [hr x hx, ← card_filter_add_card_filter_not (s := S.filter fun y => a x y) (fun y => d ≤ 2 * r y)]
      congr 2 <;> · ext y; simp only [hB, hL, mem_filter]; tauto
    have hLL : ∀ x ∈ L, (L.filter fun y => a x y).card = 0 := by
      intro x hx
      rw [card_eq_zero, filter_eq_empty_iff]
      intro y hy hxy
      obtain ⟨hx1, hx2⟩ := mem_filter.1 hx
      obtain ⟨hy1, hy2⟩ := mem_filter.1 hy
      have := h3 x hx1 y hy1 hxy
      omega
    have hBB : ((B ×ˢ B).filter fun p => a p.1 p.2).card = ∑ x ∈ B, (B.filter fun y => a x y).card := by
      rw [card_filter, sum_product]; exact sum_congr rfl fun x _ => (card_filter _ _).symm
    have hcross : ∑ x ∈ L, (B.filter fun y => a x y).card = ∑ x ∈ B, (L.filter fun y => a x y).card := by
      simp only [card_filter]
      rw [sum_comm]
      refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => ?_
      by_cases h : a x y
      · simp [h, hs _ _ h]
      · have : ¬ a y x := fun h' => h (hs _ _ h')
        simp [h, this]
    rw [sum_congr rfl fun x hx => hsplit x (mem_filter.1 hx).1, sum_add_distrib, sum_congr rfl hLL,
      sum_congr rfl fun x hx => hsplit x (mem_filter.1 hx).1, sum_add_distrib, hBB, hcross]
    simp; ring
  have hsum : ∑ x ∈ B, r x + ∑ x ∈ L, r x = d * e := by
    rw [← h2]; exact sum_filter_add_sum_filter_not S _ _
  set b := ((B ×ˢ B).filter fun p => a p.1 p.2).card with hb
  set D := ∑ x ∈ B, (d - r x) with hD
  have hDB : ∑ x ∈ B, r x + D = B.card * d := by
    rw [hD, ← sum_add_distrib, sum_congr rfl (g := fun _ => d), sum_const, smul_eq_mul]
    intro x hx
    have := h1 x (mem_filter.1 hx).1
    omega
  have hD2 : D ≤ B.card * (2 * e) := by
    rw [hD, ← smul_eq_mul, ← sum_const]
    exact sum_le_sum fun x hx => by have := big x hx; omega
  have hb2 : b ≤ B.card * B.card := (card_filter_le _ _).trans_eq (card_product _ _)
  -- the number of vertices of large degree
  have hm : B.card ≤ 2 * e := by
    by_contra hcon
    push Not at hcon
    have c1 : B.card * d ≤ d * e + B.card * (2 * e) := by omega
    have c2 : 4 * e ≤ d := by nlinarith
    have c3 : B.card * (4 * e) ≤ B.card * d := Nat.mul_le_mul_left _ c2
    have c4 : (2 * e + 1) * d ≤ B.card * d := Nat.mul_le_mul_right _ hcon
    nlinarith
  have hkey : 2 * (B.card * d) = d * e + b + 2 * D := by omega
  have hsmall : b + 2 * D < d := by
    have c1 : b ≤ 2 * e * (2 * e) := hb2.trans (Nat.mul_le_mul hm hm)
    have c2 : D ≤ 2 * e * (2 * e) := hD2.trans (Nat.mul_le_mul_right _ hm)
    nlinarith
  have h2m : 2 * B.card = e := by
    have c1 : d * e ≤ d * (2 * B.card) := by nlinarith
    have c2 : d * (2 * B.card) < d * (e + 1) := by nlinarith
    have c3 := Nat.le_of_mul_le_mul_left c1 hd0
    have c4 := Nat.lt_of_mul_lt_mul_left c2
    omega
  have hz : b + 2 * D = 0 := by
    have : 2 * (B.card * d) = d * e := by rw [← h2m]; ring
    omega
  have hb0 : b = 0 := by omega
  have hD0 : ∀ x ∈ B, d - r x = 0 := by
    have : D = 0 := by omega
    exact sum_eq_zero_iff.1 this
  have final : ∀ x ∈ S, ∀ y ∈ S, a x y → d ≤ 2 * r x → r x = d ∧ 2 * r y < d := by
    intro x hx y hy hxy h
    have hxB : x ∈ B := mem_filter.2 ⟨hx, h⟩
    have := hD0 x hxB
    have h5 := h1 x hx
    refine ⟨by omega, ?_⟩
    by_contra hcon
    push Not at hcon
    have hyB : y ∈ B := mem_filter.2 ⟨hy, hcon⟩
    rw [hb, card_eq_zero, filter_eq_empty_iff] at hb0
    exact hb0 (mem_product.2 ⟨hxB, hyB⟩ : (x, y) ∈ B ×ˢ B) hxy
  intro x hx y hy hxy
  have := h3 x hx y hy hxy
  by_cases h : d ≤ 2 * r x
  · exact Or.inl (final x hx y hy hxy h)
  · exact Or.inr (final y hy x hx (hs _ _ hxy) (by omega))

section
variable {V : Type*} {G : SimpleGraph V}

/-- Two different short paths with the same ends contradict the girth. -/
lemma same_path {g : ℕ} (hg : (g : ℕ∞) ≤ G.egirth) {u v : V} {p q : G.Walk u v} (hp : p.IsPath)
    (hq : q.IsPath) (h : p.length + q.length < g) : p = q := by
  by_contra hne
  obtain ⟨w, -, -, c, hc, hl⟩ := hp.exists_isCycle_length_le_add_of_ne hq hne
  have := hg.trans hc.egirth_le_length
  have : g ≤ c.length := by exact_mod_cast this
  omega

variable [Fintype V] [DecidableEq V] [DecidableRel G.Adj]

/-- Below the girth, a walk that never turns back is a path. -/
lemma nb_path {g : ℕ} (hg : (g : ℕ∞) ≤ G.egirth) : ∀ i x u v, i + 1 < g → G.Adj x u → nb G i x u v ≠ 0 →
    ∃ p : G.Walk u v, p.IsPath ∧ p.length = i ∧ x ∉ p.support := by
  intro i
  induction i with
  | zero =>
    intro x u v _ hx h
    have : u = v := by by_contra hc; exact h (by simp [nb, hc])
    subst this
    exact ⟨.nil, by simp, rfl, by simpa using hx.ne⟩
  | succ i ih =>
    intro x u v hi hx h
    obtain ⟨w, hw, h1⟩ := exists_ne_zero_of_sum_ne_zero h
    obtain ⟨hwx, hw⟩ := mem_erase.1 hw
    have hw : G.Adj u w := by simpa using hw
    obtain ⟨p, hp, hl, hu⟩ := ih u w v (by omega) hw h1
    have hP : (SimpleGraph.Walk.cons hw p).IsPath := by
      rw [SimpleGraph.Walk.cons_isPath_iff]; exact ⟨hp, hu⟩
    refine ⟨.cons hw p, hP, by simp [hl], ?_⟩
    intro hxs
    have h2 : (SimpleGraph.Walk.cons hx ((SimpleGraph.Walk.cons hw p).takeUntil x hxs)).IsCycle := by
      rw [SimpleGraph.Walk.cons_isCycle_iff]
      refine ⟨hP.takeUntil hxs, fun he => ?_⟩
      have he := SimpleGraph.Walk.edges_takeUntil_subset_edges _ hxs he
      rw [SimpleGraph.Walk.edges_cons, List.mem_cons] at he
      rcases he with he | he
      · rw [Sym2.eq_iff] at he
        rcases he with ⟨h3, -⟩ | ⟨h3, -⟩
        · exact hx.ne h3
        · exact hwx h3.symm
      · exact hu (p.snd_mem_support_of_mem_edges he)
    have h3 := hg.trans h2.egirth_le_length
    have h4 := (SimpleGraph.Walk.cons hw p).length_takeUntil_le_length hxs
    rw [SimpleGraph.Walk.length_cons] at h3 h4
    have h5 : g ≤ ((SimpleGraph.Walk.cons hw p).takeUntil x hxs).length + 1 := by exact_mod_cast h3
    omega

/-- The same, seen from one step earlier. -/
lemma nb_path' {g : ℕ} (hg : (g : ℕ∞) ≤ G.egirth) (i : ℕ) (x u v : V) (hi : i + 1 < g) (hx : G.Adj x u)
    (h : nb G i x u v ≠ 0) : ∃ p : G.Walk x v, p.IsPath ∧ p.length = i + 1 ∧ p.getVert 1 = u := by
  obtain ⟨p, hp, hl, hxp⟩ := nb_path hg i x u v hi hx h
  exact ⟨.cons hx p, by rw [SimpleGraph.Walk.cons_isPath_iff]; exact ⟨hp, hxp⟩, by simp [hl], by simp⟩

lemma nb_le_one {g : ℕ} (hg : (g : ℕ∞) ≤ G.egirth) : ∀ i x u v, 2 * i < g → G.Adj x u →
    nb G i x u v ≤ 1 := by
  intro i
  induction i with
  | zero => intro x u v _ _; simp only [nb]; split_ifs <;> omega
  | succ i ih =>
    intro x u v hi hx
    simp only [nb]
    by_contra hcon
    push Not at hcon
    obtain ⟨w, hw, hw0⟩ := exists_ne_zero_of_sum_ne_zero (show ∑ w ∈ (G.neighborFinset u).erase x, nb G i u w v ≠ 0 by omega)
    have hwa : G.Adj u w := by simpa using (mem_erase.1 hw).2
    have h1 := ih u w v (by omega) hwa
    rw [← add_sum_erase _ _ hw] at hcon
    obtain ⟨y, hy, hy0⟩ := exists_ne_zero_of_sum_ne_zero (show ∑ w ∈ ((G.neighborFinset u).erase x).erase w, nb G i u w v ≠ 0 by omega)
    obtain ⟨hyw, hy⟩ := mem_erase.1 hy
    have hya : G.Adj u y := by simpa using (mem_erase.1 hy).2
    obtain ⟨p, hp, hpl, hp1⟩ := nb_path' hg i u w v (by omega) hwa hw0
    obtain ⟨q, hq, hql, hq1⟩ := nb_path' hg i u y v (by omega) hya hy0
    have := same_path hg hp hq (by omega)
    rw [this, hq1] at hp1
    exact hyw hp1

lemma nw_path {g : ℕ} (hg : (g : ℕ∞) ≤ G.egirth) (i : ℕ) (u v : V) (hi : i < g) (h : nw G i u v ≠ 0) :
    ∃ p : G.Walk u v, p.IsPath ∧ p.length = i := by
  rcases i with _ | i
  · have : u = v := by by_contra hc; exact h (by simp [nw, hc])
    subst this; exact ⟨.nil, by simp, rfl⟩
  · obtain ⟨w, hw, h1⟩ := exists_ne_zero_of_sum_ne_zero h
    obtain ⟨p, hp, hl, -⟩ := nb_path' hg i u w v hi (by simpa using hw) h1
    exact ⟨p, hp, hl⟩

lemma nw_le_one {g : ℕ} (hg : (g : ℕ∞) ≤ G.egirth) (i : ℕ) (u v : V) (hi : 2 * i < g) : nw G i u v ≤ 1 := by
  rcases i with _ | i
  · simp only [nw]; split_ifs <;> omega
  · simp only [nw]
    by_contra hcon
    push Not at hcon
    obtain ⟨w, hw, hw0⟩ := exists_ne_zero_of_sum_ne_zero (show ∑ w ∈ G.neighborFinset u, nb G i u w v ≠ 0 by omega)
    have hwa : G.Adj u w := by simpa using hw
    have h1 := nb_le_one hg i u w v (by omega) hwa
    rw [← add_sum_erase _ _ hw] at hcon
    obtain ⟨y, hy, hy0⟩ := exists_ne_zero_of_sum_ne_zero (show ∑ w ∈ (G.neighborFinset u).erase w, nb G i u w v ≠ 0 by omega)
    obtain ⟨hyw, hy⟩ := mem_erase.1 hy
    have hya : G.Adj u y := by simpa using hy
    obtain ⟨p, hp, hpl, hp1⟩ := nb_path' hg i u w v (by omega) hwa hw0
    obtain ⟨q, hq, hql, hq1⟩ := nb_path' hg i u y v (by omega) hya hy0
    have := same_path hg hp hq (by omega)
    rw [this, hq1] at hp1
    exact hyw hp1

/-- At most one of several numbers that are at most one, at most one of them nonzero. -/
lemma sum_le_one {ι : Type*} [DecidableEq ι] (s : Finset ι) (f : ι → ℕ) (h1 : ∀ i ∈ s, f i ≤ 1)
    (h2 : ∀ i ∈ s, ∀ j ∈ s, f i ≠ 0 → f j ≠ 0 → i = j) : ∑ i ∈ s, f i ≤ 1 := by
  by_cases h : ∃ i ∈ s, f i ≠ 0
  · obtain ⟨i, hi, hi0⟩ := h
    rw [sum_eq_single_of_mem i hi fun j hj hji => by
      by_contra hj0; exact hji (h2 j hj i hi hj0 hi0)]
    exact h1 i hi
  · push Not at h
    rw [sum_eq_zero h]; omega

lemma upTo_le_one {k : ℕ} (hg : ((2 * k : ℕ) : ℕ∞) ≤ G.egirth) (m : ℕ) (hm : m < k) (u v : V) :
    upTo G m u v ≤ 1 := by
  refine sum_le_one _ _ (fun i hi => ?_) fun i hi j hj h1 h2 => ?_
  · exact nw_le_one hg i u v (by have := mem_range.1 hi; omega)
  · have hi := mem_range.1 hi
    have hj := mem_range.1 hj
    obtain ⟨p, hp, hpl⟩ := nw_path hg i u v (by omega) h1
    obtain ⟨q, hq, hql⟩ := nw_path hg j u v (by omega) h2
    have := same_path hg hp hq (by omega)
    rw [← hpl, ← hql, this]

lemma le_sum_nb {q : ℕ} (hdeg : ∀ v, q + 1 ≤ G.degree v) :
    ∀ i x u, G.Adj x u → q ^ i ≤ ∑ v, nb G i x u v := by
  intro i
  induction i with
  | zero => intro x u _; simp [nb]
  | succ i ih =>
    intro x u h
    simp only [nb]
    rw [sum_comm]
    calc q ^ (i + 1) = q * q ^ i := by ring
      _ ≤ ((G.neighborFinset u).erase x).card * q ^ i := by
          gcongr
          rw [card_erase_of_mem (by simpa using h.symm), G.card_neighborFinset_eq_degree]
          have := hdeg u; omega
      _ = ∑ w ∈ (G.neighborFinset u).erase x, q ^ i := by simp
      _ ≤ _ := sum_le_sum fun w hw => ih u w (by simpa using (mem_erase.1 hw).2)

lemma le_sum_nb_big {q : ℕ} (hdeg : ∀ v, q + 1 ≤ G.degree v) (i : ℕ) (x u : V) (h : G.Adj x u)
    (hu : q + 2 ≤ G.degree u) : q ^ (i + 1) + q ^ i ≤ ∑ v, nb G (i + 1) x u v := by
  simp only [nb]
  rw [sum_comm]
  calc q ^ (i + 1) + q ^ i = (q + 1) * q ^ i := by ring
    _ ≤ ((G.neighborFinset u).erase x).card * q ^ i := by
        gcongr
        rw [card_erase_of_mem (by simpa using h.symm), G.card_neighborFinset_eq_degree]
        omega
    _ = ∑ w ∈ (G.neighborFinset u).erase x, q ^ i := by simp
    _ ≤ _ := sum_le_sum fun w hw => le_sum_nb hdeg i u w (by simpa using (mem_erase.1 hw).2)

/-- The vertices reached from an edge. -/
def ed (G : SimpleGraph V) [DecidableRel G.Adj] (k : ℕ) (u v x : V) : ℕ :=
  ∑ i ∈ range k, nb G i v u x + ∑ i ∈ range k, nb G i u v x

lemma half_le_one {k : ℕ} (hg : ((2 * k : ℕ) : ℕ∞) ≤ G.egirth) {u v : V} (h : G.Adj u v) (x : V) :
    ∑ i ∈ range k, nb G i v u x ≤ 1 := by
  refine sum_le_one _ _ (fun i hi => ?_) fun i hi j hj h1 h2 => ?_
  · exact nb_le_one hg i v u x (by have := mem_range.1 hi; omega) h.symm
  · have hi := mem_range.1 hi
    have hj := mem_range.1 hj
    obtain ⟨p, hp, hpl, -⟩ := nb_path hg i v u x (by omega) h.symm h1
    obtain ⟨q, hq, hql, -⟩ := nb_path hg j v u x (by omega) h.symm h2
    have := same_path hg hp hq (by omega)
    rw [← hpl, ← hql, this]

lemma ed_le_one {k : ℕ} (hg : ((2 * k : ℕ) : ℕ∞) ≤ G.egirth) {u v : V} (h : G.Adj u v) (x : V) :
    ed G k u v x ≤ 1 := by
  have h1 := half_le_one hg h x
  have h2 := half_le_one hg h.symm x
  unfold ed
  by_contra hcon
  obtain ⟨i, hi, hi0⟩ := exists_ne_zero_of_sum_ne_zero (show ∑ i ∈ range k, nb G i v u x ≠ 0 by omega)
  obtain ⟨j, hj, hj0⟩ := exists_ne_zero_of_sum_ne_zero (show ∑ i ∈ range k, nb G i u v x ≠ 0 by omega)
  have hi := mem_range.1 hi
  have hj := mem_range.1 hj
  obtain ⟨p, hp, hpl, hvp⟩ := nb_path hg i v u x (by omega) h.symm hi0
  obtain ⟨q, hq, hql, hq1⟩ := nb_path' hg j u v x (by omega) h hj0
  have := same_path hg hp hq (by omega)
  refine hvp ?_
  rw [this, ← hq1]
  exact q.getVert_mem_support 1

lemma le_sum_half {q : ℕ} (hdeg : ∀ v, q + 1 ≤ G.degree v) {k : ℕ} (hk : 1 ≤ k) {u v : V} (h : G.Adj u v) :
    geo q (k - 1) ≤ ∑ x, ∑ i ∈ range k, nb G i v u x := by
  rw [sum_comm]; unfold geo; rw [show k - 1 + 1 = k by omega]
  exact sum_le_sum fun i _ => le_sum_nb hdeg i v u h.symm

lemma le_sum_half_big {q : ℕ} (hdeg : ∀ v, q + 1 ≤ G.degree v) {k : ℕ} (hk : 2 ≤ k) {u v : V} (h : G.Adj u v)
    (hu : q + 2 ≤ G.degree u) :
    geo q (k - 1) + q ^ (k - 2) ≤ ∑ x, ∑ i ∈ range k, nb G i v u x := by
  rw [sum_comm]; unfold geo
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 2 := ⟨k - 2, by omega⟩
  rw [show m + 2 - 1 + 1 = m + 1 + 1 by omega, sum_range_succ, sum_range_succ (n := m + 1),
    show m + 2 - 2 = m by omega]
  have h1 := le_sum_nb_big hdeg m v u h.symm hu
  have h2 := sum_le_sum fun i (_ : i ∈ range (m + 1)) => le_sum_nb hdeg i v u h.symm
  omega

lemma sum_ed {q : ℕ} (hdeg : ∀ v, q + 1 ≤ G.degree v) {k : ℕ} (hk : 1 ≤ k) {u v : V} (h : G.Adj u v) :
    2 * geo q (k - 1) ≤ ∑ x, ed G k u v x := by
  unfold ed; rw [sum_add_distrib]
  have h1 := le_sum_half hdeg hk h
  have h2 := le_sum_half hdeg hk h.symm
  omega

lemma ed_reach {k : ℕ} {u v x : V} (h : G.Adj u v) (h1 : ed G k u v x ≠ 0) : G.Reachable u x := by
  unfold ed at h1
  have h1 : ∑ i ∈ range k, nb G i v u x ≠ 0 ∨ ∑ i ∈ range k, nb G i u v x ≠ 0 := by omega
  rcases h1 with h1 | h1
  · obtain ⟨i, -, hi⟩ := exists_ne_zero_of_sum_ne_zero h1
    obtain ⟨p, -⟩ := nb_walk i v u x hi; exact ⟨p⟩
  · obtain ⟨i, -, hi⟩ := exists_ne_zero_of_sum_ne_zero h1
    obtain ⟨p, -⟩ := nb_walk i u v x hi; exact ⟨.cons h p⟩

end
end NearPolygons

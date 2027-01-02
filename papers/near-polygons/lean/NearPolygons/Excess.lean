import NearPolygons.Girth

/-!
# The girth problem: small gaps force a bipartite graph, and then no gap
-/

open Finset Polynomial Matrix

namespace NearPolygons

section
variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

lemma nw_walk (i : ℕ) (u v : V) (h : nw G i u v ≠ 0) : ∃ p : G.Walk u v, p.length = i := by
  rcases i with _ | i
  · have : u = v := by by_contra hc; exact h (by simp [nw, hc])
    subst this; exact ⟨.nil, rfl⟩
  · obtain ⟨w, hw, h1⟩ := exists_ne_zero_of_sum_ne_zero h
    obtain ⟨p, hp⟩ := nb_walk i u w v h1
    exact ⟨.cons (by simpa using hw) p, by simp [hp]⟩

lemma nw_zero {i : ℕ} {u v : V} (h : i < G.dist u v) : nw G i u v = 0 := by
  by_contra h0
  obtain ⟨p, hp⟩ := nw_walk i u v h0
  have := SimpleGraph.dist_le p
  omega

lemma upTo_zero {m : ℕ} {u v : V} (h : m < G.dist u v) : upTo G m u v = 0 :=
  sum_eq_zero fun i hi => nw_zero (by have := mem_range.1 hi; omega)

lemma upTo_eq_F (u v : V) (m : ℕ) : upTo G (m + 1) u v = F G (m + 1) u v + F G m u v := by
  induction m with
  | zero => simp [upTo, F, sum_range_succ, add_comm]
  | succ m ih =>
    have : upTo G (m + 2) u v = upTo G (m + 1) u v + nw G (m + 2) u v := by simp [upTo, sum_range_succ]
    rw [this, ih, show F G (m + 1 + 1) u v = F G m u v + nw G (m + 2) u v from rfl]; ring

/-- Two walks of the same length from one vertex to the ends of an edge. -/
lemma no_odd {k t : ℕ} (hg : ((2 * k : ℕ) : ℕ∞) ≤ G.egirth) (ht : t < k) {w x y : V} (hxy : G.Adj x y)
    {p : G.Walk w x} {q : G.Walk w y} (hp : p.IsPath) (hq : q.IsPath) (hpl : p.length = t) (hql : q.length = t)
    (hd : t ≤ G.dist w x) : False := by
  have hx : x ∉ q.support := by
    intro hx
    have h1 := SimpleGraph.dist_le (q.takeUntil x hx)
    have h2 := SimpleGraph.Walk.length_takeUntil_lt_length hx hxy.ne
    omega
  have h1 : (q.concat hxy.symm).IsPath := hq.concat hx hxy.symm
  have h2 := same_path hg hp h1 (by rw [SimpleGraph.Walk.length_concat]; omega)
  have h3 := congrArg SimpleGraph.Walk.length h2
  rw [SimpleGraph.Walk.length_concat] at h3
  omega

/-- **Small gaps force distances to alternate.** -/
lemma alternate {k z e : ℕ} (hk : 3 ≤ k) (hg : ((2 * k : ℕ) : ℕ∞) ≤ G.egirth) (hc : G.Connected)
    (hreg : ∀ v, G.degree v = z + 1) (hn : Fintype.card V = 2 * geo z (k - 1) + e)
    (hz : 20 * (e + 1) ^ 2 ≤ z + 1) (v x y : V) (hxy : G.Adj x y) : G.dist x v ≠ G.dist y v := by
  intro heq
  set S := univ.filter fun x => k ≤ G.dist x v with hS
  let r : V → ℕ := fun x => (S.filter fun y => G.Adj x y).card
  have hone : ∀ w, upTo G (k - 1) w v = if k ≤ G.dist w v then 0 else 1 := by
    intro w
    split_ifs with h
    · exact upTo_zero (by omega)
    · exact le_antisymm (upTo_le_one hg (k - 1) (by omega) w v) (upTo_pos hc (by omega))
  -- neighbours that are not far
  have hr : ∀ x ∈ S, r x + nw G k x v = z + 1 := by
    intro x hx
    have hx := (mem_filter.1 hx).2
    have h1 := upTo_rec hreg (k - 2) x v
    rw [show k - 2 + 1 = k - 1 by omega, show k - 2 + 2 = k by omega, upTo_zero (m := k - 2) (by omega),
      mul_zero, add_zero] at h1
    have h2 : upTo G k x v = nw G k x v := by
      have : upTo G k x v = upTo G (k - 1) x v + nw G k x v := by
        unfold upTo
        rw [show k - 1 + 1 = k by omega, sum_range_succ]
      rw [this, upTo_zero (by omega), zero_add]
    rw [h2, sum_congr rfl fun w _ => hone w] at h1
    have h3 := hreg x
    rw [← G.card_neighborFinset_eq_degree, ← card_filter_add_card_filter_not (fun w => k ≤ G.dist w v)] at h3
    have h4 : ∑ w ∈ G.neighborFinset x, (if k ≤ G.dist w v then 0 else 1)
        = ((G.neighborFinset x).filter fun w => ¬ k ≤ G.dist w v).card := by
      rw [card_filter]; exact sum_congr rfl fun w _ => by split_ifs <;> simp_all
    have h5 : r x = ((G.neighborFinset x).filter fun w => k ≤ G.dist w v).card := by
      simp only [r]; congr 1; ext w; simp only [hS, mem_filter, mem_univ, true_and, SimpleGraph.mem_neighborFinset]
      tauto
    rw [h5, ← h1, h4]; exact h3
  have hzero : ∀ x ∉ S, nw G k x v = 0 := by
    intro x hx
    have hx : G.dist x v < k := by
      by_contra h; exact hx (mem_filter.2 ⟨mem_univ _, by omega⟩)
    by_contra h0
    obtain ⟨p, hp, hpl⟩ := nw_path hg k x v (by omega) h0
    obtain ⟨q, hq, hql⟩ := hc.exists_path_of_dist x v
    have := same_path hg hp hq (by omega)
    rw [this] at hpl; omega
  have hsumnw : ∑ x ∈ S, nw G k x v = (z + 1) * z ^ (k - 1) := by
    rw [sum_subset (subset_univ S) fun x _ hx => hzero x hx, sum_congr rfl fun x _ => nw_sym hreg k x v]
    have := sum_nw_eq hreg (k - 1) v
    rwa [show k - 1 + 1 = k by omega] at this
  have hgeo : geo z (k - 1) = geo z (k - 2) + z ^ (k - 1) := by
    have := geo_succ z (k - 2)
    rwa [show k - 2 + 1 = k - 1 by omega] at this
  have hcardS : S.card = z ^ (k - 1) + e := by
    have h1 : ∑ x, upTo G (k - 1) v x = geo z (k - 1) + geo z (k - 2) := by
      have := fun x => upTo_eq_F (G := G) v x (k - 2)
      rw [show k - 2 + 1 = k - 1 by omega] at this
      rw [sum_congr rfl fun x _ => this x, sum_add_distrib, sum_F_eq hreg, sum_F_eq hreg]
    have h2 : ∑ x, upTo G (k - 1) v x = (univ.filter fun x => ¬ k ≤ G.dist x v).card := by
      rw [card_filter]
      refine sum_congr rfl fun x _ => ?_
      have : upTo G (k - 1) v x = upTo G (k - 1) x v := sum_congr rfl fun i _ => nw_sym hreg i v x
      rw [this, hone]; split_ifs <;> simp_all
    have h3 : S.card + (univ.filter fun x => ¬ k ≤ G.dist x v).card = Fintype.card V := by
      rw [← card_univ]
      exact card_filter_add_card_filter_not (s := (univ : Finset V)) (fun x => k ≤ G.dist x v)
    omega
  have hsumr : ∑ x ∈ S, r x = (z + 1) * e := by
    have h1 := sum_congr rfl hr
    rw [sum_add_distrib, hsumnw, sum_const, smul_eq_mul, hcardS] at h1
    have : (z ^ (k - 1) + e) * (z + 1) = (z + 1) * e + (z + 1) * z ^ (k - 1) := by ring
    omega
  have hpair : ∀ x ∈ S, ∀ y ∈ S, G.Adj x y → nw G k x v + nw G k y v ≤ z + 1 := by
    intro x hx y hy hxy
    have hx := (mem_filter.1 hx).2
    obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
    rw [nw_sym hreg _ x v, nw_sym hreg _ y v]
    simp only [nw]
    rw [← sum_add_distrib, ← hreg v, ← G.card_neighborFinset_eq_degree, card_eq_sum_ones]
    refine sum_le_sum fun u hu => ?_
    have hu : G.Adj v u := by simpa using hu
    have h1 := nb_le_one hg m v u x (by omega) hu
    have h2 := nb_le_one hg m v u y (by omega) hu
    by_contra hcon
    obtain ⟨p, hp, hpl, -⟩ := nb_path hg m v u x (by omega) hu (by omega)
    obtain ⟨q, hq, hql, -⟩ := nb_path hg m v u y (by omega) hu (by omega)
    refine no_odd hg (by omega) hxy hp hq hpl hql ?_
    have := hc.dist_triangle (u := x) (v := u) (w := v)
    rw [SimpleGraph.dist_eq_one_iff_adj.2 hu.symm, G.dist_comm (u := x) (v := u)] at this
    omega
  rcases lt_or_ge (G.dist x v) k with hlt | hge
  · obtain ⟨p, hp, hpl⟩ := hc.exists_path_of_dist v x
    obtain ⟨q, hq, hql⟩ := hc.exists_path_of_dist v y
    rw [G.dist_comm] at hpl hql
    exact no_odd hg hlt hxy hp hq hpl (by rw [hql, heq]) (by rw [G.dist_comm])
  have hxS : x ∈ S := mem_filter.2 ⟨mem_univ _, hge⟩
  have hyS : y ∈ S := mem_filter.2 ⟨mem_univ _, heq ▸ hge⟩
  have key : ∀ x ∈ S, ∀ y ∈ S, G.dist x v = G.dist y v → r x = z + 1 → 2 * r y < z + 1 → False := by
    intro x hx y hy hd h1 h2
    have h3 := hr x hx
    have h4 := hr y hy
    have h5 : k < G.dist x v := by
      refine lt_of_le_of_ne (mem_filter.1 hx).2 fun h => ?_
      have := nw_pos hc x v
      rw [← h] at this; omega
    have h6 := nw_zero (G := G) (i := k) (u := y) (v := v) (by omega)
    omega
  rcases count_edges S G.Adj (fun _ _ h => h.symm) r (fun _ _ => rfl) hz
    (fun x hx => by have := hr x hx; omega) hsumr
    (fun x hx y hy h => by have a1 := hpair x hx y hy h; have a2 := hr x hx; have a3 := hr y hy; omega)
    x hxS y hyS hxy with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact key x hxS y hyS heq h1 h2
  · exact key y hyS x hxS heq.symm h1 h2

end

/-- **The girth problem.** Fix `k ≥ 4` and `C`. For all large `d`, a graph with all degrees at least `d`
and girth at least `2k` which has at most (bipartite Moore bound) `+ C` vertices has exactly as many
vertices as the bipartite Moore bound, and then `k` is 4 or 6. -/
theorem girth_near {k : ℕ} (hk : 4 ≤ k) (C : ℕ) :
    ∃ d₀, ∀ {V : Type*} [Fintype V] [Nonempty V] (G : SimpleGraph V) [DecidableRel G.Adj] (d : ℕ), d₀ ≤ d →
      (∀ v, d ≤ G.degree v) → ((2 * k : ℕ) : ℕ∞) ≤ G.egirth →
      Fintype.card V ≤ bipartiteMoore d k + C →
      Fintype.card V = bipartiteMoore d k ∧ (k = 4 ∨ k = 6) := by
  choose! Zf _ hZf using fun (f : ℕ) (hf : 1 ≤ f) => common hk f hf
  obtain ⟨Z₀, -, hZ₀⟩ := common_exact hk
  refine ⟨max ((range (C + 1)).sup Zf) (20 * (C + 1) ^ 2) + 2 + Z₀, ?_⟩
  intro V _ _ G _ d hd hdeg hg hcard
  classical
  obtain ⟨z, rfl⟩ : ∃ z, d = z + 1 := ⟨d - 1, by omega⟩
  rw [bipartiteMoore_eq (by omega)] at *
  have hz1 : (range (C + 1)).sup Zf ≤ z := by
    have := le_max_left ((range (C + 1)).sup Zf) (20 * (C + 1) ^ 2); omega
  have hz2 : 20 * (C + 1) ^ 2 ≤ z := by
    have := le_max_right ((range (C + 1)).sup Zf) (20 * (C + 1) ^ 2); omega
  have hzC : C < z := by nlinarith
  have hgeo : geo z (k - 1) = geo z (k - 2) + z ^ (k - 1) := by
    have := geo_succ z (k - 2)
    rwa [show k - 2 + 1 = k - 1 by omega] at this
  have hzk : z ≤ z ^ (k - 2) := Nat.le_self_pow (by omega) z
  have hzk' : z ^ (k - 2) ≤ z ^ (k - 1) := Nat.pow_le_pow_right (by omega) (by omega)
  have hnb : ∀ u, ∃ v, G.Adj u v := by
    intro u
    have : 0 < (G.neighborFinset u).card := by
      rw [G.card_neighborFinset_eq_degree]; have := hdeg u; omega
    obtain ⟨v, hv⟩ := card_pos.1 this
    exact ⟨v, by simpa using hv⟩
  have hedn : ∀ {u v}, G.Adj u v → ∑ x, ed G k u v x ≤ Fintype.card V := by
    intro u v h
    calc _ ≤ ∑ _x : V, 1 := sum_le_sum fun x _ => ed_le_one hg h x
      _ = _ := by simp
  have hge : 2 * geo z (k - 1) ≤ Fintype.card V := by
    obtain ⟨u⟩ := ‹Nonempty V›
    obtain ⟨v, h⟩ := hnb u
    exact (sum_ed hdeg (by omega) h).trans (hedn h)
  have hreg : ∀ v, G.degree v = z + 1 := by
    intro u
    by_contra hne
    obtain ⟨v, h⟩ := hnb u
    have h1 := le_sum_half_big hdeg (k := k) (by omega) h (by have := hdeg u; omega)
    have h2 := le_sum_half hdeg (k := k) (by omega) h.symm
    have h3 := hedn h
    unfold ed at h3; rw [sum_add_distrib] at h3
    omega
  have hc : G.Connected := by
    refine ⟨fun u w => ?_⟩
    by_contra hun
    obtain ⟨v, h⟩ := hnb u
    obtain ⟨t, h'⟩ := hnb w
    have h1 := sum_ed hdeg (k := k) (by omega) h
    have h2 := sum_ed hdeg (k := k) (by omega) h'
    have h3 : ∑ x, (ed G k u v x + ed G k w t x) ≤ ∑ _x : V, 1 := by
      refine sum_le_sum fun x _ => ?_
      have a1 := ed_le_one hg h x
      have a2 := ed_le_one hg h' x
      by_contra hcon
      exact hun ((ed_reach (k := k) (x := x) h (by omega)).trans (ed_reach (k := k) (x := x) h' (by omega)).symm)
    rw [sum_add_distrib] at h3
    simp only [sum_const, card_univ, smul_eq_mul, mul_one] at h3
    omega
  obtain ⟨e, he⟩ : ∃ e, Fintype.card V = 2 * geo z (k - 1) + e := ⟨Fintype.card V - 2 * geo z (k - 1), by omega⟩
  have heC : e ≤ C := by omega
  have hez : 20 * (e + 1) ^ 2 ≤ z + 1 := by
    have : 20 * (e + 1) ^ 2 ≤ 20 * (C + 1) ^ 2 := by gcongr
    omega
  obtain ⟨v₀⟩ := ‹Nonempty V›
  let c : V → Bool := fun x => decide (G.dist x v₀ % 2 = 1)
  have hcol : ∀ u v, G.Adj u v → c u ≠ c v := by
    intro u v h
    have h1 := alternate (by omega) hg hc hreg he hez v₀ u v h
    have h2 := hc.dist_triangle (u := u) (v := v) (w := v₀)
    have h3 := hc.dist_triangle (u := v) (v := u) (w := v₀)
    rw [SimpleGraph.dist_eq_one_iff_adj.2 h] at h2
    rw [SimpleGraph.dist_eq_one_iff_adj.2 h.symm] at h3
    simp only [c, ne_eq, decide_eq_decide]; omega
  have hFJ : ∀ u v, (F G (k - 1) u v : ℤ) ≤ Jc k c u v := by
    intro u v
    by_cases h0 : F G (k - 1) u v = 0
    · rw [h0]; simp only [Jc, of_apply]; split_ifs <;> simp
    · obtain ⟨l, j, e, hnw⟩ := F_exists u v _ h0
      have h1 := nw_colour hcol l u v hnw
      have h2 : Jc k c u v = 1 := by
        simp only [Jc, of_apply]
        rw [h1, show (k - 1) % 2 = l % 2 by omega]; simp
      rw [h2]
      exact_mod_cast (F_le_upTo u v (k - 1)).trans (upTo_le_one hg (k - 1) (by omega) u v)
  suffices hmain : Fintype.card V = 2 * geo z (k - 1) from
    ⟨hmain, hZ₀ (G := G) (z := z) (c := c) (s := 1) (by omega) (by simp) hreg hcol
      (by omega) (fun u v => by have := hFJ u v; linarith) hmain⟩
  by_contra hne
  have h2n := side hreg hcol true
  obtain ⟨f, hf⟩ : ∃ f, Fintype.card V = 2 * geo z (k - 1) + 2 * f :=
    ⟨(univ.filter fun v => c v = true).card - geo z (k - 1), by omega⟩
  have hf1 : 1 ≤ f := by omega
  have hfC : f ∈ range (C + 1) := mem_range.2 (by omega)
  obtain ⟨u, hu⟩ := hZf f hf1 (G := G) (z := z) (c := c) (s := 1) ((le_sup hfC).trans hz1) (by simp) hreg hcol
    (by omega) (fun u v => by have := hFJ u v; linarith)
    (by rw [hf]; push_cast; ring)
  have huu := hu u
  rw [ite_eq_left rfl] at huu
  rcases Nat.mod_two_eq_zero_or_one (k - 1) with hp | hp
  · have hJ : Jc k c u u = 1 := by simp [Jc, hp]
    have h1 := nw_le_F (G := G) u u 0 ((k - 1) / 2)
    rw [show 0 + 2 * ((k - 1) / 2) = k - 1 by omega] at h1
    have h2 : nw G 0 u u = 1 := by simp [nw]
    rw [hJ] at huu; omega
  · have hJ : Jc k c u u = 0 := by simp [Jc, hp]
    rw [hJ] at huu; omega

end NearPolygons

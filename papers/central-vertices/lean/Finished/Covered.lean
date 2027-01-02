import Finished.Cover
import Finished.Swap

/-!
# Failures covered by few vertices: a Moore graph, or one edge swap, or more failures

Let a set `Q` with `2|Q| ≤ k + 1` meet every wrong pair. Then `G` is a Moore graph with the edges
inside `Q` changed. If the change is not trivial, at least `4k - 6` vertices are unfinished, and with
exactly `4k - 6` the change is one edge swap.
-/

namespace Finished

open Finset SimpleGraph Classical

set_option linter.unusedSectionVars false

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} {k : ℕ}

/-- `repair` with few covering vertices: the private neighbours exist automatically -/
theorem repair_few (hr : G.IsRegularOfDegree k) (hn : Fintype.card V = k ^ 2 + 1)
    (Q : Finset V) (hq : 2 * Q.card ≤ k + 1) (hQ : ∀ x, x ∉ Q → ∀ y, y ∉ Q → M G k x y = 0) :
    ∃ H : SimpleGraph V, H.IsRegularOfDegree k ∧ (∀ x, Fin H x) ∧
      ∀ x y, x ∉ Q ∨ y ∉ Q → (H.Adj x y ↔ G.Adj x y) := by
  refine repair hr hn Q hQ fun h hh => ?_
  by_contra c; push Not at c
  choose! f f1 f2 f3 using c
  have i1 : ((G.neighborFinset h) \ Q).card ≤ (Q.erase h).card := by
    refine card_le_card_of_injOn f (fun z hz => ?_) fun z hz w hw e => ?_
    · simp only [coe_sdiff, Set.mem_sdiff, mem_coe, mem_neighborFinset] at hz
      exact mem_coe.2 (mem_erase.2 ⟨f3 z hz.2 hz.1.symm, f1 z hz.2 hz.1.symm⟩)
    · simp only [coe_sdiff, Set.mem_sdiff, mem_coe, mem_neighborFinset] at hz hw
      by_contra hzw
      have hne := f3 z hz.2 hz.1.symm
      have h0 := hQ z hz.2 w hw.2
      unfold M at h0
      simp only [hzw, ite_false] at h0
      have : ∑ v ∈ {h, f z}, a G z v * a G v w ≤ ∑ v, a G z v * a G v w :=
        sum_le_sum_of_subset_of_nonneg (subset_univ _) fun v _ _ =>
          mul_nonneg (a_nonneg G z v) (a_nonneg G v w)
      rw [sum_pair hne.symm, a_adj G hz.1.symm, a_adj G hw.1, a_adj G (f2 z hz.2 hz.1.symm),
        e, a_adj G (f2 w hw.2 hw.1.symm).symm] at this
      have := a_nonneg G z w
      lia
  have i2 : (G.neighborFinset h ∩ Q).card ≤ (Q.erase h).card := by
    refine card_le_card fun z hz => ?_
    rw [mem_inter, mem_neighborFinset] at hz
    exact mem_erase.2 ⟨hz.1.ne', hz.2⟩
  have i3 := card_sdiff_add_card_inter (G.neighborFinset h) Q
  rw [card_neighborFinset_eq_degree, hr h] at i3
  rw [card_erase_of_mem hh] at i1 i2
  have := card_pos.2 ⟨h, hh⟩
  lia

section change
variable {H : SimpleGraph V}

/-- the vertices whose neighbourhoods differ -/
noncomputable def Ch (G H : SimpleGraph V) : Finset V :=
  univ.filter fun h => ∃ w, ¬ (H.Adj h w ↔ G.Adj h w)

theorem mem_Ch {h : V} : h ∈ Ch G H ↔ ∃ w, ¬ (H.Adj h w ↔ G.Adj h w) := by simp [Ch]

theorem same {x y : V} (h : x ∉ Ch G H ∨ y ∉ Ch G H) : H.Adj x y ↔ G.Adj x y := by
  rcases h with h | h
  · by_contra c; exact h (mem_Ch.2 ⟨y, c⟩)
  · by_contra c; exact h (mem_Ch.2 ⟨x, by rwa [H.adj_comm, G.adj_comm]⟩)

variable (hr : G.IsRegularOfDegree k) (hH : H.IsRegularOfDegree k)
include hr hH

/-- a changed vertex has lost a neighbour and gained one -/
theorem lost_gained {h : V} (hh : h ∈ Ch G H) :
    (∃ w ∈ Ch G H, H.Adj h w ∧ ¬ G.Adj h w) ∧ ∃ u ∈ Ch G H, G.Adj h u ∧ ¬ H.Adj h u := by
  have hc : (H.neighborFinset h).card = (G.neighborFinset h).card := by
    rw [card_neighborFinset_eq_degree, card_neighborFinset_eq_degree, hr h, hH h]
  have hne : H.neighborFinset h ≠ G.neighborFinset h := by
    intro e
    obtain ⟨w, hw⟩ := mem_Ch.1 hh
    exact hw (by rw [← mem_neighborFinset, ← mem_neighborFinset, e])
  have mem : ∀ w, ¬ (H.Adj h w ↔ G.Adj h w) → w ∈ Ch G H := fun w c => by
    by_contra c'; exact c (same (Or.inr c'))
  constructor
  · by_contra c; push Not at c
    refine hne (eq_of_subset_of_card_le (fun w hw => ?_) hc.ge)
    rw [mem_neighborFinset] at hw ⊢
    by_contra c'; exact c' (c w (mem w (by tauto)) hw)
  · by_contra c; push Not at c
    refine hne (eq_of_subset_of_card_le (fun w hw => ?_) hc.le).symm
    rw [mem_neighborFinset] at hw ⊢
    by_contra c'; exact c' (c w (mem w (by tauto)) hw)

theorem four {h : V} (hh : h ∈ Ch G H) : 4 ≤ (Ch G H).card := by
  obtain ⟨⟨w, hw, w1, w2⟩, u, hu, u1, u2⟩ := lost_gained hr hH hh
  have hwu : w ≠ u := by rintro rfl; exact w2 u1
  have mk : ∀ x ∈ Ch G H, x ≠ h → x ≠ w → x ≠ u → 4 ≤ (Ch G H).card := by
    intro x hx n1 n2 n3
    have : ({x, h, w, u} : Finset V).card = 4 := by
      rw [card_insert_of_notMem (by simp [n1, n2, n3]), card_insert_of_notMem (by simp [w1.ne, u1.ne]),
        card_pair hwu]
    rw [← this]
    exact card_le_card (by intro z; simp only [mem_insert, mem_singleton]; rintro (rfl | rfl | rfl | rfl) <;> assumption)
  obtain ⟨-, x, hx, x1, x2⟩ := lost_gained hr hH hw
  by_cases e : x = u
  · subst e
    obtain ⟨⟨y, hy, y1, y2⟩, -⟩ := lost_gained hr hH hu
    exact mk y hy (by rintro rfl; exact y2 u1.symm) (by rintro rfl; exact y2 x1.symm) y1.ne'
  · exact mk x hx (by rintro rfl; exact x2 w1.symm) x1.ne' e

/-- unchanged neighbours of `h` with no other changed neighbour -/
noncomputable def Pr (G H : SimpleGraph V) (h : V) : Finset V :=
  univ.filter fun z => z ∉ Ch G H ∧ H.Adj z h ∧ ∀ h' ∈ Ch G H, H.Adj z h' → h' = h

omit hr hH in
theorem mem_Pr {h z : V} :
    z ∈ Pr G H h ↔ z ∉ Ch G H ∧ H.Adj z h ∧ ∀ h' ∈ Ch G H, H.Adj z h' → h' = h := by simp [Pr]

variable (hn : Fintype.card V = k ^ 2 + 1) (hM : ∀ x, Fin H x)
include hn hM

theorem Pr_unf {h z : V} (hh : h ∈ Ch G H) (hz : z ∈ Pr G H h) : ¬ Fin G z := by
  obtain ⟨⟨w, hw, w1, w2⟩, -⟩ := lost_gained hr hH hh
  obtain ⟨z1, z2, z3⟩ := mem_Pr.1 hz
  intro hf
  rcases hf w (by rintro rfl; exact z1 hw) with e | ⟨v, e1, e2⟩
  · exact w1.ne (z3 w hw ((same (Or.inl z1)).2 e)).symm
  · have e1' := (same (Or.inl z1)).2 e1
    by_cases hv : v ∈ Ch G H
    · rw [z3 v hv e1'] at e2; exact w2 e2
    · have e2' := (same (Or.inl hv)).2 e2
      have : v = h := one_walk hH hn (hM z) (by rintro rfl; exact z1 hw) e1' e2' z2 w1
      exact hv (this ▸ hh)

theorem Ch_unf {h : V} (hh : h ∈ Ch G H) (hp : ∀ w ∈ Ch G H, (Pr G H w).Nonempty) : ¬ Fin G h := by
  obtain ⟨⟨w, hw, w1, w2⟩, -⟩ := lost_gained hr hH hh
  obtain ⟨z, hz⟩ := hp w hw
  obtain ⟨z1, z2, z3⟩ := mem_Pr.1 hz
  intro hf
  have hzh : z ≠ h := by rintro rfl; exact z1 hh
  rcases hf z hzh with e | ⟨v, e1, e2⟩
  · exact w1.ne (z3 h hh ((same (Or.inl z1)).2 e.symm))
  · have e2' := (same (Or.inr z1)).2 e2
    by_cases hv : v ∈ Ch G H
    · rw [z3 v hv e2'.symm] at e1; exact w2 e1
    · have e1' := (same (Or.inr hv)).2 e1
      have : v = w := one_walk hH hn (hM h) hzh.symm e1' e2' w1 z2.symm
      exact hv (this ▸ hw)

omit hr in
/-- if `W` holds every changed neighbour of `h`, and its common neighbour with every other changed
vertex, then `h` has at least `k - |W|` private neighbours -/
theorem Pr_card {h : V} (W : Finset V) (hW : ∀ h' ∈ Ch G H, h' ≠ h →
    (H.Adj h h' ∧ h' ∈ W) ∨ ∃ m ∈ W, H.Adj h m ∧ H.Adj m h') : k ≤ (Pr G H h).card + W.card := by
  rw [← hH h, ← card_neighborFinset_eq_degree]
  refine (card_le_card fun z hz => ?_).trans (card_union_le _ _)
  rw [mem_neighborFinset] at hz
  rw [mem_union]
  by_contra c; push Not at c
  obtain ⟨c1, c2⟩ := c
  by_cases hzS : z ∈ Ch G H
  · rcases hW z hzS hz.ne' with e | ⟨m, -, e1, e2⟩
    · exact c2 e.2
    · exact no_tri hH hn (hM m) e1.symm e2 hz
  · have : ∃ h' ∈ Ch G H, H.Adj z h' ∧ h' ≠ h := by
      by_contra c3; push Not at c3; exact c1 (mem_Pr.2 ⟨hzS, hz.symm, c3⟩)
    obtain ⟨h', h1, h2, h3⟩ := this
    rcases hW h' h1 h3 with e | ⟨m, m1, e1, e2⟩
    · exact no_tri hH hn (hM z) hz.symm h2 e.1
    · exact c2 (one_walk hH hn (hM h) h3.symm hz h2 e1 e2 ▸ m1)

omit hr in
theorem Pr_card' {h : V} (hh : h ∈ Ch G H) : k + 1 ≤ (Pr G H h).card + (Ch G H).card := by
  have : ∀ h' : V, ∃ m, h' ≠ h → (H.Adj h h' ∧ m = h') ∨ (H.Adj h m ∧ H.Adj m h') := by
    intro h'
    by_cases e : h' = h
    · exact ⟨h, fun c => absurd e c⟩
    · rcases hM h h' e with e1 | ⟨m, e1, e2⟩
      · exact ⟨h', fun _ => Or.inl ⟨e1, rfl⟩⟩
      · exact ⟨m, fun _ => Or.inr ⟨e1, e2⟩⟩
  choose f hf using this
  have h1 := Pr_card (G := G) hH hn hM (h := h) (((Ch G H).erase h).image f) fun h' h1 h2 => by
    have hm : f h' ∈ ((Ch G H).erase h).image f := mem_image_of_mem f (mem_erase.2 ⟨h2, h1⟩)
    rcases hf h' h2 with e | e
    · exact Or.inl ⟨e.1, e.2 ▸ hm⟩
    · exact Or.inr ⟨_, hm, e⟩
  have h2 := card_image_le (s := (Ch G H).erase h) (f := f)
  rw [card_erase_of_mem hh] at h2
  have := card_pos.2 ⟨h, hh⟩
  lia

/-- the changed vertices and their private neighbours are all unfinished -/
theorem count (p : ℕ) (hp0 : 0 < p) (hp : ∀ h ∈ Ch G H, p ≤ (Pr G H h).card) :
    (Ch G H).card * (p + 1) ≤ (B G).card := by
  have hd : Disjoint ((Ch G H).biUnion (Pr G H)) (Ch G H) := by
    rw [Finset.disjoint_left]; intro z hz
    obtain ⟨h, _, h2⟩ := mem_biUnion.1 hz; exact (mem_Pr.1 h2).1
  have h1 : ((Ch G H).biUnion (Pr G H)).card = ∑ h ∈ Ch G H, (Pr G H h).card := by
    refine card_biUnion fun h _ h' hh' hne => ?_
    refine Finset.disjoint_left.2 fun z hz hz' => ?_
    exact hne ((mem_Pr.1 hz).2.2 h' hh' (mem_Pr.1 hz').2.1).symm
  have h2 : (Ch G H).card * p ≤ ∑ h ∈ Ch G H, (Pr G H h).card := by
    rw [← smul_eq_mul]; exact card_nsmul_le_sum _ _ _ hp
  have h3 : (Ch G H).biUnion (Pr G H) ∪ Ch G H ⊆ B G := by
    intro z hz
    rw [mem_B]
    rcases mem_union.1 hz with h | h
    · obtain ⟨h, h1, h2⟩ := mem_biUnion.1 h; exact Pr_unf hr hH hn hM h1 h2
    · exact Ch_unf hr hH hn hM h fun w hw => card_pos.1 (hp0.trans_le (hp w hw))
  have h4 := card_le_card h3
  rw [card_union_of_disjoint hd, h1] at h4
  nlinarith

theorem count' (h1 : (Ch G H).card < k + 1) :
    (Ch G H).card * (k + 2 - (Ch G H).card) ≤ (B G).card := by
  have := count hr hH hn hM (k + 1 - (Ch G H).card) (by lia) fun h hh => by
    have := Pr_card' (G := G) hH hn hM hh; lia
  rwa [show k + 1 - (Ch G H).card + 1 = k + 2 - (Ch G H).card by lia] at this

omit hn hM in
/-- four changed vertices: one edge swap -/
theorem is_swap (h4 : (Ch G H).card = 4) : ∃ a b c d, H.Adj a b ∧ H.Adj c d ∧ ¬ H.Adj a c ∧
    ¬ H.Adj b d ∧ Ch G H = {a, b, c, d} ∧ G = swap H a b c d := by
  obtain ⟨x, hx⟩ : (Ch G H).Nonempty := card_pos.1 (by lia)
  obtain ⟨⟨y, hy, y1, y2⟩, z, hz, z1, z2⟩ := lost_gained hr hH hx
  have hyz : y ≠ z := by rintro rfl; exact y2 z1
  have h3 : ({x, y, z} : Finset V).card = 3 := by
    rw [card_insert_of_notMem (by simp [y1.ne, z1.ne]), card_pair hyz]
  obtain ⟨w, hw, hw'⟩ : ∃ w ∈ Ch G H, w ∉ ({x, y, z} : Finset V) := by
    by_contra c; push Not at c; have := card_le_card (show Ch G H ⊆ _ from c); lia
  simp only [mem_insert, mem_singleton, not_or] at hw'
  obtain ⟨n1, n2, n3⟩ := hw'
  have hS : Ch G H = {x, y, z, w} := by
    symm
    refine eq_of_subset_of_card_le (fun t => ?_) ?_
    · simp only [mem_insert, mem_singleton]; rintro (rfl | rfl | rfl | rfl) <;> assumption
    · rw [h4, card_insert_of_notMem (by simp [y1.ne, z1.ne, Ne.symm n1]),
        card_insert_of_notMem (by simp [hyz, Ne.symm n2]), card_pair (Ne.symm n3)]
  let e : V → V → ℤ := fun s t => a G s t - a H s t
  have e0 : ∀ s t, s ∉ Ch G H ∨ t ∉ Ch G H → e s t = 0 := by
    intro s t h; simp only [e, a, same h]; ring
  have er : ∀ s, e s x + (e s y + (e s z + e s w)) = 0 := by
    intro s
    have : ∑ t ∈ Ch G H, e s t = 0 := by
      rw [sum_subset (subset_univ _) fun t _ ht => e0 s t (Or.inr ht)]
      simp only [e, sum_sub_distrib, deg hH, deg hr, sub_self]
    rw [← this, hS, sum_insert (by simp [y1.ne, z1.ne, Ne.symm n1]),
      sum_insert (by simp [hyz, Ne.symm n2]), sum_pair (Ne.symm n3)]
  have es : ∀ s t, e s t = e t s := fun s t => by simp only [e]; rw [a_symm H, a_symm G]
  have ed : ∀ s, e s s = 0 := fun s => by simp [e, a_self]
  have v1 : e x y = -1 := by simp [e, a, y1, y2]
  have v2 : e x z = 1 := by simp [e, a, z1, z2]
  have r1 := er x; have r2 := er y; have r3 := er z; have r4 := er w
  rw [ed] at r1 r2 r3 r4
  rw [es y x] at r2
  rw [es z x, es z y] at r3
  rw [es w x, es w y, es w z] at r4
  have v3 : e x w = 0 := by lia
  have v4 : e y z = 0 := by lia
  have v5 : e y w = 1 := by lia
  have v6 : e z w = -1 := by lia
  have neg : ∀ s t, e s t = -1 → H.Adj s t ∧ ¬ G.Adj s t := by
    intro s t h; simp only [e, a] at h
    by_cases h1 : H.Adj s t <;> by_cases h2 : G.Adj s t <;> simp_all
  have pos : ∀ s t, e s t = 1 → G.Adj s t ∧ ¬ H.Adj s t := by
    intro s t h; simp only [e, a] at h
    by_cases h1 : H.Adj s t <;> by_cases h2 : G.Adj s t <;> simp_all
  have zer : ∀ s t, e s t = 0 → (G.Adj s t ↔ H.Adj s t) := by
    intro s t h; simp only [e, a] at h
    by_cases h1 : H.Adj s t <;> by_cases h2 : G.Adj s t <;> simp_all
  refine ⟨x, y, z, w, y1, (neg _ _ v6).1, z2, (pos _ _ v5).2, hS, ?_⟩
  have sym : ∀ s t, (G.Adj s t ↔ (swap H x y z w).Adj s t) → (G.Adj t s ↔ (swap H x y z w).Adj t s) :=
    fun s t h => by rw [G.adj_comm, h, SimpleGraph.adj_comm]
  have q0 : ∀ s t, e s t = 0 → s(s, t) ≠ s(x, y) → s(s, t) ≠ s(z, w) → s(s, t) ≠ s(x, z) →
      s(s, t) ≠ s(y, w) → (G.Adj s t ↔ (swap H x y z w).Adj s t) := by
    intro s t h h1 h2 h3 h4
    rw [zer s t h]; simp only [swap]
    exact ⟨fun c => ⟨c.ne, Or.inl ⟨c, h1, h2⟩⟩, fun c => by tauto⟩
  have d1 := y1.ne; have d2 := z1.ne; have d3 := (neg _ _ v6).1.ne; have d4 := (pos _ _ v5).1.ne
  have pxy : G.Adj x y ↔ (swap H x y z w).Adj x y := by
    have := (neg _ _ v1).2; simp only [swap, ne_eq, Sym2.eq_iff]; tauto
  have pzw : G.Adj z w ↔ (swap H x y z w).Adj z w := by
    have := (neg _ _ v6).2; simp only [swap, ne_eq, Sym2.eq_iff]; tauto
  have pxz : G.Adj x z ↔ (swap H x y z w).Adj x z := by
    have := (pos _ _ v2).1; simp only [swap]; tauto
  have pyw : G.Adj y w ↔ (swap H x y z w).Adj y w := by
    have := (pos _ _ v5).1; simp only [swap]; tauto
  ext s t
  by_cases h1 : s(s, t) = s(x, y)
  · rcases Sym2.eq_iff.1 h1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exacts [pxy, sym _ _ pxy]
  by_cases h2 : s(s, t) = s(z, w)
  · rcases Sym2.eq_iff.1 h2 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exacts [pzw, sym _ _ pzw]
  by_cases h3 : s(s, t) = s(x, z)
  · rcases Sym2.eq_iff.1 h3 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exacts [pxz, sym _ _ pxz]
  by_cases h4 : s(s, t) = s(y, w)
  · rcases Sym2.eq_iff.1 h4 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exacts [pyw, sym _ _ pyw]
  refine q0 s t ?_ h1 h2 h3 h4
  by_cases hst : s ∈ Ch G H ∧ t ∈ Ch G H
  · rw [hS] at hst
    simp only [mem_insert, mem_singleton] at hst
    obtain ⟨hs, ht⟩ := hst
    rcases hs with rfl | rfl | rfl | rfl <;> rcases ht with rfl | rfl | rfl | rfl <;>
      first
      | exact ed _
      | exact v3
      | exact v4
      | (rw [es]; first | exact v3 | exact v4)
      | (exfalso; simp [Sym2.eq_swap] at h1 h2 h3 h4)
  · exact e0 s t (by tauto)

/-- a swap along a path spoils more vertices -/
theorem path_swap (hk : 3 ≤ k) {a b c d : V} (hS : Ch G H = {a, b, c, d}) (h4 : (Ch G H).card = 4)
    (ab : H.Adj a b) (cd : H.Adj c d) (ad : H.Adj a d) (hbc : b ≠ c) : 4 * (k - 1) ≤ (B G).card := by
  obtain ⟨m, hm⟩ : ∃ m, (H.Adj b c ∧ m = a) ∨ (H.Adj b m ∧ H.Adj m c) := by
    rcases hM b c hbc.symm with e | ⟨m, e⟩
    exacts [⟨a, Or.inl ⟨e, rfl⟩⟩, ⟨m, Or.inr e⟩]
  have two : ∀ h ∈ Ch G H, ∃ W : Finset V, W.card ≤ 2 ∧ ∀ h' ∈ Ch G H, h' ≠ h →
      (H.Adj h h' ∧ h' ∈ W) ∨ ∃ m ∈ W, H.Adj h m ∧ H.Adj m h' := by
    intro h hh
    rw [hS] at hh ⊢
    simp only [mem_insert, mem_singleton] at hh
    rcases hh with rfl | rfl | rfl | rfl
    · refine ⟨{b, d}, card_le_two, ?_⟩
      simp only [mem_insert, mem_singleton]
      rintro h' (rfl | rfl | rfl | rfl) hne
      · exact absurd rfl hne
      · exact Or.inl ⟨ab, by simp⟩
      · exact Or.inr ⟨d, by simp, ad, cd.symm⟩
      · exact Or.inl ⟨ad, by simp⟩
    · rcases hm with ⟨e, -⟩ | ⟨e1, e2⟩
      · refine ⟨{a, c}, card_le_two, ?_⟩
        simp only [mem_insert, mem_singleton]
        rintro h' (rfl | rfl | rfl | rfl) hne
        · exact Or.inl ⟨ab.symm, by simp⟩
        · exact absurd rfl hne
        · exact Or.inl ⟨e, by simp⟩
        · exact Or.inr ⟨a, by simp, ab.symm, ad⟩
      · refine ⟨{a, m}, card_le_two, ?_⟩
        simp only [mem_insert, mem_singleton]
        rintro h' (rfl | rfl | rfl | rfl) hne
        · exact Or.inl ⟨ab.symm, by simp⟩
        · exact absurd rfl hne
        · exact Or.inr ⟨m, by simp, e1, e2⟩
        · exact Or.inr ⟨a, by simp, ab.symm, ad⟩
    · rcases hm with ⟨e, -⟩ | ⟨e1, e2⟩
      · refine ⟨{d, b}, card_le_two, ?_⟩
        simp only [mem_insert, mem_singleton]
        rintro h' (rfl | rfl | rfl | rfl) hne
        · exact Or.inr ⟨d, by simp, cd, ad.symm⟩
        · exact Or.inl ⟨e.symm, by simp⟩
        · exact absurd rfl hne
        · exact Or.inl ⟨cd, by simp⟩
      · refine ⟨{d, m}, card_le_two, ?_⟩
        simp only [mem_insert, mem_singleton]
        rintro h' (rfl | rfl | rfl | rfl) hne
        · exact Or.inr ⟨d, by simp, cd, ad.symm⟩
        · exact Or.inr ⟨m, by simp, e2.symm, e1.symm⟩
        · exact absurd rfl hne
        · exact Or.inl ⟨cd, by simp⟩
    · refine ⟨{a, c}, card_le_two, ?_⟩
      simp only [mem_insert, mem_singleton]
      rintro h' (rfl | rfl | rfl | rfl) hne
      · exact Or.inl ⟨ad.symm, by simp⟩
      · exact Or.inr ⟨a, by simp, ad.symm, ab⟩
      · exact Or.inl ⟨cd.symm, by simp⟩
      · exact absurd rfl hne
  have := count hr hH hn hM (k - 2) (by lia) fun h hh => by
    obtain ⟨W, h1, h2⟩ := two h hh
    have := Pr_card (G := G) hH hn hM W h2; lia
  rw [h4] at this
  rwa [show k - 2 + 1 = k - 1 by lia] at this

end change

/-- **Covered failures, exactly.** Let `Q` meet every wrong pair, `2|Q| ≤ k + 1`, `k ≥ 10`. Then every
vertex is finished, or `G` is a Moore graph after one edge swap (and has exactly `4k - 6` unfinished
vertices), or `G` has more than `4k - 6` unfinished vertices. -/
theorem covered_exact (hr : G.IsRegularOfDegree k) (hn : Fintype.card V = k ^ 2 + 1) (hk : 10 ≤ k)
    (Q : Finset V) (hq : 2 * Q.card ≤ k + 1) (hQ : ∀ x, x ∉ Q → ∀ y, y ∉ Q → M G k x y = 0) :
    (∀ x, Fin G x) ∨
    (∃ (H : SimpleGraph V) (a b c d : V), H.IsRegularOfDegree k ∧ (∀ x, Fin H x) ∧ Apart H a b c d ∧
      G = swap H a b c d ∧ (B G).card + 6 = 4 * k) ∨ 4 * k < (B G).card + 6 := by
  obtain ⟨H, hH, hM, hE⟩ := repair_few hr hn Q hq hQ
  have hSQ : Ch G H ⊆ Q := by
    intro h hh; by_contra c
    obtain ⟨w, hw⟩ := mem_Ch.1 hh; exact hw (hE h w (Or.inl c))
  have hs := card_le_card hSQ
  rcases (Ch G H).eq_empty_or_nonempty with h0 | ⟨x, hx⟩
  · left
    have : H = G := by ext x y; exact same (Or.inl (by simp [h0]))
    exact this ▸ hM
  right
  have h4 := four hr hH hx
  rcases h4.eq_or_lt with h4 | h5
  · obtain ⟨a, b, c, d, ab, cd, ac, bd, hS, hG⟩ := is_swap hr hH h4.symm
    have hbc : b ≠ c := by rintro rfl; exact ac ab
    have had : a ≠ d := by rintro rfl; exact ac cd.symm
    by_cases ad : H.Adj a d
    · right
      have := path_swap hr hH hn hM (by lia) hS h4.symm ab cd ad hbc; lia
    by_cases bc : H.Adj b c
    · right
      have := path_swap hr hH hn hM (by lia) (a := b) (b := a) (c := d) (d := c)
        (by rw [hS]; ext; simp; tauto) h4.symm ab.symm cd.symm bc had
      lia
    · left
      have hA : Apart H a b c d := ⟨ab, cd, ac, ad, bc, bd⟩
      exact ⟨H, a, b, c, d, hH, hM, hA, hG, by rw [hG]; exact hA.card_eq hH hn hM⟩
  · right
    have h6 := count' hr hH hn hM (by lia)
    obtain ⟨t, ht⟩ : ∃ t, k = (Ch G H).card + t := ⟨k - (Ch G H).card, by lia⟩
    rw [show k + 2 - (Ch G H).card = t + 2 by lia] at h6
    have : 5 * (k - 3) ≤ (Ch G H).card * (t + 2) := by
      obtain ⟨s, hs'⟩ : ∃ s, (Ch G H).card = s + 5 := ⟨(Ch G H).card - 5, by lia⟩
      rw [hs'] at ht hs ⊢
      have : 3 ≤ t := by lia
      rw [show k - 3 = s + t + 2 by lia]; nlinarith
    lia

/-- **Covered failures, for every `k ≥ 5`.** -/
theorem covered_big (hr : G.IsRegularOfDegree k) (hn : Fintype.card V = k ^ 2 + 1) (hk : 5 ≤ k)
    (Q : Finset V) (hq : 2 * Q.card ≤ k + 1) (hQ : ∀ x, x ∉ Q → ∀ y, y ∉ Q → M G k x y = 0) :
    (∀ x, Fin G x) ∨ 4 * (k - 2) ≤ (B G).card := by
  obtain ⟨H, hH, hM, hE⟩ := repair_few hr hn Q hq hQ
  have hSQ : Ch G H ⊆ Q := by
    intro h hh; by_contra c
    obtain ⟨w, hw⟩ := mem_Ch.1 hh; exact hw (hE h w (Or.inl c))
  have hs := card_le_card hSQ
  rcases (Ch G H).eq_empty_or_nonempty with h0 | ⟨x, hx⟩
  · left
    have : H = G := by ext x y; exact same (Or.inl (by simp [h0]))
    exact this ▸ hM
  right
  have h4 := four hr hH hx
  refine le_trans ?_ (count' hr hH hn hM (by lia))
  obtain ⟨s, hs'⟩ : ∃ s, (Ch G H).card = s + 4 := ⟨(Ch G H).card - 4, by lia⟩
  obtain ⟨t, ht⟩ : ∃ t, k = s + 4 + t := ⟨k - (s + 4), by lia⟩
  rw [hs'] at hs ⊢
  rw [show k + 2 - (s + 4) = t + 2 by lia, show k - 2 = s + t + 2 by lia]
  rcases Nat.eq_zero_or_pos s with h | h
  · subst h; lia
  · have : 2 ≤ t := by lia
    nlinarith

end Finished

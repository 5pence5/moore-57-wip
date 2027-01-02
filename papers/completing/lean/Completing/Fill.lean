import Completing.Assemble

/-!
# Filling in a few vertices, part 3: the theorem

If the Moore rule holds between any two vertices outside a set `Q` of at most `k` vertices
(`k + 1` if `k ≥ 6`), then the edges inside `Q` can be chosen so that the graph is a Moore graph.
-/

namespace Finished

open Finset SimpleGraph Classical Matrix

set_option linter.unusedSectionVars false

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} {k : ℕ} {Q : Finset V}

/-- being a whole number -/
def IsZ (q : ℚ) : Prop := ∃ m : ℤ, q = m

theorem IsZ.int (m : ℤ) : IsZ (m : ℚ) := ⟨m, rfl⟩
theorem IsZ.add {p q : ℚ} : IsZ p → IsZ q → IsZ (p + q) := by
  rintro ⟨m, rfl⟩ ⟨n, rfl⟩; exact ⟨m + n, by push_cast; rfl⟩
theorem IsZ.sub {p q : ℚ} : IsZ p → IsZ q → IsZ (p - q) := by
  rintro ⟨m, rfl⟩ ⟨n, rfl⟩; exact ⟨m - n, by push_cast; rfl⟩
theorem IsZ.mul {p q : ℚ} : IsZ p → IsZ q → IsZ (p * q) := by
  rintro ⟨m, rfl⟩ ⟨n, rfl⟩; exact ⟨m * n, by push_cast; rfl⟩
theorem IsZ.sum {ι : Type*} (s : Finset ι) (f : ι → ℚ) (h : ∀ i ∈ s, IsZ (f i)) :
    IsZ (∑ i ∈ s, f i) := by
  induction s using Finset.induction_on with
  | empty => exact ⟨0, by simp⟩
  | insert i s hi ih =>
    rw [sum_insert hi]
    exact (h i (mem_insert_self _ _)).add (ih fun j hj => h j (mem_insert_of_mem hj))

theorem eZ (h : V) : IsZ (e G k Q h) :=
  (IsZ.int k).sub (IsZ.sum _ _ fun _ _ => IsZ.int _)

theorem BBZ (x y : V) : IsZ (BB G k Q x y) := by
  unfold BB; split_ifs
  · exact eZ x
  · exact IsZ.int 0
  · exact IsZ.int _

theorem MMZ (x y : V) : IsZ (MM G k Q x y) := by
  rw [MM_apply]
  refine (((IsZ.sum _ _ fun _ _ => (BBZ _ _).mul (BBZ _ _)).add (BBZ _ _)).sub (IsZ.int 1)).sub ?_
  split_ifs
  · exact ⟨k - 1, by push_cast; rfl⟩
  · exact IsZ.int 0

theorem rwZ (c : ℤ) {h : V} {ℓ : V → ℚ} (hl : ∀ w, IsZ (c * ℓ w)) (y : V) :
    IsZ (c * rw' G k Q h ℓ y) := by
  unfold rw'
  rw [mul_sub, mv, mul_sum]
  refine ((IsZ.int c).mul (BBZ _ _)).sub (IsZ.sum _ _ fun w _ => ?_)
  rw [mul_left_comm]; exact (MMZ _ _).mul (hl w)

/-- vertices that are integer combinations of outside neighbourhoods -/
def Good (G : SimpleGraph V) (Q : Finset V) (h : V) : Prop := ∃ ℓ : V → ℤ, Inv G Q h fun w => ℓ w

variable (hM : ∀ x, x ∉ Q → ∀ y, y ∉ Q → M G k x y = 0) (hn : Fintype.card V = k ^ 2 + 1)
include hM hn

/-- a whole-number row has entries 0 and 1 -/
theorem row01 {h : V} {n : V → ℚ} (hi : ∀ y, IsZ (n y)) (h3 : ∑ y, n y = k)
    (h4 : ∑ y, n y * n y + n h = k) : n h = 0 ∧ ∀ y, n y = 0 ∨ n y = 1 := by
  choose m hm using hi
  have h3' : ∑ y, m y = k := by simp_rw [hm] at h3; exact_mod_cast h3
  have h4' : ∑ y, m y * m y + m h = k := by simp_rw [hm] at h4; exact_mod_cast h4
  have h5 : ∑ y, (m y * m y - m y) = - m h := by rw [sum_sub_distrib]; linarith
  have h6 : ∀ y, m y * m y - m y ≤ - m h := fun y => by
    rw [← h5]; exact single_le_sum (fun y _ => sq_sub_nonneg (m y)) (mem_univ y)
  have h7 : m h = 0 := by have := h6 h; nlinarith
  refine ⟨by rw [hm, h7]; rfl, fun y => ?_⟩
  rcases zero_one (by have := h6 y; lia : m y * m y - m y ≤ 0) with c | c
  · left; rw [hm, c]; rfl
  · right; rw [hm, c]; rfl

omit hM hn in
/-- if `z` is not good, every outside neighbour of `z` has another neighbour that is not good -/
theorem stuck {z : V} (hz : z ∈ Q) (hg : ¬ Good G Q z) {x : V} (hx : x ∉ Q) (hxz : G.Adj z x) :
    ∃ g ∈ Q, ¬ Good G Q g ∧ g ≠ z ∧ G.Adj x g := by
  by_contra c; push Not at c
  apply hg
  have : ∀ h, ∃ ℓ : V → ℤ, Good G Q h → Inv G Q h fun w => ℓ w := fun h => by
    by_cases hh : Good G Q h
    · obtain ⟨ℓ, hl⟩ := hh; exact ⟨ℓ, fun _ => hl⟩
    · exact ⟨0, fun c => absurd c hh⟩
  choose L hL using this
  let T := Q.filter (Good G Q)
  have hT : ∀ h ∈ T, Good G Q h := fun h hh => (mem_filter.1 hh).2
  refine ⟨fun w => (if w = x then 1 else 0) - ∑ h ∈ T, a G x h * L h w, ?_, ?_⟩
  · intro w hw
    have h1 : w ≠ x := fun c => hx (c ▸ hw)
    have h2 : ∑ h ∈ T, a G x h * L h w = 0 := sum_eq_zero fun h hh => by
      have t : (L h w : ℚ) = 0 := (hL h (hT h hh)).1 w hw
      have : L h w = 0 := by exact_mod_cast t
      rw [this, mul_zero]
    simp [h1, h2]
  · intro y hy
    have h1 : ∀ h ∈ T, ∑ w, a G y w * L h w = if y = h then 1 else 0 := by
      intro h hh
      have t := (hL h (hT h hh)).2 y hy
      beta_reduce at t; exact_mod_cast t
    have h2 : ∑ w, a G y w * ((if w = x then 1 else 0) - ∑ h ∈ T, a G x h * L h w)
        = a G y x - ∑ h ∈ T, a G x h * (if y = h then 1 else 0) := by
      simp_rw [mul_sub]
      rw [sum_sub_distrib]; congr 1
      · simp
      · simp_rw [mul_sum]; rw [sum_comm]
        refine sum_congr rfl fun h hh => ?_
        rw [← h1 h hh, mul_sum]; exact sum_congr rfl fun w _ => by ring
    have h3 : ∑ h ∈ T, a G x h * (if y = h then 1 else 0) = if y ∈ T then a G x y else 0 := by
      simp
    have h4 : a G y x - (if y ∈ T then a G x y else 0) = if y = z then 1 else 0 := by
      by_cases hyz : y = z
      · subst hyz
        have : y ∉ T := fun c => hg (hT y c)
        simp [this, a_adj G hxz]
      · by_cases hyT : y ∈ T
        · simp [hyT, hyz, a_symm G y x]
        · have hyg : ¬ Good G Q y := fun c => hyT (mem_filter.2 ⟨hy, c⟩)
          have : ¬ G.Adj y x := fun c' => c y hy hyg hyz c'.symm
          simp [hyT, hyz, a, this]
    rw [h3, h4] at h2
    beta_reduce; exact_mod_cast h2

theorem good_row {h : V} (hh : h ∈ Q) (hg : Good G Q h) : ∃ n : V → ℚ,
    (∃ ℓ : V → ℚ, Inv G Q h ℓ ∧ n = rw' G k Q h ℓ) ∧ ∀ y, IsZ (n y) := by
  obtain ⟨ℓ, hl⟩ := hg
  refine ⟨_, ⟨_, hl, rfl⟩, fun y => ?_⟩
  have := rwZ (G := G) (k := k) (Q := Q) 1 (h := h) (ℓ := fun w => (ℓ w : ℚ))
    (fun w => by simpa using IsZ.int (ℓ w)) y
  simpa using this

/-- if `n` is a 0/1 row of `h` and `n z = 1`, then `h` and `z` share no outside neighbour -/
theorem no_share {h z : V} (hz : z ∈ Q) {n : V → ℚ} (h01 : ∀ y, n y = 0 ∨ n y = 1)
    (h1 : ∀ x, x ∉ Q → n x = a G h x)
    (h2 : ∀ x, x ∉ Q → ∑ y, n y * BB G k Q y x + n x = 1) (hnz : n z = 1) : sh G Q h z = 0 := by
  by_contra c
  obtain ⟨x, hx, c1, c2⟩ := sh_pos c
  have e1 := h2 x hx
  have e2 : n z * BB G k Q z x ≤ ∑ y, n y * BB G k Q y x := by
    refine single_le_sum (f := fun y => n y * BB G k Q y x) (fun y _ => mul_nonneg ?_ ?_) (mem_univ z)
    · rcases h01 y with h | h <;> simp [h]
    · rw [BB_out (Or.inr hx)]; exact aq_nonneg _ _
  rw [hnz, BB_out (Or.inr hx), a_adj G c2.symm] at e2
  rw [h1 x hx, a_adj G c1] at e1
  norm_num at e1 e2; linarith

/-- **Case 1.** every vertex of `Q` is stuck: then `Q` has `k+1` vertices, nearly all pairs of
which share a neighbour, and the rational rows are whole -/
theorem all_stuck (hk : 6 ≤ k) (hq : Q.card = k + 1)
    (hu : ∀ h ∈ Q, un G Q h ≤ 1) (he : ∀ h ∈ Q, e G k Q h ≤ 1)
    (hx : ∀ h ∈ Q, ∀ x, x ∉ Q → G.Adj h x → ∀ g ∈ Q, ∀ g' ∈ Q, g ≠ h → g' ≠ h → G.Adj x g →
      G.Adj x g' → g = g') :
    ∃ H : SimpleGraph V, H.IsRegularOfDegree k ∧ (∀ x, Fin H x) ∧
      ∀ x y, x ∉ Q ∨ y ∉ Q → (H.Adj x y ↔ G.Adj x y) := by
  -- few pairs are unshared
  let U : V → Finset V := fun h => (Q.erase h).filter fun g => sh G Q h g = 0
  have hU : ∀ h ∈ Q, (U h).card ≤ 1 := by
    intro h hh
    have h1 : ((U h).card : ℚ) ≤ un G Q h := by
      unfold un
      rw [card_eq_sum_ones]; push_cast
      calc ∑ g ∈ U h, (1 : ℚ) = ∑ g ∈ U h, (1 - sh G Q h g) :=
            sum_congr rfl fun g hg => by rw [(mem_filter.1 hg).2, sub_zero]
        _ ≤ _ := sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun g hg _ =>
            sub_nonneg.2 (sh_le hM (Ne.symm (mem_erase.1 hg).1))
    exact_mod_cast h1.trans (hu h hh)
  have pick : ∀ h ∈ Q, ∀ g ∈ Q, ∃ w ∈ Q, w ≠ h ∧ w ≠ g ∧ sh G Q h w ≠ 0 ∧ sh G Q g w ≠ 0 := by
    intro h hh g hg
    by_contra c; push Not at c
    have : Q ⊆ ({h, g} ∪ U h) ∪ U g := by
      intro w hw
      simp only [mem_union, mem_insert, mem_singleton, U, mem_filter, mem_erase]
      by_cases c1 : w = h
      · tauto
      by_cases c2 : w = g
      · tauto
      by_cases c3 : sh G Q h w = 0
      · tauto
      · have := c w hw c1 c2 c3; tauto
    have h1 := card_le_card this
    have h2 := card_union_le ({h, g} ∪ U h) (U g)
    have h3 := card_union_le {h, g} (U h)
    have h4 := card_le_two (a := h) (b := g)
    have h5 := hU h hh
    have h6 := hU g hg
    lia
  -- the value of `z`'s neighbourhood vectors at a shared vertex
  have val : ∀ h ∈ Q, ∀ g ∈ Q, h ≠ g → ∀ x, x ∉ Q → G.Adj h x → G.Adj x g → ∀ z ∈ Q,
      (a G z x : ℚ) = (if z = h then 1 else 0) + if z = g then 1 else 0 := by
    intro h hh g hg hne x hxQ h1 h2 z hz
    by_cases c1 : z = h
    · subst c1; simp [hne, a, h1]
    · by_cases c2 : z = g
      · subst c2; simp [c1, a, h2.symm]
      · have : ¬ G.Adj z x := fun c => c2 (hx h hh x hxQ h1 z hz g hg c1 (Ne.symm hne) c.symm h2)
        simp [c1, c2, a, this]
  have inv : ∀ h ∈ Q, ∃ ℓ : V → ℚ, Inv G Q h ℓ ∧ ∀ w, IsZ ((2 : ℤ) * ℓ w) := by
    intro h hh
    obtain ⟨g, hg, g1, -, g2, -⟩ := pick h hh h hh
    obtain ⟨w, hw, w1, w2, w3, w4⟩ := pick h hh g hg
    obtain ⟨x, xQ, x1, x2⟩ := sh_pos g2
    obtain ⟨y, yQ, y1, y2⟩ := sh_pos w3
    obtain ⟨t, tQ, t1, t2⟩ := sh_pos w4
    refine ⟨fun v => ((if v = x then 1 else 0) + (if v = y then 1 else 0) - if v = t then 1 else 0) / 2,
      ⟨fun v hv => ?_, fun z hz => ?_⟩, fun v => ?_⟩
    · have c1 : v ≠ x := fun c => xQ (c ▸ hv)
      have c2 : v ≠ y := fun c => yQ (c ▸ hv)
      have c3 : v ≠ t := fun c => tQ (c ▸ hv)
      simp [c1, c2, c3]
    · have : ∑ v, (a G z v : ℚ) * (((if v = x then 1 else 0) + (if v = y then 1 else 0)
          - if v = t then 1 else 0) / 2) = ((a G z x : ℚ) + a G z y - a G z t) / 2 := by
        simp_rw [mul_div_assoc', mul_sub, mul_add]
        rw [← sum_div, sum_sub_distrib, sum_add_distrib]; simp
      rw [this, val h hh g hg (Ne.symm g1) x xQ x1 x2 z hz, val h hh w hw (Ne.symm w1) y yQ y1 y2 z hz,
        val g hg w hw (Ne.symm w2) t tQ t1 t2 z hz]
      ring
    · refine ⟨(if v = x then 1 else 0) + (if v = y then 1 else 0) - if v = t then 1 else 0, ?_⟩
      push_cast; ring
  choose! L hL hL2 using inv
  let n : V → V → ℚ := fun h => rw' G k Q h (L h)
  have h1 : ∀ h ∈ Q, ∀ x, x ∉ Q → n h x = a G h x := fun h hh x hx => r1 hM (hL h hh) hx
  have h2 : ∀ h ∈ Q, ∀ x, x ∉ Q → ∑ y, n h y * BB G k Q y x + n h x = 1 :=
    fun h hh x hx => r2 hM hh (hL h hh) hx
  have h3 : ∀ h ∈ Q, ∑ y, n h y = k := fun h hh => r3 hM hn (hL h hh)
  have h4 : ∀ h ∈ Q, ∀ h' ∈ Q, ∑ y, n h y * n h' y + n h h' = 1 + if h = h' then (k : ℚ) - 1 else 0 :=
    fun h hh h' hh' => r4 hM hn hh (hL h hh) (hL h' hh') hh'
  have two : ∀ h ∈ Q, ∀ y, IsZ ((2 : ℤ) * n h y) := fun h hh y => rwZ 2 (hL2 h hh) y
  -- entries at a shared pair add to a whole number
  have pair : ∀ h ∈ Q, ∀ g ∈ Q, ∀ g' ∈ Q, g ≠ g' → sh G Q g g' ≠ 0 → IsZ (n h g + n h g') := by
    intro h hh g hg g' hg' hne hs
    obtain ⟨x, xQ, x1, x2⟩ := sh_pos hs
    have e1 := h2 h hh x xQ
    rw [← sum_add_sum_compl Q] at e1
    have e2 : ∑ y ∈ Q, n h y * BB G k Q y x = n h g + n h g' := by
      rw [sum_congr rfl fun y hy => by rw [BB_out (Or.inr xQ), val g hg g' hg' hne x xQ x1 x2 y hy, mul_add]]
      rw [sum_add_distrib]; simp [hg, hg']
    have e3 : n h g + n h g' = 1 - ∑ y ∈ Qᶜ, n h y * BB G k Q y x - n h x := by rw [← e2]; linarith
    rw [e3]
    refine ((IsZ.int 1).sub (IsZ.sum _ _ fun y hy => ?_)).sub ?_
    · rw [h1 h hh y (mem_compl.1 hy)]; exact (IsZ.int _).mul (BBZ _ _)
    · rw [h1 h hh x xQ]; exact IsZ.int _
  have step : ∀ h ∈ Q, ∀ g ∈ Q, ∀ g' ∈ Q, IsZ (n h g) → IsZ (n h g') := by
    intro h hh g hg g' hg' hi
    obtain ⟨w, hw, w1, w2, w3, w4⟩ := pick g hg g' hg'
    have e1 := (pair h hh g hg w hw (Ne.symm w1) w3).sub hi
    have e2 := (pair h hh g' hg' w hw (Ne.symm w2) w4).sub e1
    ring_nf at e2; exact e2
  have whole : ∀ h ∈ Q, ∀ y, IsZ (n h y) := by
    intro h hh y
    by_cases hy : y ∈ Q
    swap
    · rw [h1 h hh y hy]; exact IsZ.int _
    by_contra c
    have hodd : ∀ g ∈ Q, ∃ m : ℤ, n h g = m + 1 / 2 := by
      intro g hg
      have c1 : ¬ IsZ (n h g) := fun c' => c (step h hh g hg y hy c')
      obtain ⟨m, hm⟩ := two h hh g
      rcases Int.even_or_odd' m with ⟨r, hr | hr⟩
      · exact absurd ⟨r, by rw [hr] at hm; push_cast at hm; linarith⟩ c1
      · exact ⟨r, by rw [hr] at hm; push_cast at hm; linarith⟩
    have q1 : ∀ g ∈ Q, 1 / 4 ≤ n h g * n h g := by
      intro g hg
      obtain ⟨m, hm⟩ := hodd g hg
      have : 0 ≤ m * m + m := by rcases le_or_gt 0 m with h | h <;> nlinarith
      have : (0 : ℚ) ≤ m * m + m := by exact_mod_cast this
      rw [hm]; nlinarith
    have q2 : -(1 / 4) ≤ n h h * n h h + n h h := by nlinarith [sq_nonneg (n h h + 1 / 2)]
    have q3 := h4 h hh h hh
    rw [ite_eq_left rfl, ← sum_add_sum_compl Q] at q3
    have q4 : ∑ y ∈ Qᶜ, n h y * n h y = o G Q h := sum_congr rfl fun x hx => by
      rw [h1 h hh x (mem_compl.1 hx)]; exact_mod_cast a_sq G h x
    rw [q4, ← add_sum_erase _ _ hh] at q3
    have q5 := card_nsmul_le_sum (Q.erase h) (fun g => n h g * n h g) (1 / 4)
      fun g hg => q1 g (mem_erase.1 hg).2
    rw [card_erase_of_mem hh, hq, nsmul_eq_mul] at q5
    have q6 := he h hh
    unfold e at q6
    have q7 : (6 : ℚ) ≤ k := by exact_mod_cast hk
    simp only [Nat.add_sub_cancel] at q5
    linarith
  obtain ⟨z, hz⟩ : Q.Nonempty := card_pos.1 (by lia)
  exact assemble hM hn Q (Subset.refl _) n whole h1 h2 h3 h4 z (fun y hy c => absurd hy c)
    (fun h c => absurd h c)

/-- **Theorem (filling in a few vertices).** Let `G` be a graph on `k^2+1` vertices and `Q` a set of
at most `k` vertices (or `k+1`, if `k ≥ 6`). Suppose every vertex outside `Q` has degree `k`, and any
two vertices outside `Q` are adjacent or have exactly one common neighbour, never both (this is
`M = 0`). Then edges inside `Q` can be chosen so that the graph is a Moore graph of degree `k`. -/
theorem fill (hq : Q.card ≤ k ∨ Q.card ≤ k + 1 ∧ 6 ≤ k) :
    ∃ H : SimpleGraph V, H.IsRegularOfDegree k ∧ (∀ x, Fin H x) ∧
      ∀ x y, x ∉ Q ∨ y ∉ Q → (H.Adj x y ↔ G.Adj x y) := by
  let T := Q.filter (Good G Q)
  let S := Q.filter fun h => ¬ Good G Q h
  have TQ : T ⊆ Q := filter_subset _ _
  have SQ : S ⊆ Q := filter_subset _ _
  have split : ∀ f : V → ℚ, ∑ y ∈ Q, f y = ∑ y ∈ T, f y + ∑ y ∈ S, f y := fun f =>
    (sum_filter_add_sum_filter_not Q (Good G Q) f).symm
  have hcard : T.card + S.card = Q.card := card_filter_add_card_filter_not _
  have hST : ∀ y ∈ Q, y ∉ T → y ∈ S := fun y hy c =>
    mem_filter.2 ⟨hy, fun c' => c (mem_filter.2 ⟨hy, c'⟩)⟩
  have hne : ∀ h ∈ T, ∀ z ∈ S, h ≠ z := fun h hh z hz c =>
    (mem_filter.1 hz).2 (c ▸ (mem_filter.1 hh).2)
  have hrow : ∀ h, ∃ n : V → ℚ, h ∈ T →
      (∃ ℓ : V → ℚ, Inv G Q h ℓ ∧ n = rw' G k Q h ℓ) ∧ ∀ y, IsZ (n y) := fun h => by
    by_cases hh : h ∈ T
    · obtain ⟨n, hn'⟩ := good_row hM hn (TQ hh) (mem_filter.1 hh).2
      exact ⟨n, fun _ => hn'⟩
    · exact ⟨0, fun c => absurd c hh⟩
  choose n hn' using hrow
  have h1 : ∀ h ∈ T, ∀ x, x ∉ Q → n h x = a G h x := fun h hh x hx => by
    obtain ⟨⟨ℓ, hl, e⟩, -⟩ := hn' h hh; rw [e]; exact r1 hM hl hx
  have h2 : ∀ h ∈ T, ∀ x, x ∉ Q → ∑ y, n h y * BB G k Q y x + n h x = 1 := fun h hh x hx => by
    obtain ⟨⟨ℓ, hl, e⟩, -⟩ := hn' h hh; rw [e]; exact r2 hM (TQ hh) hl hx
  have h3 : ∀ h ∈ T, ∑ y, n h y = k := fun h hh => by
    obtain ⟨⟨ℓ, hl, e⟩, -⟩ := hn' h hh; rw [e]; exact r3 hM hn hl
  have h4 : ∀ h ∈ T, ∀ h' ∈ T, ∑ y, n h y * n h' y + n h h' = 1 + if h = h' then (k : ℚ) - 1 else 0 := by
    intro h hh h' hh'
    obtain ⟨⟨ℓ, hl, e⟩, -⟩ := hn' h hh
    obtain ⟨⟨ℓ', hl', e'⟩, -⟩ := hn' h' hh'
    rw [e, e']; exact r4 hM hn (TQ hh) hl hl' (TQ hh')
  have h5 : ∀ h ∈ T, ∀ h' ∈ T, n h h' = n h' h := by
    intro h hh h' hh'
    obtain ⟨⟨ℓ, hl, e⟩, -⟩ := hn' h hh
    obtain ⟨⟨ℓ', hl', e'⟩, -⟩ := hn' h' hh'
    rw [e, e']; exact r5 hM hn (TQ hh) hl hl' (TQ hh')
  have h01 : ∀ h ∈ T, n h h = 0 ∧ ∀ y, n h y = 0 ∨ n h y = 1 := fun h hh =>
    row01 hM hn (hn' h hh).2 (h3 h hh) (by have := h4 h hh h hh; rw [ite_eq_left rfl] at this; linarith)
  have hnn : ∀ h ∈ T, ∀ y, 0 ≤ n h y := fun h hh y => by rcases (h01 h hh).2 y with c | c <;> simp [c]
  -- the missing degree of a good vertex
  have he : ∀ h ∈ T, e G k Q h = ∑ y ∈ Q, n h y := by
    intro h hh
    have := h3 h hh
    rw [← sum_add_sum_compl Q, sum_congr rfl fun x hx => h1 h hh x (mem_compl.1 hx)] at this
    unfold e o; linarith
  have hu : ∀ h ∈ T, un G Q h = ∑ y ∈ Q, n h y * e G k Q y := fun h hh =>
    un_eq hM hn (TQ hh) (h1 h hh) (h2 h hh) (h3 h hh)
  let d : V → ℚ := fun z => ∑ h ∈ T, n h z
  -- facts about a stuck vertex
  have unS : ∀ z ∈ S, un G Q z = ∑ h ∈ T, (1 - sh G Q z h) + ∑ g ∈ S.erase z, (1 - sh G Q z g) := by
    intro z hz
    have hzT : z ∉ T := fun c => hne z c z hz rfl
    unfold un
    have : Q.erase z = T ∪ S.erase z := by
      ext y; simp only [mem_erase, mem_union, T, S, mem_filter]
      constructor
      · rintro ⟨c1, c2⟩; by_cases c : Good G Q y <;> tauto
      · rintro (⟨c1, c2⟩ | c)
        · exact ⟨fun c' => hzT (c' ▸ mem_filter.2 ⟨c1, c2⟩), c1⟩
        · tauto
    rw [this, sum_union]
    exact disjoint_left.2 fun y hy hy' => hne y hy y (mem_erase.1 hy').2 rfl
  have oth : ∀ z ∈ S, ∀ x, x ∉ Q → G.Adj z x → 1 ≤ ∑ g ∈ S.erase z, (a G x g : ℚ) := by
    intro z hz x hx hzx
    obtain ⟨g, hg, c1, c2, c3⟩ := stuck (SQ hz) (mem_filter.1 hz).2 hx hzx
    have := single_le_sum (f := fun g => (a G x g : ℚ)) (fun g _ => aq_nonneg x g)
      (mem_erase.2 ⟨c2, mem_filter.2 ⟨hg, c1⟩⟩ : g ∈ S.erase z)
    simp only [a_adj G c3] at this; exact_mod_cast this
  have shS : ∀ z, ∑ g ∈ S.erase z, sh G Q z g = ∑ x ∈ Qᶜ, (a G z x : ℚ) * ∑ g ∈ S.erase z, (a G x g : ℚ) := by
    intro z; unfold sh; rw [sum_comm]; exact sum_congr rfl fun x _ => by rw [mul_sum]
  have oS : ∀ z ∈ S, o G Q z ≤ ∑ g ∈ S.erase z, sh G Q z g := by
    intro z hz
    rw [shS]
    refine sum_le_sum fun x hx => ?_
    rcases aq (G := G) z x with c | c
    · simp [c]
    · rw [c, one_mul]; exact oth z hz x (mem_compl.1 hx) (aq_adj (by rw [c]; norm_num))
  have sT : ∀ z ∈ S, 0 ≤ ∑ h ∈ T, sh G Q z h := fun z _ => sum_nonneg fun h _ => sh_nonneg z h
  have qk : (Q.card : ℚ) ≤ k + 1 := by
    rcases hq with c | c
    · have : (Q.card : ℚ) ≤ k := by exact_mod_cast c
      linarith
    · exact_mod_cast c.1
  have ub : ∀ z ∈ S, un G Q z + ∑ h ∈ T, sh G Q z h + (∑ g ∈ S.erase z, sh G Q z g - o G Q z)
      + (k + 1 - Q.card) = e G k Q z := by
    intro z hz
    rw [unS z hz, sum_sub_distrib, sum_sub_distrib, sum_const, sum_const, card_erase_of_mem hz]
    have : 1 ≤ S.card := card_pos.2 ⟨z, hz⟩
    have hc : (T.card : ℚ) + S.card = Q.card := by exact_mod_cast hcard
    rw [nsmul_eq_mul, nsmul_eq_mul, Nat.cast_sub this, ← hc]; unfold e; push_cast; ring
  have dT : ∀ z ∈ S, d z ≤ ∑ h ∈ T, (1 - sh G Q z h) := by
    intro z hz
    refine sum_le_sum fun h hh => ?_
    rcases (h01 h hh).2 z with c | c
    · rw [c]; exact sub_nonneg.2 (sh_le hM (Ne.symm (hne h hh z hz)))
    · rw [c, sh_s, no_share hM hn (SQ hz) (h01 h hh).2 (h1 h hh) (h2 h hh) c]; norm_num
  have du : ∀ z ∈ S, d z ≤ un G Q z := by
    intro z hz
    rw [unS z hz]
    have := sum_nonneg fun g (hg : g ∈ S.erase z) => sub_nonneg.2 (sh_le hM (Ne.symm (mem_erase.1 hg).1))
    linarith [dT z hz]
  have d0 : ∀ z, 0 ≤ d z := fun z => sum_nonneg fun h hh => hnn h hh z
  have e1 : ∀ h ∈ T, ∀ z ∈ S, n h z = 1 → 1 ≤ e G k Q h := by
    intro h hh z hz c
    rw [he h hh, ← c]; exact single_le_sum (fun y _ => hnn h hh y) (SQ hz)
  -- the count
  let t : V → ℚ := fun z => e G k Q z * e G k Q z - un G Q z + ∑ h ∈ T, n h z * (e G k Q h - e G k Q z)
  have tot : ∑ z ∈ S, t z = 0 := by
    have i1 := ident hM hn
    rw [split] at i1
    have i2 : ∑ h ∈ T, (e G k Q h * e G k Q h - un G Q h)
        = ∑ h ∈ T, ∑ z ∈ S, n h z * (e G k Q h - e G k Q z) := by
      have j1 : ∀ h ∈ T, e G k Q h * e G k Q h - un G Q h = ∑ z ∈ T, n h z * (e G k Q h - e G k Q z)
          + ∑ z ∈ S, n h z * (e G k Q h - e G k Q z) := by
        intro h hh
        rw [← split, hu h hh]
        nth_rewrite 1 [he h hh]
        rw [sum_mul, ← sum_sub_distrib]; exact sum_congr rfl fun y _ => by ring
      have j2 : ∑ h ∈ T, ∑ z ∈ T, n h z * (e G k Q h - e G k Q z) = 0 := by
        have : ∑ h ∈ T, ∑ z ∈ T, n h z * (e G k Q h - e G k Q z)
            = - ∑ h ∈ T, ∑ z ∈ T, n h z * (e G k Q h - e G k Q z) := by
          conv_lhs => rw [sum_comm]
          rw [← sum_neg_distrib]
          refine sum_congr rfl fun h hh => ?_
          rw [← sum_neg_distrib]
          exact sum_congr rfl fun z hz => by rw [h5 z hz h hh]; ring
        linarith
      rw [sum_congr rfl j1, sum_add_distrib, j2, zero_add]
    rw [i2, sum_comm] at i1
    simp only [t, sum_add_distrib]; linarith
  -- each term is at least a sum of three nonnegative parts
  have parts : ∀ z ∈ S, 0 ≤ (e G k Q z - 1) * (e G k Q z - d z) ∧ 0 ≤ e G k Q z - un G Q z ∧
      0 ≤ ∑ h ∈ T, n h z * (e G k Q h - 1) ∧ t z = (e G k Q z - 1) * (e G k Q z - d z)
        + (e G k Q z - un G Q z) + ∑ h ∈ T, n h z * (e G k Q h - 1) := by
    intro z hz
    have c1 := ub z hz
    have c2 := oS z hz
    have c3 := sT z hz
    have c4 := du z hz
    have c5 := d0 z
    have c6 : 0 ≤ e G k Q z - un G Q z := by linarith
    refine ⟨?_, c6, ?_, ?_⟩
    · obtain ⟨m, hm⟩ := eZ (G := G) (k := k) (Q := Q) z
      have : 0 ≤ m := by have : (0 : ℚ) ≤ m := by rw [← hm]; linarith
                         exact_mod_cast this
      rcases this.eq_or_lt with c | c
      · have : e G k Q z = 0 := by rw [hm, ← c]; rfl
        have : d z = 0 := by linarith
        rw [this, ‹e G k Q z = 0›]; norm_num
      · have : (1 : ℚ) ≤ m := by exact_mod_cast c
        exact mul_nonneg (by rw [hm]; linarith) (by linarith)
    · refine sum_nonneg fun h hh => ?_
      rcases (h01 h hh).2 z with c | c
      · rw [c, zero_mul]
      · rw [c, one_mul]; linarith [e1 h hh z hz c]
    · have : ∑ h ∈ T, n h z * (e G k Q h - e G k Q z)
          = ∑ h ∈ T, n h z * (e G k Q h - 1) - d z * (e G k Q z - 1) := by
        simp only [d]; rw [sum_mul, ← sum_sub_distrib]; exact sum_congr rfl fun h _ => by ring
      simp only [t]; rw [this]; ring
  have t0 : ∀ z ∈ S, t z = 0 := (sum_eq_zero_iff_of_nonneg fun z hz => by
    obtain ⟨c1, c2, c3, c4⟩ := parts z hz; linarith).1 tot
  have hi : ∀ h ∈ T, ∀ y, ∃ m : ℤ, n h y = m := fun h hh y => (hn' h hh).2 y
  have finish := assemble hM hn T TQ n hi h1 h2 h3 h4
  rcases S.eq_empty_or_nonempty with hS | ⟨z, hz⟩
  · have : ∀ y ∈ Q, y ∈ T := fun y hy => by
      by_contra c; have := hST y hy c; rw [hS] at this; simp at this
    rcases Q.eq_empty_or_nonempty with c | ⟨z, -⟩
    · obtain ⟨z⟩ : Nonempty V := Fintype.card_pos_iff.1 (by rw [hn]; positivity)
      exact finish z (fun y hy c => absurd (this y hy) c) fun h c => absurd (this z h) c
    · exact finish z (fun y hy c => absurd (this y hy) c) fun h c => absurd (this z h) c
  -- now some vertex is stuck, so all inequalities are equalities
  have eqs : ∀ z ∈ S, (e G k Q z - 1) * (e G k Q z - d z) = 0 ∧ un G Q z = e G k Q z ∧
      (∀ h ∈ T, n h z = 1 → e G k Q h = 1) ∧ (∀ h ∈ T, sh G Q z h = 0) ∧
      ∑ g ∈ S.erase z, sh G Q z g = o G Q z ∧ (Q.card : ℚ) = k + 1 := by
    intro z hz
    obtain ⟨c1, c2, c3, c4⟩ := parts z hz
    have c5 := t0 z hz
    have c6 := ub z hz
    have c7 := oS z hz
    have c8 := sT z hz
    refine ⟨by linarith, by linarith, fun h hh c => ?_, ?_, by linarith, by linarith⟩
    · have := (sum_eq_zero_iff_of_nonneg fun h hh => by
        rcases (h01 h hh).2 z with c | c
        · rw [c, zero_mul]
        · rw [c, one_mul]; linarith [e1 h hh z hz c]).1
        (by linarith : ∑ h ∈ T, n h z * (e G k Q h - 1) = 0) h hh
      rw [c, one_mul] at this; linarith
    · exact (sum_eq_zero_iff_of_nonneg fun h _ => sh_nonneg z h).1 (by linarith)
  have hq1 : Q.card = k + 1 := by exact_mod_cast (eqs z hz).2.2.2.2.2
  have hk6 : 6 ≤ k := by rcases hq with c | c; · lia
                         · exact c.2
  rcases T.eq_empty_or_nonempty with hT | ⟨h, hh⟩
  · -- every vertex is stuck
    have all : ∀ y ∈ Q, y ∈ S := fun y hy => hST y hy (by rw [hT]; simp)
    have e01 : ∀ y ∈ Q, e G k Q y ≤ 1 := by
      intro y hy
      have c := (eqs y (all y hy)).1
      have : d y = 0 := by simp [d, hT]
      rw [this, sub_zero] at c
      rcases mul_eq_zero.1 c with c | c <;> linarith
    refine all_stuck hM hn hk6 hq1 (fun y hy => (eqs y (all y hy)).2.1 ▸ e01 y hy) e01 ?_
    intro y hy x hx hyx g hg g' hg' c1 c2 c3 c4
    by_contra c
    have f1 := (eqs y (all y hy)).2.2.2.2.1
    rw [shS] at f1
    have f2 : ∑ x ∈ Qᶜ, (a G y x : ℚ) * (∑ g ∈ S.erase y, (a G x g : ℚ) - 1) = 0 := by
      simp_rw [mul_sub, mul_one]; rw [sum_sub_distrib, f1]; exact sub_self _
    have f3 := (sum_eq_zero_iff_of_nonneg fun x hx => by
      rcases aq (G := G) y x with c | c
      · simp [c]
      · rw [c, one_mul]
        have := oth y (all y hy) x (mem_compl.1 hx) (aq_adj (by rw [c]; norm_num)); linarith).1 f2 x
        (mem_compl.2 hx)
    rw [a_adj G hyx] at f3
    have f4 : (a G x g : ℚ) + a G x g' ≤ ∑ g ∈ S.erase y, (a G x g : ℚ) := by
      rw [← sum_pair (f := fun g => (a G x g : ℚ)) c]
      refine sum_le_sum_of_subset_of_nonneg ?_ fun g _ _ => aq_nonneg x g
      intro w hw
      rcases mem_insert.1 hw with r | r
      · rw [r]; exact mem_erase.2 ⟨c1, all g hg⟩
      · rw [mem_singleton.1 r]; exact mem_erase.2 ⟨c2, all g' hg'⟩
    rw [a_adj G c3, a_adj G c4] at f4
    norm_num at f3 f4; linarith
  -- there are both kinds: then `Q` is a vertex and its neighbours
  have uT : ∀ z ∈ S, (T.card : ℚ) ≤ e G k Q z := by
    intro z hz
    obtain ⟨-, c2, -, c4, -⟩ := eqs z hz
    rw [← c2, unS z hz, sum_congr rfl fun h hh => by rw [c4 h hh, sub_zero]]
    have := sum_nonneg fun g (hg : g ∈ S.erase z) => sub_nonneg.2 (sh_le hM (Ne.symm (mem_erase.1 hg).1))
    rw [sum_const, nsmul_eq_mul, mul_one]; linarith
  have uS : ∀ h ∈ T, (S.card : ℚ) ≤ un G Q h := by
    intro h hh
    unfold un
    have : S ⊆ Q.erase h := fun y hy => mem_erase.2 ⟨Ne.symm (hne h hh y hy), SQ hy⟩
    calc (S.card : ℚ) = ∑ g ∈ S, (1 - sh G Q h g) := by
          rw [sum_congr rfl fun g hg => by rw [sh_s, (eqs g hg).2.2.2.1 h hh, sub_zero]]; simp
      _ ≤ _ := sum_le_sum_of_subset_of_nonneg this fun g hg _ =>
          sub_nonneg.2 (sh_le hM (Ne.symm (mem_erase.1 hg).1))
  have hT1 : (1 : ℚ) ≤ T.card := by exact_mod_cast card_pos.2 ⟨h, hh⟩
  have hS1 : (1 : ℚ) ≤ S.card := by exact_mod_cast card_pos.2 ⟨z, hz⟩
  have dle : ∀ z, d z ≤ T.card := fun z => by
    have := sum_le_sum fun h hh => (show n h z ≤ 1 by rcases (h01 h hh).2 z with c | c <;> simp [c])
    simpa [d] using this
  have hc : (T.card : ℚ) + S.card = k + 1 := by rw [← (eqs z hz).2.2.2.2.2]; exact_mod_cast hcard
  have hk6' : (6 : ℚ) ≤ k := by exact_mod_cast hk6
  -- some stuck vertex is joined to every good one
  have full : ∃ z ∈ S, d z = e G k Q z := by
    by_contra c; push Not at c
    have f1 : ∀ z ∈ S, e G k Q z = 1 := fun z hz => by
      rcases mul_eq_zero.1 (eqs z hz).1 with r | r
      · linarith
      · exact absurd (by linarith) (c z hz)
    have f2 : ∀ y ∈ T, y = h := by
      have : T.card ≤ 1 := by have := uT z hz; rw [f1 z hz] at this; exact_mod_cast this
      exact fun y hy => card_le_one.1 this y hy h hh
    have f3 : ∀ z ∈ S, n h z = 0 := fun z hz => by
      rcases (h01 h hh).2 z with r | r
      · exact r
      · refine absurd ?_ (c z hz)
        rw [f1 z hz]; simp only [d]
        rw [sum_eq_single_of_mem h hh fun y hy r' => absurd (f2 y hy) r', r]
    have f4 : un G Q h = 0 := by
      rw [hu h hh]
      refine sum_eq_zero fun y hy => ?_
      by_cases r : y ∈ T
      · rw [f2 y r, (h01 h hh).1, zero_mul]
      · rw [f3 y (hST y hy r), zero_mul]
    have := uS h hh; linarith
  obtain ⟨z, hz, hdz⟩ := full
  have g1 : ∀ h ∈ T, n h z = 1 := by
    have : ∑ h ∈ T, (1 - n h z) = 0 := by
      have r1 := uT z hz
      have r2 := dle z
      rw [sum_sub_distrib]; simp only [d] at hdz r2; simp; linarith
    intro h hh
    have := (sum_eq_zero_iff_of_nonneg fun h hh => by
      rcases (h01 h hh).2 z with c | c <;> simp [c]).1 this h hh
    linarith
  have g2 : ∀ h ∈ T, ∀ y ∈ Q, y ≠ z → n h y = 0 := by
    intro h hh y hy hyz
    have r1 := he h hh
    rw [(eqs z hz).2.2.1 h hh (g1 h hh), ← add_sum_erase _ _ (SQ hz), g1 h hh] at r1
    exact (sum_eq_zero_iff_of_nonneg fun y _ => hnn h hh y).1 (by linarith) y (mem_erase.2 ⟨hyz, hy⟩)
  have g3 : ∀ z' ∈ S, z' = z := by
    intro z' hz'
    by_contra c
    have r1 : d z' = 0 := sum_eq_zero fun h hh => g2 h hh z' (SQ hz') c
    have r2 := uT z' hz'
    have r3 : e G k Q z' = 1 := by
      have := (eqs z' hz').1
      rw [r1, sub_zero] at this
      rcases mul_eq_zero.1 this with r | r <;> linarith
    have r4 : un G Q h = e G k Q z := by
      rw [hu h hh, sum_eq_single_of_mem z (SQ hz) fun y hy r => by rw [g2 h hh y hy r, zero_mul],
        g1 h hh, one_mul]
    have r5 := uS h hh
    have r6 := dle z
    linarith
  exact finish z (fun y hy c => g3 y (hST y hy c)) fun _ _ => by
    change o G Q z + d z = k
    rw [hdz]; unfold e; ring

/-- The same conclusion for a set `Q` of any size, if every vertex of `Q` is an integer combination
of outside neighbourhoods. In particular it applies to windows: complete branches outside `Q`, the
leaves of the open branches inside. -/
theorem fill_of_good (hg : ∀ h ∈ Q, Good G Q h) :
    ∃ H : SimpleGraph V, H.IsRegularOfDegree k ∧ (∀ x, Fin H x) ∧
      ∀ x y, x ∉ Q ∨ y ∉ Q → (H.Adj x y ↔ G.Adj x y) := by
  have : ∀ h, ∃ ℓ : V → ℤ, h ∈ Q → Inv G Q h fun w => ℓ w := fun h => by
    by_cases hh : h ∈ Q
    · obtain ⟨ℓ, hl⟩ := hg h hh; exact ⟨ℓ, fun _ => hl⟩
    · exact ⟨0, fun c => absurd c hh⟩
  choose L hL using this
  obtain ⟨z⟩ : Nonempty V := Fintype.card_pos_iff.1 (by rw [hn]; positivity)
  exact assemble hM hn Q (Subset.refl _) (fun h => rw' G k Q h fun w => L h w)
    (fun h hh y => by
      have := rwZ (G := G) (k := k) (Q := Q) 1 (h := h) (ℓ := fun w => (L h w : ℚ))
        (fun w => by simpa using IsZ.int (L h w)) y
      simpa [IsZ] using this)
    (fun h hh x hx => r1 hM (hL h hh) hx) (fun h hh x hx => r2 hM hh (hL h hh) hx)
    (fun h hh => r3 hM hn (hL h hh))
    (fun h hh h' hh' => r4 hM hn hh (hL h hh) (hL h' hh') hh') z
    (fun y hy c => absurd hy c) fun h c => absurd h c

end Finished

namespace Finished

open Finset SimpleGraph Classical

/-- **Degree 57.** A graph on 3250 vertices in which everything is right outside some 58 vertices
becomes a Moore graph after changing edges among those vertices. -/
theorem fill57 {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} {Q : Finset V}
    (hn : Fintype.card V = 3250) (hQ : Q.card ≤ 58)
    (hd : ∀ x, x ∉ Q → G.degree x = 57)
    (h : ∀ x, x ∉ Q → ∀ y, y ∉ Q → x ≠ y → ∑ z, a G x z * a G z y + a G x y = 1) :
    ∃ H : SimpleGraph V, H.IsRegularOfDegree 57 ∧ (∀ x, Fin H x) ∧
      ∀ x y, x ∉ Q ∨ y ∉ Q → (H.Adj x y ↔ G.Adj x y) := by
  refine fill (k := 57) (fun x hx y hy => ?_) (by rw [hn]; norm_num) (Or.inr ⟨hQ, by norm_num⟩)
  by_cases c : x = y
  · subst c
    have : ∑ z, a G x z * a G z x = 57 := by
      have e1 : ∑ z, a G x z = 57 := by
        unfold a; rw [sum_boole, ← neighborFinset_eq_filter, card_neighborFinset_eq_degree, hd x hx]; rfl
      rw [← e1]; exact sum_congr rfl fun z _ => by rw [a_symm G z x, a_sq]
    unfold M; rw [this, a_self]; simp
  · unfold M; rw [h x hx y hy c]; simp [c]

end Finished

import Finished.Cover

/-!
# Few failures: either a handful of crowded vertices explains them, or there are about `3k`

Call an unfinished vertex crowded if it has at least `D` unfinished neighbours; `Q` is the set of
crowded vertices. If every wrong pair meets `Q`, `repair` applies and `G` is a Moore graph. If not,
the uncrowded vertices with a wrong pair among themselves form a set `L`, and counting walks between
vertices of `L` shows that `L` is large.
-/

namespace Finished

open Finset SimpleGraph Classical

set_option linter.unusedSectionVars false

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} {k : ℕ}

/-- vertices outside `Q` in a wrong pair with another vertex outside `Q` -/
noncomputable def L (G : SimpleGraph V) (k : ℕ) (Q : Finset V) : Finset V :=
  univ.filter fun x => x ∉ Q ∧ ∃ y, y ∉ Q ∧ M G k x y ≠ 0

theorem mem_L {Q : Finset V} {x : V} : x ∈ L G k Q ↔ x ∉ Q ∧ ∃ y, y ∉ Q ∧ M G k x y ≠ 0 := by
  simp [L]

theorem L_right {Q : Finset V} {x y : V} (hx : x ∈ L G k Q) (hy : y ∉ Q) (h : M G k x y ≠ 0) :
    y ∈ L G k Q := mem_L.2 ⟨hy, x, (mem_L.1 hx).1, by rwa [M_symm]⟩

theorem L_sub (hr : G.IsRegularOfDegree k) (hn : Fintype.card V = k ^ 2 + 1) {Q : Finset V} {x : V}
    (hx : x ∈ L G k Q) : x ∈ B G := by
  obtain ⟨_, y, _, h⟩ := mem_L.1 hx; exact (zero_of hr hn h).1

/-- finished vertices next to `Q` -/
noncomputable def near (G : SimpleGraph V) (Q : Finset V) : Finset V :=
  (B G)ᶜ.filter fun g => ∃ h ∈ Q, G.Adj g h

/-- **The count.** For any set `Q`, the wrong pairs inside `L` number at most
`|L| (|L| - k - 1)`, plus the finished vertices next to `Q`, plus the sum of `d` over `L`. -/
theorem wrong_pairs (hr : G.IsRegularOfDegree k) (hn : Fintype.card V = k ^ 2 + 1) (Q : Finset V) :
    ∑ x ∈ L G k Q, (((L G k Q).filter fun y => M G k x y ≠ 0).card : ℤ) ≤
      (L G k Q).card * ((L G k Q).card - k - 1) + (near G Q).card + ∑ x ∈ L G k Q, d G x := by
  set T := L G k Q with hT
  let t : V → ℤ := fun v => ∑ x ∈ T, a G v x
  have tn : ∀ v, 0 ≤ t v := fun v => sum_nonneg fun x _ => a_nonneg G v x
  have sq : ∀ S : Finset V, ∑ v ∈ S, t v * t v
      = ∑ x ∈ T, ∑ y ∈ T, ∑ v ∈ S, a G x v * a G v y := by
    intro S
    simp only [t, sum_mul_sum]
    rw [sum_comm]
    refine sum_congr rfl fun x _ => ?_
    rw [sum_comm]
    exact sum_congr rfl fun y _ => sum_congr rfl fun v _ => by rw [a_symm G v x]
  -- all vertices
  have h1 : ∑ v, t v * t v = (∑ x ∈ T, ∑ y ∈ T, M G k x y) + (T.card : ℤ) * T.card
      - (∑ x ∈ T, t x) + T.card * ((k : ℤ) - 1) := by
    rw [sq]
    have : ∀ x ∈ T, ∑ y ∈ T, ∑ v, a G x v * a G v y
        = (∑ y ∈ T, M G k x y) + T.card - t x + ((k : ℤ) - 1) := by
      intro x hx
      have e : ∀ y ∈ T, ∑ v, a G x v * a G v y
          = M G k x y + 1 - a G x y + (if x = y then (k : ℤ) - 1 else 0) := by
        intro y _; unfold M; ring
      rw [sum_congr rfl e, sum_add_distrib, sum_sub_distrib, sum_add_distrib]
      simp [t, hx]
    rw [sum_congr rfl this]
    simp only [sum_add_distrib, sum_sub_distrib, sum_const, nsmul_eq_mul]; ring
  have h2 : ∑ v, t v = k * T.card := by
    simp only [t]; rw [sum_comm, sum_congr rfl fun x _ => deg' hr x]; simp [mul_comm]
  -- finished vertices
  have h3 : ∑ v ∈ (B G)ᶜ, (2 * t v - t v * t v) ≤ (near G Q).card := by
    have : ∀ v ∈ (B G)ᶜ, 2 * t v - t v * t v ≤ if ∃ h ∈ Q, G.Adj v h then 1 else 0 := by
      intro v hv
      have hv : Fin G v := by simpa [B] using hv
      split_ifs with c
      · nlinarith [sq_nonneg (t v - 1)]
      · have h01 : t v ≠ 1 := by
          intro h
          obtain ⟨x, hx, hax⟩ : ∃ x ∈ T, a G v x ≠ 0 := by
            by_contra c; push Not at c
            have : t v = 0 := sum_eq_zero c
            lia
          have hvx : G.Adj v x := by by_contra c; exact hax (by simp [a, c])
          obtain ⟨hxQ, x', hx', hne⟩ := mem_L.1 hx
          have hx'T : x' ∈ T := L_right hx hx' hne
          have hc := cancel hr hn x' hv
          have h5 : ∀ y, y ≠ x → M G k x' y * a G y v = 0 := by
            intro y hy
            by_contra c1
            have c2 : M G k x' y ≠ 0 := left_ne_zero_of_mul c1
            have c3 : G.Adj v y := by
              by_contra c4; exact (right_ne_zero_of_mul c1) (by simp [a, G.adj_comm, c4])
            have hyT : y ∈ T := L_right hx'T (fun hyQ => c ⟨y, hyQ, c3⟩) c2
            have : a G v x + a G v y ≤ t v := by
              rw [← sum_pair hy.symm]
              exact sum_le_sum_of_subset_of_nonneg (by intro z; simp; rintro (rfl | rfl) <;> assumption)
                fun z _ _ => a_nonneg G v z
            rw [a_adj G hvx, a_adj G c3] at this; lia
          rw [sum_eq_single x (fun y _ hy => h5 y hy) (by simp), a_adj G hvx.symm, mul_one] at hc
          exact hne (by rw [M_symm]; exact hc)
        have h0 := tn v
        rcases le_or_gt (t v) 0 with h | h
        · have : t v = 0 := le_antisymm h h0
          simp [this]
        · have : 2 ≤ t v := by lia
          nlinarith
    refine (sum_le_sum this).trans ?_
    rw [sum_boole]; rfl
  -- unfinished vertices
  have h4 : (∑ x ∈ T, ∑ y ∈ T, M G k x y) + ∑ x ∈ T, ((T.filter fun y => M G k x y ≠ 0).card : ℤ)
      - ∑ x ∈ T, t x + ∑ x ∈ T, d G x ≤ ∑ v ∈ B G, t v * t v := by
    rw [sq, ← sum_add_distrib, ← sum_sub_distrib, ← sum_add_distrib]
    refine sum_le_sum fun x hx => ?_
    have e1 : ((T.filter fun y => M G k x y ≠ 0).card : ℤ) = ∑ y ∈ T, if M G k x y ≠ 0 then 1 else 0 := by
      rw [sum_boole]
    have e2 : d G x = ∑ y ∈ T, if x = y then d G x else 0 := by simp [hx]
    rw [e1, e2, ← sum_add_distrib, ← sum_sub_distrib, ← sum_add_distrib]
    refine sum_le_sum fun y _ => ?_
    have hW : 0 ≤ ∑ v ∈ B G, a G x v * a G v y :=
      sum_nonneg fun v _ => mul_nonneg (a_nonneg G x v) (a_nonneg G v y)
    have ha := a_nonneg G x y
    by_cases hxy : x = y
    · subst hxy
      rw [M_self hr, a_self]
      simp only [ne_eq, not_true_eq_false, ite_false, ite_true]
      have : ∑ v ∈ B G, a G x v * a G v x = d G x :=
        sum_congr rfl fun v _ => by rw [a_symm G v x, a_sq]
      rw [this]; lia
    · have hge := M_ge (G := G) (k := k) x y hxy
      simp only [hxy, ite_false]
      rcases lt_trichotomy (M G k x y) 0 with h | h | h
      · rw [ite_eq_left h.ne]; lia
      · rw [h]; simp; lia
      · rw [ite_eq_left h.ne']
        have e : ∑ v ∈ B G, a G x v * a G v y = ∑ v, a G x v * a G v y := by
          refine sum_subset (subset_univ _) fun v _ hv => ?_
          have hv : Fin G v := by simpa [B] using hv
          by_contra c
          have c1 : G.Adj x v := by by_contra c'; exact left_ne_zero_of_mul c (by simp [a, c'])
          have c2 : G.Adj v y := by by_contra c'; exact right_ne_zero_of_mul c (by simp [a, c'])
          exact h.ne' (good_mid hr hn hv c1 c2 hxy)
        have e' : ∑ v, a G x v * a G v y = M G k x y + 1 - a G x y := by
          unfold M; simp only [hxy, ite_false]; ring
        rw [e, e']; lia
  have h5 : ∑ v ∈ B G, t v = ∑ x ∈ T, d G x := by
    simp only [t, d]; rw [sum_comm]
    exact sum_congr rfl fun x _ => sum_congr rfl fun v _ => a_symm G v x
  have h6 := sum_add_sum_compl (B G) t
  have h7 := sum_add_sum_compl (B G) fun v => t v * t v
  rw [sum_sub_distrib, ← mul_sum] at h3
  have e : (T.card : ℤ) * (T.card - k - 1) = T.card * T.card + T.card * ((k : ℤ) - 1) - 2 * (k * T.card) := by
    ring
  rw [e]
  beta_reduce at h7
  lia

/-- **The covered case.** If every wrong pair meets a set of at most three vertices, every vertex is
finished. -/
theorem covered (hr : G.IsRegularOfDegree k) (hn : Fintype.card V = k ^ 2 + 1) (hk : 5 ≤ k)
    (Q : Finset V) (hq : Q.card ≤ 3) (hQ : ∀ x, x ∉ Q → ∀ y, y ∉ Q → M G k x y = 0) (x : V) :
    Fin G x := by
  have hp : ∀ h ∈ Q, ∃ x, x ∉ Q ∧ G.Adj x h ∧ ∀ h' ∈ Q, G.Adj x h' → h' = h := by
    intro h hh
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
    lia
  obtain ⟨H, hH, hF, hE⟩ := repair hr hn Q hQ hp
  let e : V → V → ℤ := fun x y => a H x y - a G x y
  have e0 : ∀ x y, x ∉ Q ∨ y ∉ Q → e x y = 0 := by
    intro x y h; simp only [e, a, hE x y h]; ring
  have es : ∀ x y, e x y = e y x := fun x y => by simp only [e]; rw [a_symm H, a_symm G]
  have ed : ∀ x, e x x = 0 := fun x => by simp [e, a_self]
  have er : ∀ x, ∑ y ∈ Q, e x y = 0 := by
    intro x
    rw [sum_subset (subset_univ Q) fun y _ hy => e0 x y (Or.inr hy)]
    simp only [e, sum_sub_distrib, deg hH, deg hr, sub_self]
  have all : ∀ x ∈ Q, ∀ y ∈ Q, e x y = 0 := by
    have hc : Q.card = 0 ∨ Q.card = 1 ∨ Q.card = 2 ∨ Q.card = 3 := by lia
    rcases hc with h | h | h | h
    · rw [card_eq_zero.1 h]; simp
    · obtain ⟨p, rfl⟩ := card_eq_one.1 h
      simp [ed]
    · obtain ⟨p, q, hpq, rfl⟩ := card_eq_two.1 h
      have h1 := er p
      rw [sum_pair hpq, ed, zero_add] at h1
      have h2 := es p q
      simp [ed, h1, ← h2]
    · obtain ⟨p, q, r, hpq, hpr, hqr, rfl⟩ := card_eq_three.1 h
      have hs : ∀ x, e x p + (e x q + e x r) = 0 := fun x => by
        rw [← er x, sum_insert (by simp [hpq, hpr]), sum_pair hqr]
      have h1 := hs p; have h2 := hs q; have h3 := hs r
      rw [ed] at h1 h2 h3
      have s1 := es p q; have s2 := es p r; have s3 := es q r
      intro x hx y hy
      simp only [mem_insert, mem_singleton] at hx hy
      rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl <;>
        first | exact ed _ | lia
  have hHG : H = G := by
    ext x y
    have h : e x y = 0 := by
      by_cases h : x ∈ Q ∧ y ∈ Q
      · exact all x h.1 y h.2
      · exact e0 x y (by tauto)
    simp only [e, a] at h
    by_cases h1 : H.Adj x y <;> by_cases h2 : G.Adj x y <;> simp_all
  rw [← hHG]; exact hF x

theorem cast_pred_mul (m : ℕ) : ((m * (m - 1) : ℕ) : ℤ) = m * ((m : ℤ) - 1) := by
  cases m <;> simp

/-- the finite check on one row: `q` crowded vertices, smallest values `m₁`, `m₂` of `d` on the two
signs, `n₁` crowded vertices of the first sign -/
def RowCheck (k D S q N : ℕ) : Prop := ∀ m₁ < D, ∀ m₂ < D, ∀ n₁ ≤ q,
  S < (k - m₂ - n₁) * (m₁ * (m₁ - 1)) + (k - m₁ - (q - n₁)) * (m₂ * (m₂ - 1)) + q * (D * (D - 1)) ∨
    N + m₁ + m₂ + q ≤ 2 * k

/-- the finite check on the size `t` of `L` -/
def SumCheck (k D S b q N : ℕ) : Prop := ∀ t ≤ b, N < t → ∃ s < k,
  2 * s * (t * t + q * (k - D)) + S + s * (s + 1) * t
    < 2 * s * (t * N + t * (k + 1)) + q * (D * (D - 1))

instance (k D S q N : ℕ) : Decidable (RowCheck k D S q N) := by unfold RowCheck; infer_instance
instance (k D S b q N : ℕ) : Decidable (SumCheck k D S b q N) := by unfold SumCheck; infer_instance

theorem f_nonneg (x : V) : 0 ≤ d G x * (d G x - 1) := by
  have := d_nonneg (G := G) x
  rcases this.eq_or_lt with h | h
  · rw [← h]; simp
  · exact mul_nonneg this (by lia)

theorem f_mono {x : V} {m : ℕ} (h : (m : ℤ) ≤ d G x) :
    ((m * (m - 1) : ℕ) : ℤ) ≤ d G x * (d G x - 1) := by
  rw [cast_pred_mul]
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simpa using f_nonneg x
  · have : (1 : ℤ) ≤ m := by exact_mod_cast hm
    nlinarith

/-- **The split.** With the finite checks, a graph with at most `b` unfinished vertices has none. -/
theorem split (hr : G.IsRegularOfDegree k) (hn : Fintype.card V = k ^ 2 + 1) (hk : 5 ≤ k)
    (D S b q₀ : ℕ) (N : ℕ → ℕ) (hb : (B G).card ≤ b) (hS : b * (b - (k + 1)) ≤ S)
    (hq3 : q₀ ≤ 3) (hqD : q₀ + D ≤ k) (hq : S < (q₀ + 1) * (D * (D - 1)))
    (hrow : ∀ q ≤ q₀, RowCheck k D S q (N q)) (hsum : ∀ q ≤ q₀, SumCheck k D S b q (N q))
    (x : V) : Fin G x := by
  have hB : ∑ x ∈ B G, d G x * (d G x - 1) ≤ S := by
    refine (squares hr hn).trans ?_
    rcases le_or_gt (B G).card (k + 1) with h | h
    · have : ((B G).card : ℤ) ≤ k + 1 := by exact_mod_cast h
      have h0 : (0 : ℤ) ≤ S := by positivity
      nlinarith [Nat.cast_nonneg (α := ℤ) (B G).card]
    · have h1 : (B G).card * ((B G).card - (k + 1)) ≤ S :=
        (Nat.mul_le_mul hb (by lia)).trans hS
      have h2 : (((B G).card * ((B G).card - (k + 1)) : ℕ) : ℤ) ≤ S := by exact_mod_cast h1
      rw [Nat.cast_mul, Nat.cast_sub h.le] at h2
      push_cast at h2; linarith
  set Q := (B G).filter fun x => (D : ℤ) ≤ d G x with hQ
  have QB : Q ⊆ B G := filter_subset _ _
  have hQs : ((Q.card * (D * (D - 1)) : ℕ) : ℤ) ≤ ∑ x ∈ Q, d G x * (d G x - 1) := by
    rw [Nat.cast_mul, ← nsmul_eq_mul]
    exact card_nsmul_le_sum _ _ _ fun w hw => f_mono (mem_filter.1 hw).2
  have sub : ∀ T ⊆ B G, Disjoint T Q →
      ∑ x ∈ T, d G x * (d G x - 1) + ((Q.card * (D * (D - 1)) : ℕ) : ℤ) ≤ S := by
    intro T hT hd
    have h1 : ∑ x ∈ T ∪ Q, d G x * (d G x - 1) ≤ ∑ x ∈ B G, d G x * (d G x - 1) :=
      sum_le_sum_of_subset_of_nonneg (union_subset hT QB) fun w _ _ => f_nonneg w
    rw [sum_union hd] at h1; linarith
  have hqc : Q.card ≤ q₀ := by
    by_contra h
    have h1 := sub ∅ (by simp) (by simp)
    rw [sum_empty, zero_add] at h1
    have h1 : Q.card * (D * (D - 1)) ≤ S := by exact_mod_cast h1
    have : (q₀ + 1) * (D * (D - 1)) ≤ Q.card * (D * (D - 1)) := Nat.mul_le_mul_right _ (by lia)
    lia
  by_cases hL : L G k Q = ∅
  · refine covered hr hn hk Q (hqc.trans hq3) (fun x hx y hy => ?_) x
    by_contra h
    have : x ∈ L G k Q := mem_L.2 ⟨hx, y, hy, h⟩
    rw [hL] at this; simp at this
  exfalso
  have light : ∀ y, y ∉ Q → y ∈ B G → d G y < D := by
    intro y h1 h2; by_contra h; exact h1 (mem_filter.2 ⟨h2, by linarith⟩)
  -- one row
  have hR : ∀ x ∈ L G k Q, N Q.card ≤ ((L G k Q).filter fun y => M G k x y ≠ 0).card := by
    intro x hx
    obtain ⟨hxQ, y, hyQ, hy⟩ := mem_L.1 hx
    have big : ∀ T : Finset V, (k : ℤ) - d G y ≤ T.card → (T \ Q).Nonempty := by
      intro T hT
      have h1 := light y hyQ (zero_of hr hn hy).2
      rw [nonempty_iff_ne_empty]; intro h
      have := card_le_card (sdiff_eq_empty_iff_subset.1 h)
      lia
    have both : (Neg G k x \ Q).Nonempty ∧ (Pos G k x \ Q).Nonempty := by
      rcases lt_or_gt_of_ne hy with h | h
      · exact ⟨⟨y, by simp [Neg, h, hyQ]⟩, big _ ((other_sign hr hn x y).1 h)⟩
      · exact ⟨big _ ((other_sign hr hn x y).2 h), ⟨y, by simp [Pos, h, hyQ]⟩⟩
    obtain ⟨y₁, hy1, hy1'⟩ := exists_min_image _ (fun y => d G y) both.1
    obtain ⟨z₁, hz1, hz1'⟩ := exists_min_image _ (fun y => d G y) both.2
    have hy0 : M G k x y₁ < 0 ∧ y₁ ∉ Q := by simpa [Neg] using hy1
    have hz0 : 0 < M G k x z₁ ∧ z₁ ∉ Q := by simpa [Pos] using hz1
    obtain ⟨m₁, hm1⟩ := Int.eq_ofNat_of_zero_le (d_nonneg (G := G) y₁)
    obtain ⟨m₂, hm2⟩ := Int.eq_ofNat_of_zero_le (d_nonneg (G := G) z₁)
    have l1 := light y₁ hy0.2 (zero_of hr hn hy0.1.ne).2
    have l2 := light z₁ hz0.2 (zero_of hr hn hz0.1.ne').2
    have s1 := (other_sign hr hn x z₁).2 hz0.1
    have s2 := (other_sign hr hn x y₁).1 hy0.1
    have c1 := card_sdiff_add_card_inter (Neg G k x) Q
    have c2 := card_sdiff_add_card_inter (Pos G k x) Q
    have hd : Disjoint (Neg G k x) (Pos G k x) := by
      rw [Finset.disjoint_left]; intro y; simp [Neg, Pos]; intro h; linarith
    have c3 : (Neg G k x ∩ Q).card + (Pos G k x ∩ Q).card ≤ Q.card := by
      rw [← card_union_of_disjoint (hd.mono inter_subset_left inter_subset_left)]
      exact card_le_card (union_subset inter_subset_right inter_subset_right)
    have hd' : Disjoint (Neg G k x \ Q) (Pos G k x \ Q) := hd.mono sdiff_subset sdiff_subset
    have c4 : (Neg G k x \ Q).card + (Pos G k x \ Q).card
        ≤ ((L G k Q).filter fun y => M G k x y ≠ 0).card := by
      rw [← card_union_of_disjoint hd']
      refine card_le_card fun w hw => ?_
      have hw' : M G k x w ≠ 0 ∧ w ∉ Q := by
        rcases mem_union.1 hw with h | h
        · have : M G k x w < 0 ∧ w ∉ Q := by simpa [Neg] using h
          exact ⟨this.1.ne, this.2⟩
        · have : 0 < M G k x w ∧ w ∉ Q := by simpa [Pos] using h
          exact ⟨this.1.ne', this.2⟩
      exact mem_filter.2 ⟨L_right hx hw'.2 hw'.1, hw'.1⟩
    have c5 := sub ((Neg G k x \ Q) ∪ (Pos G k x \ Q)) (by
        intro w hw
        rcases mem_union.1 hw with h | h
        · have : M G k x w < 0 ∧ w ∉ Q := by simpa [Neg] using h
          exact (zero_of hr hn this.1.ne).2
        · have : 0 < M G k x w ∧ w ∉ Q := by simpa [Pos] using h
          exact (zero_of hr hn this.1.ne').2)
      (disjoint_union_left.2 ⟨sdiff_disjoint, sdiff_disjoint⟩)
    rw [sum_union hd'] at c5
    have c6 : (((Neg G k x \ Q).card * (m₁ * (m₁ - 1)) : ℕ) : ℤ)
        ≤ ∑ w ∈ Neg G k x \ Q, d G w * (d G w - 1) := by
      rw [Nat.cast_mul, ← nsmul_eq_mul]
      exact card_nsmul_le_sum _ _ _ fun w hw => f_mono (by rw [← hm1]; exact hy1' w hw)
    have c7 : (((Pos G k x \ Q).card * (m₂ * (m₂ - 1)) : ℕ) : ℤ)
        ≤ ∑ w ∈ Pos G k x \ Q, d G w * (d G w - 1) := by
      rw [Nat.cast_mul, ← nsmul_eq_mul]
      exact card_nsmul_le_sum _ _ _ fun w hw => f_mono (by rw [← hm2]; exact hz1' w hw)
    have c8 : (Neg G k x \ Q).card * (m₁ * (m₁ - 1)) + (Pos G k x \ Q).card * (m₂ * (m₂ - 1))
        + Q.card * (D * (D - 1)) ≤ S := by
      have := (add_le_add (add_le_add c6 c7) le_rfl).trans c5
      exact_mod_cast this
    rcases hrow _ hqc m₁ (by lia) m₂ (by lia) (Neg G k x ∩ Q).card (by lia) with h | h
    · have e1 := Nat.mul_le_mul_right (m₁ * (m₁ - 1))
        (show k - m₂ - (Neg G k x ∩ Q).card ≤ (Neg G k x \ Q).card by lia)
      have e2 := Nat.mul_le_mul_right (m₂ * (m₂ - 1))
        (show k - m₁ - (Q.card - (Neg G k x ∩ Q).card) ≤ (Pos G k x \ Q).card by lia)
      exact absurd (h.trans_le ((Nat.add_le_add_right (Nat.add_le_add e1 e2) _).trans c8)) (lt_irrefl _)
    · lia
  -- all rows
  have hnear : ((near G Q).card : ℤ) ≤ Q.card * ((k : ℤ) - D) := by
    have h1 : near G Q ⊆ Q.biUnion fun h => univ.filter fun g => G.Adj g h ∧ Fin G g := by
      intro g hg
      simp only [near, mem_filter, mem_compl, mem_B, not_not] at hg
      obtain ⟨h1, h, h2, h3⟩ := hg
      exact mem_biUnion.2 ⟨h, h2, by simp [h1, h3]⟩
    have h2 := (card_le_card h1).trans card_biUnion_le
    have h3 : ((near G Q).card : ℤ) ≤ ∑ h ∈ Q, ((univ.filter fun g => G.Adj g h ∧ Fin G g).card : ℤ) := by
      exact_mod_cast h2
    refine h3.trans ((sum_le_card_nsmul _ _ ((k : ℤ) - D) fun h hh => ?_).trans (by simp))
    rw [fin_nbrs hr]
    have := (mem_filter.1 hh).2
    linarith
  have hw := wrong_pairs hr hn Q
  have h1 : ((L G k Q).card : ℤ) * N Q.card
      ≤ ∑ x ∈ L G k Q, (((L G k Q).filter fun y => M G k x y ≠ 0).card : ℤ) := by
    rw [← nsmul_eq_mul]
    exact card_nsmul_le_sum _ _ _ fun x hx => by exact_mod_cast hR x hx
  have LB : L G k Q ⊆ B G := fun x hx => L_sub hr hn hx
  have h2 := sub _ LB (by rw [Finset.disjoint_left]; exact fun x hx => (mem_L.1 hx).1)
  obtain ⟨x₀, hx0⟩ := nonempty_iff_ne_empty.2 hL
  have h3 : N Q.card < (L G k Q).card := by
    refine (hR x₀ hx0).trans_lt (card_lt_card ?_)
    rw [filter_ssubset]; exact ⟨x₀, hx0, by simp [M_self hr]⟩
  obtain ⟨s, -, hs⟩ := hsum _ hqc _ ((card_le_card LB).trans hb) h3
  have h4 : 2 * (s : ℤ) * ∑ x ∈ L G k Q, d G x
      ≤ ∑ x ∈ L G k Q, d G x * (d G x - 1) + s * (s + 1) * (L G k Q).card := by
    have : ∀ x ∈ L G k Q, 2 * (s : ℤ) * d G x ≤ d G x * (d G x - 1) + s * (s + 1) := by
      intro x _
      rcases le_or_gt (d G x) s with h | h <;> nlinarith
    have := sum_le_sum this
    rw [← mul_sum, sum_add_distrib, sum_const, nsmul_eq_mul] at this
    linarith
  have hs' : 2 * (s : ℤ) * ((L G k Q).card * (L G k Q).card + Q.card * ((k : ℤ) - D)) + S
      + s * (s + 1) * (L G k Q).card < 2 * s * ((L G k Q).card * N Q.card
      + (L G k Q).card * (k + 1)) + ((Q.card * (D * (D - 1)) : ℕ) : ℤ) := by
    rw [← Nat.cast_sub (show D ≤ k by lia)]; exact_mod_cast hs
  have h5 := mul_le_mul_of_nonneg_left (h1.trans (hw.trans (add_le_add (add_le_add le_rfl hnear) le_rfl)))
    (show (0 : ℤ) ≤ 2 * s by positivity)
  linarith

/-- Degree 13: no unfinished vertex, or at least 27. -/
theorem split13 (hr : G.IsRegularOfDegree 13) (hn : Fintype.card V = 13 ^ 2 + 1)
    (hB : (B G).Nonempty) : 27 ≤ (B G).card := by
  by_contra h
  obtain ⟨x, hx⟩ := hB
  exact mem_B.1 hx (split hr hn (by norm_num) 11 312 26 2 (fun q => if q = 0 then 17 else if q = 1 then 18 else 19)
    (by lia) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by decide +kernel)
    (by decide +kernel) x)

/-- Degree 21: no unfinished vertex, or at least 46. -/
theorem split21 (hr : G.IsRegularOfDegree 21) (hn : Fintype.card V = 21 ^ 2 + 1)
    (hB : (B G).Nonempty) : 46 ≤ (B G).card := by
  by_contra h
  obtain ⟨x, hx⟩ := hB
  exact mem_B.1 hx (split hr hn (by norm_num) 18 1035 45 3 (fun q => if q = 0 then 30 else if q = 1 then 31 else if q = 2 then 32 else 35)
    (by lia) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by decide +kernel)
    (by decide +kernel) x)

/-- Degree 31: no unfinished vertex, or at least 72. -/
theorem split31 (hr : G.IsRegularOfDegree 31) (hn : Fintype.card V = 31 ^ 2 + 1)
    (hB : (B G).Nonempty) : 72 ≤ (B G).card := by
  by_contra h
  obtain ⟨x, hx⟩ := hB
  exact mem_B.1 hx (split hr hn (by norm_num) 28 2769 71 3 (fun q => if q = 0 then 46 else if q = 1 then 47 else if q = 2 then 49 else 52)
    (by lia) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by decide +kernel)
    (by decide +kernel) x)

/-- Degree 43: no unfinished vertex, or at least 103. -/
theorem split43 (hr : G.IsRegularOfDegree 43) (hn : Fintype.card V = 43 ^ 2 + 1)
    (hB : (B G).Nonempty) : 103 ≤ (B G).card := by
  by_contra h
  obtain ⟨x, hx⟩ := hB
  exact mem_B.1 hx (split hr hn (by norm_num) 40 5916 102 3 (fun q => if q = 0 then 67 else if q = 1 then 68 else if q = 2 then 71 else 74)
    (by lia) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by decide +kernel)
    (by decide +kernel) x)

/-- Degree 57: no unfinished vertex, or at least 140. -/
theorem split57 (hr : G.IsRegularOfDegree 57) (hn : Fintype.card V = 57 ^ 2 + 1)
    (hB : (B G).Nonempty) : 140 ≤ (B G).card := by
  by_contra h
  obtain ⟨x, hx⟩ := hB
  exact mem_B.1 hx (split hr hn (by norm_num) 54 11259 139 3 (fun q => if q = 0 then 91 else if q = 1 then 93 else if q = 2 then 96 else 100)
    (by lia) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by decide +kernel)
    (by decide +kernel) x)

end Finished

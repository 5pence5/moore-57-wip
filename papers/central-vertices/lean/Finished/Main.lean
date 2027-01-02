import Finished.Basic

namespace Finished

open Finset SimpleGraph Classical

set_option linter.unusedSectionVars false

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} {k : ℕ}

theorem mem_B {x : V} : x ∈ B G ↔ ¬ Fin G x := by simp [B]

/-- a finished vertex lies on no triangle -/
theorem no_tri (hr : G.IsRegularOfDegree k) (hn : Fintype.card V = k ^ 2 + 1) {z x y : V}
    (hz : Fin G z) (h1 : G.Adj z x) (h2 : G.Adj z y) : ¬ G.Adj x y := by
  intro h
  have h0 := fin_zero hr hn hz y
  unfold M at h0
  have hzy : z ≠ y := h2.ne
  simp only [hzy, ite_false] at h0
  have hs := fun w (_ : w ∈ univ) => mul_nonneg (a_nonneg G z w) (a_nonneg G w y)
  have := single_le_sum hs (mem_univ x)
  rw [a_adj G h1, a_adj G h] at this
  rw [a_adj G h2] at h0; linarith

/-- two vertices with a common finished neighbour are in order -/
theorem good_mid (hr : G.IsRegularOfDegree k) (hn : Fintype.card V = k ^ 2 + 1) {z x y : V}
    (hz : Fin G z) (h1 : G.Adj x z) (h2 : G.Adj z y) (hxy : x ≠ y) : M G k x y = 0 := by
  unfold M
  have h3 : a G x y = 0 := by simp [a, no_tri hr hn hz h1.symm h2]
  have : ∑ w, a G x w * a G w y = a G x z * a G z y := by
    refine sum_eq_single_of_mem z (mem_univ z) fun w _ hw => ?_
    by_cases h4 : G.Adj x w
    · by_cases h5 : G.Adj w y
      · exact absurd (one_walk hr hn hz hw.symm h1.symm h4 h2 h5.symm) hxy
      · simp [a, h5]
    · simp [a, h4]
  rw [this, a_adj G h1, a_adj G h2, h3]; simp [hxy]

theorem row_signs (hr : G.IsRegularOfDegree k) (hn : Fintype.card V = k ^ 2 + 1) (x : V) :
    ∑ y ∈ Pos G k x, M G k x y = (Neg G k x).card := by
  have h1 := row hr hn x
  rw [← sum_filter_add_sum_filter_not univ (fun y => 0 < M G k x y)] at h1
  have h2 : ∑ y ∈ univ.filter (fun y => ¬ 0 < M G k x y), M G k x y
      = ∑ y ∈ univ.filter (fun y => ¬ 0 < M G k x y), (if M G k x y < 0 then (-1 : ℤ) else 0) := by
    refine sum_congr rfl fun y hy => ?_
    have hy : ¬ 0 < M G k x y := by simpa using hy
    split_ifs with h
    · have : x ≠ y := by rintro rfl; rw [M_self hr] at h; simp at h
      have := M_ge (G := G) (k := k) x y this; lia
    · lia
  have h3 : ∑ y ∈ univ.filter (fun y => ¬ 0 < M G k x y), (if M G k x y < 0 then (-1 : ℤ) else 0)
      = -((Neg G k x).card : ℤ) := by
    rw [← sum_filter, filter_filter, sum_const]
    have : univ.filter (fun y => ¬ 0 < M G k x y ∧ M G k x y < 0) = Neg G k x := by
      ext y; simp [Neg]; intro h; exact h.le
    rw [this]; simp
  rw [h2, h3] at h1; unfold Pos; linarith

/-- everything that goes wrong at `x` is reached through unfinished neighbours -/
theorem signs_le (hr : G.IsRegularOfDegree k) (hn : Fintype.card V = k ^ 2 + 1) {x : V}
    (hx : x ∈ B G) :
    ((Neg G k x).card : ℤ) + (Pos G k x).card ≤ ∑ z ∈ B G, a G x z * d G z := by
  have e1 : ((Neg G k x).card : ℤ) + (Pos G k x).card = ∑ y ∈ Pos G k x, (M G k x y + 1) := by
    rw [sum_add_distrib, row_signs hr hn]; simp
  have hnn : ∀ y z, 0 ≤ a G x z * a G z y := fun y z => mul_nonneg (a_nonneg G x z) (a_nonneg G z y)
  have e2 : ∀ y ∈ Pos G k x, M G k x y + 1 = (∑ z ∈ B G, a G x z * a G z y) + a G x y := by
    intro y hy
    have hy : 0 < M G k x y := by simpa [Pos] using hy
    have hxy : x ≠ y := by rintro rfl; rw [M_self hr] at hy; simp at hy
    have : ∑ z ∈ B G, a G x z * a G z y = ∑ z, a G x z * a G z y := by
      refine sum_subset (subset_univ _) fun z _ hz => ?_
      have hz : Fin G z := by simpa [B] using hz
      by_cases h1 : G.Adj x z
      · by_cases h2 : G.Adj z y
        · have := good_mid hr hn hz h1 h2 hxy; lia
        · simp [a, h2]
      · simp [a, h1]
    rw [this]; unfold M; simp [hxy]
  have hsub : Pos G k x ⊆ (B G).erase x := by
    intro y hy
    have hy : 0 < M G k x y := by simpa [Pos] using hy
    refine mem_erase.2 ⟨?_, (zero_of hr hn hy.ne').2⟩
    rintro rfl; rw [M_self hr] at hy; simp at hy
  rw [e1, sum_congr rfl e2]
  refine (sum_le_sum_of_subset_of_nonneg hsub fun y _ _ =>
    add_nonneg (sum_nonneg fun z _ => hnn y z) (a_nonneg G x y)).trans ?_
  have h1 := add_sum_erase (B G) (fun y => (∑ z ∈ B G, a G x z * a G z y) + a G x y) hx
  have h2 : ∑ y ∈ B G, ((∑ z ∈ B G, a G x z * a G z y) + a G x y)
      = (∑ z ∈ B G, a G x z * d G z) + d G x := by
    rw [sum_add_distrib, sum_comm]; congr 1
    exact sum_congr rfl fun z _ => by rw [← mul_sum]; rfl
  have h3 : ∑ z ∈ B G, a G x z * a G z x = d G x :=
    sum_congr rfl fun z _ => by rw [a_symm G z x, a_sq]
  simp only [h3, a_self, h2] at h1; linarith

theorem d_nonneg (x : V) : 0 ≤ d G x := sum_nonneg fun z _ => a_nonneg G x z

theorem d_le (hr : G.IsRegularOfDegree k) (x : V) : d G x ≤ k := by
  rw [← deg hr x]
  exact sum_le_sum_of_subset_of_nonneg (subset_univ _) fun z _ _ => a_nonneg G x z

/-- **Theorem A.** If every unfinished vertex has at most `t` unfinished neighbours and
`(t+1)^2 < 2k+1`, then every vertex is finished. -/
theorem all_finished (hr : G.IsRegularOfDegree k) (hn : Fintype.card V = k ^ 2 + 1) (t : ℕ)
    (ht : (t + 1) ^ 2 < 2 * k + 1) (h : ∀ x ∈ B G, d G x ≤ t) (x : V) : Fin G x := by
  by_contra hx
  have hx := mem_B.2 hx
  obtain ⟨y, hy⟩ := exists_neg (k := k) hx
  obtain ⟨z, hz⟩ := exists_pos hr hn hx
  have h1 := (other_sign hr hn x y).1 hy
  have h2 := (other_sign hr hn x z).2 hz
  have h3 := h y (zero_of hr hn hy.ne).2
  have h4 := h z (zero_of hr hn hz.ne').2
  have h5 := signs_le hr hn hx
  have h6 : ∑ z ∈ B G, a G x z * d G z ≤ ∑ z ∈ B G, a G x z * t :=
    sum_le_sum fun z hz => mul_le_mul_of_nonneg_left (h z hz) (a_nonneg G x z)
  have h7 : ∑ z ∈ B G, a G x z * (t : ℤ) = d G x * t := by rw [← sum_mul]; rfl
  have h8 : d G x * t ≤ t * t := mul_le_mul_of_nonneg_right (h x hx) (by positivity)
  zify at ht
  nlinarith

/-- **Theorem B.** With `b` unfinished vertices, the sum of `d(d-1)` over them is at most
`b(b-k-1)`. -/
theorem squares (hr : G.IsRegularOfDegree k) (hn : Fintype.card V = k ^ 2 + 1) :
    ∑ x ∈ B G, d G x * (d G x - 1) ≤ ((B G).card : ℤ) * ((B G).card - k - 1) := by
  have hB : ∀ x, ∑ y ∈ B G, M G k x y = 0 := by
    intro x
    rw [← row hr hn x]
    refine sum_subset (subset_univ _) fun y _ hy => ?_
    by_contra h; exact hy (zero_of hr hn h).2
  -- all squares
  have h1 : ∑ g, d G g * d G g = (B G).card * (B G).card - ∑ x ∈ B G, d G x + (k - 1) * (B G).card := by
    have : ∀ g, d G g * d G g = ∑ x ∈ B G, ∑ y ∈ B G, a G x g * a G g y := by
      intro g; unfold d; rw [sum_mul_sum]
      exact sum_congr rfl fun x _ => sum_congr rfl fun y _ => by rw [a_symm G x g]
    simp_rw [this]
    rw [sum_comm]
    have : ∀ x ∈ B G, ∑ g, ∑ y ∈ B G, a G x g * a G g y = (B G).card - d G x + (k - 1) := by
      intro x hx
      rw [sum_comm]
      have e : ∀ y, ∑ g, a G x g * a G g y = M G k x y - a G x y + 1 + (if x = y then (k : ℤ) - 1 else 0) := by
        intro y; unfold M; ring
      simp_rw [e, sum_add_distrib, sum_sub_distrib, hB]
      rw [sum_ite_eq]; simp [hx, d]; ring
    rw [sum_congr rfl this]
    simp only [sum_add_distrib, sum_sub_distrib, sum_const, nsmul_eq_mul]; ring
  have h2 : ∑ g, d G g = k * (B G).card := by
    unfold d; rw [sum_comm, sum_congr rfl fun y _ => deg' hr y]; simp [mul_comm]
  have h3 : ∀ g ∈ univ.filter (fun g => ¬ g ∈ B G), 2 * d G g ≤ d G g * d G g := by
    intro g hg
    have hg : Fin G g := by simpa [B] using hg
    have h0 := d_nonneg (G := G) g
    have h4 : d G g ≠ 1 := by
      intro h1
      have e : d G g = (((B G).filter fun z => G.Adj g z).card : ℤ) := by unfold d a; rw [sum_boole]
      rw [e] at h1
      obtain ⟨y, hy⟩ := card_eq_one.1 (by exact_mod_cast h1)
      have hy' : y ∈ B G ∧ G.Adj g y := by
        have : y ∈ (B G).filter fun z => G.Adj g z := by rw [hy]; simp
        simpa using this
      obtain ⟨x, hx⟩ := exists_neg (k := k) hy'.1
      rw [M_symm] at hx
      have hc := cancel hr hn x hg
      rw [sum_eq_single_of_mem y (mem_univ y), a_adj G hy'.2.symm] at hc
      · lia
      · intro z _ hz
        by_cases hzB : z ∈ B G
        · have : ¬ G.Adj g z := fun h => hz (by
            have : z ∈ (B G).filter fun z => G.Adj g z := by simp [hzB, h]
            rw [hy] at this; simpa using this)
          simp [a, G.adj_comm z g, this]
        · have : M G k x z = 0 := by by_contra h; exact hzB (zero_of hr hn h).2
          rw [this, zero_mul]
    rcases (by lia : d G g = 0 ∨ 2 ≤ d G g) with h | h
    · simp [h]
    · nlinarith
  have h4 := sum_le_sum h3
  have h5 := sum_filter_add_sum_filter_not univ (fun g => g ∈ B G) (fun g => d G g * d G g)
  have h6 := sum_filter_add_sum_filter_not univ (fun g => g ∈ B G) (fun g => d G g)
  have hf : univ.filter (fun g => g ∈ B G) = B G := by ext; simp
  rw [hf] at h5 h6
  rw [← mul_sum] at h4
  have h7 : ∑ x ∈ B G, d G x * (d G x - 1) = ∑ x ∈ B G, d G x * d G x - ∑ x ∈ B G, d G x := by
    rw [← sum_sub_distrib]; exact sum_congr rfl fun x _ => by ring
  rw [h7]; nlinarith

/-- **Theorem C.** If some vertex is unfinished there are numbers `D, E ≤ k`, `u, p ≥ 1` with
`u ≥ k - E`, `p ≥ k - D`, at least `u + p + 1` unfinished vertices, and
`u D(D-1) + p E(E-1) ≤ b(b-k-1)`. -/
theorem numbers (hr : G.IsRegularOfDegree k) (hn : Fintype.card V = k ^ 2 + 1)
    (hB : (B G).Nonempty) : ∃ D E u p : ℤ, 0 ≤ D ∧ D ≤ k ∧ 0 ≤ E ∧ E ≤ k ∧ 1 ≤ u ∧ 1 ≤ p ∧
      k - E ≤ u ∧ k - D ≤ p ∧ u + p + 1 ≤ (B G).card ∧
      u * (D * (D - 1)) + p * (E * (E - 1)) ≤ ((B G).card : ℤ) * ((B G).card - k - 1) := by
  obtain ⟨x, hx⟩ := hB
  have hN : (Neg G k x).Nonempty := by
    obtain ⟨y, hy⟩ := exists_neg (k := k) hx; exact ⟨y, by simpa [Neg] using hy⟩
  have hP : (Pos G k x).Nonempty := by
    obtain ⟨y, hy⟩ := exists_pos hr hn hx; exact ⟨y, by simpa [Pos] using hy⟩
  obtain ⟨y, hy, hy'⟩ := exists_min_image _ (fun y => d G y) hN
  obtain ⟨z, hz, hz'⟩ := exists_min_image _ (fun y => d G y) hP
  have hy0 : M G k x y < 0 := by simpa [Neg] using hy
  have hz0 : 0 < M G k x z := by simpa [Pos] using hz
  have hd : Disjoint (Neg G k x) (Pos G k x) := by
    rw [Finset.disjoint_left]; intro y; simp [Neg, Pos]; intro h; linarith
  have hsub : Neg G k x ∪ Pos G k x ⊆ B G := by
    intro w hw
    rcases mem_union.1 hw with h | h
    · exact (zero_of hr hn (x := x) (by simp [Neg] at h; exact h.ne)).2
    · exact (zero_of hr hn (x := x) (by simp [Pos] at h; exact h.ne')).2
  have hmono : ∀ s t : ℤ, 0 ≤ s → s ≤ t → s * (s - 1) ≤ t * (t - 1) := by
    intro s t h1 h2
    rcases h2.eq_or_lt with h | h
    · rw [h]
    · nlinarith
  have hnn : ∀ t : ℤ, 0 ≤ t * (t - 1) := by
    intro t; rcases le_or_gt t 0 with h | h <;> nlinarith
  refine ⟨d G y, d G z, (Neg G k x).card, (Pos G k x).card, d_nonneg y, d_le hr y, d_nonneg z,
    d_le hr z, by exact_mod_cast hN.card_pos, by exact_mod_cast hP.card_pos,
    (other_sign hr hn x z).2 hz0, (other_sign hr hn x y).1 hy0,
    by exact_mod_cast card_signs hr hn hx, le_trans ?_ (squares hr hn)⟩
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg hsub fun w _ _ => hnn _)
  rw [sum_union hd]
  refine add_le_add ?_ ?_
  · rw [← nsmul_eq_mul]
    exact card_nsmul_le_sum _ _ _ fun w hw => hmono _ _ (d_nonneg y) (hy' w hw)
  · rw [← nsmul_eq_mul]
    exact card_nsmul_le_sum _ _ _ fun w hw => hmono _ _ (d_nonneg z) (hz' w hw)

/-- **Degree 57.** If some vertex is unfinished, at least 101 are. -/
theorem moore57 (hr : G.IsRegularOfDegree 57) (hn : Fintype.card V = 57 ^ 2 + 1)
    (hB : (B G).Nonempty) : 101 ≤ (B G).card := by
  obtain ⟨D, E, u, p, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩ := numbers hr hn hB
  by_contra hb
  have hb : ((B G).card : ℤ) ≤ 100 := by lia
  have h11 : ((B G).card : ℤ) * ((B G).card - (57 : ℕ) - 1) ≤ 4200 := by push_cast; nlinarith
  have h12 : 15 ≤ D + E := by push_cast at *; lia
  have hnn : ∀ t : ℤ, 0 ≤ t * (t - 1) := by
    intro t; rcases le_or_gt t 0 with h | h <;> nlinarith
  have key : ∀ D ∈ Finset.range 58, ∀ E ∈ Finset.range 58, 15 ≤ D + E →
      4200 < max 1 (57 - E) * (D * (D - 1)) + max 1 (57 - D) * (E * (E - 1)) := by decide +kernel
  lift D to ℕ using h1
  lift E to ℕ using h3
  have k1 := key D (by simp; lia) E (by simp; lia) (by lia)
  have k2 : ∀ n : ℕ, ((n * (n - 1) : ℕ) : ℤ) = (n : ℤ) * (n - 1) := by
    intro n; cases n <;> simp
  zify at k1
  have c1 : ((57 - E : ℕ) : ℤ) ≤ 57 - E := by push_cast at *; lia
  have c2 : ((57 - D : ℕ) : ℤ) ≤ 57 - D := by push_cast at *; lia
  have m1 := mul_le_mul_of_nonneg_right (show max 1 ((57 - E : ℕ) : ℤ) ≤ u by
    push_cast at *; exact max_le h5 (c1.trans h7)) (hnn D)
  have m2 := mul_le_mul_of_nonneg_right (show max 1 ((57 - D : ℕ) : ℤ) ≤ p by
    push_cast at *; exact max_le h6 (c2.trans h8)) (hnn E)
  rw [← k2] at m1 m2
  have k1' := k1
  push_cast at k1' m1 m2 h10 h11
  rw [← k2, ← k2] at h10
  push_cast at h10
  linarith

/-- **Ten open branches.** Let `r` and its neighbours be finished, and suppose every unfinished
vertex is a neighbour of one of the vertices in `S`, where `S` consists of finished vertices and
`|S|^2 < 2k+1`. Then every vertex is finished. -/
theorem branches (hr : G.IsRegularOfDegree k) (hn : Fintype.card V = k ^ 2 + 1) (S : Finset V)
    (hS : ∀ u ∈ S, Fin G u) (hc : S.card ^ 2 < 2 * k + 1)
    (h : ∀ x, ¬ Fin G x → ∃ u ∈ S, G.Adj u x) (x : V) : Fin G x := by
  rcases S.eq_empty_or_nonempty with rfl | hne
  · by_contra hx; simpa using h x hx
  have hpos := hne.card_pos
  refine all_finished hr hn (S.card - 1) (by rwa [Nat.sub_add_cancel hpos]) (fun y hy => ?_) x
  obtain ⟨u, hu, huy⟩ := h y (mem_B.1 hy)
  have e : d G y = (((B G).filter fun z => G.Adj y z).card : ℤ) := by unfold d a; rw [sum_boole]
  rw [e, ← card_erase_of_mem hu]
  choose! f hf using fun x (hx : ¬ Fin G x) => h x hx
  norm_cast
  refine card_le_card_of_injOn f (fun z hz => ?_) fun z hz z' hz' ee => ?_
  · simp only [coe_filter, Set.mem_ofPred_eq] at hz
    have h1 := hf z (mem_B.1 hz.1)
    refine mem_coe.2 (mem_erase.2 ⟨fun e => ?_, h1.1⟩)
    rw [e] at h1
    exact no_tri hr hn (hS u hu) huy h1.2 hz.2
  · simp only [coe_filter, Set.mem_ofPred_eq] at hz hz'
    have h1 := hf z (mem_B.1 hz.1)
    have h2 := hf z' (mem_B.1 hz'.1)
    have ee : f z = f z' := ee
    rw [← ee] at h2
    have hne : f z ≠ y := by
      intro e; rw [e] at h1
      exact (mem_B.1 hy) (hS y h1.1)
    exact one_walk hr hn (hS _ h1.1) hne h1.2 hz.2.symm h2.2 hz'.2.symm

/-- Degree 57: ten branches cannot be the only ones with unfinished leaves. -/
theorem ten_branches (hr : G.IsRegularOfDegree 57) (hn : Fintype.card V = 57 ^ 2 + 1) (S : Finset V)
    (hS : ∀ u ∈ S, Fin G u) (hc : S.card ≤ 10) (h : ∀ x, ¬ Fin G x → ∃ u ∈ S, G.Adj u x)
    (x : V) : Fin G x :=
  branches hr hn S hS (by nlinarith) h x

end Finished

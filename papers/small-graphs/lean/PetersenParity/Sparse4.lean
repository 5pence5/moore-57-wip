import PetersenParity.Sparse3
/-! # Counting sparse patterns near the largest number of edges: many edges make a graph typical, and the theorems -/
set_option linter.unusedSectionVars false
namespace PetersenParity.Near
open Finset Classical Function
variable {V : Type*} [Fintype V] {G : SimpleGraph V}

/-- Pairs with a common neighbour in `A`. -/
noncomputable def met (G : SimpleGraph V) (A : Finset V) : Finset (V × V) := univ.filter fun p => p.1 ≠ p.2 ∧ ∃ z ∈ A, G.Adj p.1 z ∧ G.Adj p.2 z

theorem met_card (h : NoFour G) (A : Finset V) : ((met G A).card : ℝ) = ∑ z ∈ A, ((deg G z : ℝ) ^ 2 - deg G z) := by
  have e1 : met G A = A.biUnion fun z => (univ.filter fun y => G.Adj z y).offDiag := by
    ext p
    simp only [met, mem_filter, mem_univ, true_and, mem_biUnion, mem_offDiag]
    exact ⟨fun ⟨ne, z, hz, a, b⟩ => ⟨z, hz, a.symm, b.symm, ne⟩, fun ⟨z, hz, a, b, ne⟩ => ⟨ne, z, hz, a.symm, b.symm⟩⟩
  rw [e1, card_biUnion, Nat.cast_sum]
  · refine sum_congr rfl fun z _ => ?_
    rw [offDiag_card, Nat.cast_sub (Nat.le_mul_self _)]
    unfold deg; push_cast; ring
  · intro z _ z' _ ne
    rw [Function.onFun, disjoint_left]
    intro p hp hp'
    simp only [mem_offDiag, mem_filter, mem_univ, true_and] at hp hp'
    exact ne (h p.1 p.2 z z' hp.2.2 hp.1.symm hp.2.1.symm hp'.1.symm hp'.2.1.symm)

theorem typical {s K θ ε : ℝ} (hn : (Fintype.card V : ℝ) = s ^ 2) (h4 : NoFour G) (hK : 2 ≤ K) (h0 : 0 < θ) (h1 : θ ≤ 1) (e0 : 0 ≤ ε) (h : ℕ)
    (hs : 2 ≤ s) (hh : K * h ≤ θ * s) (ht : 4 * ε + 2 / s ≤ θ ^ 3 / 8) (hE : (1 - 2 * ε) * s ^ 3 ≤ ∑ x : V, (deg G x : ℝ)) :
    Typical G (univ.filter fun x => (deg G x : ℝ) ≤ K * s) s K θ h := by
  have s0 : 0 < s := by linarith
  set A := univ.filter fun x => (deg G x : ℝ) ≤ K * s with hA
  set τ := 4 * ε + 2 / s with hτ
  have s2 : 0 < 2 / s := by positivity
  have τ0 : 0 < τ := by positivity
  set D1 := ∑ x : V, (deg G x : ℝ) with hD1
  have cmet : ∀ B : Finset V, ((univ.filter fun p : V × V => p.1 ≠ p.2 ∧ ¬ ∃ z ∈ B, G.Adj p.1 z ∧ G.Adj p.2 z).card : ℝ) + (met G B).card ≤ s ^ 4 := by
    intro B
    have : (univ.filter fun p : V × V => p.1 ≠ p.2 ∧ ¬ ∃ z ∈ B, G.Adj p.1 z ∧ G.Adj p.2 z).card + (met G B).card ≤ Fintype.card (V × V) := by
      rw [← card_union_of_disjoint]
      · exact card_le_univ _
      · rw [disjoint_left]; intro p hp hp'; exact (mem_filter.1 hp).2.2 (mem_filter.1 hp').2.2
    have h' : ((univ.filter fun p : V × V => p.1 ≠ p.2 ∧ ¬ ∃ z ∈ B, G.Adj p.1 z ∧ G.Adj p.2 z).card : ℝ) + (met G B).card ≤ (Fintype.card V : ℝ) * Fintype.card V := by
      rw [Fintype.card_prod] at this; exact_mod_cast this
    rw [hn] at h'; linarith
  have i1 : ∑ x : V, (deg G x : ℝ) ^ 2 ≤ s ^ 4 + D1 := by
    have := cmet univ
    rw [met_card h4, sum_sub_distrib] at this
    have := (Nat.cast_nonneg _ : (0 : ℝ) ≤ (univ.filter fun p : V × V => p.1 ≠ p.2 ∧ ¬ ∃ z ∈ univ, G.Adj p.1 z ∧ G.Adj p.2 z).card)
    linarith
  have D0 : 0 ≤ D1 := sum_nonneg fun _ _ => Nat.cast_nonneg _
  have i2 : D1 ≤ (s + 1) * s ^ 2 := by
    have cs := sq_sum_le_card_mul_sum_sq (s := (univ : Finset V)) (f := fun x => (deg G x : ℝ))
    rw [card_univ, hn] at cs
    have h2 := cs.trans (mul_le_mul_of_nonneg_left i1 (by positivity : 0 ≤ s ^ 2))
    by_contra c
    push Not at c
    have c1 : s ^ 3 < D1 - s ^ 2 := by nlinarith
    have c2 : (s + 1) * s ^ 2 * s ^ 3 < D1 * (D1 - s ^ 2) := by
      have : 0 < s ^ 3 := by positivity
      have : 0 < (s + 1) * s ^ 2 := by positivity
      nlinarith
    have : 0 < s ^ 5 := by positivity
    change D1 ^ 2 ≤ _ at h2
    nlinarith
  set Q := ∑ x : V, ((deg G x : ℝ) - s) ^ 2 with hQ
  have i3 : Q ≤ τ * s ^ 4 := by
    have e1 : Q = ∑ x : V, (deg G x : ℝ) ^ 2 - 2 * s * D1 + s ^ 4 := by
      have : ∀ x : V, ((deg G x : ℝ) - s) ^ 2 = (deg G x : ℝ) ^ 2 - 2 * s * deg G x + s ^ 2 := fun x => by ring
      rw [hQ]; simp only [this]
      rw [sum_add_distrib, sum_sub_distrib, ← mul_sum, sum_const, card_univ, nsmul_eq_mul, hn]; ring
    have e2 : τ * s ^ 4 = 4 * ε * s ^ 4 + 2 * s ^ 3 := by rw [hτ]; field_simp
    have := mul_le_mul_of_nonneg_left hE (by positivity : 0 ≤ 2 * s)
    have : s ^ 2 ≤ s ^ 3 := by nlinarith [sq_nonneg s]
    rw [e1, e2]; nlinarith
  have bad : ∀ x ∈ univ \ A, 2 * s ≤ deg G x := fun x hx => by
    have : ¬ (deg G x : ℝ) ≤ K * s := fun h => (mem_sdiff.1 hx).2 (mem_filter.2 ⟨mem_univ _, h⟩)
    nlinarith
  have Qs : ∀ B : Finset V, ∑ x ∈ B, ((deg G x : ℝ) - s) ^ 2 ≤ Q := fun B => sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ => sq_nonneg _
  have i4 : ((univ \ A).card : ℝ) ≤ τ * s ^ 2 := by
    have := (card_nsmul_le_sum (univ \ A) (fun x => ((deg G x : ℝ) - s) ^ 2) (s ^ 2) fun x hx => by have := bad x hx; nlinarith).trans ((Qs _).trans i3)
    rw [nsmul_eq_mul] at this
    exact le_of_mul_le_mul_right (by linarith) (by positivity : 0 < s ^ 2)
  have i5 : ∑ x ∈ univ \ A, (deg G x : ℝ) ≤ 2 * τ * s ^ 3 := by
    have : ∀ x ∈ univ \ A, s * (deg G x : ℝ) ≤ 2 * ((deg G x : ℝ) - s) ^ 2 := fun x hx => by have := bad x hx; nlinarith
    have := sum_le_sum this
    rw [← mul_sum, ← mul_sum] at this
    have := this.trans (mul_le_mul_of_nonneg_left ((Qs _).trans i3) (by norm_num : (0 : ℝ) ≤ 2))
    exact le_of_mul_le_mul_left (by linarith) s0
  have sA : (A.card : ℝ) + (univ \ A).card = s ^ 2 := by
    rw [← hn]; have := card_sdiff_add_card_eq_card (subset_univ A); rw [card_univ] at this; rw [← this]; push_cast; ring
  have θ3 : θ ^ 3 ≤ θ ^ 2 := by nlinarith [sq_nonneg θ]
  have θ2 : θ ^ 2 ≤ θ := by nlinarith
  have hh' : (h : ℝ) ≤ θ * s / 2 := by nlinarith [(Nat.cast_nonneg h : (0 : ℝ) ≤ h)]
  refine ⟨⟨h4, by linarith, hn, by linarith, fun x hx => (mem_filter.1 hx).2⟩, h0.le, h1, ?_, hh, ?_, ?_⟩
  · have a1 : τ * s ^ 2 ≤ θ / 8 * s ^ 2 := by gcongr; linarith
    have a2 : θ * s ≤ θ * s ^ 2 := by gcongr; nlinarith
    have : 0 ≤ θ * s ^ 2 := by positivity
    linarith
  · let c : V → ℝ := fun y => ((univ \ A).filter fun x => G.Adj y x).card
    have cs : ∑ y : V, c y = ∑ x ∈ univ \ A, (deg G x : ℝ) := by
      simp only [c, deg, card_filter, Nat.cast_sum]
      rw [sum_comm]
      exact sum_congr rfl fun x _ => sum_congr rfl fun y _ => by simp [G.adj_comm]
    let B1 := univ.filter fun y => θ * s / 2 < |(deg G y : ℝ) - s|
    let B2 := univ.filter fun y => θ * s / 2 < c y
    have b1 : (B1.card : ℝ) * (θ ^ 2 / 4) ≤ τ * s ^ 2 := by
      have := (card_nsmul_le_sum B1 (fun x => ((deg G x : ℝ) - s) ^ 2) ((θ * s / 2) ^ 2) fun x hx => by
        have := (mem_filter.1 hx).2
        rw [← sq_abs ((deg G x : ℝ) - s)]
        have p : 0 ≤ θ * s / 2 := by positivity
        nlinarith).trans ((Qs _).trans i3)
      rw [nsmul_eq_mul] at this
      exact le_of_mul_le_mul_right (by linarith) (by positivity : 0 < s ^ 2)
    have b2 : (B2.card : ℝ) * (θ / 2) ≤ 2 * τ * s ^ 2 := by
      have h1 := card_nsmul_le_sum B2 c (θ * s / 2) fun x hx => (mem_filter.1 hx).2.le
      have h2 : ∑ x ∈ B2, c x ≤ ∑ x, c x := sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ => Nat.cast_nonneg _
      rw [nsmul_eq_mul] at h1
      have := h1.trans (h2.trans (cs.le.trans i5))
      exact le_of_mul_le_mul_right (by linarith) s0
    refine ⟨B1 ∪ B2, ?_, fun y _ hy => ?_⟩
    · have u : ((B1 ∪ B2).card : ℝ) ≤ B1.card + B2.card := by exact_mod_cast card_union_le _ _
      refine u.trans ?_
      have t1 : τ * s ^ 2 ≤ θ ^ 3 / 8 * s ^ 2 := by gcongr
      have q1 : (B1.card : ℝ) ≤ θ / 2 * s ^ 2 := le_of_mul_le_mul_right (by linarith) (by positivity : 0 < θ ^ 2 / 4)
      have q2 : (B2.card : ℝ) ≤ θ ^ 2 / 2 * s ^ 2 := le_of_mul_le_mul_right (by linarith) (by positivity : 0 < θ / 2)
      have : θ ^ 2 / 2 * s ^ 2 ≤ θ / 2 * s ^ 2 := by gcongr
      linarith
    · have n1 : ¬ θ * s / 2 < |(deg G y : ℝ) - s| := fun h => hy (mem_union_left _ (mem_filter.2 ⟨mem_univ _, h⟩))
      have n2 : ¬ θ * s / 2 < c y := fun h => hy (mem_union_right _ (mem_filter.2 ⟨mem_univ _, h⟩))
      have sp : (deg G y : ℝ) = (A.filter fun x => G.Adj y x).card + c y := by
        have : univ.filter (fun x => G.Adj y x) = (A.filter fun x => G.Adj y x) ∪ (univ \ A).filter fun x => G.Adj y x := by
          rw [← filter_union, union_sdiff_of_subset (subset_univ _)]
        have h := congrArg card this
        rw [card_union_of_disjoint (disjoint_filter_filter disjoint_sdiff)] at h
        simp only [c, deg]; rw [h]; push_cast; rfl
      have c0 : 0 ≤ c y := Nat.cast_nonneg _
      push Not at n1 n2
      rw [abs_le] at n1 ⊢
      constructor <;> linarith [n1.1, n1.2]
  · have a := cmet A
    rw [met_card h4, sum_sub_distrib] at a
    have b1 : ∑ z ∈ A, (deg G z : ℝ) ≤ D1 := sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ => Nat.cast_nonneg _
    have b2 : D1 = ∑ z ∈ A, (deg G z : ℝ) + ∑ x ∈ univ \ A, (deg G x : ℝ) := by
      rw [hD1, ← sum_sdiff (subset_univ A)]; ring
    have b3 : 2 * s * ∑ z ∈ A, (deg G z : ℝ) - A.card * s ^ 2 ≤ ∑ z ∈ A, (deg G z : ℝ) ^ 2 := by
      have : ∀ z ∈ A, 2 * s * (deg G z : ℝ) - s ^ 2 ≤ (deg G z : ℝ) ^ 2 := fun z _ => by nlinarith [sq_nonneg ((deg G z : ℝ) - s)]
      have := sum_le_sum this
      rw [sum_sub_distrib, ← mul_sum, sum_const, nsmul_eq_mul] at this
      exact this
    have b4 : (A.card : ℝ) * s ^ 2 ≤ s ^ 2 * s ^ 2 := by gcongr; linarith [(Nat.cast_nonneg _ : (0 : ℝ) ≤ (univ \ A).card)]
    have b5 : 2 * s * ((1 - 2 * ε) * s ^ 3 - 2 * τ * s ^ 3) ≤ 2 * s * ∑ z ∈ A, (deg G z : ℝ) := by gcongr; linarith
    have e2 : τ * s ^ 4 = 4 * ε * s ^ 4 + 2 * s ^ 3 := by rw [hτ]; field_simp
    have : s ^ 2 ≤ s ^ 3 := by nlinarith [sq_nonneg s]
    have t1 : τ * s ^ 4 ≤ θ / 8 * s ^ 4 := by gcongr; linarith
    have : 0 ≤ θ * s ^ 4 := by positivity
    linarith
end PetersenParity.Near

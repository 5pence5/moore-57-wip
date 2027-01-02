import PetersenParity.Sparse4
/-! # Every sparse pattern occurs in every graph without 4-cycles that has nearly the largest number of edges

Let `H` have girth at least five, and let any `s` of its points span at most `s + 3` lines. Let `G` have `n` points, no 4-cycle
and at least `(1/2 - ε) n^(3/2)` lines. Then `G` has at least `(1 - η) n^(h - e/2)` labelled induced copies of `H` (`at_least`),
where `h` and `e` count the points and lines of `H`. If all degrees are at most `K √n` the number is `(1 ± η) n^(h - e/2)` (`exactly`, `regular`).

Without a bound on the degrees only the lower half holds: a few points of very large degree can add many copies of a star. -/
set_option linter.unusedSectionVars false
namespace PetersenParity.Near
open Finset Classical Function
universe u
variable {W : Type*} [Fintype W] {H : SimpleGraph W}

theorem deg_eq {V : Type*} [Fintype V] (G : SimpleGraph V) (x : V) : deg G x = G.degree x := by
  unfold deg; rw [← SimpleGraph.card_neighborFinset_eq_degree]; congr 1; ext; simp

theorem sum_deg {V : Type*} [Fintype V] (G : SimpleGraph V) : ∑ x : V, (deg G x : ℝ) = 2 * G.edgeFinset.card := by
  have := G.sum_degrees_eq_twice_card_edges
  simp only [deg_eq]; exact_mod_cast this

/-- `e H univ` is the number of lines of `H`. -/
theorem e_univ : e H univ = H.edgeFinset.card := by
  have h := two_e (H := H) univ
  have h' := H.sum_degrees_eq_twice_card_edges
  have : ∀ v, d H univ v = H.degree v := deg_eq H
  simp only [this] at h
  omega

/-- The count, over the points of degree at most `K √n`. -/
theorem near_extremal (g : Girth5 H) (hT : Three H) {K η : ℝ} (hK : 2 ≤ K) (hη : 0 < η) :
    ∃ ε > 0, ∃ n₀ : ℕ, ∀ (V : Type u) [Fintype V] (G : SimpleGraph V), NoFour G → n₀ ≤ Fintype.card V →
      (1 / 2 - ε) * (Fintype.card V * √(Fintype.card V)) ≤ G.edgeFinset.card →
      |Ind H G (univ.filter fun x => (deg G x : ℝ) ≤ K * √(Fintype.card V)) -
        (Fintype.card V : ℝ) ^ Fintype.card W / √(Fintype.card V) ^ H.edgeFinset.card| ≤
      η * ((Fintype.card V : ℝ) ^ Fintype.card W / √(Fintype.card V) ^ H.edgeFinset.card) := by
  set C : ℝ := 5 * Fintype.card W * K ^ (Fintype.card W + 4)
  have C0 : 0 ≤ C := by positivity
  set θ := min 1 (η / (C + 1)) with hθ
  have θ0 : 0 < θ := by positivity
  have θη : C * θ ≤ η := by
    have h1 : θ ≤ η / (C + 1) := min_le_right _ _
    have h2 : θ * (C + 1) ≤ η := by rwa [le_div_iff₀ (by positivity)] at h1
    linarith
  set s₀ : ℝ := 2 + 32 / θ ^ 3 + K * Fintype.card W / θ with hs₀
  refine ⟨θ ^ 3 / 64, by positivity, ⌈s₀ ^ 2⌉₊, fun V _ G h4 hn hE => ?_⟩
  have hs : s₀ ≤ √(Fintype.card V) := Real.le_sqrt_of_sq_le ((Nat.le_ceil _).trans (by exact_mod_cast hn))
  have sq : (Fintype.card V : ℝ) = √(Fintype.card V) ^ 2 := (Real.sq_sqrt (Nat.cast_nonneg _)).symm
  set s := √(Fintype.card V) with hsdef
  have p1 : 0 < 32 / θ ^ 3 := by positivity
  have p2 : 0 ≤ K * Fintype.card W / θ := by positivity
  have s2 : 2 ≤ s := by linarith
  have a1 : K * Fintype.card W ≤ θ * s := by
    have : K * Fintype.card W / θ ≤ s := by linarith
    rw [div_le_iff₀ θ0] at this; linarith
  have a2 : 4 * (θ ^ 3 / 64) + 2 / s ≤ θ ^ 3 / 8 := by
    have : 32 / θ ^ 3 ≤ s := by linarith
    rw [div_le_iff₀ (by positivity)] at this
    have : 2 / s ≤ θ ^ 3 / 16 := by rw [div_le_iff₀ (by linarith)]; linarith
    linarith
  have a3 : (1 - 2 * (θ ^ 3 / 64)) * s ^ 3 ≤ ∑ x : V, (deg G x : ℝ) := by
    rw [sum_deg]
    have e : (Fintype.card V : ℝ) * s = s ^ 3 := by rw [sq]; ring
    rw [e] at hE; linarith
  have t := typical sq h4 hK θ0 (min_le_left _ _) (by positivity) (Fintype.card W) s2 a1 a2 a3
  have c := count_induced t g hT
  rw [e_univ, Fintype.card_fun, Nat.cast_pow] at c
  refine c.trans ?_
  have : 0 ≤ (Fintype.card V : ℝ) ^ Fintype.card W / s ^ H.edgeFinset.card := by positivity
  exact mul_le_mul_of_nonneg_right θη this

theorem ind_mono {V : Type*} [Fintype V] (G : SimpleGraph V) (A : Finset V) :
    Ind H G A ≤ (univ.filter fun φ : W → V => Injective φ ∧ ∀ u w, G.Adj (φ u) (φ w) ↔ H.Adj u w).card := by
  unfold Ind; exact_mod_cast card_le_card fun φ hφ => by simp only [mem_filter, mem_univ, true_and] at hφ ⊢; exact hφ.2

/-- At least as many induced copies as in a random graph. -/
theorem at_least (g : Girth5 H) (hT : Three H) {η : ℝ} (hη : 0 < η) :
    ∃ ε > 0, ∃ n₀ : ℕ, ∀ (V : Type u) [Fintype V] (G : SimpleGraph V), NoFour G → n₀ ≤ Fintype.card V →
      (1 / 2 - ε) * (Fintype.card V * √(Fintype.card V)) ≤ G.edgeFinset.card →
      (1 - η) * ((Fintype.card V : ℝ) ^ Fintype.card W / √(Fintype.card V) ^ H.edgeFinset.card) ≤
        (univ.filter fun φ : W → V => Injective φ ∧ ∀ u w, G.Adj (φ u) (φ w) ↔ H.Adj u w).card := by
  obtain ⟨ε, h, n₀, H1⟩ := near_extremal.{u} g hT le_rfl hη
  refine ⟨ε, h, n₀, fun V _ G h4 hn hE => ?_⟩
  have := (abs_le.1 (H1 V G h4 hn hE)).1
  have := ind_mono (H := H) G (univ.filter fun x => (deg G x : ℝ) ≤ 2 * √(Fintype.card V))
  linarith

/-- As many induced copies as in a random graph, if no degree is above `K √n`. -/
theorem exactly (g : Girth5 H) (hT : Three H) {K η : ℝ} (hη : 0 < η) :
    ∃ ε > 0, ∃ n₀ : ℕ, ∀ (V : Type u) [Fintype V] (G : SimpleGraph V), NoFour G → n₀ ≤ Fintype.card V →
      (1 / 2 - ε) * (Fintype.card V * √(Fintype.card V)) ≤ G.edgeFinset.card → (∀ x, (G.degree x : ℝ) ≤ K * √(Fintype.card V)) →
      |((univ.filter fun φ : W → V => Injective φ ∧ ∀ u w, G.Adj (φ u) (φ w) ↔ H.Adj u w).card : ℝ) -
        (Fintype.card V : ℝ) ^ Fintype.card W / √(Fintype.card V) ^ H.edgeFinset.card| ≤
      η * ((Fintype.card V : ℝ) ^ Fintype.card W / √(Fintype.card V) ^ H.edgeFinset.card) := by
  obtain ⟨ε, h, n₀, H1⟩ := near_extremal.{u} g hT (le_max_left 2 K) hη
  refine ⟨ε, h, n₀, fun V _ G h4 hn hE hd => ?_⟩
  have := H1 V G h4 hn hE
  have e1 : (univ.filter fun x => (deg G x : ℝ) ≤ max 2 K * √(Fintype.card V)) = univ := filter_true_of_mem fun x _ => by
    rw [deg_eq]; exact (hd x).trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.sqrt_nonneg _))
  rw [e1] at this
  simpa [Ind] using this

/-- A graph with no 4-cycle and no induced `H` has a positive proportion of lines fewer than the largest number. -/
theorem occurs (g : Girth5 H) (hT : Three H) :
    ∃ δ > 0, ∃ n₀ : ℕ, ∀ (V : Type u) [Fintype V] (G : SimpleGraph V), NoFour G → n₀ ≤ Fintype.card V →
      (1 / 2 - δ) * (Fintype.card V * √(Fintype.card V)) ≤ G.edgeFinset.card → Nonempty (H ↪g G) := by
  obtain ⟨ε, h, n₀, H1⟩ := at_least.{u} g hT (by norm_num : (0 : ℝ) < 1 / 2)
  refine ⟨ε, h, n₀ + 1, fun V _ G h4 hn hE => ?_⟩
  have h1 := H1 V G h4 (by omega) hE
  have n0 : (0 : ℝ) < Fintype.card V := by exact_mod_cast (by omega : 0 < Fintype.card V)
  have h2 : (0 : ℝ) < (univ.filter fun φ : W → V => Injective φ ∧ ∀ u w, G.Adj (φ u) (φ w) ↔ H.Adj u w).card := lt_of_lt_of_le (by positivity) h1
  obtain ⟨φ, hφ⟩ := card_pos.1 (by exact_mod_cast h2)
  have hφ := (mem_filter.1 hφ).2
  exact ⟨⟨⟨φ, hφ.1⟩, fun {u w} => hφ.2 u w⟩⟩

/-- Regular graphs without 4-cycles of degree `k` on at most `(1 + ε) k²` points. -/
theorem regular (g : Girth5 H) (hT : Three H) {η : ℝ} (hη : 0 < η) :
    ∃ ε > 0, ∃ k₀ : ℕ, ∀ (V : Type u) [Fintype V] [Nonempty V] (G : SimpleGraph V) (k : ℕ), NoFour G → k₀ ≤ k → (∀ x, G.degree x = k) →
      (Fintype.card V : ℝ) ≤ (1 + ε) * k ^ 2 →
      |((univ.filter fun φ : W → V => Injective φ ∧ ∀ u w, G.Adj (φ u) (φ w) ↔ H.Adj u w).card : ℝ) -
        (Fintype.card V : ℝ) ^ Fintype.card W / √(Fintype.card V) ^ H.edgeFinset.card| ≤
      η * ((Fintype.card V : ℝ) ^ Fintype.card W / √(Fintype.card V) ^ H.edgeFinset.card) := by
  obtain ⟨ε, h, n₀, H1⟩ := exactly.{u} (K := 2) g hT hη
  refine ⟨ε, h, n₀ + 2, fun V _ _ G k h4 hk hd hn => ?_⟩
  have n1 : (1 : ℝ) ≤ Fintype.card V := by exact_mod_cast Fintype.card_pos
  have kn : (k : ℝ) ^ 2 - k ≤ Fintype.card V := by
    have h1 := met_card h4 univ
    have h2 : ((met G univ).card : ℝ) ≤ Fintype.card V * Fintype.card V := by
      have := card_le_univ (met G univ); rw [Fintype.card_prod] at this; exact_mod_cast this
    simp only [deg_eq, hd, sum_const, card_univ, nsmul_eq_mul] at h1
    rw [h1] at h2
    exact le_of_mul_le_mul_left h2 (by linarith)
  have sq : √(Fintype.card V : ℝ) ^ 2 = Fintype.card V := Real.sq_sqrt (Nat.cast_nonneg _)
  have s1 : 1 ≤ √(Fintype.card V : ℝ) := Real.one_le_sqrt.2 n1
  have k2 : (n₀ : ℝ) + 2 ≤ k := by exact_mod_cast hk
  have n00 : (0 : ℝ) ≤ n₀ := Nat.cast_nonneg _
  refine H1 V G h4 ?_ ?_ fun x => ?_
  · have : (n₀ : ℝ) ≤ Fintype.card V := by nlinarith
    exact_mod_cast this
  · have e1 : 2 * (G.edgeFinset.card : ℝ) = Fintype.card V * k := by
      rw [← sum_deg]; simp [deg_eq, hd]
    have s2 : √(Fintype.card V : ℝ) ≤ (1 + ε) * k := Real.sqrt_le_iff.2 ⟨by positivity, hn.trans (by nlinarith [sq_nonneg (k : ℝ), mul_nonneg h.le (sq_nonneg (k : ℝ)), mul_nonneg (sq_nonneg ε) (sq_nonneg (k : ℝ))])⟩
    have s3 : (1 - 2 * ε) * √(Fintype.card V : ℝ) ≤ k := by
      by_cases c : 1 - 2 * ε ≤ 0
      · exact (mul_nonpos_of_nonpos_of_nonneg c (by linarith)).trans (by linarith)
      · push Not at c
        have := mul_le_mul_of_nonneg_left s2 c.le
        have : 0 ≤ (ε + 2 * ε ^ 2) * k := by positivity
        linarith
    have := mul_le_mul_of_nonneg_left s3 (by linarith : (0 : ℝ) ≤ Fintype.card V)
    linarith
  · rw [hd]
    by_contra c
    push Not at c
    nlinarith
end PetersenParity.Near

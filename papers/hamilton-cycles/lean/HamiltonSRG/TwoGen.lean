import HamiltonSRG.TwoTotal
import HamiltonSRG.TwoParam

/-! # μ = 2, part 5: the independent set `S ∪ {h} ∪ Z₁` and the general inequality -/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace HamSRG
open SimpleGraph Finset

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {v k l μ : ℕ}

theorem S_sub_const (f : ℕ → ℝ) (a : ℝ) (B : Finset ℕ) :
    S k (fun g => f g - a) B = S k f B - a * (#B * (#B - 1)) := by
  unfold S
  have : ∀ x ∈ B, (∑ y ∈ B, if x = y then (0 : ℝ) else f (cd k x y) - a) =
      (∑ y ∈ B, if x = y then 0 else f (cd k x y)) - a * (#B - 1) := by
    intro x hx
    have e : ∀ y, (if x = y then (0 : ℝ) else f (cd k x y) - a) =
        (if x = y then 0 else f (cd k x y)) - a * (1 - if x = y then 1 else 0) := by
      intro y; split_ifs <;> ring
    simp only [e, sum_sub_distrib, ← mul_sum, sum_ite_eq, hx, if_true]
    simp
  rw [sum_congr rfl this, sum_sub_distrib, sum_const, nsmul_eq_mul]; ring

namespace Setup
variable (m : Setup G k)

/-- the chosen `s i` and the single zeros with positive jump are among the empty positions -/
theorem E_ge : k + #{t ∈ range m.L | m.IsZ1 t} ≤ #{t ∈ range m.L | ¬ m.N t} := by
  have e := m.IsS_card
  calc k + #{t ∈ range m.L | m.IsZ1 t} = #{t ∈ range m.L | m.IsS t} + #{t ∈ range m.L | m.IsZ1 t} := by
        rw [e]
    _ = #({t ∈ range m.L | m.IsS t} ∪ {t ∈ range m.L | m.IsZ1 t}) := by
        rw [card_union_of_disjoint (disjoint_filter.2 fun t _ a b => b.2.1 a)]
    _ ≤ _ := ?_
  · refine card_le_card fun t ht => ?_
    rw [mem_union, mem_filter, mem_filter] at ht
    rw [mem_filter]
    rcases ht with ⟨a, b⟩ | ⟨a, b⟩
    · exact ⟨a, m.IsS_not_N b⟩
    · exact ⟨a, b.1⟩

theorem z1_vertex {t : ℕ} (z : m.IsZ1 t) : (∀ i, ¬ G.Adj (m.s i) (m.c t)) ∧ ∀ i, m.c t ≠ m.s i :=
  ⟨fun i e => z.1 (m.N_of_adj e), fun i e => z.2.1 ⟨i, e⟩⟩

/-- the set `S ∪ {h} ∪ Z₁` -/
def XS : Finset V :=
  insert m.h (univ.image m.s ∪ ({t ∈ range m.L | m.IsZ1 t}).image m.c)

/-- `S ∪ {h} ∪ Z₁` is independent, with `k + 1 + z₁` vertices. -/
theorem XS_spec : #m.XS = k + 1 + #{t ∈ range m.L | m.IsZ1 t} ∧
    ∀ x ∈ m.XS, ∀ y ∈ m.XS, ¬ G.Adj x y := by
  let Z := {t ∈ range m.L | m.IsZ1 t}
  let S := univ.image m.s
  let ZV := Z.image m.c
  have inj : Set.InjOn m.c (Z : Set ℕ) := fun i hi j hj e =>
    m.lng.inj i j (mem_range.1 (mem_filter.1 hi).1) (mem_range.1 (mem_filter.1 hj).1) e
  have hoff : ∀ t, m.c t ≠ m.h := fun t => m.o.off _ m.hH t
  have d1 : Disjoint S ZV := disjoint_left.2 fun x hx hx' => by
    obtain ⟨i, _, rfl⟩ := mem_image.1 hx
    obtain ⟨t, ht, e⟩ := mem_image.1 hx'
    exact (m.z1_vertex (mem_filter.1 ht).2).2 i e
  have d2 : m.h ∉ S ∪ ZV := by
    rw [mem_union, not_or]
    constructor
    · intro hx; obtain ⟨i, _, e⟩ := mem_image.1 hx; exact hoff _ e
    · intro hx; obtain ⟨t, _, e⟩ := mem_image.1 hx; exact hoff _ e
  show #(insert m.h (S ∪ ZV)) = _ ∧ ∀ x ∈ insert m.h (S ∪ ZV), ∀ y ∈ insert m.h (S ∪ ZV), _
  refine ⟨?_, ?_⟩
  · rw [card_insert_of_notMem d2, card_union_of_disjoint d1, card_image_of_injective _ m.s_inj,
      card_image_of_injOn inj, card_univ, Fintype.card_fin]; ring
  · have hz : ∀ t ∈ Z, ¬ G.Adj m.h (m.c t) := fun t ht e => by
      obtain ⟨i, hi⟩ := m.full t e
      have := m.as i
      rw [a, ← hi] at this
      exact (m.z1_vertex (mem_filter.1 ht).2).1 i this.symm
    have key : ∀ x ∈ insert m.h (S ∪ ZV), ∀ y ∈ insert m.h (S ∪ ZV), ¬ G.Adj x y := by
      intro x hx y hy
      rcases mem_insert.1 hx with rfl | hx <;> rcases mem_insert.1 hy with rfl | hy
      · exact G.loopless.irrefl _
      · rcases mem_union.1 hy with hy | hy
        · obtain ⟨i, _, rfl⟩ := mem_image.1 hy; exact fun e => m.sH i m.hH e.symm
        · obtain ⟨t, ht, rfl⟩ := mem_image.1 hy; exact hz t ht
      · rcases mem_union.1 hx with hx | hx
        · obtain ⟨i, _, rfl⟩ := mem_image.1 hx; exact m.sH i m.hH
        · obtain ⟨t, ht, rfl⟩ := mem_image.1 hx; exact fun e => hz t ht e.symm
      · rcases mem_union.1 hx with hx | hx <;> rcases mem_union.1 hy with hy | hy
        · obtain ⟨i, _, rfl⟩ := mem_image.1 hx; obtain ⟨j, _, rfl⟩ := mem_image.1 hy
          exact m.indep i j
        · obtain ⟨i, _, rfl⟩ := mem_image.1 hx; obtain ⟨t, ht, rfl⟩ := mem_image.1 hy
          exact (m.z1_vertex (mem_filter.1 ht).2).1 i
        · obtain ⟨t, ht, rfl⟩ := mem_image.1 hx; obtain ⟨i, _, rfl⟩ := mem_image.1 hy
          exact fun e => (m.z1_vertex (mem_filter.1 ht).2).1 i e.symm
        · obtain ⟨t, ht, rfl⟩ := mem_image.1 hx; obtain ⟨u, hu, rfl⟩ := mem_image.1 hy
          exact m.z1_nonadj (mem_range.1 (mem_filter.1 ht).1) (mem_range.1 (mem_filter.1 hu).1)
            (mem_filter.1 ht).2 (mem_filter.1 hu).2
    exact key

theorem indep_X : ∃ X : Finset V, #X = k + 1 + #{t ∈ range m.L | m.IsZ1 t} ∧
    ∀ x ∈ X, ∀ y ∈ X, ¬ G.Adj x y := ⟨_, m.XS_spec⟩

end Setup

/-- The Hoffman bound, from `indep_bound` and the eigenvalues. -/
theorem hoffman_nat (hs : G.IsSRGWith v k l μ) (h2 : 2 ≤ μ) {r n : ℕ} (ek : k = μ + r * n)
    (el : l + n = μ + r) (hr : 1 ≤ r) (hn : 1 ≤ n) (X : Finset V) (hX : 0 < #X)
    (ind : ∀ x ∈ X, ∀ y ∈ X, ¬ G.Adj x y) : (k + n) * #X ≤ n * v := by
  have p := param hs (by have := hX.trans_le (card_le_univ X); rw [hs.card] at this; exact this)
  have B := indep_bound hs X hX ind
  have ekR : (k : ℝ) = μ + r * n := by exact_mod_cast ek
  have elR : (l : ℝ) = μ + r - n := by have : (l : ℝ) + n = μ + r := by exact_mod_cast el
                                       linarith
  have n0 : (0 : ℝ) < n := by exact_mod_cast hn
  have r0 : (0 : ℝ) < r := by exact_mod_cast hr
  have μ0 : (0 : ℝ) < μ := by exact_mod_cast (by omega : 0 < μ)
  have vμ : (v : ℝ) * μ = (k - r) * (k + n) := by rw [elR] at p; rw [ekR] at p ⊢; linear_combination -p
  set T : ℝ := (#X : ℝ) with hT
  have T0 : 0 < T := by rw [hT]; exact_mod_cast hX
  have fac : ((k : ℝ) + n) * ((v - T) * ((k - μ) + μ * T) - k ^ 2 * T) =
      (n * v - (k + n) * T) * ((k + n) * r + μ * T) := by
    have e : (k : ℝ) - μ = r * n := by rw [ekR]; ring
    rw [e]
    linear_combination (T * k) * vμ
  have H : ((k : ℝ) + n) * T ≤ n * v := by
    by_contra h
    push Not at h
    have h1 : 0 ≤ ((k : ℝ) + n) * ((v - T) * ((k - μ) + μ * T) - k ^ 2 * T) :=
      mul_nonneg (by positivity) (by linarith)
    rw [fac] at h1
    have h2 : 0 < ((k : ℝ) + n) * r + μ * T := by positivity
    nlinarith
  rw [hT] at H; exact_mod_cast H

end HamSRG

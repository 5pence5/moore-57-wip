import HamiltonSRG.TwoTotal

/-! # μ = 2, part 8: the total with the vertices off the cycle counted exactly -/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace HamSRG
open SimpleGraph Finset

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {v k l μ : ℕ}

namespace Setup
variable (m : Setup G k) (hs : G.IsSRGWith v k l μ)
include hs

theorem total_sharp (f : ℕ → ℝ) (C Q w : ℝ) (c : ℕ) (hc : c ≤ 1) (k2 : 2 ≤ k) (w0 : 0 ≤ w)
    (C0 : 0 ≤ C) (Q0 : 0 ≤ Q)
    (tri : c = 1 → ∀ i y z, G.Adj y z → G.Adj (m.s i) y → ¬ G.Adj (m.s i) z)
    (hv : ∀ B : Finset ℕ, (ne : B.Nonempty) → (∀ x ∈ B, x < k) →
      S k f B + 2 * C * #B ≤ 2 * (Q + w * ((sp B ne : ℝ) + c)))
    (HF : Finset V) (hHF : ∀ y, y ∈ HF ↔ m.H y) :
    μ * S k f (range k) + 2 * C * k ^ 2 + w * ∑ t ∈ range m.L, (m.loss c t : ℝ) ≤
      2 * Q * #{t ∈ range m.L | m.N t} + 2 * C * ((v : ℝ) - m.L - #HF) +
        w * (((k : ℝ) - 1 + c) * (#{t ∈ range m.L | ¬ m.N t} + k + #{t ∈ range m.L | m.IsZ1 t})) := by
  classical
  let val : Finset (Fin k) → ℝ := fun A => S k f (A.image Fin.val) + 2 * C * #A
  have vS : ∀ A : Finset (Fin k), S k f (A.image Fin.val) =
      ∑ i ∈ A, ∑ j ∈ A, if i = j then 0 else f (cd k i j) := fun A =>
    S_image f A _ Fin.val_injective (fun _ _ => rfl)
  -- the left side
  have tot : ∑ y, val (m.A y) = μ * S k f (range k) + 2 * C * k ^ 2 := by
    simp only [val, sum_add_distrib, ← mul_sum, vS]
    rw [m.sum_pairs hs (fun i j => f (cd k i j)), m.sum_size hs, S_univ]; ring
  -- twice the spans
  let sp2 : ℕ → ℤ := fun t => if m.N t then 2 * (m.hi t - m.lo t + c) else 0
  have hsp : ∑ t ∈ range m.L, sp2 t = ∑ t ∈ range m.L, m.cap c t - ∑ t ∈ range m.L, m.loss c t := by
    have se := m.spans_eq c
    have : ∑ t ∈ range m.L, sp2 t = 2 * ∑ t ∈ range m.L, (if m.N t then m.hi t - m.lo t + c else 0) := by
      rw [mul_sum]; refine sum_congr rfl fun t _ => ?_
      simp only [sp2]; split_ifs <;> ring
    rw [this]; linarith
  -- on the cycle
  let Cy := (range m.L).image m.c
  have inj : Set.InjOn m.c (range m.L : Set ℕ) := fun i hi j hj e =>
    m.lng.inj i j (by simpa using hi) (by simpa using hj) e
  have pt : ∀ t ∈ range m.L, val (m.A (m.c t)) ≤
      (if m.N t then 2 * Q else 0) + w * (sp2 t : ℝ) := by
    intro t _
    by_cases h : m.N t
    · have ne : ((m.A (m.c t)).image (m.rk t)).Nonempty := h.image _
      have := hv _ ne (fun x hx => by obtain ⟨i, _, rfl⟩ := mem_image.1 hx; exact m.rk_lt t i)
      rw [S_image f _ _ (m.rk_inj t) (m.cd_rk t), card_image_of_injective _ (m.rk_inj t)] at this
      obtain ⟨i, hi⟩ := h
      have le : (m.A (m.c t)).inf' ⟨i, hi⟩ (m.rk t) ≤ (m.A (m.c t)).sup' ⟨i, hi⟩ (m.rk t) :=
        (inf'_le _ hi).trans (le_sup' _ hi)
      have sp_eq : (sp _ ne : ℝ) = (m.hi t : ℝ) - m.lo t := by
        rw [sp, max'_image_rk m ⟨i, hi⟩, min'_image_rk m ⟨i, hi⟩]
        simp only [Setup.hi, Setup.lo, dif_pos (show m.N t from ⟨i, hi⟩)]
        push_cast [Nat.cast_sub le]; ring
      rw [sp_eq] at this
      have e1 : (sp2 t : ℝ) = 2 * ((m.hi t : ℝ) - m.lo t + c) := by
        simp only [sp2, if_pos (show m.N t from ⟨i, hi⟩)]; push_cast; ring
      rw [if_pos (show m.N t from ⟨i, hi⟩), e1]
      simp only [val, vS]; linarith
    · have e1 : m.A (m.c t) = ∅ := not_nonempty_iff_eq_empty.1 h
      have e2 : sp2 t = 0 := by simp only [sp2, if_neg h]
      simp [val, e1, e2, h]
  have cnt : (#{t ∈ range m.L | ¬ m.N t} : ℝ) + #{t ∈ range m.L | m.N t} = m.L := by
    have := card_filter_add_card_filter_not (s := range m.L) (fun t => m.N t)
    rw [card_range] at this; exact_mod_cast (by omega)
  have on : ∑ y ∈ Cy, val (m.A y) ≤ 2 * Q * #{t ∈ range m.L | m.N t} +
      w * ((∑ t ∈ range m.L, m.cap c t - ∑ t ∈ range m.L, m.loss c t : ℤ) : ℝ) := by
    rw [sum_image inj, ← hsp]
    refine (sum_le_sum pt).trans (le_of_eq ?_)
    rw [sum_add_distrib, ← mul_sum, Int.cast_sum, sum_ite, sum_const_zero, add_zero, sum_const,
      nsmul_eq_mul]; ring
  -- off the cycle
  have off1 : ∀ y ∈ univ \ Cy, y ∉ HF → val (m.A y) ≤ 2 * C := by
    intro y hy nh
    have hy' : ∀ t, m.c t ≠ y := fun t e => by
      apply (mem_sdiff.1 hy).2
      rw [← e, ← m.lng.mod t]
      exact mem_image_of_mem _ (mem_range.2 (Nat.mod_lt _ m.Lpos))
    have nH : ¬ m.H y := fun h => nh ((hHF y).2 h)
    rcases (m.A y).eq_empty_or_nonempty with e | ⟨i, hi⟩
    · simp [val, e]; linarith
    · have : m.A y = {i} := by
        ext j; rw [mem_singleton]
        exact ⟨fun hj => m.one hy' nH (m.mem_A.1 hj) (m.mem_A.1 hi), fun e => e ▸ hi⟩
      simp [val, this, S]
  have off0 : ∀ y ∈ HF, val (m.A y) = 0 := by
    intro y hy
    have : m.A y = ∅ := by
      ext i; simp only [mem_A, notMem_empty, iff_false]; exact m.sH i ((hHF y).1 hy)
    simp [val, this]
  have HC : HF ⊆ univ \ Cy := fun y hy => by
    rw [mem_sdiff]; refine ⟨mem_univ _, fun h => ?_⟩
    obtain ⟨t, _, e⟩ := mem_image.1 h
    exact m.o.off y ((hHF y).1 hy) t e
  have off : ∑ y ∈ univ \ Cy, val (m.A y) ≤ 2 * C * ((#(univ \ Cy) : ℝ) - #HF) := by
    rw [← sum_sdiff HC, sum_congr rfl off0, sum_const_zero, add_zero]
    have := sum_le_sum (s := (univ \ Cy) \ HF) fun y hy =>
      off1 y (mem_sdiff.1 hy).1 (mem_sdiff.1 hy).2
    rw [sum_const, nsmul_eq_mul, card_sdiff_of_subset HC] at this
    rw [Nat.cast_sub (card_le_card HC)] at this; linarith
  have Lv : m.L ≤ v := by
    rw [← hs.card, ← card_range m.L, ← card_image_of_injOn inj]; exact card_le_univ _
  have cC : (#(univ \ Cy) : ℝ) = v - m.L := by
    rw [card_sdiff_of_subset (subset_univ _), card_univ, hs.card, card_image_of_injOn inj,
      card_range]
    push_cast [Lv]; ring
  have cs := m.cap_sum c
  have split := sum_sdiff (f := fun y => val (m.A y)) (subset_univ Cy)
  rw [tot] at split
  rw [cC] at off
  have e3 : ((∑ t ∈ range m.L, m.cap c t - ∑ t ∈ range m.L, m.loss c t : ℤ) : ℝ) =
      ((k : ℝ) - 1 + c) * (#{t ∈ range m.L | ¬ m.N t} + k + #{t ∈ range m.L | m.IsZ1 t}) -
        ∑ t ∈ range m.L, (m.loss c t : ℝ) := by
    rw [cs]; push_cast; ring
  rw [e3] at on
  nlinarith [on, off, split, cnt]

end Setup
end HamSRG

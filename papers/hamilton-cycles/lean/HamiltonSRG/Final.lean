import HamiltonSRG.Param
import HamiltonSRG.Gap

/-! # Strongly regular graphs with `μ ≥ 3` have Hamilton cycles -/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace HamSRG
open SimpleGraph Finset

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {v k l μ b : ℕ}

section
variable (m : Miss G b) (hs : G.IsSRGWith v k l μ)
include hs

theorem sum_size : ∑ x, (#(m.A x) : ℝ) = k * b := by
  have : ∀ x, (#(m.A x) : ℝ) = nb G (ind (univ.image m.s)) x := fun x => by
    rw [nb_ind, filter_image, card_image_of_injective _ m.s_inj]; rfl
  simp only [this]
  rw [sum_nb hs, sum_ind, card_image_of_injective _ m.s_inj, card_univ, Fintype.card_fin]

theorem sum_pairs (F : Fin b → Fin b → ℝ) :
    ∑ x, ∑ i ∈ m.A x, ∑ j ∈ m.A x, (if i = j then 0 else F i j) =
      μ * ∑ i, ∑ j, if i = j then 0 else F i j := by
  have e : ∀ x, ∑ i ∈ m.A x, ∑ j ∈ m.A x, (if i = j then 0 else F i j) =
      ∑ i, ∑ j, (if i = j then 0 else F i j) *
        (if G.Adj (m.s i) x ∧ G.Adj (m.s j) x then 1 else 0) := fun x => by
    rw [Miss.A, sum_filter]
    refine sum_congr rfl fun i _ => ?_
    split_ifs with h
    · rw [sum_filter]
      refine sum_congr rfl fun j _ => ?_
      simp [h]
    · simp [h]
  simp only [e]
  rw [sum_comm, mul_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [sum_comm, mul_sum]
  refine sum_congr rfl fun j _ => ?_
  rw [← mul_sum]
  by_cases h : i = j
  · simp [h]
  · have := common_card hs (m.s i) (m.s j)
    push_cast at this
    rw [this]
    simp [h, m.s_inj.eq_iff, m.indep i j]
    ring
end

/-- which side of the cut `i < h`, read from `e` -/
def cat (h e i : ℕ) : ℕ :=
  if e < h then (if e ≤ i then (if i < h then 0 else 1) else 2)
  else (if e ≤ i then 0 else if i < h then 1 else 2)

/-- The sides of the cut. -/
def lft (A : Finset (Fin b)) : Finset (Fin b) := A.filter fun i => (i : ℕ) < b / 2
def rgt (A : Finset (Fin b)) : Finset (Fin b) := A.filter fun i => ¬ (i : ℕ) < b / 2

theorem pairs_one (A : Finset (Fin b)) :
    ∑ i ∈ A, ∑ j ∈ A, (if i = j then (0 : ℝ) else 1) = #A * (#A - 1) := by
  have : ∀ i ∈ A, ∑ j ∈ A, (if i = j then (0 : ℝ) else 1) = #A - 1 := fun i hi => by
    have : ∀ j, (if i = j then (0 : ℝ) else 1) = 1 - if i = j then 1 else 0 := fun j => by
      split_ifs <;> simp
    simp only [this, sum_sub_distrib, sum_ite_eq, hi, ite_true]; simp
  rw [sum_congr rfl this, sum_const, nsmul_eq_mul]

theorem pairs_cut (A : Finset (Fin b)) : ∑ i ∈ A, ∑ j ∈ A, (if i = j then (0 : ℝ) else
    if (i : ℕ) < b / 2 ∧ ¬ (j : ℕ) < b / 2 then 1 else 0) = #(lft A) * #(rgt A) := by
  rw [lft, rgt, card_filter, card_filter]; push_cast
  rw [sum_mul_sum]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  by_cases e : i = j
  · subst e; by_cases q : (i : ℕ) < b / 2 <;> simp [q]
  · by_cases q : (i : ℕ) < b / 2 <;> by_cases q' : (j : ℕ) < b / 2 <;> simp [e, q, q']

theorem card_cut : (#(lft (univ : Finset (Fin b))) : ℝ) * #(rgt (univ : Finset (Fin b))) =
    (b / 2 : ℕ) * (b - (b / 2 : ℕ)) := by
  have cX : #(lft (univ : Finset (Fin b))) = b / 2 := by
    rw [lft, Fin.card_filter_val_lt]; omega
  have : #(lft univ) + #(rgt univ) = #(univ : Finset (Fin b)) := card_filter_add_card_filter_not _
  rw [card_univ, Fintype.card_fin, cX] at this
  have : ((b / 2 : ℕ) : ℝ) + #(rgt (univ : Finset (Fin b))) = b := by exact_mod_cast this
  rw [cX, ← this]; ring

/-- **The count, for any graph.** Cut the indices into two halves. The weight of a set counts the
pairs that are separated. -/
theorem Miss.cut_count (m : Miss G b) (α β γ σ Q : ℝ) (σ0 : 0 ≤ σ)
    (σQ : 2 * σ ≤ Q)
    (h1 : ∀ x w : ℕ, 1 ≤ x → 1 ≤ w → x + w ≤ b →
      α * (x + w) - β * ((x + w) * (x + w - 1)) + γ * (x * w) ≤ Q + σ)
    (h0 : ∀ d : ℕ, d ≤ b → α * d - β * (d * (d - 1)) ≤ Q) :
    ∑ x, (α * #(m.A x) - β * (#(m.A x) * (#(m.A x) - 1)) + γ * (#(lft (m.A x)) * #(rgt (m.A x)))) ≤
      Q * ((Fintype.card V : ℝ) - 1 - b) + 2 * σ * b := by
  classical
  let h := b / 2
  let X : Finset (Fin b) → Finset (Fin b) := fun A => A.filter fun i => (i : ℕ) < h
  let Y : Finset (Fin b) → Finset (Fin b) := fun A => A.filter fun i => ¬ (i : ℕ) < h
  have XY : ∀ A, #(X A) + #(Y A) = #A := fun A => card_filter_add_card_filter_not _
  have cb : ∀ A : Finset (Fin b), #A ≤ b := fun A => by simpa using card_le_univ A
  let val : Finset (Fin b) → ℝ := fun A =>
    α * #A - β * (#A * (#A - 1)) + γ * (#(X A) * #(Y A))
  have c := m.count val (fun e i => cat h e i) 2 σ Q σ0 (by push_cast; linarith)
    (fun e i => by unfold cat; split_ifs <;> omega)
    (fun e he p q hpq => by
      have := p.2; have := q.2
      unfold lab at hpq; unfold cat
      split_ifs at hpq ⊢ <;> omega)
    (by simp [val, X, Y])
    (fun i => by
      have x := XY {i}
      have z : (#(X {i}) : ℝ) * #(Y {i}) = 0 := by
        rw [card_singleton] at x
        rcases Nat.eq_zero_or_pos #(X {i}) with q | q
        · rw [q]; simp
        · rw [show #(Y {i}) = 0 by omega]; simp
      have := h0 1 (by have := i.2; omega)
      simp only [val, z, card_singleton]; push_cast at this ⊢; linarith)
    (fun e he A hA => by
      have x := XY A
      by_cases hX : (X A).Nonempty
      · by_cases hY : (Y A).Nonempty
        · obtain ⟨i, hi⟩ := hX; obtain ⟨j, hj⟩ := hY
          have hi' := mem_filter.1 hi; have hj' := mem_filter.1 hj
          have ne : cat h e i ≠ cat h e j := by
            have := i.2; have := j.2
            unfold cat; split_ifs <;> omega
          have a := h1 #(X A) #(Y A) (card_pos.2 ⟨i, hi⟩) (card_pos.2 ⟨j, hj⟩) (by rw [x]; exact cb A)
          have xr : (#(X A) : ℝ) + #(Y A) = #A := by exact_mod_cast x
          rw [xr] at a
          have fin : ∀ p q : Fin b, cat h e q < cat h e p →
              val A ≤ Q + σ * ((cat h e p - cat h e q : ℕ) : ℝ) := fun p q lt => by
            have : (1 : ℝ) ≤ ((cat h e p - cat h e q : ℕ) : ℝ) := by exact_mod_cast (by omega)
            have := mul_le_mul_of_nonneg_left this σ0
            simp only [val]; linarith
          rcases lt_or_gt_of_ne ne with q | q
          · exact ⟨j, hj'.1, i, hi'.1, q.le, fin _ _ q⟩
          · exact ⟨i, hi'.1, j, hj'.1, q.le, fin _ _ q⟩
        · obtain ⟨i, hi⟩ := hA
          refine ⟨i, hi, i, hi, le_rfl, ?_⟩
          have := h0 #A (cb A)
          simp only [val, not_nonempty_iff_eq_empty.1 hY]; simpa using this
      · obtain ⟨i, hi⟩ := hA
        refine ⟨i, hi, i, hi, le_rfl, ?_⟩
        have := h0 #A (cb A)
        simp only [val, not_nonempty_iff_eq_empty.1 hX]; simpa using this)
  push_cast at c
  have e : σ * 2 * b = 2 * σ * b := by ring
  rw [e] at c
  exact c

/-- The same count in a strongly regular graph. -/
theorem Miss.cut (m : Miss G b) (hs : G.IsSRGWith v k l μ) (α β γ σ Q : ℝ) (σ0 : 0 ≤ σ)
    (σQ : 2 * σ ≤ Q)
    (h1 : ∀ x w : ℕ, 1 ≤ x → 1 ≤ w → x + w ≤ b →
      α * (x + w) - β * ((x + w) * (x + w - 1)) + γ * (x * w) ≤ Q + σ)
    (h0 : ∀ d : ℕ, d ≤ b → α * d - β * (d * (d - 1)) ≤ Q) :
    α * (k * b) - β * (μ * (b * (b - 1))) + γ * (μ * ((b / 2 : ℕ) * (b - (b / 2 : ℕ)))) ≤
      Q * (v - 1 - b) + 2 * σ * b := by
  have c := m.cut_count α β γ σ Q σ0 σQ h1 h0
  have s1 := sum_size m hs
  have s2 := sum_pairs m hs fun _ _ => 1
  have s3 := sum_pairs m hs fun i j => if (i : ℕ) < b / 2 ∧ ¬ (j : ℕ) < b / 2 then 1 else 0
  simp only [pairs_one] at s2
  simp only [pairs_cut, card_cut] at s3
  rw [card_univ, Fintype.card_fin] at s2
  simp only [sum_add_distrib, sum_sub_distrib, ← mul_sum] at c
  rw [s1, s2, s3, hs.card] at c
  exact c

/-- The integer form, for given numbers. -/
theorem Miss.cutZ (m : Miss G b) (hs : G.IsSRGWith v k l μ) (α β γ σ Q : ℤ) (σ0 : 0 ≤ σ)
    (σQ : 2 * σ ≤ Q)
    (h1 : ∀ x < b, ∀ w < b, 1 ≤ x → 1 ≤ w → x + w ≤ b →
      α * (x + w) - β * ((x + w) * (x + w - 1)) + γ * (x * w) ≤ Q + σ)
    (h0 : ∀ d < b + 1, α * d - β * (d * (d - 1)) ≤ Q) :
    α * (k * b) - β * (μ * (b * (b - 1))) + γ * (μ * ((b / 2 : ℕ) * (b - (b / 2 : ℕ)))) ≤
      Q * (v - 1 - b) + 2 * σ * b := by
  have := m.cut hs α β γ σ Q (by exact_mod_cast σ0) (by exact_mod_cast σQ)
    (fun x w hx hw h => by exact_mod_cast h1 x (by omega) w (by omega) hx hw h)
    (fun d hd => by exact_mod_cast h0 d (by omega))
  have e : ((α * (k * b) - β * (μ * (b * (b - 1))) + γ * (μ * ((b / 2 : ℕ) * (b - (b / 2 : ℕ)))) : ℤ)
      : ℝ) ≤ ((Q * (v - 1 - b) + 2 * σ * b : ℤ) : ℝ) := by push_cast at this ⊢; exact this
  exact_mod_cast e

/-- The gap count for a given table of weights. -/
theorem Miss.gap (m : Miss G b) (hs : G.IsSRGWith v k l μ) {f : ℕ → ℤ} {C Q w F : ℤ} {n : ℕ}
    (w0 : 0 ≤ w) (h0 : C ≤ Q) (hok : ok f C Q w b n 0 [0] C = true)
    (hf : ∀ d < b, 0 < d → f d ≤ F) (F0 : F ≤ 0) (big : C + (n + 1) * F ≤ 0)
    (sym : ∀ d < b, 0 < d → f (b - d) = f d) (wQ : w * (b - 1 : ℕ) ≤ Q) :
    μ * (∑ i : Fin b, ∑ j : Fin b, if i = j then 0 else f (dst i j)) + 2 * C * (k * b) ≤
      2 * Q * (v - 1 - b) + 2 * w * (b - 1 : ℕ) * b := by
  classical
  let F' : Fin b → Fin b → ℝ := fun i j => (f (dst i j) : ℝ)
  let val : Finset (Fin b) → ℝ := fun A =>
    (∑ i ∈ A, ∑ j ∈ A, if i = j then 0 else F' i j) + 2 * C * #A
  have Q0 : 0 ≤ Q := le_trans (by positivity) wQ
  have c := m.count val (fun e i => min (lab b e i) (b - 1)) (b - 1) (2 * w) (2 * Q)
    (by exact_mod_cast (by omega : 0 ≤ 2 * w)) (by
      have : 2 * w * (b - 1 : ℕ) ≤ 2 * Q := by linarith
      exact_mod_cast this)
    (fun _ _ => min_le_right _ _) (fun e _ p q h => min_le_min_right _ h) (by simp [val])
    (fun i => by simp [val]; exact_mod_cast h0)
    (fun e he A hA => by
      let g : Fin b → ℕ := fun i => lab b e i
      have gb : ∀ i, g i < b := fun i => by
        have := i.2; simp only [g, lab]; split_ifs <;> omega
      have gi : Function.Injective g := fun i j h => by
        have := i.2; have := j.2; ext
        simp only [g, lab] at h; split_ifs at h <;> omega
      obtain ⟨q, hq, hq'⟩ := A.exists_min_image g hA
      obtain ⟨p, hp, hp'⟩ := A.exists_max_image g hA
      refine ⟨p, hp, q, hq, min_le_min_right _ (hp' q hq), ?_⟩
      let B := A.image fun i => g i - g q
      have inj : Set.InjOn (fun i => g i - g q) (A : Set (Fin b)) := fun i hi j hj h => by
        have := hq' i hi; have := hq' j hj
        exact gi (by simp only at h; omega)
      have z : 0 ∈ B := mem_image.2 ⟨q, hq, by simp⟩
      have mx : B.max' ⟨0, z⟩ ≤ g p - g q := by
        refine Finset.max'_le _ _ _ fun x hx => ?_
        obtain ⟨i, hi, rfl⟩ := mem_image.1 hx
        have := hp' i hi; omega
      have le := WS_le w0 h0 hok (fun d d0 db => hf d db d0) F0 big B z (fun x hx => by
        obtain ⟨i, _, rfl⟩ := mem_image.1 hx
        have := gb i; omega)
      have e : (WS f C B : ℝ) = val A := by
        rw [WS, sum_image inj, card_image_of_injOn inj]
        push_cast
        simp only [val]
        congr 1
        refine sum_congr rfl fun i hi => ?_
        rw [sum_image inj]
        refine sum_congr rfl fun j hj => ?_
        by_cases h : i = j
        · simp [h]
        · have h1 := hq' i hi; have h2 := hq' j hj
          have h3 : g i ≠ g j := fun e => h (gi e)
          have h4 : (i : ℕ) ≠ j := fun e => h (Fin.ext e)
          rw [ite_eq_right (by omega), ite_eq_right h]
          simp only [F']
          congr 1
          have hi := i.2; have hj := j.2
          have key : dst (g i - g q) (g j - g q) = dst i j ∨
              (0 < dst (i : ℕ) j ∧ dst (i : ℕ) j < b ∧
                dst (g i - g q) (g j - g q) = b - dst i j) := by
            simp only [dst]
            simp only [g, lab] at h1 h2 h3 ⊢
            split_ifs at h1 h2 h3 ⊢ <;> omega
          rcases key with h | ⟨a, a', h⟩
          · rw [h]
          · rw [h, sym _ a' a]
      rw [← e]
      have le' : WS f C B ≤ 2 * Q + 2 * w * ((min (g p) (b - 1) - min (g q) (b - 1) : ℕ) : ℤ) := by
        have a := gb p; have a' := gb q
        rw [min_eq_left (by omega), min_eq_left (by omega)]
        have := mul_le_mul_of_nonneg_left (show ((B.max' ⟨0, z⟩ : ℕ) : ℤ) ≤ ((g p - g q : ℕ) : ℤ) by
          exact_mod_cast mx) w0
        linarith
      exact_mod_cast le')
  have tot : ∑ x, val (m.A x) =
      μ * (∑ i, ∑ j, if i = j then 0 else F' i j) + 2 * C * (k * b) := by
    simp only [val, sum_add_distrib, ← mul_sum]
    rw [sum_pairs m hs F', sum_size m hs]
  rw [tot, hs.card] at c
  simp only [F'] at c
  have : ((μ * (∑ i : Fin b, ∑ j : Fin b, if i = j then 0 else f (dst i j)) + 2 * C * (k * b) : ℤ)
      : ℝ) ≤ ((2 * Q * (v - 1 - b) + 2 * w * (b - 1 : ℕ) * b : ℤ) : ℝ) := by
    push_cast at c ⊢; linarith
  exact_mod_cast this

end HamSRG

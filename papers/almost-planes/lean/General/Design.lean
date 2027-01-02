import General.Plane

/-!
# Symmetric designs: none or many wrong points or lines

The first step of the plane theorem for structures with the parameters of a symmetric design.
-/

namespace General
open Finset Classical
set_option linter.unusedSectionVars false

variable {P Λ : Type*} [Fintype P] [Fintype Λ]

/-- `v` points and `v` lines, `k` on each, with `k (k - 1) = l (v - 1)` -/
structure DReg (I : P → Λ → Prop) (k l : ℕ) : Prop where
  cP : (k : ℤ) * (k - 1) = l * (Fintype.card P - 1)
  cL : (k : ℤ) * (k - 1) = l * (Fintype.card Λ - 1)
  rP : ∀ x, #{β | I x β} = k
  rL : ∀ β, #{x | I x β} = k

/-- points that are not on exactly `l` common lines with some other point -/
noncomputable def DP (I : P → Λ → Prop) (l : ℕ) : Finset P :=
  {x | ∃ y, y ≠ x ∧ #{β | I x β ∧ I y β} ≠ l}

/-- lines that do not share exactly `l` points with some other line -/
noncomputable def DL (I : P → Λ → Prop) (l : ℕ) : Finset Λ :=
  {β | ∃ γ, γ ≠ β ∧ #{x | I x β ∧ I x γ} ≠ l}

noncomputable def E (I : P → Λ → Prop) (k l : ℕ) (x y : P) : ℤ :=
  (∑ β, b I x β * b I y β) - l - (if x = y then (k : ℤ) - l else 0)

variable {I : P → Λ → Prop} {k l : ℕ}

lemma DReg.flip (h : DReg I k l) : DReg (fun β x => I x β) k l := ⟨h.cL, h.cP, h.rL, h.rP⟩
lemma DP_flip : DP (fun β x => I x β) l = DL I l := rfl
lemma DL_flip : DL (fun β x => I x β) l = DP I l := rfl

lemma DReg.sP (h : DReg I k l) (x : P) : ∑ β, b I x β = k := by
  unfold b; rw [sum_boole, h.rP]
lemma DReg.sL (h : DReg I k l) (β : Λ) : ∑ x, b I x β = k := by
  unfold b; rw [sum_boole, h.rL]

lemma DReg.E_self (h : DReg I k l) (x : P) : E I k l x x = 0 := by
  unfold E; simp_rw [b_sq]; rw [h.sP]; simp
lemma E_ne {x y : P} (h : x ≠ y) : E I k l x y = #{β | I x β ∧ I y β} - (l : ℤ) := by
  unfold E; rw [cnt, ite_eq_right h, sub_zero]
lemma E_symm (x y : P) : E I k l x y = E I k l y x := by
  unfold E; simp only [mul_comm, eq_comm]

lemma DReg.zero (h : DReg I k l) {x : P} (hx : x ∉ DP I l) (y : P) : E I k l x y = 0 := by
  by_cases e : x = y
  · rw [e, h.E_self]
  · by_contra c
    rw [E_ne e] at c
    exact hx (by simp only [DP, mem_filter, mem_univ, true_and]; exact ⟨y, Ne.symm e, by lia⟩)
lemma DReg.nonzero {x : P} (hx : x ∈ DP I l) : ∃ y, E I k l x y ≠ 0 := by
  simp only [DP, mem_filter, mem_univ, true_and] at hx
  obtain ⟨y, h1, h2⟩ := hx
  exact ⟨y, by rw [E_ne h1.symm]; lia⟩

lemma DReg.row (h : DReg I k l) (x : P) : ∑ y ∈ DP I l, E I k l x y = 0 := by
  have h1 : ∑ y, E I k l x y = 0 := by
    unfold E
    rw [sum_sub_distrib, sum_sub_distrib, sum_comm]
    simp_rw [← mul_sum, h.sL, ← sum_mul, h.sP]
    simp; linear_combination h.cP
  rw [← h1]
  exact sum_subset (subset_univ _) fun y _ hy => by rw [E_symm]; exact h.zero hy x

lemma DReg.link (h : DReg I k l) (x : P) (β : Λ) :
    ∑ y, E I k l x y * b I y β = ∑ γ, b I x γ * E (fun β x => I x β) k l γ β := by
  have e1 : ∑ y, E I k l x y * b I y β
      = (∑ y, ∑ γ, b I x γ * b I y γ * b I y β) - l * k - (k - l) * b I x β := by
    simp only [E, sub_mul, sum_sub_distrib, sum_mul, ← mul_sum, h.sL]
    congr 1; simp [sub_mul]
  have e2 : ∑ γ, b I x γ * E (fun β x => I x β) k l γ β
      = (∑ γ, ∑ y, b I x γ * b I y γ * b I y β) - l * k - (k - l) * b I x β := by
    simp only [E, mul_sub, sum_sub_distrib, mul_sum, ← mul_assoc, ← sum_mul, h.sP]
    have : (∑ γ, b I x γ * if γ = β then (k : ℤ) - l else 0) = (k - l) * b I x β := by
      simp [mul_comm]
    rw [this]
    have : ∑ γ, ∑ y, b I x γ * b (fun β x => I x β) γ y * b (fun β x => I x β) β y
      = ∑ γ, ∑ y, b I x γ * b I y γ * b I y β := rfl
    rw [this]; ring
  rw [e1, e2, sum_comm]

/-- a right line does not have exactly one wrong point -/
lemma DReg.t_ne (h : DReg I k l) {β : Λ} (hβ : β ∉ DL I l) :
    0 ≤ (∑ x ∈ DP I l, b I x β) * (∑ x ∈ DP I l, b I x β) - 2 * ∑ x ∈ DP I l, b I x β := by
  have h1 : ∑ x ∈ DP I l, b I x β = #{x ∈ DP I l | I x β} := by unfold b; rw [sum_boole]
  rw [h1]
  by_contra c
  have h2 : #{x ∈ DP I l | I x β} = 1 := by
    have a0 : (0 : ℤ) ≤ #{x ∈ DP I l | I x β} := by positivity
    have a1 : (#{x ∈ DP I l | I x β} : ℤ) < 2 := by nlinarith
    have a2 : (#{x ∈ DP I l | I x β} : ℤ) ≠ 0 := by intro e; rw [e] at c; simp at c
    lia
  obtain ⟨y, hy⟩ := card_eq_one.1 h2
  have hy' : ∀ z, z ∈ DP I l → I z β → z = y := fun z a d => by
    have : z ∈ ({x ∈ DP I l | I x β} : Finset P) := mem_filter.2 ⟨a, d⟩
    rw [hy] at this; exact mem_singleton.1 this
  obtain ⟨y1, y2⟩ := mem_filter.1 (show y ∈ ({x ∈ DP I l | I x β} : Finset P) by rw [hy]; simp)
  obtain ⟨x, hx⟩ := DReg.nonzero (k := k) y1
  have h3 := h.link x β
  rw [sum_eq_zero (s := (univ : Finset Λ)) fun γ _ => by
    rw [E_symm, h.flip.zero hβ γ, mul_zero]] at h3
  rw [sum_eq_single y] at h3
  · rw [E_symm] at h3; simp [b, y2] at h3; exact hx h3
  · intro z _ hz
    by_cases a : z ∈ DP I l
    · have : ¬ I z β := fun d => hz (hy' z a d)
      simp [b, this]
    · rw [E_symm, h.zero a, zero_mul]
  · simp

lemma DReg.main (h : DReg I k l) (h0 : (DP I l).Nonempty) (h1 : #(DL I l) ≤ #(DP I l)) :
    (k : ℤ) - 1 ≤ l * (#(DP I l) - 1) := by
  let t : Λ → ℤ := fun β => ∑ x ∈ DP I l, b I x β
  have h2 : ∑ β, t β * t β = l * (#(DP I l) : ℤ) ^ 2 + (k - l) * #(DP I l) := by
    have e1 : ∑ β, t β * t β = ∑ x ∈ DP I l, ∑ y ∈ DP I l, ∑ β, b I x β * b I y β := by
      simp_rw [t, sum_mul_sum]
      rw [sum_comm]; exact sum_congr rfl fun x _ => sum_comm
    have e2 : ∀ x ∈ DP I l, ∑ y ∈ DP I l, ∑ β, b I x β * b I y β = l * #(DP I l) + (k - l) := by
      intro x hx
      have : ∀ y, ∑ β, b I x β * b I y β
          = E I k l x y + l + (if x = y then (k : ℤ) - l else 0) := by intro y; unfold E; ring
      simp_rw [this, sum_add_distrib, h.row]
      simp [hx]; ring
    rw [e1, sum_congr rfl e2]; simp; ring
  have h3 : ∑ β, t β = k * #(DP I l) := by
    simp only [t]; rw [sum_comm]; simp_rw [h.sP]; simp; ring
  have h4 : ∑ β ∈ DL I l, (t β * t β - 2 * t β) ≤ ∑ β, (t β * t β - 2 * t β) :=
    sum_le_sum_of_subset_of_nonneg' fun β hβ => h.t_ne hβ
  have h5 : ∑ β ∈ DL I l, (-1 : ℤ) ≤ ∑ β ∈ DL I l, (t β * t β - 2 * t β) :=
    sum_le_sum fun β _ => by nlinarith [sq_nonneg (t β - 1)]
  have h10 : ∑ β, (t β * t β - 2 * t β) = l * (#(DP I l) : ℤ) ^ 2 + (k - l) * #(DP I l)
      - 2 * (k * #(DP I l)) := by rw [sum_sub_distrib, h2, ← mul_sum, h3]
  rw [h10] at h4
  have h6 : ∑ β ∈ DL I l, (-1 : ℤ) = - #(DL I l) := by simp
  have h7 : (0 : ℤ) < #(DP I l) := by exact_mod_cast card_pos.2 h0
  have h8 : (#(DL I l) : ℤ) ≤ #(DP I l) := by exact_mod_cast h1
  rw [h6] at h5
  have h9 : 0 ≤ (#(DP I l) : ℤ) * (l * (#(DP I l) - 1) - (k - 1)) := by linarith
  linarith [nonneg_of_mul_nonneg_right h9 h7]
where
  sum_le_sum_of_subset_of_nonneg' {f : Λ → ℤ} {s : Finset Λ} (hf : ∀ x ∉ s, 0 ≤ f x) :
      ∑ x ∈ s, f x ≤ ∑ x, f x :=
    sum_le_sum_of_subset_of_nonneg (subset_univ _) fun x _ hx => hf x hx

/-- **Symmetric designs.** Nothing is wrong, or `l (w - 1) ≥ k - 1` for the larger of the numbers of
wrong points and wrong lines. -/
theorem design_or_many (h : DReg I k l) : (DP I l = ∅ ∧ DL I l = ∅) ∨
    (k : ℤ) - 1 ≤ l * ((max #(DP I l) #(DL I l) : ℕ) - 1) := by
  by_cases c : DP I l = ∅ ∧ DL I l = ∅
  · exact Or.inl c
  right
  rcases le_total #(DL I l) #(DP I l) with h1 | h1
  · rw [max_eq_left h1]
    refine h.main ?_ h1
    rw [← ne_empty_iff_nonempty]; intro e
    exact c ⟨e, card_eq_zero.1 (by rw [e, card_empty] at h1; lia)⟩
  · rw [max_eq_right h1]
    refine h.flip.main ?_ h1
    rw [DP_flip, ← ne_empty_iff_nonempty]; intro e
    exact c ⟨card_eq_zero.1 (by rw [e, card_empty] at h1; lia), e⟩

end General

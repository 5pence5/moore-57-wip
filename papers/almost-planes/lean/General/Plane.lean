import General.Arith

/-!
# Incidence structures that are almost projective planes

`n² + n + 1` points, as many lines, `n + 1` points on every line and `n + 1` lines through every
point. A point is *right* if it is joined to every other point by exactly one line, and a line is
right if it meets every other line in exactly one point. Either everything is right, and the
structure is a projective plane, or at least `2n` points or at least `2n` lines are wrong.
-/

namespace General
open Finset Classical
set_option linter.unusedSectionVars false

variable {P Λ : Type*} [Fintype P] [Fintype Λ]

/-- incidence as a number -/
noncomputable def b (I : P → Λ → Prop) (x : P) (β : Λ) : ℤ := if I x β then 1 else 0

/-- number of lines through both points, minus what it should be -/
noncomputable def M (I : P → Λ → Prop) (n : ℕ) (x y : P) : ℤ :=
  (∑ β, b I x β * b I y β) - 1 - (if x = y then (n : ℤ) else 0)

/-- the structures in question -/
structure Reg (I : P → Λ → Prop) (n : ℕ) : Prop where
  cP : Fintype.card P = n ^ 2 + n + 1
  cL : Fintype.card Λ = n ^ 2 + n + 1
  rP : ∀ x, #{β | I x β} = n + 1
  rL : ∀ β, #{x | I x β} = n + 1

/-- points not joined to some other point by exactly one line -/
noncomputable def WP (I : P → Λ → Prop) : Finset P :=
  {x | ∃ y, y ≠ x ∧ #{β | I x β ∧ I y β} ≠ 1}

/-- lines not meeting some other line in exactly one point -/
noncomputable def WL (I : P → Λ → Prop) : Finset Λ :=
  {β | ∃ γ, γ ≠ β ∧ #{x | I x β ∧ I x γ} ≠ 1}

variable {I : P → Λ → Prop} {n : ℕ}

lemma Reg.flip (h : Reg I n) : Reg (fun β x => I x β) n := ⟨h.cL, h.cP, h.rL, h.rP⟩
lemma WP_flip : WP (fun β x => I x β) = WL I := rfl
lemma WL_flip : WL (fun β x => I x β) = WP I := rfl

lemma b_mul (x y : P) (β : Λ) : b I x β * b I y β = if I x β ∧ I y β then 1 else 0 := by
  unfold b; split_ifs <;> simp_all
lemma b_sq (x : P) (β : Λ) : b I x β * b I x β = b I x β := by unfold b; split_ifs <;> simp
lemma b_nn (x : P) (β : Λ) : 0 ≤ b I x β := by unfold b; split_ifs <;> simp

lemma cnt (x y : P) : ∑ β, b I x β * b I y β = #{β | I x β ∧ I y β} := by
  simp_rw [b_mul]; simp

lemma Reg.sP (h : Reg I n) (x : P) : ∑ β, b I x β = n + 1 := by
  unfold b; rw [sum_boole, h.rP]; push_cast; rfl
lemma Reg.sL (h : Reg I n) (β : Λ) : ∑ x, b I x β = n + 1 := by
  unfold b; rw [sum_boole, h.rL]; push_cast; rfl

lemma M_symm (x y : P) : M I n x y = M I n y x := by
  unfold M; simp only [mul_comm, eq_comm]

lemma Reg.M_self (h : Reg I n) (x : P) : M I n x x = 0 := by
  unfold M; simp_rw [b_sq]; rw [h.sP]; simp

lemma M_ne {x y : P} (h : x ≠ y) : M I n x y = #{β | I x β ∧ I y β} - 1 := by
  unfold M; rw [cnt, ite_eq_right h, sub_zero]

lemma Reg.M_ge (h : Reg I n) (x y : P) : -1 ≤ M I n x y := by
  by_cases e : x = y
  · rw [e, h.M_self]; norm_num
  · rw [M_ne e]; linarith [Int.natCast_nonneg (#{β | I x β ∧ I y β})]

lemma Reg.mem_WP (h : Reg I n) {x : P} : x ∈ WP I ↔ ∃ y, M I n x y ≠ 0 := by
  simp only [WP, mem_filter, mem_univ, true_and]
  constructor
  · rintro ⟨y, h1, h2⟩
    exact ⟨y, by rw [M_ne h1.symm]; lia⟩
  · rintro ⟨y, hy⟩
    have h1 : x ≠ y := fun e => hy (e ▸ h.M_self x)
    exact ⟨y, h1.symm, by rw [M_ne h1] at hy; lia⟩

lemma Reg.zero_left (h : Reg I n) {x : P} (hx : x ∉ WP I) (y : P) : M I n x y = 0 := by
  by_contra c; exact hx (h.mem_WP.2 ⟨y, c⟩)
lemma Reg.zero_right (h : Reg I n) {y : P} (hy : y ∉ WP I) (x : P) : M I n x y = 0 := by
  rw [M_symm]; exact h.zero_left hy x

lemma Reg.row (h : Reg I n) (x : P) : ∑ y, M I n x y = 0 := by
  unfold M
  rw [sum_sub_distrib, sum_sub_distrib, sum_comm]
  simp_rw [← mul_sum, h.sL, ← sum_mul, h.sP]
  simp [h.cP]; ring

/-- the two error matrices are linked by the incidence matrix -/
lemma Reg.link (h : Reg I n) (x : P) (β : Λ) :
    ∑ y, M I n x y * b I y β = ∑ γ, b I x γ * M (fun β x => I x β) n γ β := by
  have e1 : ∑ y, M I n x y * b I y β
      = (∑ y, ∑ γ, b I x γ * b I y γ * b I y β) - (n + 1) - n * b I x β := by
    simp only [M, sub_mul, sum_sub_distrib, one_mul, h.sL, sum_mul]
    congr 1; simp
  have e2 : ∑ γ, b I x γ * M (fun β x => I x β) n γ β
      = (∑ γ, ∑ y, b I x γ * b I y γ * b I y β) - (n + 1) - n * b I x β := by
    simp only [M, mul_sub, sum_sub_distrib, mul_one, h.sP, mul_sum, ← mul_assoc]
    have : (∑ γ, b I x γ * if γ = β then (n : ℤ) else 0) = n * b I x β := by simp [mul_comm]
    rw [this]; rfl
  rw [e1, e2, sum_comm]

lemma Reg.link0 (h : Reg I n) {β : Λ} (hβ : β ∉ WL I) (x : P) :
    ∑ y, M I n x y * b I y β = 0 := by
  rw [h.link]
  exact sum_eq_zero fun γ _ => by rw [h.flip.zero_right hβ γ, mul_zero]

/-- on a right line all points are joined once -/
lemma Reg.on_right (h : Reg I n) {β : Λ} (hβ : β ∉ WL I) {x y : P} (hx : I x β) (hy : I y β) :
    M I n x y = 0 := by
  by_cases e : x = y
  · rw [e, h.M_self]
  have h1 : ({γ | I x γ ∧ I y γ} : Finset Λ) = {β} := by
    ext γ
    simp only [mem_filter, mem_univ, true_and, mem_singleton]
    refine ⟨fun ⟨h1, h2⟩ => ?_, fun h1 => h1 ▸ ⟨hx, hy⟩⟩
    by_contra c
    have h2' := h.flip.zero_left hβ γ
    rw [M_ne (Ne.symm c)] at h2'
    have h3 : 1 < #{z | I z β ∧ I z γ} := one_lt_card.2
      ⟨x, by simp [hx, h1], y, by simp [hy, h2], e⟩
    lia
  rw [M_ne e, h1]; simp

/-- number of wrong points on a line -/
noncomputable def t (I : P → Λ → Prop) (β : Λ) : ℤ := ∑ x ∈ WP I, b I x β

lemma t_flip (x : P) : t (fun β x => I x β) x = ∑ β ∈ WL I, b I x β := rfl

/-- a right line does not have exactly one wrong point -/
lemma Reg.t_ne (h : Reg I n) {β : Λ} (hβ : β ∉ WL I) : 0 ≤ t I β * t I β - 2 * t I β := by
  have h1 : t I β = #{x ∈ WP I | I x β} := by unfold t b; rw [sum_boole]
  by_contra c
  have h2 : #{x ∈ WP I | I x β} = 1 := by
    have : (0 : ℤ) ≤ #{x ∈ WP I | I x β} := by positivity
    rw [h1] at c
    have : (#{x ∈ WP I | I x β} : ℤ) < 2 := by nlinarith
    have : (#{x ∈ WP I | I x β} : ℤ) ≠ 0 := by intro e; rw [e] at c; simp at c
    lia
  obtain ⟨y, hy⟩ := card_eq_one.1 h2
  have hy' : y ∈ ({x ∈ WP I | I x β} : Finset P) := by rw [hy]; simp
  obtain ⟨y1, y2⟩ := mem_filter.1 hy'
  obtain ⟨x, hx⟩ := h.mem_WP.1 y1
  have h3 := h.link0 hβ x
  rw [sum_eq_single y] at h3
  · rw [M_symm] at h3; simp [b, y2] at h3; exact hx h3
  · intro z _ hz
    by_cases hzW : z ∈ WP I
    · have : ¬ I z β := fun hc => hz (by
        have : z ∈ ({x ∈ WP I | I x β} : Finset P) := mem_filter.2 ⟨hzW, hc⟩
        rw [hy] at this; simpa using this)
      simp [b, this]
    · rw [h.zero_right hzW, zero_mul]
  · simp

lemma Reg.rowW (h : Reg I n) (x : P) : ∑ y ∈ WP I, M I n x y = 0 := by
  rw [← h.row (n := n) x]
  exact sum_subset (subset_univ _) fun y _ hy => h.zero_right hy x

/-- **Counting wrong points on lines.** -/
lemma Reg.squares (h : Reg I n) : ∑ β ∈ WL I, (t I β * t I β - 2 * t I β)
    ≤ (#(WP I) : ℤ) ^ 2 - (n + 2) * #(WP I) := by
  have h1 : ∑ β, t I β * t I β = n * #(WP I) + (#(WP I) : ℤ) ^ 2 := by
    have : ∑ β, t I β * t I β = ∑ x ∈ WP I, ∑ y ∈ WP I, ∑ β, b I x β * b I y β := by
      simp_rw [t, sum_mul_sum]
      rw [sum_comm]; exact sum_congr rfl fun x _ => sum_comm
    rw [this]
    have h2 : ∀ x ∈ WP I, ∑ y ∈ WP I, ∑ β, b I x β * b I y β = n + #(WP I) := by
      intro x hx
      have : ∀ y, ∑ β, b I x β * b I y β = M I n x y + 1 + (if x = y then (n : ℤ) else 0) := by
        intro y; unfold M; ring
      simp_rw [this, sum_add_distrib, h.rowW]
      simp [hx]; ring
    rw [sum_congr rfl h2]; simp; ring
  have h2 : ∑ β, t I β = (n + 1) * #(WP I) := by
    unfold t; rw [sum_comm]; simp_rw [h.sP]; simp; ring
  have h3 : ∑ β ∈ WL I, (t I β * t I β - 2 * t I β) ≤ ∑ β, (t I β * t I β - 2 * t I β) :=
    sum_le_univ_sum_of_nonneg_right _ fun β hβ => h.t_ne hβ
  refine h3.trans (le_of_eq ?_)
  rw [sum_sub_distrib, h1, ← mul_sum, h2]; ring
where
  sum_le_univ_sum_of_nonneg_right {f : Λ → ℤ} (s : Finset Λ) (hf : ∀ x ∉ s, 0 ≤ f x) :
      ∑ x ∈ s, f x ≤ ∑ x, f x :=
    sum_le_sum_of_subset_of_nonneg (subset_univ _) fun x _ hx => hf x hx

/-- points `z` whose error with `x` has the other sign than that of `y` are many -/
lemma Reg.many (h : Reg I n) {x y : P} (hxy : M I n x y ≠ 0) :
    (n : ℤ) + 1 - t (fun β x => I x β) y ≤ #{z | M I n x z * M I n x y < 0} := by
  have h0 : ∀ β, I y β → β ∉ WL I → ∃ z, I z β ∧ M I n x z * M I n x y < 0 := by
    intro β h1 h2
    by_contra c
    push Not at c
    have h3 := h.link0 h2 x
    have h4 : ∑ z, M I n x z * M I n x y * b I z β = 0 := by
      have : ∀ z, M I n x z * M I n x y * b I z β = M I n x y * (M I n x z * b I z β) := by
        intro z; ring
      simp_rw [this, ← mul_sum, h3, mul_zero]
    have h5 := (sum_eq_zero_iff_of_nonneg fun z _ => by
      by_cases hz : I z β
      · exact mul_nonneg (c z hz) (b_nn _ _)
      · simp [b, hz]).1 h4 y (mem_univ _)
    simp [b, h1, hxy] at h5
  have : ∀ β, ∃ z, I y β → β ∉ WL I → I z β ∧ M I n x z * M I n x y < 0 := fun β => by
    by_cases h1 : I y β ∧ β ∉ WL I
    · obtain ⟨z, hz⟩ := h0 β h1.1 h1.2; exact ⟨z, fun _ _ => hz⟩
    · exact ⟨y, fun a c => absurd ⟨a, c⟩ h1⟩
  choose z hz using this
  have hz1 := fun β h1 h2 => (hz β h1 h2).1
  have hz2 := fun β h1 h2 => (hz β h1 h2).2
  have h1 : #({β | I y β ∧ β ∉ WL I} : Finset Λ) ≤ #{z | M I n x z * M I n x y < 0} := by
    refine card_le_card_of_injOn z (fun β hβ => ?_) ?_
    · have hβ : β ∈ ({β | I y β ∧ β ∉ WL I} : Finset Λ) := hβ
      simp only [mem_filter, mem_univ, true_and] at hβ
      simpa using hz2 β hβ.1 hβ.2
    · intro β hβ γ hγ e
      have hβ : β ∈ ({β | I y β ∧ β ∉ WL I} : Finset Λ) := hβ
      have hγ : γ ∈ ({β | I y β ∧ β ∉ WL I} : Finset Λ) := hγ
      simp only [mem_filter, mem_univ, true_and] at hβ hγ
      by_contra c
      have k1 := h.flip.zero_left hβ.2 γ
      rw [M_ne c] at k1
      have k2 : z β ≠ y := fun e => by
        have := hz2 β hβ.1 hβ.2; rw [e] at this; nlinarith [mul_self_nonneg (M I n x y)]
      have k3 : 1 < #{p | I p β ∧ I p γ} := one_lt_card.2
        ⟨z β, by simp only [mem_filter, mem_univ, true_and]
                 exact ⟨hz1 β hβ.1 hβ.2, e ▸ hz1 γ hγ.1 hγ.2⟩, y, by simp [hβ.1, hγ.1], k2⟩
      lia
  have h2 : #{β | I y β} ≤ #({β | I y β ∧ β ∉ WL I} : Finset Λ) + #{β ∈ WL I | I y β} := by
    refine (card_le_card fun β hβ => ?_).trans (card_union_le _ _)
    by_cases c : β ∈ WL I <;> simp_all
  have h3 : t (fun β x => I x β) y = #{β ∈ WL I | I y β} := by
    rw [t_flip]; unfold b; rw [sum_boole]
  rw [h.rP] at h2
  rw [h3]; lia

/-- number of points with positive, and with negative, error -/
noncomputable def pos (I : P → Λ → Prop) (n : ℕ) (x : P) : Finset P := {y | 0 < M I n x y}
noncomputable def neg (I : P → Λ → Prop) (n : ℕ) (x : P) : Finset P := {y | M I n x y < 0}

lemma Reg.pos_sub (h : Reg I n) (x : P) : pos I n x ⊆ WP I := fun y hy => by
  by_contra c; simp [pos, h.zero_right c] at hy
lemma Reg.neg_sub (h : Reg I n) (x : P) : neg I n x ⊆ WP I := fun y hy => by
  by_contra c; simp [neg, h.zero_right c] at hy

lemma Reg.sum_pos (h : Reg I n) (x : P) : ∑ y ∈ pos I n x, M I n x y = #(neg I n x) := by
  have h1 := h.row x
  have h2 : ∑ y, M I n x y = ∑ y ∈ pos I n x, M I n x y + ∑ y ∈ neg I n x, M I n x y := by
    unfold pos neg
    rw [sum_filter, sum_filter, ← sum_add_distrib]
    refine sum_congr rfl fun y _ => ?_
    split_ifs <;> lia
  have h3 : ∑ y ∈ neg I n x, M I n x y = ∑ y ∈ neg I n x, (-1 : ℤ) := by
    refine sum_congr rfl fun y hy => ?_
    have := h.M_ge x y
    simp only [neg, mem_filter, mem_univ, true_and] at hy
    lia
  rw [h2, h3] at h1; simp at h1; lia

/-- a nonzero row is seen along wrong lines only -/
lemma Reg.seen (h : Reg I n) {x : P} (hx : x ∈ WP I) :
    (#(neg I n x) : ℤ) + #(pos I n x) ≤ ∑ β ∈ WL I, b I x β * (t I β - 1) := by
  have h1 : (#(neg I n x) : ℤ) + #(pos I n x) = ∑ β, ∑ y ∈ pos I n x, b I x β * b I y β := by
    rw [sum_comm, ← h.sum_pos x]
    have : ∀ y ∈ pos I n x, ∑ β, b I x β * b I y β = M I n x y + 1 := by
      intro y hy
      have hne : x ≠ y := fun e => by simp [pos, e, h.M_self] at hy
      unfold M; simp [hne]
    rw [sum_congr rfl this, sum_add_distrib]; simp
  rw [h1, ← sum_subset (subset_univ (WL I))]
  · refine sum_le_sum fun β _ => ?_
    rw [← mul_sum]
    by_cases hb : I x β
    · refine mul_le_mul_of_nonneg_left ?_ (b_nn _ _)
      have hxp : x ∉ pos I n x := by simp [pos, h.M_self]
      have h2 : ∑ y ∈ insert x (pos I n x), b I y β ≤ t I β :=
        sum_le_sum_of_subset_of_nonneg (insert_subset hx (h.pos_sub x)) fun _ _ _ => b_nn _ _
      rw [sum_insert hxp] at h2
      have : b I x β = 1 := by simp [b, hb]
      linarith
    · simp [b, hb]
  · intro β _ hβ
    refine sum_eq_zero fun y hy => ?_
    rw [b_mul, ite_eq_right]
    rintro ⟨h2, h3⟩
    simp [pos, h.on_right hβ h2 h3] at hy

/-- the theorem when there are at least as many wrong points as wrong lines -/
lemma Reg.main (h : Reg I n) (hn : 2 ≤ n) (h0 : (WP I).Nonempty) (h1 : #(WL I) ≤ #(WP I)) :
    2 * n ≤ #(WP I) := by
  by_contra c
  push Not at c
  let d : P → ℤ := t fun β x => I x β
  have hd : ∀ x, d x = ∑ β ∈ WL I, b I x β := fun x => rfl
  let D := ∑ x ∈ WP I, d x
  have hD : D = ∑ β ∈ WL I, t I β := by simp only [D, hd, t]; exact sum_comm
  let S := ∑ x ∈ WP I, (d x - 1) ^ 2
  have hS : S ≤ (#(WL I) : ℤ) ^ 2 - (n + 2) * #(WL I) + #(WP I) := by
    have := h.flip.squares
    rw [WP_flip, WL_flip] at this
    have e : S = ∑ x ∈ WP I, (d x * d x - 2 * d x) + #(WP I) := by
      simp only [S]; rw [card_eq_sum_ones]; push_cast; rw [← sum_add_distrib]
      exact sum_congr rfl fun x _ => by ring
    rw [e]; linarith
  have hC : (D - #(WP I)) ^ 2 ≤ #(WP I) * S := by
    have := sq_sum_le_card_mul_sum_sq (s := WP I) (f := fun x => d x - 1)
    rw [sum_sub_distrib] at this; simpa using this
  obtain ⟨x, hx, hmin⟩ := exists_min_image (WP I)
    (fun x => (#(neg I n x) : ℤ) + #(pos I n x)) h0
  have hm : (#(WP I) : ℤ) * (#(neg I n x) + #(pos I n x))
      ≤ (#(WP I) : ℤ) ^ 2 - (n + 2) * #(WP I) + D := by
    have k1 : (#(WP I) : ℤ) * (#(neg I n x) + #(pos I n x))
        ≤ ∑ y ∈ WP I, ((#(neg I n y) : ℤ) + #(pos I n y)) := by
      rw [← nsmul_eq_mul]; exact card_nsmul_le_sum _ _ _ hmin
    have k2 := k1.trans (sum_le_sum fun y hy => h.seen hy)
    rw [sum_comm] at k2
    simp_rw [← sum_mul] at k2
    have k3 : ∑ β ∈ WL I, (∑ y ∈ WP I, b I y β) * (t I β - 1)
        = ∑ β ∈ WL I, (t I β * t I β - 2 * t I β) + D := by
      rw [hD, ← sum_add_distrib]; exact sum_congr rfl fun β _ => by unfold t; ring
    rw [k3] at k2; linarith [h.squares]
  -- both signs occur in the row of `x`
  obtain ⟨y0, hy0⟩ := h.mem_WP.1 hx
  have hpq : (pos I n x).Nonempty ∧ (neg I n x).Nonempty := by
    have k := h.sum_pos x
    have k1 : ∑ y ∈ pos I n x, (1 : ℤ) ≤ ∑ y ∈ pos I n x, M I n x y :=
      sum_le_sum fun y hy => by simp only [pos, mem_filter, mem_univ, true_and] at hy; lia
    simp only [sum_const, nsmul_eq_mul, mul_one] at k1
    rcases lt_or_gt_of_ne hy0 with h2 | h2
    · have h3 : y0 ∈ neg I n x := by simp [neg, h2]
      refine ⟨?_, ⟨y0, h3⟩⟩
      by_contra c2
      rw [not_nonempty_iff_eq_empty.1 c2, sum_empty] at k
      have := card_pos.2 ⟨y0, h3⟩; lia
    · have h3 : y0 ∈ pos I n x := by simp [pos, h2]
      have := card_pos.2 ⟨y0, h3⟩
      exact ⟨⟨y0, h3⟩, card_pos.1 (by lia)⟩
  have dn : ∀ y ∈ neg I n x, (n : ℤ) - #(pos I n x) ≤ d y - 1 := by
    intro y hy
    simp only [neg, mem_filter, mem_univ, true_and] at hy
    have k := h.many hy.ne
    have e : ({z | M I n x z * M I n x y < 0} : Finset P) = pos I n x := by
      ext z; simp only [pos, mem_filter, mem_univ, true_and]
      constructor
      · intro h2; by_contra c2; nlinarith
      · intro h2; nlinarith
    rw [e] at k; simp only [d]; linarith
  have dp : ∀ y ∈ pos I n x, (n : ℤ) - #(neg I n x) ≤ d y - 1 := by
    intro y hy
    simp only [pos, mem_filter, mem_univ, true_and] at hy
    have k := h.many hy.ne'
    have e : ({z | M I n x z * M I n x y < 0} : Finset P) = neg I n x := by
      ext z; simp only [neg, mem_filter, mem_univ, true_and]
      constructor
      · intro h2; by_contra c2; nlinarith
      · intro h2; nlinarith
    rw [e] at k; simp only [d]; linarith
  have sn : (#(pos I n x) : ℤ) ≤ n →
      (#(neg I n x) : ℤ) * (n - #(pos I n x)) ^ 2 ≤ ∑ y ∈ neg I n x, (d y - 1) ^ 2 := fun k => by
    rw [← nsmul_eq_mul]
    exact card_nsmul_le_sum _ _ _ fun y hy => pow_le_pow_left₀ (by linarith) (dn y hy) 2
  have sp : (#(neg I n x) : ℤ) ≤ n →
      (#(pos I n x) : ℤ) * (n - #(neg I n x)) ^ 2 ≤ ∑ y ∈ pos I n x, (d y - 1) ^ 2 := fun k => by
    rw [← nsmul_eq_mul]
    exact card_nsmul_le_sum _ _ _ fun y hy => pow_le_pow_left₀ (by linarith) (dp y hy) 2
  have hdis : Disjoint (neg I n x) (pos I n x) := by
    rw [disjoint_left]; intro y h1 h2; simp [pos, neg] at h1 h2; lia
  have hsum : ∑ y ∈ neg I n x, (d y - 1) ^ 2 + ∑ y ∈ pos I n x, (d y - 1) ^ 2 ≤ S := by
    rw [← sum_union hdis]
    exact sum_le_sum_of_subset_of_nonneg (union_subset (h.neg_sub x) (h.pos_sub x))
      fun _ _ _ => sq_nonneg _
  have z1 : 0 ≤ ∑ y ∈ neg I n x, (d y - 1) ^ 2 := sum_nonneg fun _ _ => sq_nonneg _
  have z2 : 0 ≤ ∑ y ∈ pos I n x, (d y - 1) ^ 2 := sum_nonneg fun _ _ => sq_nonneg _
  have := card_pos.2 hpq.1
  have := card_pos.2 hpq.2
  have := card_pos.2 h0
  exact arith (n := n) (w1 := #(WP I)) (w2 := #(WL I)) (D := D) (S := S) (u := #(neg I n x))
    (p := #(pos I n x)) (by lia) (by lia) (by lia) (by lia) (by lia) (by lia) (by lia) hS hC hm
    (fun a c => by linarith [sn a, sp c]) (fun c => by linarith [sp c]) (fun a => by linarith [sn a])

/-- **Theorem.** Let every line have `n + 1` points and every point `n + 1` lines, with
`n² + n + 1` points and as many lines, `n ≥ 2`. Then any two points are joined by exactly one line
and any two lines meet in exactly one point, or at least `2n` points or at least `2n` lines are
wrong. -/
theorem plane_or_many_wrong (h : Reg I n) (hn : 2 ≤ n) :
    ((∀ x y, x ≠ y → #{β | I x β ∧ I y β} = 1) ∧ ∀ β γ, β ≠ γ → #{x | I x β ∧ I x γ} = 1) ∨
      2 * n ≤ max #(WP I) #(WL I) := by
  by_cases h1 : WP I = ∅ ∧ WL I = ∅
  · left
    constructor
    · intro x y hxy; by_contra c
      have : x ∈ WP I := by simp only [WP, mem_filter, mem_univ, true_and]; exact ⟨y, hxy.symm, c⟩
      simp [h1.1] at this
    · intro x y hxy; by_contra c
      have : x ∈ WL I := by simp only [WL, mem_filter, mem_univ, true_and]; exact ⟨y, hxy.symm, c⟩
      simp [h1.2] at this
  right
  rcases le_total #(WL I) #(WP I) with h2 | h2
  · refine le_max_of_le_left (h.main hn ?_ h2)
    rw [← ne_empty_iff_nonempty]; intro c
    rw [c, card_empty] at h2
    exact h1 ⟨c, card_eq_zero.1 (by lia)⟩
  · refine le_max_of_le_right (h.flip.main hn ?_ h2)
    rw [WP_flip, ← ne_empty_iff_nonempty]; intro c
    rw [c, card_empty] at h2
    exact h1 ⟨card_eq_zero.1 (by lia), c⟩

end General

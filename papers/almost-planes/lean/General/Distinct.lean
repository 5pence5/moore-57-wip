import General.Both

/-!
# Different lines have different points: at least `2n` wrong lines

If fewer than `2n` lines are wrong, two wrong lines share at most two points or have the same
points. So if no two lines have the same points, every wrong point lies on many wrong lines.
-/

namespace General
open Finset Classical
set_option linter.unusedSectionVars false

variable {P Λ : Type*} [Fintype P] [Fintype Λ] {I : P → Λ → Prop} {n : ℕ}

/-- number of wrong lines on a point -/
noncomputable def dg (I : P → Λ → Prop) (x : P) : ℤ := t (fun β x => I x β) x

lemma dg_eq (x : P) : dg I x = ∑ β ∈ WL I, b I x β := rfl
lemma dg_card (x : P) : dg I x = #{β ∈ WL I | I x β} := by
  rw [dg_eq]; unfold b; rw [sum_boole]

/-- a point on a wrong line is on at least two wrong lines -/
lemma Reg.two_le' (h : Reg I n) {x : P} {β : Λ} (hβ : β ∈ WL I) (hx : I x β) : 2 ≤ dg I x := by
  by_cases c : x ∈ WP I
  · exact h.two_le c
  have h1 : 0 ≤ dg I x * dg I x - 2 * dg I x := h.flip.t_ne (β := x) c
  have h2 : 0 < dg I x := by
    rw [dg_card]; exact_mod_cast card_pos.2 ⟨β, mem_filter.2 ⟨hβ, hx⟩⟩
  nlinarith

/-- **The excess on a wrong line.** -/
lemma Reg.excess (h : Reg I n) {β : Λ} (hβ : β ∈ WL I) :
    ∑ x, b I x β * (dg I x - 2) = #(WL I) - n - 2 := by
  have h1 : ∑ x, b I x β * dg I x = #(WL I) + n := by
    simp_rw [dg_eq, mul_sum]
    rw [sum_comm]
    have : ∀ γ, ∑ x, b I x β * b I x γ
        = M (fun β x => I x β) n β γ + 1 + (if β = γ then (n : ℤ) else 0) := by
      intro γ; unfold M b; ring
    simp_rw [this, sum_add_distrib]
    have h2 := h.flip.rowW β
    rw [WP_flip] at h2
    rw [h2]; simp [hβ]
  simp_rw [mul_sub, sum_sub_distrib, h1, ← sum_mul, h.sL]; ring

/-- a point of `β` that is not on `γ` is on many wrong lines -/
lemma Reg.off_ge (h : Reg I n) {β γ : Λ} (hβ : β ∈ WL I) (hγ : γ ∈ WL I) {z : P}
    (hz : I z β) (hz' : ¬ I z γ) : (n : ℤ) + 1 - dg I z ≤ #{x | I x γ ∧ ¬ I x β} := by
  have h1 : ∀ δ, ∃ x, I z δ → δ ∉ WL I → I x δ ∧ I x γ := by
    intro δ
    by_cases c : I z δ ∧ δ ∉ WL I
    · have h2 := h.flip.zero_left c.2 γ
      have hne : δ ≠ γ := fun e => c.2 (by rw [e]; exact hγ)
      rw [M_ne hne] at h2
      have h3 : 0 < #{x | I x δ ∧ I x γ} := by lia
      obtain ⟨x, hx⟩ := card_pos.1 h3
      exact ⟨x, fun _ _ => by simpa using hx⟩
    · exact ⟨z, fun a d => absurd ⟨a, d⟩ c⟩
  choose f hf using h1
  have uniq : ∀ δ ε : Λ, δ ∉ WL I → δ ≠ ε → ∀ x y, I x δ → I x ε → I y δ → I y ε → x = y := by
    intro δ ε hδ hne x y x1 x2 y1 y2
    by_contra c
    have h2 := h.flip.zero_left hδ ε
    rw [M_ne hne] at h2
    have : 1 < #{x | I x δ ∧ I x ε} := one_lt_card.2 ⟨x, by simp [x1, x2], y, by simp [y1, y2], c⟩
    lia
  have h2 : #({δ | I z δ ∧ δ ∉ WL I} : Finset Λ) ≤ #{x | I x γ ∧ ¬ I x β} := by
    refine card_le_card_of_injOn f (fun δ hδ => ?_) ?_
    · have hδ : δ ∈ ({δ | I z δ ∧ δ ∉ WL I} : Finset Λ) := hδ
      simp only [mem_filter, mem_univ, true_and] at hδ
      obtain ⟨a1, a2⟩ := hf δ hδ.1 hδ.2
      simp only [coe_filter, Set.mem_ofPred_eq, mem_univ, true_and]
      refine ⟨a2, fun a3 => hz' ?_⟩
      rw [uniq δ β hδ.2 (fun e => hδ.2 (e ▸ hβ)) z (f δ) hδ.1 hz a1 a3]; exact a2
    · intro δ hδ ε hε e
      have hδ : δ ∈ ({δ | I z δ ∧ δ ∉ WL I} : Finset Λ) := hδ
      have hε : ε ∈ ({δ | I z δ ∧ δ ∉ WL I} : Finset Λ) := hε
      simp only [mem_filter, mem_univ, true_and] at hδ hε
      by_contra c
      obtain ⟨a1, a2⟩ := hf δ hδ.1 hδ.2
      obtain ⟨b1, -⟩ := hf ε hε.1 hε.2
      have := uniq δ ε hδ.2 c z (f δ) hδ.1 hε.1 a1 (e ▸ b1)
      exact hz' (this ▸ a2)
  have h3 : #{δ | I z δ} ≤ #({δ | I z δ ∧ δ ∉ WL I} : Finset Λ) + #{β ∈ WL I | I z β} := by
    refine (card_le_card fun δ hδ => ?_).trans (card_union_le _ _)
    by_cases c : δ ∈ WL I <;> simp_all
  rw [h.rP] at h3
  rw [dg_card]; lia

lemma Reg.card_off (h : Reg I n) (β γ : Λ) :
    #{x | I x β ∧ ¬ I x γ} + #{x | I x β ∧ I x γ} = n + 1 := by
  have h1 := card_filter_add_card_filter_not (s := ({x | I x β} : Finset P)) fun x => I x γ
  rw [filter_filter, filter_filter, h.rL] at h1; lia

/-- **Two wrong lines share at most two points, or all.** -/
lemma Reg.dichotomy (h : Reg I n) (hw : #(WL I) < 2 * n) {β γ : Λ} (hβ : β ∈ WL I)
    (hγ : γ ∈ WL I) : #{x | I x β ∧ I x γ} ≤ 2 ∨ ∀ x, I x β ↔ I x γ := by
  by_contra c
  push Not at c
  obtain ⟨c1, c2⟩ := c
  have k1 := h.card_off β γ
  have k2 := h.card_off γ β
  have k3 : #{x | I x γ ∧ I x β} = #{x | I x β ∧ I x γ} := by simp only [and_comm]
  rw [k3] at k2
  set j := #{x | I x β ∧ ¬ I x γ} with hj
  have k4 : #{x | I x γ ∧ ¬ I x β} = j := by lia
  have j1 : 1 ≤ j := by
    by_contra d
    have e1 : ({x | I x β ∧ ¬ I x γ} : Finset P) = ∅ := card_eq_zero.1 (by lia)
    have e2 : ({x | I x γ ∧ ¬ I x β} : Finset P) = ∅ := card_eq_zero.1 (by lia)
    obtain ⟨x, hx⟩ := c2
    rcases hx with hx | hx
    · have : x ∈ ({x | I x β ∧ ¬ I x γ} : Finset P) := by simpa using hx
      rw [e1] at this; simp at this
    · have : x ∈ ({x | I x γ ∧ ¬ I x β} : Finset P) := by simpa using hx.symm
      rw [e2] at this; simp at this
  have h1 := h.excess hβ
  have h2 : ∑ x ∈ ({x | I x β ∧ ¬ I x γ} : Finset P), ((n : ℤ) - 1 - j)
      ≤ ∑ x ∈ ({x | I x β ∧ ¬ I x γ} : Finset P), b I x β * (dg I x - 2) := by
    refine sum_le_sum fun x hx => ?_
    simp only [mem_filter, mem_univ, true_and] at hx
    have := h.off_ge hβ hγ hx.1 hx.2
    rw [k4] at this
    simp only [b, hx.1, ite_true, one_mul]; linarith
  have h3 : ∑ x ∈ ({x | I x β ∧ ¬ I x γ} : Finset P), b I x β * (dg I x - 2)
      ≤ ∑ x, b I x β * (dg I x - 2) := by
    refine sum_le_sum_of_subset_of_nonneg (subset_univ _) fun x _ _ => ?_
    by_cases hx : I x β
    · exact mul_nonneg (b_nn _ _) (by linarith [h.two_le' hβ hx])
    · simp [b, hx]
  rw [sum_const, nsmul_eq_mul, ← hj] at h2
  have h4 : (j : ℤ) * (n - 1 - j) ≤ n - 3 := by
    have : (#(WL I) : ℤ) ≤ 2 * n - 1 := by lia
    linarith
  have j2 : (j : ℤ) ≤ n - 2 := by lia
  have j3 : (1 : ℤ) ≤ j := by exact_mod_cast j1
  nlinarith [mul_nonneg (sub_nonneg.2 j2) (sub_nonneg.2 j3)]

/-- if two wrong lines never share more than two points, few entries in a row need few lines -/
lemma Reg.row_le (h : Reg I n)
    (h2 : ∀ β ∈ WL I, ∀ γ ∈ WL I, β ≠ γ → #{x | I x β ∧ I x γ} ≤ 2) (x : P) :
    (#(neg I n x) : ℤ) + #(pos I n x) ≤ dg I x * (dg I x - 1) := by
  let S := {β ∈ WL I | I x β}
  have h1 : (#(neg I n x) : ℤ) + #(pos I n x) = ∑ β ∈ S, ∑ y ∈ pos I n x, b I y β := by
    rw [sum_comm, ← h.sum_pos x]
    have : ∀ y ∈ pos I n x, ∑ β ∈ S, b I y β = M I n x y + 1 := by
      intro y hy
      simp only [pos, mem_filter, mem_univ, true_and] at hy
      have hne : x ≠ y := fun e => by rw [e, h.M_self] at hy; exact lt_irrefl _ hy
      have e1 : ∑ β, b I x β * b I y β = M I n x y + 1 := by unfold M; simp [hne]
      rw [← e1]
      have e2 : ∑ β ∈ S, b I y β = ∑ β ∈ S, b I x β * b I y β :=
        sum_congr rfl fun β hβ => by simp [b, (mem_filter.1 hβ).2]
      rw [e2]
      refine sum_subset (subset_univ _) fun β _ hβ => ?_
      rw [b_mul, ite_eq_right]
      rintro ⟨a1, a2⟩
      refine hβ (mem_filter.2 ⟨?_, a1⟩)
      by_contra c
      exact hy.ne' (h.on_right c a1 a2)
    rw [sum_congr rfl this, sum_add_distrib]; simp
  have hS : (#S : ℤ) = dg I x := by rw [dg_card]
  rw [h1]
  have h3 : ∀ β ∈ S, ∑ y ∈ pos I n x, b I y β ≤ dg I x - 1 := by
    intro β hβ
    have e1 : ∑ y ∈ pos I n x, b I y β = #{y ∈ pos I n x | I y β} := by
      unfold b; rw [sum_boole]
    have e2 : ∀ y, ∃ γ, y ∈ pos I n x → I y β → γ ∈ S ∧ γ ≠ β ∧ I y γ := by
      intro y
      by_cases c : y ∈ pos I n x ∧ I y β
      · have hy := c.1
        simp only [pos, mem_filter, mem_univ, true_and] at hy
        have hne : x ≠ y := fun e => by rw [e, h.M_self] at hy; exact lt_irrefl _ hy
        rw [M_ne hne] at hy
        have : 1 < #{γ | I x γ ∧ I y γ} := by lia
        obtain ⟨γ, hγ, hγβ⟩ := exists_mem_ne this β
        simp only [mem_filter, mem_univ, true_and] at hγ
        refine ⟨γ, fun _ _ => ⟨mem_filter.2 ⟨?_, hγ.1⟩, hγβ, hγ.2⟩⟩
        by_contra d
        have h5 := h.on_right d hγ.1 hγ.2
        rw [M_ne hne] at h5; lia
      · exact ⟨β, fun a d => absurd ⟨a, d⟩ c⟩
    choose f hf using e2
    have e3 : #{y ∈ pos I n x | I y β} ≤ #(S.erase β) := by
      refine card_le_card_of_injOn f (fun y hy => ?_) ?_
      · have hy := mem_filter.1 (show y ∈ {y ∈ pos I n x | I y β} from hy)
        obtain ⟨a1, a2, -⟩ := hf y hy.1 hy.2
        exact mem_coe.2 (mem_erase.2 ⟨a2, a1⟩)
      · intro y hy z hz e
        have hy := mem_filter.1 (show y ∈ {y ∈ pos I n x | I y β} from hy)
        have hz := mem_filter.1 (show z ∈ {y ∈ pos I n x | I y β} from hz)
        by_contra c
        obtain ⟨a1, a2, a3⟩ := hf y hy.1 hy.2
        obtain ⟨-, -, c3⟩ := hf z hz.1 hz.2
        rw [← e] at c3
        have hxy : x ≠ y := fun e => by have := hy.1; simp [pos, ← e, h.M_self] at this
        have hxz : x ≠ z := fun e => by have := hz.1; simp [pos, ← e, h.M_self] at this
        have hS' := mem_filter.1 hβ
        have hS'' := mem_filter.1 a1
        have := h2 β hS'.1 (f y) hS''.1 a2.symm
        have h6 : ({x, y, z} : Finset P) ⊆ ({w | I w β ∧ I w (f y)} : Finset P) := by
          intro w hw
          simp only [mem_insert, mem_singleton] at hw
          simp only [mem_filter, mem_univ, true_and]
          rcases hw with rfl | rfl | rfl
          · exact ⟨hS'.2, hS''.2⟩
          · exact ⟨hy.2, a3⟩
          · exact ⟨hz.2, c3⟩
        have h7 := card_le_card h6
        rw [card_eq_three.2 ⟨x, y, z, hxy, hxz, c, rfl⟩] at h7
        lia
    rw [card_erase_of_mem hβ] at e3
    have : 0 < #S := card_pos.2 ⟨β, hβ⟩
    rw [e1]; lia
  calc _ ≤ ∑ β ∈ S, (dg I x - 1) := sum_le_sum h3
    _ = _ := by rw [sum_const, nsmul_eq_mul, hS]

/-- **If no two lines have the same points, at least `2n` lines are wrong.** -/
theorem Reg.lines_two (h : Reg I n) (hn : 2 ≤ n) (h0 : (WP I).Nonempty)
    (hd : ∀ β γ, (∀ x, I x β ↔ I x γ) → β = γ) : 2 * n ≤ #(WL I) := by
  by_contra hw
  push Not at hw
  have hm := h.lines_ge h0
  have hw1 : 2 * n ≤ #(WP I) := by
    rcases plane_or_many h hn with c | c
    · obtain ⟨x, hx⟩ := h0
      obtain ⟨y, hy⟩ := h.mem_WP.1 hx
      exact absurd (c.M0 x y) hy
    · have := c.2.2; rcases le_max_iff.1 this with c | c <;> lia
  have h2 : ∀ β ∈ WL I, ∀ γ ∈ WL I, β ≠ γ → #{x | I x β ∧ I x γ} ≤ 2 := fun β hβ γ hγ hne =>
    (h.dichotomy hw hβ hγ).resolve_right fun e => hne (hd β γ e)
  have hC := h.flip.squares
  rw [WP_flip, WL_flip] at hC
  change ∑ x ∈ WP I, (dg I x * dg I x - 2 * dg I x) ≤ _ at hC
  set C := ∑ x ∈ WP I, (dg I x * dg I x - 2 * dg I x) with hCd
  have hC' : C ≤ (2 * n - 1) * (n - 3) := by
    have a1 : (#(WL I) : ℤ) ≤ 2 * n - 1 := by lia
    have a2 : (n : ℤ) + 2 ≤ #(WL I) := by exact_mod_cast hm
    nlinarith
  have hpos : ∀ x ∈ WP I, 0 ≤ dg I x * dg I x - 2 * dg I x := fun x hx => by
    have : 2 ≤ dg I x := h.two_le hx
    nlinarith
  obtain ⟨x, hx, hmin⟩ := exists_min_image (WP I) (fun x => dg I x * dg I x - 2 * dg I x) h0
  have hd2 : 2 ≤ dg I x := h.two_le hx
  have hv : dg I x * dg I x - 2 * dg I x ≤ n - 3 := by
    have a1 : (#(WP I) : ℤ) * (dg I x * dg I x - 2 * dg I x) ≤ C := by
      rw [← nsmul_eq_mul]; exact card_nsmul_le_sum _ _ _ hmin
    have a2 : (2 * n : ℤ) ≤ #(WP I) := by exact_mod_cast hw1
    have a3 := mul_le_mul_of_nonneg_right a2 (hpos x hx)
    by_contra c
    push Not at c
    have a4 : (n : ℤ) - 2 ≤ dg I x * dg I x - 2 * dg I x := by linarith
    have a5 : (3 : ℤ) ≤ n := by lia
    nlinarith
  have hs := h.row_le h2 x
  have hp : (pos I n x).Nonempty := by
    obtain ⟨y, hy⟩ := h.exists_pos hx
    exact ⟨y, by simp [pos, hy]⟩
  have hu : (neg I n x).Nonempty := by
    have k := h.sum_pos x
    have k1 : ∑ y ∈ pos I n x, (1 : ℤ) ≤ ∑ y ∈ pos I n x, M I n x y :=
      sum_le_sum fun y hy => by simp only [pos, mem_filter, mem_univ, true_and] at hy; lia
    simp only [sum_const, nsmul_eq_mul, mul_one] at k1
    have := card_pos.2 hp
    exact card_pos.1 (by lia)
  have dn : ∀ y ∈ neg I n x, (n : ℤ) - #(pos I n x) ≤ dg I y - 1 := by
    intro y hy
    simp only [neg, mem_filter, mem_univ, true_and] at hy
    have k := h.many hy.ne
    have e : ({z | M I n x z * M I n x y < 0} : Finset P) = pos I n x := by
      ext z; simp only [pos, mem_filter, mem_univ, true_and]
      constructor
      · intro h2; by_contra c2; nlinarith
      · intro h2; nlinarith
    rw [e] at k; unfold dg; linarith
  have dp : ∀ y ∈ pos I n x, (n : ℤ) - #(neg I n x) ≤ dg I y - 1 := by
    intro y hy
    simp only [pos, mem_filter, mem_univ, true_and] at hy
    have k := h.many hy.ne'
    have e : ({z | M I n x z * M I n x y < 0} : Finset P) = neg I n x := by
      ext z; simp only [neg, mem_filter, mem_univ, true_and]
      constructor
      · intro h2; by_contra c2; nlinarith
      · intro h2; nlinarith
    rw [e] at k; unfold dg; linarith
  have hdis : Disjoint (neg I n x) (pos I n x) := by
    rw [disjoint_left]; intro y h1 h2; simp [pos, neg] at h1 h2; lia
  have hsum : ∑ y ∈ neg I n x, (dg I y - 1) ^ 2 + ∑ y ∈ pos I n x, (dg I y - 1) ^ 2
      ≤ C + (#(neg I n x) + #(pos I n x)) := by
    have a1 : ∑ y ∈ neg I n x ∪ pos I n x, (dg I y * dg I y - 2 * dg I y) ≤ C :=
      sum_le_sum_of_subset_of_nonneg (union_subset (h.neg_sub x) (h.pos_sub x))
        fun y hy _ => hpos y hy
    rw [sum_union hdis] at a1
    have a2 : ∀ s : Finset P, ∑ y ∈ s, (dg I y - 1) ^ 2
        = ∑ y ∈ s, (dg I y * dg I y - 2 * dg I y) + #s := by
      intro s
      rw [card_eq_sum_ones]; push_cast; rw [← sum_add_distrib]
      exact sum_congr rfl fun y _ => by ring
    rw [a2, a2]; linarith
  have z1 : 0 ≤ ∑ y ∈ neg I n x, (dg I y - 1) ^ 2 := sum_nonneg fun _ _ => sq_nonneg _
  have z2 : 0 ≤ ∑ y ∈ pos I n x, (dg I y - 1) ^ 2 := sum_nonneg fun _ _ => sq_nonneg _
  have sn : (#(pos I n x) : ℤ) ≤ n →
      (#(neg I n x) : ℤ) * (n - #(pos I n x)) ^ 2 ≤ ∑ y ∈ neg I n x, (dg I y - 1) ^ 2 := fun k => by
    rw [← nsmul_eq_mul]
    exact card_nsmul_le_sum _ _ _ fun y hy => pow_le_pow_left₀ (by linarith) (dn y hy) 2
  have sp : (#(neg I n x) : ℤ) ≤ n →
      (#(pos I n x) : ℤ) * (n - #(neg I n x)) ^ 2 ≤ ∑ y ∈ pos I n x, (dg I y - 1) ^ 2 := fun k => by
    rw [← nsmul_eq_mul]
    exact card_nsmul_le_sum _ _ _ fun y hy => pow_le_pow_left₀ (by linarith) (dp y hy) 2
  have := card_pos.2 hp
  have := card_pos.2 hu
  set u : ℤ := (#(neg I n x) : ℤ) with hu'
  set p : ℤ := (#(pos I n x) : ℤ) with hp'
  have s1 : u + p ≤ n - 3 + dg I x := by nlinarith
  have d1 : (dg I x - 1) ^ 2 ≤ n - 2 := by nlinarith
  have d2 : dg I x ≤ n - 1 := by nlinarith
  refine arith_f (n := n) (u := u) (p := p) (S := C + (u + p)) (by lia) (by lia) (by lia) ?_
    (fun a c => by linarith [sn a, sp c]) (fun c => by linarith [sp c]) (fun a => by linarith [sn a])
    (by nlinarith)
  by_cases c : u + p ≤ n - 2
  · exact Or.inl c
  · right
    push Not at c
    exact (pow_le_pow_left₀ (by linarith) (by linarith : u + p - (n - 2) ≤ dg I x - 1) 2).trans d1

/-- **Theorem.** If different lines have different points and different points are on different
lines, then the structure is a projective plane, or at least `2n` points and at least `2n` lines are
wrong. -/
theorem plane_or_both (h : Reg I n) (hn : 2 ≤ n)
    (hL : ∀ β γ, (∀ x, I x β ↔ I x γ) → β = γ) (hP : ∀ x y, (∀ β, I x β ↔ I y β) → x = y) :
    IsPlane I n ∨ 2 * n ≤ #(WP I) ∧ 2 * n ≤ #(WL I) := by
  rcases plane_or_many h hn with c | ⟨c1, c2, -⟩
  · exact Or.inl c
  right
  constructor
  · have := h.flip.lines_two hn (by rw [WP_flip]; exact card_pos.1 (by lia)) hP
    rwa [WL_flip] at this
  · exact h.lines_two hn (card_pos.1 (by lia)) hL

end General

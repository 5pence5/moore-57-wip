import Completing.Rows

/-!
# Filling in a few vertices, part 2: counts, and putting the rows together
-/

namespace Finished

open Finset SimpleGraph Classical Matrix

set_option linter.unusedSectionVars false

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} {k : ℕ} {Q : Finset V}

/-- number of common outside neighbours -/
noncomputable def sh (G : SimpleGraph V) (Q : Finset V) (h g : V) : ℚ :=
  ∑ x ∈ Qᶜ, (a G h x : ℚ) * a G x g

/-- number of other vertices of `Q` without a common outside neighbour -/
noncomputable def un (G : SimpleGraph V) (Q : Finset V) (h : V) : ℚ :=
  ∑ g ∈ Q.erase h, (1 - sh G Q h g)

theorem aq (x y : V) : (a G x y : ℚ) = 0 ∨ (a G x y : ℚ) = 1 := by
  unfold a; split_ifs <;> simp

theorem aq_nonneg (x y : V) : (0 : ℚ) ≤ a G x y := by rcases aq (G := G) x y with h | h <;> simp [h]

theorem aq_s (x y : V) : (a G x y : ℚ) = a G y x := by rw [a_symm]

theorem aq_adj {x y : V} (h : (a G x y : ℚ) ≠ 0) : G.Adj x y := by
  by_contra c; exact h (by simp [a, c])

theorem sh_s (h g : V) : sh G Q h g = sh G Q g h :=
  sum_congr rfl fun x _ => by rw [aq_s h x, aq_s x g, mul_comm]

theorem sh_nonneg (h g : V) : 0 ≤ sh G Q h g :=
  sum_nonneg fun _ _ => mul_nonneg (aq_nonneg _ _) (aq_nonneg _ _)

theorem o_nonneg (h : V) : 0 ≤ o G Q h := sum_nonneg fun _ _ => aq_nonneg _ _

theorem sh_pos {h g : V} (hs : sh G Q h g ≠ 0) : ∃ x, x ∉ Q ∧ G.Adj h x ∧ G.Adj x g := by
  obtain ⟨x, hx, h1⟩ := exists_ne_zero_of_sum_ne_zero hs
  exact ⟨x, mem_compl.1 hx, aq_adj (left_ne_zero_of_mul h1), aq_adj (right_ne_zero_of_mul h1)⟩

variable (hM : ∀ x, x ∉ Q → ∀ y, y ∉ Q → M G k x y = 0)
include hM

theorem sh01 {h g : V} (hne : h ≠ g) : sh G Q h g = 0 ∨ sh G Q h g = 1 := by
  by_cases hs : sh G Q h g = 0
  · exact Or.inl hs
  obtain ⟨x, hx, h1, h2⟩ := sh_pos hs
  right
  unfold sh
  rw [sum_eq_single_of_mem x (mem_compl.2 hx)]
  · simp [a, h1, h2]
  · intro y hy hyx
    by_contra c
    exact out_common hM hne hx (mem_compl.1 hy) (Ne.symm hyx) h1.symm h2
      (aq_adj (left_ne_zero_of_mul c)).symm (aq_adj (right_ne_zero_of_mul c))

theorem sh_le {h g : V} (hne : h ≠ g) : sh G Q h g ≤ 1 := by
  rcases sh01 hM hne with h | h <;> simp [h]

omit hM in
theorem BB_Q {h g : V} (hh : h ∈ Q) (hg : g ∈ Q) (hne : h ≠ g) : BB G k Q h g = 0 := by
  simp [BB, hh, hg, hne]

omit hM in
theorem BB_d {h : V} (hh : h ∈ Q) : BB G k Q h h = e G k Q h := by simp [BB, hh]

omit hM in
theorem MM_Q {h g : V} (hh : h ∈ Q) (hg : g ∈ Q) (hne : h ≠ g) : MM G k Q h g = sh G Q h g - 1 := by
  rw [MM_apply, ite_eq_right hne, BB_Q hh hg hne, ← sum_add_sum_compl Q, sum_eq_zero]
  · rw [sum_congr rfl fun z hz => by
      rw [BB_out (Or.inr (mem_compl.1 hz)), BB_out (G := G) (k := k) (x := z) (Or.inl (mem_compl.1 hz))]]
    unfold sh; ring
  · intro z hz
    by_cases c : h = z
    · subst c; rw [BB_Q hh hg hne, mul_zero]
    · rw [BB_Q hh hz c, zero_mul]

omit hM in
theorem MM_d {h : V} (hh : h ∈ Q) : MM G k Q h h = e G k Q h * e G k Q h := by
  rw [MM_apply, ite_eq_left rfl, BB_d hh, ← sum_add_sum_compl Q, sum_eq_single_of_mem h hh, BB_d hh]
  · rw [sum_congr rfl fun z hz => by
      rw [BB_out (Or.inr (mem_compl.1 hz)), BB_out (G := G) (k := k) (x := z) (Or.inl (mem_compl.1 hz)),
        aq_s z h, show (a G h z : ℚ) * a G h z = a G h z by exact_mod_cast a_sq G h z]]
    change _ + o G Q h + _ - _ - _ = _
    unfold e; ring
  · intro z hz c; rw [BB_Q hh hz (Ne.symm c), zero_mul]

variable (hn : Fintype.card V = k ^ 2 + 1)
include hn

/-- the squares of the missing degrees add up to the number of pairs without a common neighbour -/
theorem ident : ∑ h ∈ Q, (e G k Q h * e G k Q h - un G Q h) = 0 := by
  have h1 : ∀ h ∈ Q, e G k Q h * e G k Q h - un G Q h = ∑ g ∈ Q, MM G k Q h g := by
    intro h hh
    rw [← add_sum_erase _ _ hh, MM_d hh, sum_congr rfl fun g hg =>
      MM_Q hh (mem_erase.1 hg).2 (Ne.symm (mem_erase.1 hg).1)]
    unfold un; rw [sub_eq_add_neg, ← sum_neg_distrib]; congr 1
    exact sum_congr rfl fun _ _ => by ring
  rw [sum_congr rfl h1, sum_comm (f := fun h g => MM G k Q h g)]
  have h2 : ∀ g, ∑ h ∈ Q, MM G k Q h g = - ∑ h ∈ Qᶜ, MM G k Q h g := by
    intro g
    have := MM_row hM hn g
    rw [sum_congr rfl fun y _ => MM_s g y, ← sum_add_sum_compl Q] at this; linarith
  rw [sum_congr rfl fun g _ => h2 g, sum_neg_distrib, sum_comm (f := fun g h => MM G k Q h g), neg_eq_zero]
  refine sum_eq_zero fun x hx => ?_
  have h3 := MM_row hM hn x
  rw [← sum_add_sum_compl Q, sum_eq_zero (s := Qᶜ) fun y hy =>
    MM_out hM (mem_compl.1 hx) (mem_compl.1 hy), add_zero] at h3
  exact h3

/-- what a forced row knows about sums of missing degrees -/
theorem un_eq {h : V} (hh : h ∈ Q) {n : V → ℚ} (h1 : ∀ x, x ∉ Q → n x = a G h x)
    (h2 : ∀ x, x ∉ Q → ∑ y, n y * BB G k Q y x + n x = 1) (h3 : ∑ y, n y = k) :
    un G Q h = ∑ y ∈ Q, n y * e G k Q y := by
  have s1 : ∑ x ∈ Qᶜ, (∑ y, n y * BB G k Q y x + n x) = (k : ℚ) ^ 2 + 1 - Q.card := by
    rw [sum_congr rfl fun x hx => h2 x (mem_compl.1 hx), sum_const, card_compl, hn]
    have : Q.card ≤ k ^ 2 + 1 := hn ▸ card_le_univ Q
    rw [nsmul_eq_mul, mul_one, Nat.cast_sub this]; push_cast; ring
  have c : ∀ y, ∑ x ∈ Qᶜ, BB G k Q y x = k - ∑ x ∈ Q, BB G k Q y x := by
    intro y; have := BB_row hM y; rw [← sum_add_sum_compl Q] at this; linarith
  have cQ : ∀ y ∈ Q, ∑ x ∈ Q, BB G k Q y x = e G k Q y := by
    intro y hy
    rw [sum_eq_single_of_mem y hy, BB_d hy]
    intro z hz hzy; exact BB_Q hy hz (Ne.symm hzy)
  have s2 : ∑ x ∈ Qᶜ, n x = o G Q h := sum_congr rfl fun x hx => h1 x (mem_compl.1 hx)
  have s3 : ∑ y ∈ Qᶜ, n y * ∑ x ∈ Q, BB G k Q y x = o G Q h + ((Q.card : ℚ) - 1 - un G Q h) := by
    have t1 : ∑ y ∈ Qᶜ, n y * ∑ x ∈ Q, BB G k Q y x = ∑ g ∈ Q, sh G Q h g := by
      unfold sh; rw [sum_comm]
      refine sum_congr rfl fun y hy => ?_
      have hy := mem_compl.1 hy
      rw [mul_sum]
      exact sum_congr rfl fun g _ => by rw [h1 y hy, BB_out (Or.inl hy)]
    have t2 : sh G Q h h = o G Q h := sum_congr rfl fun x _ => by
      rw [aq_s x h]; exact_mod_cast a_sq G h x
    rw [t1, ← add_sum_erase _ _ hh, t2]
    unfold un
    rw [sum_sub_distrib, sum_const, card_erase_of_mem hh]
    have : 1 ≤ Q.card := card_pos.2 ⟨h, hh⟩
    rw [nsmul_eq_mul, mul_one, Nat.cast_sub this]; push_cast; ring
  rw [sum_add_distrib, s2, sum_comm] at s1
  simp_rw [← mul_sum, c, mul_sub] at s1
  rw [sum_sub_distrib, ← sum_mul, h3, ← sum_add_sum_compl Q, s3,
    sum_congr rfl fun y hy => by rw [cQ y hy]] at s1
  linarith

/-- **Putting the rows together.** If all vertices of `Q`, except at most one, have a whole-number
row, and the exceptional vertex gets degree `k`, the result is a Moore graph. -/
theorem assemble (T : Finset V) (hT : T ⊆ Q) (n : V → V → ℚ)
    (hi : ∀ h ∈ T, ∀ y, ∃ m : ℤ, n h y = m)
    (h1 : ∀ h ∈ T, ∀ x, x ∉ Q → n h x = a G h x)
    (h2 : ∀ h ∈ T, ∀ x, x ∉ Q → ∑ y, n h y * BB G k Q y x + n h x = 1)
    (h3 : ∀ h ∈ T, ∑ y, n h y = k)
    (h4 : ∀ h ∈ T, ∀ h' ∈ T, ∑ y, n h y * n h' y + n h h' = 1 + if h = h' then (k : ℚ) - 1 else 0)
    (z : V) (hz : ∀ y ∈ Q, y ∉ T → y = z) (hzk : z ∈ Q → z ∉ T → o G Q z + ∑ h ∈ T, n h z = k) :
    ∃ H : SimpleGraph V, H.IsRegularOfDegree k ∧ (∀ x, Fin H x) ∧
      ∀ x y, x ∉ Q ∨ y ∉ Q → (H.Adj x y ↔ G.Adj x y) := by
  have h5 : ∀ h ∈ T, ∀ h' ∈ T, n h h' = n h' h := by
    intro h hh h' hh'
    have e1 := h4 h hh h' hh'
    have e2 := h4 h' hh' h hh
    rw [sum_congr rfl fun y _ => mul_comm _ _] at e2
    simp only [eq_comm (a := h') (b := h)] at e2; linarith
  let N : V → V → ℚ := fun x y => if x ∉ Q ∨ y ∉ Q then a G x y else
    if x ∈ T then n x y else if y ∈ T then n y x else 0
  have N0 : ∀ x y, x ∉ Q ∨ y ∉ Q → N x y = a G x y := fun x y h => by
    simp only [N]; rw [ite_eq_left h]
  have NT : ∀ x ∈ T, ∀ y, N x y = n x y := by
    intro x hx y
    by_cases hy : y ∈ Q
    · simp only [N]; rw [ite_eq_right (by have := hT hx; tauto), ite_eq_left hx]
    · rw [N0 x y (Or.inr hy), h1 x hx y hy]
  have Ns : ∀ x y, N x y = N y x := by
    intro x y
    by_cases h : x ∉ Q ∨ y ∉ Q
    · rw [N0 x y h, N0 y x h.symm, aq_s]
    · simp only [N]
      rw [ite_eq_right h, ite_eq_right (fun c => h (Or.comm.1 c))]
      by_cases hx : x ∈ T <;> by_cases hy : y ∈ T <;> simp only [hx, hy, ite_true, ite_false]
      exact h5 x hx y hy
  have Nr : ∀ x, ∑ y, N x y = k := by
    intro x
    by_cases hx : x ∈ Q
    · by_cases hxT : x ∈ T
      · rw [← h3 x hxT]; exact sum_congr rfl fun y _ => NT x hxT y
      · have e0 := hz x hx hxT
        subst e0
        rw [← hzk hx hxT, ← sum_add_sum_compl Q, add_comm]
        congr 1
        · exact sum_congr rfl fun y hy => N0 x y (Or.inr (mem_compl.1 hy))
        · rw [← sum_sdiff hT, sum_eq_zero, zero_add]
          · exact sum_congr rfl fun y hy => by rw [Ns x y, NT y hy]
          · intro y hy
            have hy := mem_sdiff.1 hy
            simp only [N]; rw [ite_eq_right (by tauto), ite_eq_right hxT, ite_eq_right hy.2]
    · rw [← deg_out hM hx]; exact sum_congr rfl fun y _ => N0 x y (Or.inl hx)
  let Z : V → V → ℚ := fun x y => (∑ w, N x w * N w y) + N x y - 1 - (if x = y then (k : ℚ) - 1 else 0)
  have Zs : ∀ x y, Z x y = Z y x := by
    intro x y; simp only [Z]
    rw [Ns x y, sum_congr rfl fun w _ => by rw [Ns x w, Ns w y, mul_comm]]; simp only [eq_comm]
  have Zr : ∀ x, ∑ y, Z x y = 0 := by
    intro x
    simp only [Z, sum_sub_distrib, sum_add_distrib]
    rw [sum_comm, Nr]
    simp_rw [← mul_sum, Nr, ← sum_mul, Nr]
    simp [hn]; ring
  have ZTo : ∀ x ∈ T, ∀ y, y ∉ Q → Z x y = 0 := by
    intro x hx y hy
    have hne : x ≠ y := fun c => hy (c ▸ hT hx)
    have := h2 x hx y hy
    simp only [Z]
    rw [ite_eq_right hne, NT x hx y, sum_congr rfl fun w _ => by
      rw [NT x hx w, N0 w y (Or.inr hy), ← BB_out (G := G) (k := k) (x := w) (Or.inr hy)]]
    linarith
  have Zz : ∀ x y, x ≠ z → y ≠ z → Z x y = 0 := by
    intro x y hx hy
    by_cases hxQ : x ∈ Q
    · have hxT : x ∈ T := by by_contra c; exact hx (hz x hxQ c)
      by_cases hyQ : y ∈ Q
      · have hyT : y ∈ T := by by_contra c; exact hy (hz y hyQ c)
        have := h4 x hxT y hyT
        simp only [Z]
        rw [NT x hxT y, sum_congr rfl fun w _ => by rw [NT x hxT w, Ns w y, NT y hyT w]]
        linarith
      · exact ZTo x hxT y hyQ
    · by_cases hyQ : y ∈ Q
      · have hyT : y ∈ T := by by_contra c; exact hy (hz y hyQ c)
        rw [Zs]; exact ZTo y hyT x hxQ
      · have h : ((M G k x y : ℤ) : ℚ) = 0 := by rw [hM x hxQ y hyQ]; rfl
        rw [← h]; unfold M; simp only [Z]
        rw [N0 x y (Or.inl hxQ), sum_congr rfl fun w _ => by
          rw [N0 x w (Or.inl hxQ), N0 w y (Or.inr hyQ)]]
        push_cast; split_ifs <;> simp
  have Zz1 : ∀ x, x ≠ z → Z x z = 0 := by
    intro x hx
    rw [← Zr x, sum_eq_single_of_mem z (mem_univ z)]
    intro y _ hy; exact Zz x y hx hy
  have Z0 : ∀ x y, Z x y = 0 := by
    intro x y
    by_cases hx : x = z
    · by_cases hy : y = z
      · subst hx; subst hy
        rw [← Zr y, sum_eq_single_of_mem y (mem_univ y)]
        intro w _ hw; rw [Zs]; exact Zz1 w hw
      · subst hx; rw [Zs]; exact Zz1 y hy
    · by_cases hy : y = z
      · subst hy; exact Zz1 x hx
      · exact Zz x y hx hy
  have Ni : ∀ x y, ∃ m : ℤ, N x y = m := by
    intro x y; simp only [N]; split_ifs with c1 c2 c3
    · exact ⟨_, rfl⟩
    · exact hi x c2 y
    · exact hi y c3 x
    · exact ⟨0, by simp⟩
  choose N' hN' using Ni
  obtain ⟨H, hH, hF, hA⟩ := of_matrix (k := k) N'
    (fun x y => by have := Ns x y; rw [hN', hN'] at this; exact_mod_cast this)
    (fun x => by have := Nr x; simp_rw [hN'] at this; exact_mod_cast this)
    (fun x y => by
      have := Z0 x y; simp only [Z] at this; simp_rw [hN'] at this
      have h' : (((∑ w, N' x w * N' w y) + N' x y - 1 - (if x = y then (k : ℤ) - 1 else 0) : ℤ) : ℚ) = 0 := by
        rw [← this]; push_cast; split_ifs <;> simp
      exact_mod_cast h')
  refine ⟨H, hH, hF, fun x y h => ?_⟩
  have := N0 x y h
  rw [hN'] at this
  have : N' x y = a G x y := by exact_mod_cast this
  rw [hA, this]; unfold a; split_ifs with c <;> simp [c]

end Finished

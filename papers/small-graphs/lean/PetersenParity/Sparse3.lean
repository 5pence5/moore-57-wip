import PetersenParity.Sparse2
/-! # Counting sparse patterns near the largest number of edges: the count -/
set_option linter.unusedSectionVars false
namespace PetersenParity.Near
open Finset Classical Function
variable {W V : Type*} [Fintype W] [Fintype V] {H : SimpleGraph W} {G : SimpleGraph V}

/-- `G` looks random up to `θ`, for patterns on `h` points: nearly all points are in `A`, nearly all points of `A` have about `s` neighbours in `A`,
and nearly all pairs have a common neighbour in `A`. -/
structure Typical (G : SimpleGraph V) (A : Finset V) (s K θ : ℝ) (h : ℕ) : Prop extends Size G A s K where
  nonneg : 0 ≤ θ
  le_one : θ ≤ 1
  few : s ^ 2 - A.card + h ≤ θ * s ^ 2
  small : K * h ≤ θ * s
  degrees : ∃ B : Finset V, (B.card : ℝ) ≤ θ * s ^ 2 ∧ ∀ y ∈ A, y ∉ B → |((A.filter fun x => G.Adj y x).card : ℝ) - s| ≤ θ * s
  pairs : ((univ.filter fun p : V × V => p.1 ≠ p.2 ∧ ¬ ∃ z ∈ A, G.Adj p.1 z ∧ G.Adj p.2 z).card : ℝ) ≤ θ * s ^ 4

/-- The number of placements of `S`, with the other points free. -/
noncomputable def N (H : SimpleGraph W) (G : SimpleGraph V) (A : Finset V) (S : Finset W) : ℝ := (univ.filter fun φ : W → V => Ok H G A S φ).card

theorem count_lines {A : Finset V} {s K : ℝ} (z : Size G A s K) :
    ((univ.filter fun p : V × V => p.1 ∈ A ∧ G.Adj p.1 p.2).card : ℝ) ≤ K * s ^ 3 := by
  have hs : 0 < s := by linarith [z.pos]
  have h : (univ.filter fun p : V × V => p.1 ∈ A ∧ G.Adj p.1 p.2).card = ∑ x ∈ A, deg G x := by
    rw [card_filter, Fintype.sum_prod_type, ← sum_filter_add_sum_filter_not univ (fun x => x ∈ A)]
    rw [sum_eq_zero (s := univ.filter fun x => ¬ x ∈ A) (fun x hx => sum_eq_zero fun y _ => ite_eq_right fun h => (mem_filter.1 hx).2 h.1), add_zero]
    refine sum_congr (by ext; simp) fun x hx => ?_
    unfold deg; rw [card_filter]
    exact sum_congr rfl fun y _ => by simp [hx]
  rw [h, Nat.cast_sum]
  refine (sum_le_sum z.deg).trans ?_
  rw [sum_const, nsmul_eq_mul]
  have : (A.card : ℝ) ≤ s ^ 2 := by rw [← z.card]; exact_mod_cast card_le_univ _
  calc _ ≤ s ^ 2 * (K * s) := mul_le_mul_of_nonneg_right this (mul_nonneg (by linarith [z.one]) hs.le)
    _ = _ := by ring

section
variable {A : Finset V} {s K θ : ℝ} (t : Typical G A s K θ (Fintype.card W)) (g : Girth5 H) (hT : Three H)
include t g hT

omit t in
theorem bound_two' (z : Size G A s K) {a b : W} (ab : a ≠ b) (hab : ¬ H.Adj a b) (R : V → V → Prop) (S : Finset W) (ha : a ∈ S) (hb : b ∈ S)
    {I : DecidablePred fun φ : W → V => R (φ a) (φ b) ∧ Ok H G A S φ} {J : DecidablePred fun p : V × V => R p.1 p.2} {c : ℝ} (hc : ((univ.filter fun p : V × V => R p.1 p.2).card : ℝ) / s ^ 4 ≤ c) :
    ((univ.filter fun φ : W → V => R (φ a) (φ b) ∧ Ok H G A S φ).card : ℝ) ≤ (K / s) ^ e H S * (Fintype.card (W → V) * c) := by
  have hs : 0 < s := by linarith [z.pos]
  have hK : 0 < K := by linarith [z.one]
  refine le_trans (le_of_eq (by congr!)) ((bound_two z g hT ab hab R S ha hb).trans ?_)
  have : ((@filter (V × V) (fun p => R p.1 p.2) (fun _ => propDecidable _) univ).card : ℝ) / s ^ 4 ≤ c := le_trans (le_of_eq (by congr!)) hc
  gcongr

/-- One more point. -/
theorem step {S : Finset W} {v : W} (hv : v ∉ S) (hd : d H S v ≤ 2) {M : ℝ} (hM : K ^ (e H S + 1) ≤ M) :
    |N H G A (insert v S) - N H G A S / s ^ d H S v| ≤ 4 * M * θ * (Fintype.card (W → V) / s ^ e H (insert v S)) := by
  have z := t.toSize
  have hs : 0 < s := by linarith [z.pos]
  have hK : 0 < K := by linarith [z.one]
  have th := t.nonneg
  set T : ℝ := ((Fintype.card (W → V) : ℕ) : ℝ) with hTT
  have T0 : 0 ≤ T := Nat.cast_nonneg _
  have cS : (S.card : ℝ) ≤ Fintype.card W := by exact_mod_cast card_le_univ S
  have small' : (Fintype.card W : ℝ) ≤ θ * s := by nlinarith [t.small, z.one, (Nat.cast_nonneg _ : (0 : ℝ) ≤ Fintype.card W)]
  have hM0 : K ^ e H S ≤ M := (pow_le_pow_right₀ z.one (Nat.le_succ _)).trans hM
  have hMK : K * K ^ e H S ≤ M := by rw [← pow_succ']; exact hM
  have M0 : 0 < M := lt_of_lt_of_le (by positivity) hM0
  -- the sum over placements of `S`
  have mv : s ^ 2 * N H G A (insert v S) = ∑ φ ∈ univ.filter (fun φ : W → V => Ok H G A S φ), ((places H G A S v φ).card : ℝ) := by
    have := move v fun φ : W → V => Ok H G A (insert v S) φ
    rw [← z.card, N, ← Nat.cast_mul]
    refine (congrArg Nat.cast this).trans ?_
    rw [sum_filter, Nat.cast_sum]
    refine sum_congr rfl fun φ _ => ?_
    simp only [ok_update hv]
    split_ifs with c
    · simp [c]
    · simp [c]
  have main : ∀ c : ℝ, (∑ φ ∈ univ.filter (fun φ : W → V => Ok H G A S φ), |((places H G A S v φ).card : ℝ) - s ^ 2 / s ^ d H S v|) ≤
      4 * M * θ * (T / s ^ e H S) * (s ^ 2 / s ^ d H S v) →
      |N H G A (insert v S) - N H G A S / s ^ d H S v| ≤ 4 * M * θ * (T / s ^ e H (insert v S)) := by
    intro _ h
    have h1 := (abs_sum_le_sum_abs _ _).trans h
    rw [sum_sub_distrib, ← mv, sum_const, nsmul_eq_mul] at h1
    have e1 : s ^ 2 * N H G A (insert v S) - ((univ.filter fun φ : W → V => Ok H G A S φ).card : ℝ) * (s ^ 2 / s ^ d H S v) =
      s ^ 2 * (N H G A (insert v S) - N H G A S / s ^ d H S v) := by unfold N; ring
    rw [e1, abs_mul, abs_of_pos (by positivity : 0 < s ^ 2)] at h1
    refine le_of_mul_le_mul_left (h1.trans (le_of_eq ?_)) (by positivity : 0 < s ^ 2)
    rw [e_insert hv, pow_add]; field_simp
  apply main 0
  have NS : N H G A S ≤ K ^ e H S * (T / s ^ e H S) := by
    have := bound_none z g hT S
    rw [div_pow] at this
    refine this.trans (le_of_eq (by ring))
  have Q0 : 0 ≤ T / s ^ e H S := by positivity
  have m : ∀ w, w ∈ S.filter (fun w => H.Adj v w) ↔ w ∈ S ∧ H.Adj v w := by simp
  have pl : ∀ φ, places H G A S v φ = (A.filter fun x => ∀ w ∈ S, H.Adj v w → G.Adj x (φ w)) \ S.image φ := by
    intro φ; ext x
    simp only [places, mem_filter, mem_univ, true_and, mem_sdiff, mem_image, not_exists, not_and]
    exact ⟨fun h => ⟨⟨h.1, h.2.1⟩, fun w hw e => h.2.2 w hw e.symm⟩, fun h => ⟨h.1.1, h.1.2, fun w hw e => h.2 w hw e.symm⟩⟩
  have low : ∀ φ : W → V, ((A.filter fun x => ∀ w ∈ S, H.Adj v w → G.Adj x (φ w)).card : ℝ) - Fintype.card W ≤ (places H G A S v φ).card := by
    intro φ
    have h1 := le_card_sdiff (S.image φ) (A.filter fun x => ∀ w ∈ S, H.Adj v w → G.Adj x (φ w))
    rw [← pl] at h1
    have h2 : (S.image φ).card ≤ S.card := card_image_le
    have h3 : (A.filter fun x => ∀ w ∈ S, H.Adj v w → G.Adj x (φ w)).card ≤ (places H G A S v φ).card + S.card := by omega
    have h4 : ((A.filter fun x => ∀ w ∈ S, H.Adj v w → G.Adj x (φ w)).card : ℝ) ≤ (places H G A S v φ).card + S.card := by exact_mod_cast h3
    linarith
  have up : ∀ φ : W → V, ((places H G A S v φ).card : ℝ) ≤ (A.filter fun x => ∀ w ∈ S, H.Adj v w → G.Adj x (φ w)).card := by
    intro φ; rw [pl]; exact_mod_cast card_le_card sdiff_subset
  obtain h | h | h : d H S v = 0 ∨ d H S v = 1 ∨ d H S v = 2 := by omega
  · -- no neighbour
    rw [h, pow_zero, div_one]
    have pt : ∀ φ ∈ univ.filter (fun φ : W → V => Ok H G A S φ), |((places H G A S v φ).card : ℝ) - s ^ 2| ≤ θ * s ^ 2 := by
      intro φ _
      have e1 : (A.filter fun x => ∀ w ∈ S, H.Adj v w → G.Adj x (φ w)) = A := filter_true_of_mem fun x _ w hw a =>
        absurd ((m w).2 ⟨hw, a⟩) (by rw [card_eq_zero.1 h]; simp)
      have l := low φ
      rw [e1] at l
      have u : ((places H G A S v φ).card : ℝ) ≤ s ^ 2 := by rw [← z.card]; exact_mod_cast card_le_univ _
      rw [abs_sub_comm, abs_of_nonneg (by linarith)]
      linarith [t.few]
    refine (sum_le_sum pt).trans ?_
    rw [sum_const, nsmul_eq_mul]
    change N H G A S * _ ≤ _
    have : N H G A S ≤ 4 * M * (T / s ^ e H S) := NS.trans (by nlinarith)
    have := mul_le_mul_of_nonneg_right this (by positivity : 0 ≤ θ * s ^ 2)
    linarith
  · -- one neighbour
    obtain ⟨w, hw⟩ := card_eq_one.1 h
    obtain ⟨wS, vw⟩ := (m w).1 (hw ▸ mem_singleton_self w)
    obtain ⟨B, cB, hB⟩ := t.degrees
    have pt : ∀ φ ∈ univ.filter (fun φ : W → V => Ok H G A S φ), |((places H G A S v φ).card : ℝ) - s ^ 2 / s ^ d H S v| ≤
        2 * θ * s + 2 * K * s * if φ w ∈ B then 1 else 0 := by
      intro φ hφ
      rw [mem_filter] at hφ
      have wA := hφ.2.1 w wS
      have e1 : (A.filter fun x => ∀ w ∈ S, H.Adj v w → G.Adj x (φ w)) = A.filter fun x => G.Adj (φ w) x := by
        refine filter_congr fun x _ => ⟨fun h => (h w wS vw).symm, fun h w' hw' a => ?_⟩
        have := (m w').2 ⟨hw', a⟩
        rw [hw, mem_singleton] at this
        rw [this]; exact h.symm
      have l := low φ
      have u := up φ
      rw [e1] at l u
      have e2 : s ^ 2 / s ^ d H S v = s := by rw [h]; field_simp
      rw [e2]
      split_ifs with c
      · have q : ((A.filter fun x => G.Adj (φ w) x).card : ℝ) ≤ K * s := by
          refine le_trans ?_ (z.deg _ wA)
          exact_mod_cast card_le_card fun x hx => by simp only [mem_filter, mem_univ, true_and] at hx ⊢; exact hx.2
        have q0 : (0 : ℝ) ≤ (places H G A S v φ).card := Nat.cast_nonneg _
        have : s ≤ K * s := by nlinarith [z.one]
        have : 0 ≤ θ * s := by positivity
        rw [abs_le]; constructor <;> linarith
      · have q := abs_le.1 (hB _ wA c)
        rw [abs_le]; constructor <;> linarith [q.1, q.2]
    refine (sum_le_sum pt).trans ?_
    rw [sum_add_distrib, sum_const, nsmul_eq_mul, ← mul_sum, ← sum_filter, filter_filter, sum_const, nsmul_eq_mul, mul_one]
    change N H G A S * _ + _ ≤ _
    have b1 := bound_one z g hT w B S wS
    have b2 : ((univ.filter fun φ : W → V => Ok H G A S φ ∧ φ w ∈ B).card : ℝ) ≤ θ * (K ^ e H S * (T / s ^ e H S)) := by
      have e3 : (univ.filter fun φ : W → V => Ok H G A S φ ∧ φ w ∈ B) = univ.filter fun φ : W → V => φ w ∈ B ∧ Ok H G A S φ := by
        ext φ; simp [and_comm]
      rw [e3]
      refine (le_trans (le_of_eq (by congr!)) b1).trans ?_
      have : (B.card : ℝ) / s ^ 2 ≤ θ := by rw [div_le_iff₀ (by positivity)]; exact cB
      calc _ ≤ (K / s) ^ e H S * (T * θ) := by gcongr
        _ = _ := by rw [div_pow]; ring
    have e2 : s ^ 2 / s ^ d H S v = s := by rw [h]; field_simp
    rw [e2]
    have a1 : N H G A S * (2 * θ * s) ≤ 2 * M * θ * (T / s ^ e H S) * s := by
      have : N H G A S ≤ M * (T / s ^ e H S) := NS.trans (by gcongr)
      have := mul_le_mul_of_nonneg_right this (by positivity : 0 ≤ 2 * θ * s)
      linarith
    have a2 : 2 * K * s * ((univ.filter fun φ : W → V => Ok H G A S φ ∧ φ w ∈ B).card : ℝ) ≤ 2 * M * θ * (T / s ^ e H S) * s := by
      have h1 := mul_le_mul_of_nonneg_left b2 (by positivity : 0 ≤ 2 * K * s)
      have h2 := mul_le_mul_of_nonneg_right hMK (by positivity : 0 ≤ 2 * θ * s * (T / s ^ e H S))
      linarith
    linarith
  · -- two neighbours
    obtain ⟨w, w', ne, hw⟩ := card_eq_two.1 h
    obtain ⟨wS, vw⟩ := (m w).1 (by rw [hw]; simp)
    obtain ⟨wS', vw'⟩ := (m w').1 (by rw [hw]; simp)
    have nadj : ¬ H.Adj w w' := fun a => g.tri vw a vw'.symm
    let R0 : V → V → Prop := fun x y => x ≠ y ∧ ¬ ∃ z ∈ A, G.Adj x z ∧ G.Adj y z
    let R1 : V → V → Prop := fun x y => x ∈ A ∧ G.Adj x y
    have e2 : s ^ 2 / s ^ d H S v = 1 := by rw [h]; field_simp
    have pt : ∀ φ ∈ univ.filter (fun φ : W → V => Ok H G A S φ), |((places H G A S v φ).card : ℝ) - s ^ 2 / s ^ d H S v| ≤
        (if R0 (φ w) (φ w') then 1 else 0) + ∑ u ∈ S, ((if (u ≠ w ∧ ¬ H.Adj u w) ∧ R1 (φ u) (φ w) then 1 else 0) +
          if (u ≠ w' ∧ ¬ H.Adj u w') ∧ R1 (φ u) (φ w') then (1 : ℝ) else 0) := by
      intro φ hφ
      rw [mem_filter] at hφ
      rw [e2]
      have nφ : φ w ≠ φ w' := fun e => ne (hφ.2.2.2 _ wS _ wS' e)
      have le1 : (places H G A S v φ).card ≤ 1 := card_le_one.2 fun x hx y hy => by
        simp only [places, mem_filter, mem_univ, true_and] at hx hy
        exact z.four (φ w) (φ w') x y nφ (hx.2.1 w wS vw).symm (hx.2.1 w' wS' vw').symm
          (hy.2.1 w wS vw).symm (hy.2.1 w' wS' vw').symm
      have pos : ∀ u ∈ S, (0 : ℝ) ≤ ((if (u ≠ w ∧ ¬ H.Adj u w) ∧ R1 (φ u) (φ w) then 1 else 0) +
          if (u ≠ w' ∧ ¬ H.Adj u w') ∧ R1 (φ u) (φ w') then (1 : ℝ) else 0) := fun u _ => by positivity
      have pos' := sum_nonneg pos
      have pos0 : (0 : ℝ) ≤ if R0 (φ w) (φ w') then 1 else 0 := by positivity
      by_cases c : (places H G A S v φ).card = 1
      · rw [c]; simp only [Nat.cast_one, sub_self, abs_zero]; linarith
      · have c0 : (places H G A S v φ).card = 0 := by omega
        rw [c0]; simp only [Nat.cast_zero, zero_sub, abs_neg, abs_one]
        by_cases r : R0 (φ w) (φ w')
        · rw [ite_eq_left r]; linarith
        · have : ∃ y ∈ A, G.Adj (φ w) y ∧ G.Adj (φ w') y := by by_contra h; exact r ⟨nφ, h⟩
          obtain ⟨y, yA, y1, y2⟩ := this
          have : ∃ u ∈ S, y = φ u := by
            by_contra no
            push Not at no
            have : y ∈ places H G A S v φ := by
              simp only [places, mem_filter, mem_univ, true_and]
              refine ⟨yA, fun x hx a => ?_, no⟩
              have := (m x).2 ⟨hx, a⟩
              rw [hw, mem_insert, mem_singleton] at this
              rcases this with rfl | rfl; exacts [y1.symm, y2.symm]
            rw [card_eq_zero.1 c0] at this
            simp at this
          obtain ⟨u, uS, rfl⟩ := this
          have n1 : u ≠ w := fun e => G.irrefl (e ▸ y1)
          have n2 : u ≠ w' := fun e => G.irrefl (e ▸ y2)
          have : ¬ H.Adj u w ∨ ¬ H.Adj u w' := by
            by_contra no
            push Not at no
            exact hv (g.uniq ne vw vw' no.1 no.2 ▸ uS)
          refine le_trans ?_ (le_trans (single_le_sum pos uS) (by linarith))
          rcases this with a | a
          · rw [ite_eq_left ⟨⟨n1, a⟩, yA, y1.symm⟩]; have : (0 : ℝ) ≤ if (u ≠ w' ∧ ¬ H.Adj u w') ∧ R1 (φ u) (φ w') then (1 : ℝ) else 0 := by positivity
            linarith
          · rw [ite_eq_left (show (u ≠ w' ∧ ¬ H.Adj u w') ∧ R1 (φ u) (φ w') from ⟨⟨n2, a⟩, yA, y2.symm⟩)]
            have : (0 : ℝ) ≤ if (u ≠ w ∧ ¬ H.Adj u w) ∧ R1 (φ u) (φ w) then (1 : ℝ) else 0 := by positivity
            linarith
    refine (sum_le_sum pt).trans ?_
    rw [e2, sum_add_distrib, sum_comm]
    set X := M * θ * (T / s ^ e H S)
    have X0 : 0 ≤ X := by positivity
    have conv : ∀ (R : V → V → Prop) (a b : W), (∑ φ ∈ univ.filter (fun φ : W → V => Ok H G A S φ), if R (φ a) (φ b) then (1 : ℝ) else 0) =
        (univ.filter fun φ : W → V => R (φ a) (φ b) ∧ Ok H G A S φ).card := by
      intro R a b
      rw [← sum_filter, filter_filter, sum_const, nsmul_eq_mul, mul_one]
      congr 2; ext φ; simp [and_comm]
    have b0 : (∑ φ ∈ univ.filter (fun φ : W → V => Ok H G A S φ), if R0 (φ w) (φ w') then (1 : ℝ) else 0) ≤ X := by
      refine (le_of_eq (b := ((univ.filter fun φ : W → V => R0 (φ w) (φ w') ∧ Ok H G A S φ).card : ℝ)) (by convert conv R0 w w')).trans ?_
      have : ((univ.filter fun p : V × V => R0 p.1 p.2).card : ℝ) / s ^ 4 ≤ θ := by
        rw [div_le_iff₀ (by positivity)]; exact le_trans (le_of_eq (by congr!)) t.pairs
      refine (bound_two' g hT z ne nadj R0 S wS wS' this).trans ?_
      calc _
        _ = K ^ e H S * (θ * (T / s ^ e H S)) := by rw [div_pow]; ring
        _ ≤ M * (θ * (T / s ^ e H S)) := by gcongr
        _ = X := by ring
    have b1 : ∀ x ∈ S, ∀ u ∈ S, (∑ φ ∈ univ.filter (fun φ : W → V => Ok H G A S φ), if (u ≠ x ∧ ¬ H.Adj u x) ∧ R1 (φ u) (φ x) then (1 : ℝ) else 0) ≤
        M * (K / s) * (T / s ^ e H S) := by
      intro x hx u hu
      by_cases c : u ≠ x ∧ ¬ H.Adj u x
      · simp only [c, not_false_eq_true, and_self, true_and, ne_eq]
        refine (le_of_eq (b := ((univ.filter fun φ : W → V => R1 (φ u) (φ x) ∧ Ok H G A S φ).card : ℝ)) (by convert conv R1 u x)).trans ?_
        have : ((univ.filter fun p : V × V => R1 p.1 p.2).card : ℝ) / s ^ 4 ≤ K / s := by
          rw [div_le_iff₀ (by positivity)]
          refine (le_trans (le_of_eq (by congr!)) (count_lines z)).trans (le_of_eq ?_)
          field_simp
        refine (bound_two' g hT z c.1 c.2 R1 S hu hx this).trans ?_
        calc _
          _ = K ^ e H S * ((K / s) * (T / s ^ e H S)) := by rw [div_pow]; ring
          _ ≤ M * ((K / s) * (T / s ^ e H S)) := by gcongr
          _ = _ := by ring
      · rw [sum_eq_zero fun φ _ => ite_eq_right fun h => c h.1]; positivity
    have b2 : (∑ u ∈ S, ∑ φ ∈ univ.filter (fun φ : W → V => Ok H G A S φ), ((if (u ≠ w ∧ ¬ H.Adj u w) ∧ R1 (φ u) (φ w) then 1 else 0) +
          if (u ≠ w' ∧ ¬ H.Adj u w') ∧ R1 (φ u) (φ w') then (1 : ℝ) else 0)) ≤ 2 * X := by
      refine (sum_le_sum fun u hu => (sum_add_distrib.le.trans (add_le_add (b1 w wS u hu) (b1 w' wS' u hu)))).trans ?_
      rw [sum_const, nsmul_eq_mul]
      have k1 : (S.card : ℝ) * (K / s) ≤ θ := by
        rw [mul_div_assoc', div_le_iff₀ hs]
        have := mul_le_mul_of_nonneg_right cS hK.le
        linarith [t.small]
      have := mul_le_mul_of_nonneg_right k1 (by positivity : 0 ≤ 2 * M * (T / s ^ e H S))
      calc _ = (S.card : ℝ) * (K / s) * (2 * M * (T / s ^ e H S)) := by ring
        _ ≤ _ := this
        _ = _ := by ring
    have : 4 * M * θ * (T / s ^ e H S) * 1 = 4 * X := by ring
    rw [this]; linarith

theorem count (S : Finset W) :
    |N H G A S - Fintype.card (W → V) / s ^ e H S| ≤ S.card * (4 * K ^ (Fintype.card W + 4) * θ * (Fintype.card (W → V) / s ^ e H S)) := by
  have hs : 0 < s := by linarith [t.pos]
  induction S using Finset.strongInduction with
  | H S ih =>
    by_cases h : S = ∅
    · subst h
      have : (univ.filter fun φ : W → V => Ok H G A ∅ φ) = univ := filter_true_of_mem fun φ _ => by simp [Ok]
      simp [N, this, e]
    · obtain ⟨v, vS, hd⟩ := peel_none g hT (Finset.nonempty_of_ne_empty h)
      have q : insert v (S.erase v) = S := insert_erase vS
      have nv : v ∉ S.erase v := by simp
      have d1 : d H (S.erase v) v ≤ 2 := (card_le_card (filter_subset_filter _ (erase_subset _ _))).trans hd
      have i := ih (S.erase v) (erase_ssubset vS)
      have hM : K ^ (e H (S.erase v) + 1) ≤ K ^ (Fintype.card W + 4) := pow_le_pow_right₀ t.one (by
        have := hT (S.erase v); have := card_le_univ (S.erase v); omega)
      have st := step t g hT nv d1 hM
      have e1 := e_insert (H := H) nv
      have c1 : (S.card : ℝ) = (S.erase v).card + 1 := by exact_mod_cast (card_erase_add_one vS).symm
      rw [q] at st e1
      rw [e1, pow_add] at st ⊢
      rw [c1]
      set p := s ^ d H (S.erase v) v
      have p0 : 0 < p := by positivity
      have i' := mul_le_mul_of_nonneg_right i (inv_nonneg.2 p0.le)
      rw [← abs_of_nonneg (inv_nonneg.2 p0.le), ← abs_mul, abs_of_nonneg (inv_nonneg.2 p0.le)] at i'
      have tri := abs_add_le (N H G A S - N H G A (S.erase v) / p) ((N H G A (S.erase v) - Fintype.card (W → V) / s ^ e H (S.erase v)) * p⁻¹)
      have e2 : (N H G A S - N H G A (S.erase v) / p) + ((N H G A (S.erase v) - Fintype.card (W → V) / s ^ e H (S.erase v)) * p⁻¹) =
        N H G A S - Fintype.card (W → V) / (s ^ e H (S.erase v) * p) := by field_simp; ring
      rw [e2] at tri
      refine tri.trans ((add_le_add st i').trans (le_of_eq ?_))
      field_simp; ring

/-- The number of induced copies with all points in `A`. -/
noncomputable def Ind (H : SimpleGraph W) (G : SimpleGraph V) (A : Finset V) : ℝ :=
  (univ.filter fun φ : W → V => (∀ w, φ w ∈ A) ∧ Injective φ ∧ ∀ u w, G.Adj (φ u) (φ w) ↔ H.Adj u w).card

theorem count_induced :
    |Ind H G A - Fintype.card (W → V) / s ^ e H univ| ≤ 5 * Fintype.card W * K ^ (Fintype.card W + 4) * θ * (Fintype.card (W → V) / s ^ e H univ) := by
  have z := t.toSize
  have hs : 0 < s := by linarith [t.pos]
  have hK : 0 < K := by linarith [t.one]
  have th := t.nonneg
  have c := count t g hT univ
  rw [card_univ] at c
  set Y : ℝ := Fintype.card (W → V) / s ^ e H univ
  have Y0 : 0 ≤ Y := by positivity
  set M := K ^ (Fintype.card W + 4)
  have M0 : 0 < M := by positivity
  let R1 : V → V → Prop := fun x y => x ∈ A ∧ G.Adj x y
  let F : W × W → Finset (W → V) := fun p => if p.1 ≠ p.2 ∧ ¬ H.Adj p.1 p.2 then univ.filter fun φ : W → V => R1 (φ p.1) (φ p.2) ∧ Ok H G A univ φ else ∅
  have sub : (univ.filter fun φ : W → V => Ok H G A univ φ) ⊆
      (univ.filter fun φ : W → V => (∀ w, φ w ∈ A) ∧ Injective φ ∧ ∀ u w, G.Adj (φ u) (φ w) ↔ H.Adj u w) ∪ univ.biUnion F := by
    intro φ hφ
    have ok := (mem_filter.1 hφ).2
    by_cases h : ∀ u w, G.Adj (φ u) (φ w) → H.Adj u w
    · exact mem_union_left _ (mem_filter.2 ⟨mem_univ _, fun w => ok.1 w (mem_univ _), fun u w e => ok.2.2 u (mem_univ _) w (mem_univ _) e,
        fun u w => ⟨h u w, ok.2.1 u (mem_univ _) w (mem_univ _)⟩⟩)
    · push Not at h
      obtain ⟨u, w, a, b⟩ := h
      refine mem_union_right _ (mem_biUnion.2 ⟨(u, w), mem_univ _, ?_⟩)
      simp only [F]
      rw [ite_eq_left ⟨fun e => G.irrefl (e ▸ a), b⟩]
      exact mem_filter.2 ⟨mem_univ _, ⟨ok.1 u (mem_univ _), a⟩, ok⟩
  have sup : (univ.filter fun φ : W → V => (∀ w, φ w ∈ A) ∧ Injective φ ∧ ∀ u w, G.Adj (φ u) (φ w) ↔ H.Adj u w) ⊆
      univ.filter fun φ : W → V => Ok H G A univ φ := by
    intro φ hφ
    have h := (mem_filter.1 hφ).2
    exact mem_filter.2 ⟨mem_univ _, fun w _ => h.1 w, fun u _ w _ a => (h.2.2 u w).2 a, fun u _ w _ e => h.2.1 e⟩
  have hF : ∀ p, ((F p).card : ℝ) ≤ M * (K / s) * Y := by
    intro p
    simp only [F]
    split_ifs with c
    · have : ((univ.filter fun p : V × V => R1 p.1 p.2).card : ℝ) / s ^ 4 ≤ K / s := by
        rw [div_le_iff₀ (by positivity)]
        refine (le_trans (le_of_eq (by congr!)) (count_lines z)).trans (le_of_eq ?_)
        field_simp
      have hM : K ^ e H univ ≤ M := pow_le_pow_right₀ t.one (by have := hT univ; rw [card_univ] at this; omega)
      refine (bound_two' g hT z c.1 c.2 R1 univ (mem_univ _) (mem_univ _) this).trans ?_
      calc _
        _ = K ^ e H univ * ((K / s) * Y) := by rw [div_pow]; ring
        _ ≤ M * ((K / s) * Y) := by gcongr
        _ = _ := by ring
    · simp; positivity
  have u1 : N H G A univ ≤ Ind H G A + ∑ p : W × W, ((F p).card : ℝ) := by
    have := (card_le_card sub).trans ((card_union_le _ _).trans (Nat.add_le_add_left card_biUnion_le _))
    unfold N Ind; exact_mod_cast this
  have u2 : Ind H G A ≤ N H G A univ := by unfold N Ind; exact_mod_cast card_le_card sup
  have u3 : ∑ p : W × W, ((F p).card : ℝ) ≤ Fintype.card W * M * θ * Y := by
    refine (sum_le_sum fun p _ => hF p).trans ?_
    rw [sum_const, card_univ, Fintype.card_prod, nsmul_eq_mul, Nat.cast_mul]
    have k1 : (Fintype.card W : ℝ) * (K / s) ≤ θ := by
      rw [mul_div_assoc', div_le_iff₀ hs]; linarith [t.small]
    have := mul_le_mul_of_nonneg_left k1 (by positivity : 0 ≤ Fintype.card W * M * Y)
    linarith
  have c' := abs_le.1 c
  have : 0 ≤ Fintype.card W * M * θ * Y := by positivity
  rw [abs_le]; constructor <;> linarith [c'.1, c'.2]
end
end PetersenParity.Near

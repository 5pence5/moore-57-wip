import PetersenParity.Sparse1
/-! # Counting sparse patterns near the largest number of edges: the bound with fixed points -/
set_option linter.unusedSectionVars false
namespace PetersenParity.Near
open Finset Classical Function
variable {W V : Type*} [Fintype W] [Fintype V] {H : SimpleGraph W} {G : SimpleGraph V}

/-- No two points have two common neighbours. -/
def NoFour (G : SimpleGraph V) : Prop := ∀ x y a b, x ≠ y → G.Adj x a → G.Adj y a → G.Adj x b → G.Adj y b → a = b

/-- The degree of `x`. -/
noncomputable def deg (G : SimpleGraph V) (x : V) : ℕ := (univ.filter fun y => G.Adj x y).card

/-- `φ` places the points of `S` in `A`, at different places, with every line of `H` going to a line of `G`. -/
def Ok (H : SimpleGraph W) (G : SimpleGraph V) (A : Finset V) (S : Finset W) (φ : W → V) : Prop :=
  (∀ w ∈ S, φ w ∈ A) ∧ (∀ u ∈ S, ∀ w ∈ S, H.Adj u w → G.Adj (φ u) (φ w)) ∧ ∀ u ∈ S, ∀ w ∈ S, φ u = φ w → u = w

/-- The places where `v` can go, once the points of `S` are placed. -/
noncomputable def places (H : SimpleGraph W) (G : SimpleGraph V) (A : Finset V) (S : Finset W) (v : W) (φ : W → V) : Finset V :=
  univ.filter fun x => x ∈ A ∧ (∀ w ∈ S, H.Adj v w → G.Adj x (φ w)) ∧ ∀ w ∈ S, x ≠ φ w

theorem ok_update {A : Finset V} {S : Finset W} {v : W} (hv : v ∉ S) (φ : W → V) (x : V) :
    Ok H G A (insert v S) (update φ v x) ↔ Ok H G A S φ ∧ x ∈ places H G A S v φ := by
  have nev : ∀ w ∈ S, w ≠ v := fun w hw h => hv (h ▸ hw)
  have ne : ∀ w ∈ S, update φ v x w = φ w := fun w hw => update_of_ne (nev w hw) _ _
  simp only [Ok, places, mem_filter, mem_univ, true_and, forall_mem_insert, update_self]
  constructor
  · rintro ⟨⟨h1, h2⟩, ⟨⟨_, h3⟩, h4⟩, ⟨_, h5⟩, h6⟩
    refine ⟨⟨fun w hw => ne w hw ▸ h2 w hw, fun u hu w hw h => ?_, fun u hu w hw h => ?_⟩, h1, fun w hw h => ne w hw ▸ h3 w hw h, fun w hw h => ?_⟩
    · have := (h4 u hu).2 w hw h; rwa [ne u hu, ne w hw] at this
    · exact (h6 u hu).2 w hw (by rw [ne u hu, ne w hw, h])
    · exact nev w hw (h5 w hw (by rw [ne w hw, h])).symm
  · rintro ⟨⟨h1, h2, h3⟩, h4, h5, h6⟩
    refine ⟨⟨h4, fun w hw => by rw [ne w hw]; exact h1 w hw⟩, ⟨⟨fun h => (H.irrefl h).elim, fun w hw h => by rw [ne w hw]; exact h5 w hw h⟩,
      fun u hu => ⟨fun h => by rw [ne u hu]; exact (h5 u hu h.symm).symm, fun w hw h => by rw [ne u hu, ne w hw]; exact h2 u hu w hw h⟩⟩,
      ⟨fun _ => trivial, fun w hw h => (h6 w hw (by rw [ne w hw] at h; exact h)).elim⟩,
      fun u hu => ⟨fun h => (h6 u hu (by rw [ne u hu] at h; exact h.symm)).elim, fun w hw h => h3 u hu w hw (by rwa [ne u hu, ne w hw] at h)⟩⟩

/-- Counting maps by moving one value. -/
theorem move (v : W) (Q : (W → V) → Prop) [DecidablePred Q] [∀ φ, DecidablePred fun x => Q (update φ v x)] :
    Fintype.card V * (univ.filter Q).card = ∑ φ : W → V, (univ.filter fun x => Q (update φ v x)).card := by
  have h : ∑ p : (W → V) × V, (if Q (update p.1 v p.2) then 1 else 0) = ∑ p : (W → V) × V, if Q p.1 then 1 else 0 := by
    refine Fintype.sum_bijective (fun p : (W → V) × V => (update p.1 v p.2, p.1 v)) ?_ _ _ fun p => by by_cases h : Q (update p.1 v p.2) <;> simp [h]
    refine Involutive.bijective fun p => ?_
    simp
  rw [Fintype.sum_prod_type, Fintype.sum_prod_type] at h
  simp only [card_filter]
  calc _ = ∑ φ : W → V, ∑ _x : V, (if Q φ then 1 else 0) := by rw [mul_sum]; simp
    _ = _ := h.symm
    _ = _ := sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => if_congr Iff.rfl rfl rfl

/-- How the graph `G` is measured: `s` is the square root of the number of points, and the points of `A` have degree at most `K s`. -/
structure Size (G : SimpleGraph V) (A : Finset V) (s K : ℝ) : Prop where
  four : NoFour G
  pos : 1 ≤ s
  card : (Fintype.card V : ℝ) = s ^ 2
  one : 1 ≤ K
  deg : ∀ x ∈ A, (deg G x : ℝ) ≤ K * s

theorem places_le {A : Finset V} {s K : ℝ} (z : Size G A s K) {S : Finset W} {v : W} (hd : d H S v ≤ 2)
    {φ : W → V} (ok : Ok H G A S φ) : ((places H G A S v φ).card : ℝ) ≤ s ^ 2 * (K / s) ^ d H S v := by
  have hs : 0 < s := by linarith [z.pos]
  have m : ∀ w, w ∈ S.filter (fun w => H.Adj v w) ↔ w ∈ S ∧ H.Adj v w := by simp
  obtain h | h | h : d H S v = 0 ∨ d H S v = 1 ∨ d H S v = 2 := by omega
  · rw [h, pow_zero, mul_one, ← z.card]; exact_mod_cast card_le_univ _
  · obtain ⟨w, hw⟩ := card_eq_one.1 h
    obtain ⟨wS, vw⟩ := (m w).1 (hw ▸ mem_singleton_self w)
    have : places H G A S v φ ⊆ univ.filter fun y => G.Adj (φ w) y := fun x hx => by
      simp only [places, mem_filter, mem_univ, true_and] at hx ⊢; exact (hx.2.1 w wS vw).symm
    have h1 : ((places H G A S v φ).card : ℝ) ≤ deg G (φ w) := by exact_mod_cast card_le_card this
    rw [h, pow_one]
    refine (h1.trans (z.deg _ (ok.1 w wS))).trans (le_of_eq ?_)
    field_simp
  · obtain ⟨w, w', ne, hw⟩ := card_eq_two.1 h
    obtain ⟨wS, vw⟩ := (m w).1 (by rw [hw]; simp)
    obtain ⟨wS', vw'⟩ := (m w').1 (by rw [hw]; simp)
    have h1 : (places H G A S v φ).card ≤ 1 := card_le_one.2 fun x hx y hy => by
      simp only [places, mem_filter, mem_univ, true_and] at hx hy
      exact z.four (φ w) (φ w') x y (fun e => ne (ok.2.2 _ wS _ wS' e)) (hx.2.1 w wS vw).symm (hx.2.1 w' wS' vw').symm
        (hy.2.1 w wS vw).symm (hy.2.1 w' wS' vw').symm
    have h2 : ((places H G A S v φ).card : ℝ) ≤ 1 := by exact_mod_cast h1
    rw [h]
    refine h2.trans ?_
    have : s ^ 2 * (K / s) ^ 2 = K ^ 2 := by field_simp
    rw [this]; exact one_le_pow₀ z.one

/-- The bound with the values on `S₀` restricted by `P`. -/
theorem rooted {A : Finset V} {s K : ℝ} (z : Size G A s K) (S₀ : Finset W) (h₀ : e H S₀ = 0)
    (peel : ∀ S, S₀ ⊆ S → S ≠ S₀ → ∃ v ∈ S \ S₀, d H S v ≤ 2)
    (P : (W → V) → Prop) (hP : ∀ φ v x, v ∉ S₀ → (P (update φ v x) ↔ P φ)) (S : Finset W) (hS : S₀ ⊆ S) :
    ((univ.filter fun φ => P φ ∧ Ok H G A S φ).card : ℝ) ≤ (K / s) ^ e H S * (univ.filter P).card := by
  have hs : 0 < s := by linarith [z.pos]
  induction S using Finset.strongInduction with
  | H S ih =>
    by_cases h : S = S₀
    · subst h
      rw [h₀, pow_zero, one_mul]
      exact_mod_cast card_le_card fun φ hφ => by simp only [mem_filter, mem_univ, true_and] at hφ ⊢; exact hφ.1
    · obtain ⟨v, hv, hd⟩ := peel S hS h
      obtain ⟨vS, v0⟩ := mem_sdiff.1 hv
      have q : insert v (S.erase v) = S := insert_erase vS
      have nv : v ∉ S.erase v := by simp
      have d1 : d H (S.erase v) v = d H S v := by
        unfold d; congr 1; ext w; simp only [mem_filter, mem_erase]
        exact ⟨fun h => ⟨h.1.2, h.2⟩, fun h => ⟨⟨fun e => H.irrefl (e ▸ h.2), h.1⟩, h.2⟩⟩
      have i := ih (S.erase v) (erase_ssubset vS) fun x hx => mem_erase.2 ⟨fun e => v0 (e ▸ hx), hS hx⟩
      have mv := move v fun φ : W → V => P φ ∧ Ok H G A S φ
      have mv' : s ^ 2 * ((univ.filter fun φ : W → V => P φ ∧ Ok H G A S φ).card : ℝ) ≤
          ∑ φ : W → V, if P φ ∧ Ok H G A (S.erase v) φ then s ^ 2 * (K / s) ^ d H S v else 0 := by
        rw [← z.card]
        have : (Fintype.card V : ℝ) * ((univ.filter fun φ : W → V => P φ ∧ Ok H G A S φ).card : ℝ) =
          ∑ φ : W → V, ((univ.filter fun x => P (update φ v x) ∧ Ok H G A S (update φ v x)).card : ℝ) := by exact_mod_cast mv
        rw [this]
        refine sum_le_sum fun φ _ => ?_
        have r : ∀ x, (P (update φ v x) ∧ Ok H G A S (update φ v x)) ↔ (P φ ∧ Ok H G A (S.erase v) φ) ∧ x ∈ places H G A (S.erase v) v φ := by
          intro x
          rw [hP φ v x v0]
          conv_lhs => rw [← q]
          rw [ok_update nv, and_assoc]
        simp only [r]
        split_ifs with c
        · rw [z.card, ← d1]
          simp only [c, true_and, and_self, filter_mem_eq_inter, univ_inter]
          exact places_le z (d1 ▸ hd) c.2
        · simp [c]
      rw [← sum_filter, sum_const, nsmul_eq_mul] at mv'
      have e1 : e H S = e H (S.erase v) + d H S v := by rw [← d1, ← e_insert nv, q]
      have p2 : 0 < s ^ 2 := by positivity
      rw [e1, pow_add]
      have p3 : 0 ≤ (K / s) ^ d H S v := pow_nonneg (div_nonneg (by linarith [z.one]) hs.le) _
      have := mul_le_mul_of_nonneg_left i p3
      refine le_of_mul_le_mul_left (mv'.trans ?_) p2
      nlinarith

theorem count_one (a : W) (B : Finset V) : Fintype.card V * (univ.filter fun φ : W → V => φ a ∈ B).card = Fintype.card (W → V) * B.card := by
  rw [move a fun φ : W → V => φ a ∈ B]; simp

theorem count_two {a b : W} (ab : a ≠ b) (R : V → V → Prop) :
    Fintype.card V * (Fintype.card V * (univ.filter fun φ : W → V => R (φ a) (φ b)).card) =
      Fintype.card (W → V) * (univ.filter fun p : V × V => R p.1 p.2).card := by
  rw [move a fun φ : W → V => R (φ a) (φ b), mul_sum]
  have : ∀ x : V, ∑ φ : W → V, (if R x (φ b) then 1 else 0) * Fintype.card V = ∑ φ : W → V, ∑ y, if R x y then 1 else 0 := by
    intro x
    have h := move b fun φ : W → V => R x (φ b)
    simp only [update_self, card_filter] at h
    rw [← sum_mul, mul_comm, h]
  simp only [update_self, update_of_ne ab.symm, card_filter, mul_sum]
  rw [sum_comm]
  simp only [mul_comm (Fintype.card V) (ite _ _ _), this]
  rw [Fintype.sum_prod_type]
  simp only [sum_const, card_univ, smul_eq_mul, mul_sum]

section
variable {A : Finset V} {s K : ℝ} (z : Size G A s K) (g : Girth5 H) (hT : Three H)
include z g hT

theorem e_one (a : W) : e H {a} = 0 := by simp [e, d, filter_singleton]
theorem e_two {a b : W} (hab : ¬ H.Adj a b) : e H {a, b} = 0 := by
  have : ∀ v ∈ ({a, b} : Finset W), d H {a, b} v = 0 := by
    intro v hv
    refine card_eq_zero.2 (filter_eq_empty_iff.2 fun w hw h => ?_)
    simp only [mem_insert, mem_singleton] at hv hw
    rcases hv with rfl | rfl <;> rcases hw with rfl | rfl
    exacts [H.irrefl h, hab h, hab h.symm, H.irrefl h]
  unfold e; rw [sum_eq_zero this]; rfl

theorem bound_one (a : W) (B : Finset V) (S : Finset W) (ha : a ∈ S) :
    ((univ.filter fun φ => φ a ∈ B ∧ Ok H G A S φ).card : ℝ) ≤ (K / s) ^ e H S * (Fintype.card (W → V) * (B.card / s ^ 2)) := by
  have hs : 0 < s := by linarith [z.pos]
  have r := (rooted z {a} (e_one z g hT a) (fun S hS h => peel_one g hT (singleton_subset_iff.1 hS) h) (fun φ => φ a ∈ B)
    (fun φ v x hv => by rw [update_of_ne (fun e => hv (by simp [e]))]) S (singleton_subset_iff.2 ha))
  refine le_trans (le_of_eq (by congr!)) (r.trans (le_of_eq ?_))
  have h : (Fintype.card V : ℝ) * (@filter (W → V) (fun φ => φ a ∈ B) (fun _ => propDecidable _) univ).card = Fintype.card (W → V) * B.card := by
    have := count_one a B; norm_cast; rw [← this]; congr!
  rw [z.card] at h
  congr 1
  field_simp
  linarith

theorem bound_two {a b : W} (ab : a ≠ b) (hab : ¬ H.Adj a b) (R : V → V → Prop) (S : Finset W) (ha : a ∈ S) (hb : b ∈ S) :
    ((univ.filter fun φ => R (φ a) (φ b) ∧ Ok H G A S φ).card : ℝ) ≤
      (K / s) ^ e H S * (Fintype.card (W → V) * ((univ.filter fun p : V × V => R p.1 p.2).card / s ^ 4)) := by
  have hs : 0 < s := by linarith [z.pos]
  refine (rooted z {a, b} (e_two z g hT hab) (fun S hS h => peel_two g hT ab hab (hS (by simp)) (hS (by simp)) h) (fun φ => R (φ a) (φ b))
    (fun φ v x hv => ?_) S (by intro x hx; rcases mem_insert.1 hx with rfl | h; exacts [ha, mem_singleton.1 h ▸ hb])).trans (le_of_eq ?_)
  · simp only [mem_insert, mem_singleton, not_or] at hv
    rw [update_of_ne (Ne.symm hv.1), update_of_ne (Ne.symm hv.2)]
  have h : (Fintype.card V : ℝ) * (Fintype.card V * (univ.filter fun φ : W → V => R (φ a) (φ b)).card) =
    Fintype.card (W → V) * (univ.filter fun p : V × V => R p.1 p.2).card := by exact_mod_cast count_two ab R
  rw [z.card] at h
  congr 1
  field_simp
  linarith

theorem bound_none (S : Finset W) :
    ((univ.filter fun φ => Ok H G A S φ).card : ℝ) ≤ (K / s) ^ e H S * Fintype.card (W → V) := by
  have := rooted z (∅ : Finset W) (by simp [e]) (fun S _ h => by
    obtain ⟨v, hv, h⟩ := peel_none g hT (Finset.nonempty_of_ne_empty h); exact ⟨v, by simpa using hv, h⟩) (fun _ => True) (fun _ _ _ _ => Iff.rfl) S (empty_subset _)
  simpa using this
end
end PetersenParity.Near

import Kept.Core

/-!
# Jack's criterion: short vectors reveal erased leaves

`G` is the matrix on kept leaves with `m` on the diagonal, 1 at joined pairs and 0 elsewhere. It depends
only on the kept graph. If an integer vector `z` has `zᵀ G z = 2` and at least three branches are erased,
then `G z` is the difference of the traces of two erased leaves of one branch, in every completion.
-/

namespace Kept

open Finset
open scoped Classical

/-- The visible matrix. -/
noncomputable def gram {L : Type*} (J : L → L → Prop) (m : ℕ) (p q : L) : ℤ :=
  if p = q then m else if J p q then 1 else 0

variable {L X E X' E' : Type*} [Fintype L] [Fintype X] [Fintype E] [Fintype X'] [Fintype E']
  {J N : L → L → Prop} {t : ℕ}

namespace Sys

/-- Incidence as a number. -/
noncomputable def n (S : Sys L X E J N t) (x : X) (p : L) : ℤ := if S.I x p then 1 else 0

theorem sum_n (S : Sys L X E J N t) (p q : L) :
    ∑ x, S.n x p * S.n x q = gram J (Fintype.card E) p q := by
  have h : ∀ x, S.n x p * S.n x q = if S.I x p ∧ S.I x q then 1 else 0 := by
    intro x; unfold n; split_ifs <;> simp_all
  simp only [h, sum_boole, gram]
  split_ifs with h1 h2
  · subst h1
    simp only [and_self]
    norm_cast
    refine le_antisymm (S.card_through p) ?_
    choose x hx1 hx2 using S.cover p
    rw [← card_univ]
    exact card_le_card_of_injOn x (fun e _ => by simpa using hx2 e) fun e _ e' _ h => by
      rw [← hx1 e, h, hx1]
  · obtain ⟨_, x, hx, hx'⟩ := (S.joined p q).1 h2
    norm_cast
    refine card_eq_one.2 ⟨x, ?_⟩
    ext y; simp only [mem_filter, mem_univ, true_and, mem_singleton]
    exact ⟨fun h => S.lin y x p q h1 h.1 h.2 hx hx', fun h => h ▸ ⟨hx, hx'⟩⟩
  · norm_cast
    rw [card_eq_zero, filter_eq_empty_iff]
    exact fun x _ h => h2 ((S.joined p q).2 ⟨h1, x, h⟩)

/-- The weight of an erased leaf. -/
noncomputable def w (S : Sys L X E J N t) (z : L → ℤ) (x : X) : ℤ := ∑ p, S.n x p * z p

theorem sum_w_n (S : Sys L X E J N t) (z : L → ℤ) (p : L) :
    ∑ x, S.n x p * S.w z x = ∑ q, gram J (Fintype.card E) p q * z q := by
  simp only [w, mul_sum, ← sum_n S, sum_mul]
  rw [sum_comm]
  exact sum_congr rfl fun q _ => sum_congr rfl fun x _ => by ring

theorem sum_w_sq (S : Sys L X E J N t) (z : L → ℤ) :
    ∑ x, S.w z x ^ 2 = ∑ p, z p * ∑ q, gram J (Fintype.card E) p q * z q := by
  have h : ∀ p, z p * ∑ q, gram J (Fintype.card E) p q * z q = ∑ x, z p * (S.n x p * S.w z x) :=
    fun p => by rw [← S.sum_w_n, mul_sum]
  rw [sum_congr rfl fun p _ => h p, sum_comm]
  refine sum_congr rfl fun x _ => ?_
  rw [sq]; conv_lhs => rw [w, sum_mul]
  exact sum_congr rfl fun p _ => by unfold w; ring

theorem sum_br (S : Sys L X E J N t) (z : L → ℤ) (e : E) : ∑ x with S.br x = e, S.w z x = ∑ p, z p := by
  simp only [w]
  rw [sum_comm]
  refine sum_congr rfl fun p _ => ?_
  rw [← sum_mul]
  obtain ⟨x, hx, hx'⟩ := S.cover p e
  rw [sum_eq_single x]
  · simp [n, hx']
  · intro y hy hne
    simp only [mem_filter, mem_univ, true_and] at hy
    simp only [n, ite_eq_right_iff]
    exact fun h => absurd (S.cover_unique p y x (hy.trans hx.symm) h hx') hne
  · intro h; exact absurd (by simpa using hx) h

/-- **Short vectors reveal two erased leaves of one branch.** -/
theorem short (S : Sys L X E J N t) (hE : 3 ≤ Fintype.card E) (z : L → ℤ)
    (hz : ∑ p, z p * ∑ q, gram J (Fintype.card E) p q * z q = 2) :
    ∃ a b, a ≠ b ∧ S.br a = S.br b ∧
      ∀ p, ∑ q, gram J (Fintype.card E) p q * z q = S.n a p - S.n b p := by
  rw [← S.sum_w_sq] at hz
  set D : Finset X := {x | S.w z x ≠ 0} with hD
  have h1 : ∀ x ∈ D, 1 ≤ S.w z x ^ 2 := fun x hx => by
    have : S.w z x ≠ 0 := by simpa [hD] using hx
    have := sq_pos_of_ne_zero this; omega
  have h2 : ∑ x ∈ D, S.w z x ^ 2 = 2 := by
    rw [← hz]; exact sum_subset (subset_univ _) fun x _ hx => by
      have : S.w z x = 0 := by simpa [hD] using hx
      simp [this]
  have h3 : #D ≤ 2 := by
    have := card_nsmul_le_sum D (fun x => S.w z x ^ 2) 1 h1
    rw [h2] at this; simpa using this
  -- some branch has no weight, so the total is zero
  obtain ⟨e, he⟩ : ∃ e, e ∉ D.image S.br := by
    by_contra h; push Not at h
    have := card_le_card (fun e _ => h e : (univ : Finset E) ⊆ _)
    have h4 := card_image_le (s := D) (f := S.br)
    rw [card_univ] at this; omega
  have h0 : ∑ p, z p = 0 := by
    rw [← S.sum_br z e]
    refine sum_eq_zero fun x hx => ?_
    by_contra hne
    exact he (mem_image.2 ⟨x, by simpa [hD] using hne, by simpa using hx⟩)
  obtain ⟨a, ha⟩ : D.Nonempty := by
    rw [nonempty_iff_ne_empty]; intro h; rw [h] at h2; simp at h2
  have ha0 : S.w z a ≠ 0 := by simpa [hD] using ha
  obtain ⟨b, hb, hab, hb0⟩ : ∃ b, S.br b = S.br a ∧ b ≠ a ∧ S.w z b ≠ 0 := by
    by_contra h; push Not at h
    have := S.sum_br z (S.br a)
    rw [h0, sum_eq_single a (fun b hb hne => h b (by simpa using hb) hne)
      (fun h => absurd (by simp) h)] at this
    exact ha0 this
  have hDe : D = {a, b} := (eq_of_subset_of_card_le (fun x hx => by
    rcases mem_insert.1 hx with h | h
    · exact h ▸ ha
    · rw [mem_singleton.1 h]; simpa [hD] using hb0) (by rw [card_pair hab.symm]; exact h3)).symm
  have h5 : S.w z a + S.w z b = 0 := by
    have h6 := S.sum_br z (S.br a)
    rw [h0, ← sum_subset (s₁ := {a, b}) (fun x hx => by
      rcases mem_insert.1 hx with h | h
      · simp [h]
      · simp [mem_singleton.1 h, hb]) (fun x _ hx => by
        by_contra h; exact hx (hDe ▸ (by simpa [hD] using h)))] at h6
    rwa [sum_pair hab.symm] at h6
  rw [hDe, sum_pair hab.symm] at h2
  have h7 : S.w z b = - S.w z a := by omega
  have h8 : S.w z a ^ 2 = 1 := by rw [h7] at h2; nlinarith
  have h9 : ∀ p, ∑ q, gram J (Fintype.card E) p q * z q = S.w z a * S.n a p - S.w z a * S.n b p := by
    intro p
    rw [← S.sum_w_n, ← sum_subset (subset_univ D) (fun x _ hx => by
      have : S.w z x = 0 := by simpa [hD] using hx
      simp [this]), hDe, sum_pair hab.symm, h7]
    ring
  have h10 : S.w z a = 1 ∨ S.w z a = -1 := by
    have : (S.w z a - 1) * (S.w z a + 1) = 0 := by linear_combination h8
    rcases mul_eq_zero.1 this with h | h
    · exact .inl (by omega)
    · exact .inr (by omega)
  rcases h10 with h | h
  · exact ⟨a, b, hab.symm, hb.symm, fun p => by rw [h9, h]; ring⟩
  · exact ⟨b, a, hab, hb, fun p => by rw [h9, h]; ring⟩

/-- **Revealed pairs are forced.** The same two traces occur in every completion. -/
theorem forced (S : Sys L X E J N t) (S' : Sys L X' E' J N t) (hc : Fintype.card E = Fintype.card E')
    (hE : 3 ≤ Fintype.card E) (z : L → ℤ)
    (hz : ∑ p, z p * ∑ q, gram J (Fintype.card E) p q * z q = 2) :
    ∃ a b a' b', a ≠ b ∧ S.br a = S.br b ∧ S'.br a' = S'.br b' ∧ S'.tr a' = S.tr a ∧
      S'.tr b' = S.tr b := by
  obtain ⟨a, b, h1, h2, h3⟩ := S.short hE z hz
  obtain ⟨a', b', h4, h5, h6⟩ := S'.short (hc ▸ hE) z (hc ▸ hz)
  rw [← hc] at h6
  have key : ∀ p, (S'.I a' p ↔ S.I a p) ∧ (S'.I b' p ↔ S.I b p) := by
    intro p
    have h7 := (h3 p).symm.trans (h6 p)
    have h8 : ¬ (S.I a p ∧ S.I b p) := fun h => h1 (S.cover_unique p a b h2 h.1 h.2)
    have h9 : ¬ (S'.I a' p ∧ S'.I b' p) := fun h => h4 (S'.cover_unique p a' b' h5 h.1 h.2)
    unfold n at h7
    split_ifs at h7 <;> simp_all
  exact ⟨a, b, a', b', h1, h2, h5, by ext p; simpa using (key p).1, by ext p; simpa using (key p).2⟩

end Sys
end Kept

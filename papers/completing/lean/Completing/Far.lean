import Completing.More
import Finished.Covered

/-!
# Near misses whose wrong pairs touch few vertices

If a Moore graph is changed at `s` vertices, at least `k s - 3 s^2 / 4` vertices are unfinished.
At degree 57, with `fill75'`, this settles every near miss whose wrong pairs touch at most 71 vertices.
-/

namespace Finished

open Finset SimpleGraph Classical

set_option linter.unusedSectionVars false

variable {V : Type*} [Fintype V] [DecidableEq V] {G H : SimpleGraph V} {k : ℕ}

/-- what has changed -/
noncomputable def Df (G H : SimpleGraph V) (h y : V) : ℤ := a G h y - a H h y

theorem Df_zero {h y : V} (c : h ∉ Ch G H ∨ y ∉ Ch G H) : Df G H h y = 0 := by
  unfold Df a; simp only [same c, sub_self]

theorem Df_ne {h : V} (hh : h ∈ Ch G H) : ∃ y, Df G H h y ≠ 0 := by
  obtain ⟨y, hy⟩ := mem_Ch.1 hh
  refine ⟨y, fun c => hy ?_⟩
  unfold Df a at c
  by_cases h1 : H.Adj h y <;> by_cases h2 : G.Adj h y <;> simp_all

/-- changed neighbours of `x` -/
noncomputable def R (G H : SimpleGraph V) (x : V) : Finset V := (Ch G H).filter fun h => H.Adj x h

theorem R_card (x : V) : ((R G H x).card : ℤ) = ∑ h ∈ Ch G H, a H x h := by
  unfold R a; rw [sum_boole]

variable (hr : G.IsRegularOfDegree k) (hH : H.IsRegularOfDegree k)
  (hn : Fintype.card V = k ^ 2 + 1) (hM : ∀ x, Fin H x)
include hr hH hn hM

/-- at a finished unchanged vertex the changes of its neighbours cancel -/
theorem R_sum {x : V} (hx : x ∉ Ch G H) (hf : Fin G x) (y : V) : ∑ h ∈ R G H x, Df G H h y = 0 := by
  have e1 : M G k x y = 0 := fin_zero hr hn hf y
  have e2 : M H k x y = 0 := fin_zero hH hn (hM x) y
  have ax : ∀ w, a G x w = a H x w := fun w => by unfold a; simp only [same (Or.inl hx)]
  unfold M at e1 e2
  rw [ax y, sum_congr rfl fun w _ => by rw [ax w]] at e1
  have e3 : ∑ w, a H x w * Df G H w y = 0 := by
    unfold Df; simp_rw [mul_sub]; rw [sum_sub_distrib]; lia
  rw [← e3, R, sum_filter, ← sum_subset (subset_univ (Ch G H)) fun w _ hw => by
    rw [Df_zero (Or.inl hw), mul_zero]]
  exact sum_congr rfl fun h _ => by unfold a; split_ifs <;> simp

/-- unchanged vertices with one or two changed neighbours -/
theorem low_count : 2 * (k : ℤ) * (Ch G H).card - (Ch G H).card * (Ch G H).card
    ≤ 2 * ((univ.filter fun x => x ∉ Ch G H ∧ ((R G H x).card = 1 ∨ (R G H x).card = 2)).card : ℤ) := by
  set S := Ch G H with hS
  let r : V → ℤ := fun x => ∑ h ∈ S, a H x h
  have s1 : ∑ x ∈ Sᶜ, r x = k * S.card - ∑ h ∈ S, r h := by
    have : ∑ x, r x = k * S.card := by
      simp only [r]; rw [sum_comm, sum_congr rfl fun h _ => deg' hH h, sum_const, nsmul_eq_mul, mul_comm]
    rw [← this, ← sum_add_sum_compl S]; ring
  have s2 : ∑ x ∈ Sᶜ, r x * r x = (k - 1) * S.card + S.card * S.card - ∑ h ∈ S, r h - ∑ h ∈ S, r h * r h := by
    have h1 : ∑ x, r x * r x = ∑ h ∈ S, ∑ g ∈ S, ∑ x, a H h x * a H x g := by
      simp only [r, sum_mul_sum]
      rw [sum_comm]; refine sum_congr rfl fun h _ => ?_
      rw [sum_comm]; exact sum_congr rfl fun g _ => sum_congr rfl fun x _ => by rw [a_symm H x h]
    have h2 : ∀ h ∈ S, ∑ g ∈ S, ∑ x, a H h x * a H x g = k - 1 + S.card - r h := by
      intro h hh
      have h3 : ∀ g, ∑ x, a H h x * a H x g = (if h = g then (k : ℤ) - 1 else 0) + 1 - a H h g := by
        intro g; have : M H k h g = 0 := fin_zero hH hn (hM h) g
        unfold M at this; lia
      rw [sum_congr rfl fun g _ => h3 g, sum_sub_distrib, sum_add_distrib]
      simp [hh, r]
    rw [sum_congr rfl h2, sum_sub_distrib, sum_const, nsmul_eq_mul, ← sum_add_sum_compl S] at h1
    linarith
  have s3 : ∑ x ∈ Sᶜ, (3 * r x - r x * r x)
      ≤ ∑ x ∈ Sᶜ, if (R G H x).card = 1 ∨ (R G H x).card = 2 then 2 else 0 := by
    refine sum_le_sum fun x _ => ?_
    have h1 : r x = (R G H x).card := (R_card x).symm
    rw [h1]; generalize (R G H x).card = c
    split_ifs with h
    · rcases h with rfl | rfl <;> norm_num
    · rcases (by lia : c = 0 ∨ 3 ≤ c) with rfl | h3
      · simp
      · have : (3 : ℤ) ≤ c := by exact_mod_cast h3
        nlinarith
  have s4 : ∑ x ∈ Sᶜ, (if (R G H x).card = 1 ∨ (R G H x).card = 2 then (2 : ℤ) else 0)
      = 2 * ((univ.filter fun x => x ∉ S ∧ ((R G H x).card = 1 ∨ (R G H x).card = 2)).card : ℤ) := by
    rw [← sum_filter, sum_const, nsmul_eq_mul, mul_comm]
    congr 3; ext x; simp
  have s5 : 0 ≤ ∑ h ∈ S, (r h - 1) * (r h - 1) := sum_nonneg fun h _ => mul_self_nonneg _
  have s6 : ∑ h ∈ S, (r h - 1) * (r h - 1) = ∑ h ∈ S, r h * r h - 2 * ∑ h ∈ S, r h + S.card := by
    rw [mul_sum, ← sum_sub_distrib, ← nsmul_one, ← sum_const, ← sum_add_distrib]
    exact sum_congr rfl fun h _ => by ring
  rw [s4, sum_sub_distrib, ← mul_sum, s1, s2] at s3
  nlinarith

/-- finished unchanged vertices with two changed neighbours -/
theorem two_count : 4 * (univ.filter fun x => x ∉ Ch G H ∧ Fin G x ∧ (R G H x).card = 2).card
    ≤ (Ch G H).card * (Ch G H).card := by
  set S := Ch G H with hS
  set F := univ.filter fun x => x ∉ S ∧ Fin G x ∧ (R G H x).card = 2 with hF
  let N : V → Finset V := fun h => S.filter fun g => ∀ y, Df G H g y = - Df G H h y
  rcases S.eq_empty_or_nonempty with h0 | h0
  · have : F = ∅ := by
      refine eq_empty_of_forall_notMem fun x hx => ?_
      have h1 := (mem_filter.1 hx).2.2.2
      have : R G H x ⊆ S := filter_subset _ _
      rw [h0, subset_empty] at this; rw [this] at h1; simp at h1
    rw [this]; simp
  obtain ⟨h₀, h1, hmax⟩ := exists_max_image S (fun h => (N h).card) h0
  have mate : ∀ x ∈ F, ∀ v ∈ S, H.Adj x v → ∃ w ∈ N v, w ≠ v ∧ H.Adj x w := by
    intro x hx v hv hxv
    obtain ⟨-, x1, x2, x3⟩ := mem_filter.1 hx
    have hvR : v ∈ R G H x := mem_filter.2 ⟨hv, hxv⟩
    obtain ⟨w, hw⟩ : ∃ w, (R G H x).erase v = {w} := card_eq_one.1 (by rw [card_erase_of_mem hvR, x3])
    have hw' : w ∈ (R G H x).erase v := by rw [hw]; exact mem_singleton_self w
    have hwR := mem_filter.1 (mem_erase.1 hw').2
    refine ⟨w, mem_filter.2 ⟨hwR.1, fun y => ?_⟩, (mem_erase.1 hw').1, hwR.2⟩
    have := R_sum hr hH hn hM x1 x2 y
    rw [← add_sum_erase _ _ hvR, hw, sum_singleton] at this; lia
  have cv : ∀ v ∈ S, (F.filter fun x => H.Adj x v).card ≤ (N h₀).card := by
    intro v hv
    refine le_trans ?_ (hmax v hv)
    have hm : ∀ x, ∃ w, x ∈ F ∧ H.Adj x v → w ∈ N v ∧ w ≠ v ∧ H.Adj x w := fun x => by
      by_cases c : x ∈ F ∧ H.Adj x v
      · obtain ⟨w, hw⟩ := mate x c.1 v hv c.2; exact ⟨w, fun _ => hw⟩
      · exact ⟨x, fun c' => absurd c' c⟩
    choose f hf using hm
    refine card_le_card_of_injOn f (fun x hx => mem_coe.2 (hf x (mem_filter.1 (mem_coe.1 hx))).1) ?_
    intro x hx x' hx' he
    have e1 := hf x (mem_filter.1 (mem_coe.1 hx))
    have e2 := hf x' (mem_filter.1 (mem_coe.1 hx'))
    rw [← he] at e2
    by_contra hne
    exact e1.2.1 (one_walk hH hn (hM x) hne e1.2.2 e2.2.2.symm (mem_filter.1 (mem_coe.1 hx)).2
      (mem_filter.1 (mem_coe.1 hx')).2.symm)
  have cover : F ⊆ (S \ N h₀).biUnion fun v => F.filter fun x => H.Adj x v := by
    intro x hx
    obtain ⟨-, x1, x2, x3⟩ := mem_filter.1 hx
    obtain ⟨v, hv⟩ : (R G H x).Nonempty := card_pos.1 (by lia)
    obtain ⟨v1, v2⟩ := mem_filter.1 hv
    by_cases c : v ∈ N h₀
    · obtain ⟨w, w1, w2, w3⟩ := mate x hx v v1 v2
      obtain ⟨w4, w5⟩ := mem_filter.1 w1
      refine mem_biUnion.2 ⟨w, mem_sdiff.2 ⟨w4, fun c' => ?_⟩, mem_filter.2 ⟨hx, w3⟩⟩
      obtain ⟨y, hy⟩ := Df_ne v1
      have := w5 y; have := (mem_filter.1 c).2 y; have := (mem_filter.1 c').2 y
      lia
    · exact mem_biUnion.2 ⟨v, mem_sdiff.2 ⟨v1, c⟩, mem_filter.2 ⟨hx, v2⟩⟩
  have h2 := (card_le_card cover).trans (card_biUnion_le_card_mul _ _ _ fun v hv => cv v (mem_sdiff.1 hv).1)
  have h3 : N h₀ ⊆ S := filter_subset _ _
  have h4 := card_sdiff_add_card_eq_card h3
  generalize (S \ N h₀).card = p at *
  generalize (N h₀).card = q at *
  rw [← h4]
  have : 4 * (p * q) ≤ (p + q) * (p + q) := by nlinarith [sq_nonneg ((p : ℤ) - q), two_mul_le_add_sq p q]
  lia

/-- **A Moore graph changed at `s` vertices has at least `k s - 3 s^2 / 4` unfinished vertices.** -/
theorem changed_count : 4 * (k : ℤ) * (Ch G H).card - 3 * ((Ch G H).card * (Ch G H).card)
    ≤ 4 * (B G).card := by
  have h1 := low_count hr hH hn hM
  have h2 := two_count hr hH hn hM
  set F := univ.filter fun x => x ∉ Ch G H ∧ Fin G x ∧ (R G H x).card = 2
  have h3 : (univ.filter fun x => x ∉ Ch G H ∧ ((R G H x).card = 1 ∨ (R G H x).card = 2)) ⊆ B G ∪ F := by
    intro x hx
    obtain ⟨-, x1, x2⟩ := mem_filter.1 hx
    by_cases c : Fin G x
    · refine mem_union_right _ (mem_filter.2 ⟨mem_univ _, x1, c, x2.resolve_left fun h => ?_⟩)
      obtain ⟨v, hv⟩ := card_eq_one.1 h
      have hv' : v ∈ R G H x := by rw [hv]; exact mem_singleton_self v
      obtain ⟨y, hy⟩ := Df_ne (mem_filter.1 hv').1
      have := R_sum hr hH hn hM x1 c y
      rw [hv, sum_singleton] at this; exact hy this
    · exact mem_union_left _ (mem_B.2 c)
  have h4 := (card_le_card h3).trans (card_union_le _ _)
  have h5 : ((univ.filter fun x => x ∉ Ch G H ∧ ((R G H x).card = 1 ∨ (R G H x).card = 2)).card : ℤ)
      ≤ (B G).card + F.card := by exact_mod_cast h4
  have h6 : 4 * (F.card : ℤ) ≤ (Ch G H).card * (Ch G H).card := by exact_mod_cast h2
  linarith

omit hH hn hM in
/-- **Degree 57.** If some 71 vertices meet every wrong pair, then the graph is a Moore graph, or a Moore
graph after one edge swap with exactly 222 unfinished vertices, or has at least 224. -/
theorem covered57 (hr : G.IsRegularOfDegree 57) (hn : Fintype.card V = 3250) (Q : Finset V)
    (hq : Q.card ≤ 71) (hQ : ∀ x, x ∉ Q → ∀ y, y ∉ Q → M G 57 x y = 0) :
    (∀ x, Fin G x) ∨
    (∃ (H : SimpleGraph V) (a b c d : V), H.IsRegularOfDegree 57 ∧ (∀ x, Fin H x) ∧ Apart H a b c d ∧
      G = swap H a b c d ∧ (B G).card = 222) ∨ 224 ≤ (B G).card := by
  have hn' : Fintype.card V = 57 ^ 2 + 1 := by rw [hn]; norm_num
  obtain ⟨H, hH, hM, hE⟩ := fill75' hn (by lia) hQ
  have hSQ : Ch G H ⊆ Q := by
    intro h hh; by_contra c
    obtain ⟨w, hw⟩ := mem_Ch.1 hh; exact hw (hE h w (Or.inl c))
  have hs := card_le_card hSQ
  rcases (Ch G H).eq_empty_or_nonempty with h0 | ⟨x, hx⟩
  · left
    have : H = G := by ext x y; exact same (Or.inl (by simp [h0]))
    exact this ▸ hM
  right
  have h4 := four hr hH hx
  rcases h4.eq_or_lt with h4 | h5
  · obtain ⟨a, b, c, d, ab, cd, ac, bd, hS, hG⟩ := is_swap hr hH h4.symm
    have hbc : b ≠ c := by rintro rfl; exact ac ab
    have had : a ≠ d := by rintro rfl; exact ac cd.symm
    by_cases ad : H.Adj a d
    · right
      have := path_swap hr hH hn' hM (by lia) hS h4.symm ab cd ad hbc; lia
    by_cases bc : H.Adj b c
    · right
      have := path_swap hr hH hn' hM (by lia) (a := b) (b := a) (c := d) (d := c)
        (by rw [hS]; ext; simp; tauto) h4.symm ab.symm cd.symm bc had
      lia
    · left
      have hA : Apart H a b c d := ⟨ab, cd, ac, ad, bc, bd⟩
      have := hA.card_eq hH hn' hM
      rw [← hG] at this
      exact ⟨H, a, b, c, d, hH, hM, hA, hG, by lia⟩
  · right
    have h6 := changed_count hr hH hn' hM
    have h7 : (Ch G H).card ≤ 71 := hs.trans hq
    generalize (Ch G H).card = s at *
    have h8 : (5 : ℤ) ≤ s := by exact_mod_cast h5
    have h9 : (s : ℤ) ≤ 71 := by exact_mod_cast h7
    have : (224 : ℤ) ≤ (B G).card := by push_cast at h6; nlinarith
    exact_mod_cast this

end Finished

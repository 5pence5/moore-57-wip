import Mathlib

/-!
# A gap for bijections between two families of parallel classes

`a w X` is the name of the line of direction `w` through `X`, and `b w X` the name of the line of
direction `w` through the image of `X`. Any two points have exactly one direction before and one
after. If the direction changes for some pair, then it changes for at least `k² / 4` ordered pairs,
where `k` is the least number of points on a line.
-/

open Finset Classical

namespace DesarguesGap

theorem gap {D W Λ : Type*} [Fintype D] [Fintype W] (a b : W → D → Λ) (k : ℕ)
    (ha : ∀ X Z, X ≠ Z → ∃ w, a w X = a w Z)
    (ha' : ∀ X Z w u, X ≠ Z → a w X = a w Z → a u X = a u Z → w = u)
    (hb : ∀ X Z, X ≠ Z → ∃ w, b w X = b w Z)
    (hs : ∀ w X, #{Z | a w Z = a w X} = #{Z | b w Z = b w X})
    (hk : ∀ w X, k ≤ #{Z | a w Z = a w X})
    (hne : ∃ X Z, X ≠ Z ∧ ∀ w, ¬ (a w X = a w Z ∧ b w X = b w Z)) :
    k ^ 2 ≤ 4 * #{p : D × D | p.1 ≠ p.2 ∧ ∀ w, ¬ (a w p.1 = a w p.2 ∧ b w p.1 = b w p.2)} := by
  let G : W → D → Finset D := fun w X => {Z | a w Z = a w X ∧ b w Z = b w X}
  let maj : W → D → Prop := fun w X => #{Z | a w Z = a w X} < 2 * #(G w X)
  have hmG : ∀ w X Z, Z ∈ G w X ↔ a w Z = a w X ∧ b w Z = b w X := fun w X Z => by simp [G]
  -- two points that change direction are not both with the majority
  have both : ∀ X Z w u, X ≠ Z → a w X = a w Z → w ≠ u → b u X = b u Z →
      maj u X → maj u Z → False := by
    intro X Z w u hXZ h1 hwu h2 m1 m2
    have s1 : G u X ⊆ ({Y | b u Y = b u X} : Finset D) := fun Y hY => by
      simpa using ((hmG _ _ _).1 hY).2
    have s2 : G u Z ⊆ ({Y | b u Y = b u X} : Finset D) := fun Y hY => by
      simpa [h2] using ((hmG _ _ _).1 hY).2
    have e1 := hs u X
    have e2 := hs u Z
    rw [← h2] at e2
    simp only [maj] at m1 m2
    obtain ⟨Y, hY⟩ : (G u X ∩ G u Z).Nonempty := by
      by_contra h
      rw [not_nonempty_iff_eq_empty, ← disjoint_iff_inter_eq_empty] at h
      have := card_le_card (union_subset s1 s2)
      rw [card_union_of_disjoint h] at this
      omega
    obtain ⟨y1, y2⟩ := mem_inter.1 hY
    have h3 := ((hmG _ _ _).1 y1).1
    have h4 := ((hmG _ _ _).1 y2).1
    exact hwu (ha' X Z w u hXZ h1 (h3.symm.trans h4))
  let M : Finset (D × W) := {p | ¬ maj p.2 p.1}
  -- some point is not with the majority
  obtain ⟨X, w0, hX⟩ : ∃ X w, ¬ maj w X := by
    obtain ⟨X, Z, hXZ, h⟩ := hne
    obtain ⟨w, hw⟩ := ha X Z hXZ
    obtain ⟨u, hu⟩ := hb X Z hXZ
    have hwu : w ≠ u := fun e => h w ⟨hw, e ▸ hu⟩
    by_contra hc
    push Not at hc
    exact both X Z w u hXZ hw hwu hu (hc _ _) (hc _ _)
  let B : Finset D := ({Z | a w0 Z = a w0 X} : Finset D) \ G w0 X
  have hB : k ≤ 2 * #B := by
    have h1 : G w0 X ⊆ ({Z | a w0 Z = a w0 X} : Finset D) := fun Y hY => by
      simpa using ((hmG _ _ _).1 hY).1
    have h2 : #B = _ := card_sdiff_of_subset h1
    have h3 := hk w0 X
    have h4 : ¬ (_ < _) := hX
    have h5 := card_le_card h1
    omega
  have hBM : #B ≤ #M := by
    have hv : ∀ Z : D, ∃ u, Z ∈ B → b u X = b u Z := by
      intro Z
      by_cases h : X = Z
      · exact ⟨w0, fun _ => by rw [h]⟩
      · obtain ⟨u, hu⟩ := hb X Z h
        exact ⟨u, fun _ => hu⟩
    choose v hv using hv
    have e1 : #B = ∑ u, #{Z ∈ B | v Z = u} := card_eq_sum_card_fiberwise fun _ _ => mem_coe.2 (mem_univ _)
    have e2 : #M = ∑ u, #{p ∈ M | p.2 = u} := card_eq_sum_card_fiberwise fun _ _ => mem_coe.2 (mem_univ _)
    rw [e1, e2]
    refine sum_le_sum fun u _ => ?_
    have hXB : X ∉ B := fun h => (mem_sdiff.1 h).2 ((hmG _ _ _).2 ⟨rfl, rfl⟩)
    let E : Finset D := insert X ({Z ∈ B | v Z = u} : Finset D)
    have hE : #E = #{Z ∈ B | v Z = u} + 1 := card_insert_of_notMem fun h => hXB (mem_filter.1 h).1
    by_cases h0 : ({Z ∈ B | v Z = u} : Finset D) = ∅
    · rw [h0]; simp
    obtain ⟨Z0, hZ0⟩ := ne_empty_iff_nonempty.1 h0
    have hu0 : w0 ≠ u := by
      rintro rfl
      obtain ⟨h1, h2⟩ := mem_filter.1 hZ0
      obtain ⟨h3, h4⟩ := mem_sdiff.1 h1
      have h5 := hv Z0 h1
      rw [h2] at h5
      exact h4 ((hmG _ _ _).2 ⟨by simpa using h3, h5.symm⟩)
    have hEp : ∀ Z ∈ E, a w0 Z = a w0 X ∧ b u Z = b u X := by
      intro Z hZ
      rcases mem_insert.1 hZ with rfl | hZ
      · exact ⟨rfl, rfl⟩
      · obtain ⟨h1, h2⟩ := mem_filter.1 hZ
        have h5 := hv Z h1
        rw [h2] at h5
        exact ⟨by simpa using (mem_sdiff.1 h1).1, h5.symm⟩
    have h1 : #{Z ∈ E | maj u Z} ≤ 1 := by
      rw [card_le_one]
      intro Y hY Z hZ
      obtain ⟨y1, y2⟩ := mem_filter.1 hY
      obtain ⟨z1, z2⟩ := mem_filter.1 hZ
      by_contra hne
      exact both Y Z w0 u hne ((hEp Y y1).1.trans (hEp Z z1).1.symm) hu0
        ((hEp Y y1).2.trans (hEp Z z1).2.symm) y2 z2
    have h2 : #{Z ∈ E | ¬ maj u Z} ≤ #{p ∈ M | p.2 = u} := by
      refine card_le_card_of_injOn (fun Z => (Z, u)) (fun Z hZ => ?_) fun Y _ Z _ h =>
        congrArg Prod.fst h
      exact mem_coe.2 (mem_filter.2 ⟨mem_filter.2 ⟨mem_univ _, (mem_filter.1 hZ).2⟩, rfl⟩)
    have h3 := card_filter_add_card_filter_not (s := E) (fun Z => maj u Z)
    omega
  have hMb : k * #M ≤ 2 * #{p : D × D | p.1 ≠ p.2 ∧ ∀ w, ¬ (a w p.1 = a w p.2 ∧ b w p.1 = b w p.2)} := by
    let R : D × W → Finset D := fun p => ({Y | a p.2 Y = a p.2 p.1} : Finset D) \ G p.2 p.1
    have h1 : ∀ p ∈ M, k ≤ 2 * #(R p) := by
      intro p hp
      have h1 : G p.2 p.1 ⊆ ({Z | a p.2 Z = a p.2 p.1} : Finset D) := fun Y hY => by
        simpa using ((hmG _ _ _).1 hY).1
      have h2 : #(R p) = _ := card_sdiff_of_subset h1
      have h3 := hk p.2 p.1
      have h4 : ¬ (_ < _) := (mem_filter.1 hp).2
      have h5 := card_le_card h1
      omega
    have h2 := sum_le_sum h1
    rw [sum_const, smul_eq_mul, ← mul_sum, ← card_sigma] at h2
    rw [mul_comm]
    refine h2.trans (Nat.mul_le_mul_left _ ?_)
    have key : ∀ t ∈ M.sigma R, t.1.1 ≠ t.2 ∧ a t.1.2 t.1.1 = a t.1.2 t.2 ∧
        ∀ w, ¬ (a w t.1.1 = a w t.2 ∧ b w t.1.1 = b w t.2) := by
      rintro ⟨⟨Z, u⟩, Y⟩ ht
      obtain ⟨h3, h4⟩ := mem_sdiff.1 (mem_sigma.1 ht).2
      have h3 : a u Y = a u Z := by simpa using h3
      have hne : Z ≠ Y := fun e => h4 ((hmG _ _ _).2 ⟨by rw [e], by rw [e]⟩)
      refine ⟨hne, h3.symm, fun w hw => ?_⟩
      have := ha' Z Y w u hne hw.1 h3.symm
      subst this
      exact h4 ((hmG _ _ _).2 ⟨h3, hw.2.symm⟩)
    refine card_le_card_of_injOn (fun t => (t.1.1, t.2)) (fun t ht => ?_) ?_
    · have := key t ht
      exact mem_coe.2 (mem_filter.2 ⟨mem_univ _, this.1, this.2.2⟩)
    · rintro ⟨⟨Z, u⟩, Y⟩ ht ⟨⟨Z', u'⟩, Y'⟩ ht' h
      obtain ⟨rfl, rfl⟩ : Z = Z' ∧ Y = Y' := by simpa using h
      have k1 := key _ ht
      have k2 := key _ ht'
      have : u = u' := ha' Z Y u u' k1.1 k1.2.1 k2.2.1
      subst this; rfl
  nlinarith

end DesarguesGap

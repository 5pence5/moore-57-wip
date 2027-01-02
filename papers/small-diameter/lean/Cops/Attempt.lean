import Cops.Policy

/-!
# Attempts, and many attempts by the same cop
-/

open Finset
open scoped Classical

namespace Cops

variable {Ω V : Type*} [Fintype Ω]

/-- The target time: fixed until time `a`, then one earlier at each turn until it meets the clock. -/
def tgt (a L i : ℕ) : ℕ := max (a + L - (i - a)) (a + L / 2)

/-- The information paid for in an attempt around time `k₀ + D`. -/
noncomputable def cost (X : Ω → ℕ → V) (D L k₀ : ℕ) : ℝ :=
  ∑ i ∈ range (D + L / 2 + 1), gam X (k₀ + i) (tgt (k₀ + D) L (k₀ + i))

theorem attempt [Fintype V] [Nonempty Ω] (X : Ω → ℕ → V) (D L k₀ : ℕ) :
    ∃ p : Ω → ℝ, (∀ ω, 0 < p ω) ∧ (∀ ω, p ω ≤ 1) ∧ ∑ ω, -Real.log (p ω) ≤ cost X D L k₀ ∧
      ∀ v : Ω → ℝ, ∃ g : Guess X (tgt (k₀ + D) L) k₀, ∑ ω, v ω * p ω ≤
        ∑ ω, if g.y (k₀ + D + L / 2 + 1) (X ω) = X ω (k₀ + D + L / 2) then v ω else 0 := by
  obtain ⟨μ, h0, h1, h3, h4, h5, h6⟩ := window X (tgt (k₀ + D) L) k₀ (D + L / 2 + 1)
  have ek : k₀ + (D + L / 2 + 1) = k₀ + D + L / 2 + 1 := by omega
  have et : tgt (k₀ + D) L (k₀ + D + L / 2 + 1) = k₀ + D + L / 2 := by unfold tgt; omega
  rw [ek, et] at h5 h4
  rw [ek] at h6
  refine ⟨fun ω => μ ω (X ω (k₀ + D + L / 2)), h4, fun ω => ?_, ?_, fun v => ?_⟩
  · exact (single_le_sum (fun y _ => h0 ω y) (mem_univ _)).trans (h1 ω)
  · have : ∀ ω, cJ X (k₀ + D + L / 2 + 1) (k₀ + D + L / 2) ω = cH X (k₀ + D + L / 2 + 1) ω := by
      refine cs_eq_of_iff fun ω ω' => ?_
      simp only [Prod.mk.injEq]
      exact ⟨fun h => h.1, fun h => ⟨h, hist_eq.1 h _ (by omega)⟩⟩
    simp_rw [this, add_sub_cancel_right] at h5
    rw [sum_neg_distrib]
    unfold cost
    linarith
  · obtain ⟨g, hg⟩ := h6 fun ω y => if y = X ω (k₀ + D + L / 2) then v ω else 0
    refine ⟨g, le_trans (le_of_eq (sum_congr rfl fun ω _ => ?_)) hg⟩
    simp [mul_comm]

variable {G : SimpleGraph V}

omit [Fintype Ω] in
lemma tgt_step {X : Ω → ℕ → V} (hX : ∀ ω t, Step G (X ω t) (X ω (t + 1))) (a L i : ℕ) (ω : Ω) :
    Step G (X ω (tgt a L i)) (X ω (tgt a L (i + 1))) := by
  have : tgt a L (i + 1) = tgt a L i ∨ tgt a L (i + 1) + 1 = tgt a L i := by unfold tgt; omega
  rcases this with h | h
  · rw [h]; exact .inl rfl
  · rw [← h]
    rcases hX ω (tgt a L (i + 1)) with h | h
    · exact .inl h.symm
    · exact .inr h.symm

omit [Fintype Ω] in
lemma tgt_const {a L i : ℕ} (h : i + 1 ≤ a) : tgt a L (i + 1) = tgt a L i := by unfold tgt; omega

omit [Fintype Ω] in
/-- A plan can be continued by walking to the first guess and then following the guesses. -/
theorem extend {X : Ω → ℕ → V} (hX : ∀ ω t, Step G (X ω t) (X ω (t + 1))) (hG : G.Connected) {D : ℕ}
    (hD : ∀ u v, G.dist u v ≤ D) (P : Plan G) {k₀ L : ℕ} (g : Guess X (tgt (k₀ + D) L) k₀) :
    ∃ P' : Plan G, (∀ t ≤ k₀, ∀ r, P'.pos t r = P.pos t r) ∧
      ∀ t, k₀ + D < t → ∀ r, P'.pos t r = g.y t r := by
  have hw : ∀ u v, ∃ w : G.Walk u v, w.length ≤ D := fun u v => by
    obtain ⟨p, hp⟩ := hG.exists_walk_length_eq_dist u v
    exact ⟨p, hp ▸ hD u v⟩
  choose w hw using hw
  have hconst : ∀ j ≤ D, ∀ r, g.y (k₀ + j) r = g.y k₀ r := by
    intro j
    induction j with
    | zero => intro _ _; rfl
    | succ j ih =>
      intro hj r
      rw [← ih (by omega) r, ← add_assoc]
      rcases g.jump (k₀ + j) (by omega) r with h | ⟨ω, h1, h2⟩
      · exact h
      · rw [h1, h2, tgt_const (by omega)]
  refine ⟨⟨fun t r => if t ≤ k₀ then P.pos t r else if t ≤ k₀ + D then
      (w (P.pos k₀ r) (g.y k₀ r)).getVert (t - k₀) else g.y t r, ?_, ?_⟩, ?_, ?_⟩
  · intro t r r' h
    split_ifs with h1 h2
    · exact P.adapted t r r' h
    · rw [P.adapted k₀ r r' fun s hs => h s (by omega), g.adapted k₀ le_rfl r r' fun s hs => h s (by omega)]
    · exact g.adapted t (by omega) r r' h
  · intro t r
    have hv : ∀ u v i, Step G ((w u v).getVert i) ((w u v).getVert (i + 1)) := by
      intro u v i
      by_cases hi : i < (w u v).length
      · exact .inr ((w u v).adj_getVert_succ hi)
      · left
        rw [(w u v).getVert_of_length_le (by omega), (w u v).getVert_of_length_le (by omega)]
    by_cases h1 : t + 1 ≤ k₀
    · rw [ite_eq_left h1, ite_eq_left (by omega)]; exact P.legal t r
    rw [ite_eq_right h1]
    by_cases h2 : t + 1 ≤ k₀ + D
    · rw [ite_eq_left h2]
      have := hv (P.pos k₀ r) (g.y k₀ r) (t - k₀)
      rw [show t - k₀ + 1 = t + 1 - k₀ by omega] at this
      by_cases h3 : t ≤ k₀
      · obtain rfl : t = k₀ := by omega
        simpa using this
      · rw [ite_eq_right h3, ite_eq_left (by omega)]; exact this
    · rw [ite_eq_right h2]
      have hlast : t = k₀ + D → Step G (g.y k₀ r) (g.y (t + 1) r) := by
        rintro rfl
        rw [← hconst D le_rfl r]
        rcases g.jump (k₀ + D) (by omega) r with h | ⟨ω, h3, h4⟩
        · exact .inl h.symm
        · rw [h3, h4]; exact tgt_step hX _ _ _ _
      by_cases h3 : t ≤ k₀
      · rw [ite_eq_left h3]
        have hD0 : D = 0 := by omega
        have e : P.pos t r = g.y k₀ r := by
          have h4 := hw (P.pos k₀ r) (g.y k₀ r)
          rw [show t = k₀ by omega]
          exact SimpleGraph.Walk.eq_of_length_eq_zero (by omega : (w _ _).length = 0)
        rw [e]; exact hlast (by omega)
      rw [ite_eq_right h3]
      by_cases h4 : t ≤ k₀ + D
      · rw [ite_eq_left h4, SimpleGraph.Walk.getVert_of_length_le _ (by have := hw (P.pos k₀ r) (g.y k₀ r); omega)]
        exact hlast (by omega)
      · rw [ite_eq_right h4]
        rcases g.jump t (by omega) r with h | ⟨ω, h3, h4⟩
        · exact .inl h.symm
        · rw [h3, h4]; exact tgt_step hX _ _ _ _
  · intro t ht r; simp [ht]
  · intro t ht r
    dsimp only
    rw [ite_eq_right (by omega), ite_eq_right (by omega)]

/-- One cop makes `Q` attempts one after the other. -/
theorem attempts [Fintype V] [Nonempty Ω] {X : Ω → ℕ → V} (hX : ∀ ω t, Step G (X ω t) (X ω (t + 1)))
    (hG : G.Connected) {D : ℕ} (hD : ∀ u v, G.dist u v ≤ D) (L B c Q : ℕ) (hB : D + L / 2 + 1 ≤ B) :
    ∃ p : ℕ → Ω → ℝ, (∀ i ω, 0 < p i ω) ∧ (∀ i ω, p i ω ≤ 1) ∧
      (∀ i, ∑ ω, -Real.log (p i ω) ≤ cost X D L (c + i * B)) ∧
      ∃ P : Plan G, (#(univ.filter fun ω => ¬ P.Catches (X ω) (c + Q * B)) : ℝ) ≤
        ∑ ω, ∏ i ∈ range Q, (1 - p i ω) := by
  choose p h0 h1 h2 h3 using fun i : ℕ => attempt X D L (c + i * B)
  refine ⟨p, h0, h1, h2, ?_⟩
  obtain ⟨v₀⟩ : Nonempty V := ⟨X (Classical.arbitrary Ω) 0⟩
  have main : ∀ i ≤ Q, ∃ P : Plan G, ∑ ω, (if P.Catches (X ω) (c + i * B) then 0 else
      ∏ j ∈ Ico i Q, (1 - p j ω)) ≤ ∑ ω, ∏ j ∈ range Q, (1 - p j ω) := by
    intro i
    induction i with
    | zero =>
      intro _
      refine ⟨⟨fun _ _ => v₀, fun _ _ _ _ => rfl, fun _ _ => .inl rfl⟩, sum_le_sum fun ω _ => ?_⟩
      rw [range_eq_Ico]
      split_ifs
      · exact prod_nonneg fun j _ => by linarith [h1 j ω]
      · exact le_rfl
    | succ i ih =>
      intro hi
      obtain ⟨P, hP⟩ := ih (by omega)
      set v : Ω → ℝ := fun ω => if P.Catches (X ω) (c + i * B) then 0 else
        ∏ j ∈ Ico (i + 1) Q, (1 - p j ω) with hv
      have hv0 : ∀ ω, 0 ≤ v ω := fun ω => by
        rw [hv]; dsimp only; split_ifs
        · exact le_rfl
        · exact prod_nonneg fun j _ => by linarith [h1 j ω]
      obtain ⟨g, hg⟩ := h3 i v
      obtain ⟨P', ha, hb⟩ := extend hX hG hD P g
      refine ⟨P', le_trans ?_ hP⟩
      have e1 : ∑ ω, (if P.Catches (X ω) (c + i * B) then 0 else ∏ j ∈ Ico i Q, (1 - p j ω)) =
          ∑ ω, v ω - ∑ ω, v ω * p i ω := by
        rw [← sum_sub_distrib]
        refine sum_congr rfl fun ω _ => ?_
        rw [hv]; dsimp only
        split_ifs
        · ring
        · rw [prod_eq_prod_Ico_succ_bot (by omega)]; ring
      rw [e1]
      refine le_trans ?_ (sub_le_sub_left hg _)
      rw [← sum_sub_distrib]
      refine sum_le_sum fun ω _ => ?_
      have hmul : (i + 1) * B = i * B + B := by ring
      split_ifs with hc1 hc2 hc2
      · simp
      · simpa using hv0 ω
      · exfalso
        refine hc1 ⟨c + i * B + D + L / 2 + 1, by omega, ?_⟩
        rw [hb _ (by omega), hc2]
        exact hX ω _
      · rw [sub_zero, hv]; dsimp only
        rw [ite_eq_right]
        rintro ⟨t, ht, hs⟩
        exact hc1 ⟨t, by omega, by rw [ha t ht]; exact hs⟩
  obtain ⟨P, hP⟩ := main Q le_rfl
  refine ⟨P, le_trans (le_of_eq ?_) hP⟩
  rw [card_filter]
  push_cast
  refine sum_congr rfl fun ω _ => ?_
  by_cases h : P.Catches (X ω) (c + Q * B) <;> simp [h]

end Cops

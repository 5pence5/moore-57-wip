import Trans.Window
import Trans.Count

/-!
# Putting plans together
-/

open Finset
open scoped Classical

namespace Cops

variable {V : Type*} {G : SimpleGraph V}

/-- Follow `P` until time `t₀`, then go to `y` on a shortest path and stay there. -/
theorem goto (hG : G.Connected) (P : Plan G) (t₀ : ℕ) (y : (ℕ → V) → V)
    (hy : ∀ r r', (∀ s < t₀ + 1, r s = r' s) → y r = y r') :
    ∃ P' : Plan G, (∀ t ≤ t₀, ∀ r, P'.pos t r = P.pos t r) ∧
      ∀ r n, G.dist (P.pos t₀ r) (y r) ≤ n → ∀ t, t₀ + n ≤ t → P'.pos t r = y r := by
  refine ⟨⟨fun t r => if t ≤ t₀ then P.pos t r else along hG (P.pos t₀ r) (y r) (t - t₀), ?_, ?_⟩, ?_, ?_⟩
  · intro t r r' h
    split_ifs with h1
    · exact P.adapted t r r' h
    · rw [P.adapted t₀ r r' fun s hs => h s (by omega), hy r r' fun s hs => h s (by omega)]
  · intro t r
    by_cases h1 : t + 1 ≤ t₀
    · rw [ite_eq_left h1, ite_eq_left (by omega)]; exact P.legal t r
    · rw [ite_eq_right h1, show t + 1 - t₀ = t - t₀ + 1 by omega]
      by_cases h2 : t ≤ t₀
      · obtain rfl : t = t₀ := by omega
        rw [ite_eq_left le_rfl]
        have := along_step hG (P.pos t r) (y r) (t - t)
        rw [Nat.sub_self] at this ⊢
        rwa [along_zero] at this
      · rw [ite_eq_right h2]; exact along_step hG _ _ _
  · intro t ht r; simp [ht]
  · intro r n hn t ht
    dsimp only
    split_ifs with h1
    · obtain rfl : t = t₀ := by omega
      obtain rfl : n = 0 := by omega
      exact (hG.dist_eq_zero_iff).1 (by omega)
    · exact along_end hG (by omega)

/-- Follow `P` until time `t₀`, then a plan that may depend on the place and on the walk so far. -/
theorem switch' (P : Plan G) (t₀ : ℕ) (Q : V → (ℕ → Option V) → Plan G)
    (hQ : ∀ y h r, (Q y h).pos 0 r = y) :
    ∃ P' : Plan G, (∀ t ≤ t₀, ∀ r, P'.pos t r = P.pos t r) ∧
      ∀ t r, P'.pos (t₀ + t) r = (Q (P.pos t₀ r) (hist t₀ r)).pos t fun s => r (t₀ + s) := by
  refine ⟨⟨fun t r => if t ≤ t₀ then P.pos t r else
    (Q (P.pos t₀ r) (hist t₀ r)).pos (t - t₀) fun s => r (t₀ + s), ?_, ?_⟩, ?_, ?_⟩
  · intro t r r' h
    split_ifs with h1
    · exact P.adapted t r r' h
    · rw [P.adapted t₀ r r' fun s hs => h s (by omega), hist_eq.2 fun s hs => h s (by omega)]
      exact (Q _ _).adapted _ _ _ fun s hs => h _ (by omega)
  · intro t r
    by_cases h1 : t + 1 ≤ t₀
    · rw [ite_eq_left h1, ite_eq_left (by omega)]; exact P.legal t r
    · rw [ite_eq_right h1, show t + 1 - t₀ = t - t₀ + 1 by omega]
      have := (Q (P.pos t₀ r) (hist t₀ r)).legal (t - t₀) fun s => r (t₀ + s)
      by_cases h2 : t ≤ t₀
      · obtain rfl : t = t₀ := by omega
        rw [ite_eq_left le_rfl]
        rw [Nat.sub_self, hQ] at this
        rw [Nat.sub_self]; exact this
      · rw [ite_eq_right h2]; exact this
  · intro t ht r; simp [ht]
  · intro t r
    dsimp only
    split_ifs with h1
    · obtain rfl : t = 0 := by omega
      rw [hQ]; simp
    · rw [Nat.add_sub_cancel_left]

/-- The same, with less information. -/
theorem switch (P : Plan G) (t₀ : ℕ) (Q : V → (ℕ → Option V) → Plan G)
    (hQ : ∀ y h r, (Q y h).pos 0 r = y) :
    ∃ P' : Plan G, (∀ r, P'.pos 0 r = P.pos 0 r) ∧
      ∀ t r, P'.pos (t₀ + t) r = (Q (P.pos t₀ r) (hist t₀ r)).pos t fun s => r (t₀ + s) := by
  obtain ⟨P', h1, h2⟩ := switch' P t₀ Q hQ
  exact ⟨P', h1 0 (by omega), h2⟩

/-- From every vertex `x`, one cop can catch a proportion `p` of every family of walks of class `C` that
are within `r` of `x` at time `W`. This is `p(r; C) ≥ p` in the paper. -/
def Good (G : SimpleGraph V) (W r : ℕ) (C : (ℕ → V) → Prop) (p : ℝ) : Prop :=
  ∀ (x : V) (Ω : Type) [Fintype Ω] (X : Ω → ℕ → V), (∀ ω, C (X ω)) → (∀ ω, G.dist x (X ω W) ≤ r) →
    ∃ P : Plan G, (∀ r, P.pos 0 r = x) ∧
      p * Fintype.card Ω ≤ #(univ.filter fun ω => P.Catches (X ω) W)

/-- If a cop reaches, in time, a vertex close to where the robber will be at time `T + a`, for the walks in
`S`, then it can catch a proportion `p` of `S`. -/
theorem finish {Ω : Type} [Fintype Ω] {X : Ω → ℕ → V} {C : (ℕ → V) → Prop} {a r T : ℕ} {p : ℝ}
    (h : Good G a r C p) (P : Plan G) (S : Finset Ω) (hC : ∀ ω ∈ S, C fun t => X ω (T + t))
    (hS : ∀ ω ∈ S, G.dist (P.pos T (X ω)) (X ω (T + a)) ≤ r)  :
    ∃ P' : Plan G, (∀ r, P'.pos 0 r = P.pos 0 r) ∧
      p * #S ≤ #(univ.filter fun ω => P'.Catches (X ω) (T + a)) := by
  have hex : ∀ (y : V) (k : ℕ → Option V), ∃ Q : Plan G, (∀ r, Q.pos 0 r = y) ∧
      p * #(S.filter fun ω => hist T (X ω) = k ∧ P.pos T (X ω) = y) ≤
        #((S.filter fun ω => hist T (X ω) = k ∧ P.pos T (X ω) = y).filter
          fun ω => Q.Catches (fun t => X ω (T + t)) a) := by
    intro y k
    set S' := S.filter fun ω => hist T (X ω) = k ∧ P.pos T (X ω) = y with hS'
    obtain ⟨Q, h1, h2⟩ := h y {ω // ω ∈ S'} (fun ω t => X ω.1 (T + t))
      (fun ω => hC _ (mem_filter.1 ω.2).1)
      (fun ω => by
        have h3 := mem_filter.1 ω.2
        have := hS _ h3.1
        rwa [h3.2.2] at this)
    refine ⟨Q, h1, ?_⟩
    rw [Fintype.card_coe] at h2
    refine h2.trans ?_
    rw [← card_map (Function.Embedding.subtype _)]
    refine Nat.cast_le.2 (card_le_card fun ω hω => ?_)
    obtain ⟨ω', h3, rfl⟩ := mem_map.1 hω
    exact mem_filter.2 ⟨ω'.2, (mem_filter.1 h3).2⟩
  choose Q hQ1 hQ2 using hex
  obtain ⟨P', h1, h2⟩ := switch P T Q hQ1
  refine ⟨P', h1, ?_⟩
  have hfib := card_eq_sum_card_fiberwise (s := S) (t := S.image fun ω => hist T (X ω))
    (f := fun ω => hist T (X ω)) fun ω hω => mem_image_of_mem _ hω
  set Ct := S.filter fun ω => P'.Catches (X ω) (T + a) with hCt
  have hfib' := card_eq_sum_card_fiberwise (s := Ct) (t := S.image fun ω => hist T (X ω))
    (f := fun ω => hist T (X ω)) fun ω hω => mem_image_of_mem _ (mem_filter.1 hω).1
  have hle : (#Ct : ℝ) ≤ #(univ.filter fun ω => P'.Catches (X ω) (T + a)) :=
    Nat.cast_le.2 (card_le_card (filter_subset_filter _ (subset_univ _)))
  refine le_trans ?_ hle
  rw [hfib, hfib']
  push_cast
  rw [mul_sum]
  refine sum_le_sum fun k hk => ?_
  obtain ⟨ω₀, h0, rfl⟩ := mem_image.1 hk
  have hpos : ∀ ω, hist T (X ω) = hist T (X ω₀) → P.pos T (X ω) = P.pos T (X ω₀) := fun ω h =>
    P.adapted _ _ _ (hist_eq.1 h)
  have e1 : (S.filter fun ω => hist T (X ω) = hist T (X ω₀)) =
      S.filter fun ω => hist T (X ω) = hist T (X ω₀) ∧ P.pos T (X ω) = P.pos T (X ω₀) :=
    filter_congr fun ω _ => ⟨fun h => ⟨h, hpos ω h⟩, fun h => h.1⟩
  rw [e1]
  refine (hQ2 _ _).trans (Nat.cast_le.2 (card_le_card fun ω hω => ?_))
  obtain ⟨h3, t, ht, h4⟩ := mem_filter.1 hω
  obtain ⟨h5, h6, h7⟩ := mem_filter.1 h3
  refine mem_filter.2 ⟨mem_filter.2 ⟨h5, T + t, by omega, ?_⟩, h6⟩
  rw [h2, h6, h7]; exact h4

/-- The law of large entropies: if the average cost is at most `F`, the average chance is at least `e^{-F}`. -/
lemma jensen_exp {Ω : Type*} [Fintype Ω] [Nonempty Ω] (q : Ω → ℝ) (hq : ∀ ω, 0 < q ω) {F : ℝ}
    (h : ∑ ω, -Real.log (q ω) ≤ Fintype.card Ω * F) :
    Fintype.card Ω * Real.exp (-F) ≤ ∑ ω, q ω := by
  have hN : (0 : ℝ) < Fintype.card Ω := by exact_mod_cast Fintype.card_pos
  have h1 := jensen_log univ q (fun ω _ => hq ω) univ_nonempty
  rw [card_univ] at h1
  have hs : 0 < ∑ ω, q ω := sum_pos (fun ω _ => hq ω) univ_nonempty
  have h2 : -F ≤ Real.log ((Fintype.card Ω : ℝ)⁻¹ * ∑ ω, q ω) := by
    refine le_trans ?_ h1
    rw [le_inv_mul_iff₀ hN]
    rw [sum_neg_distrib] at h
    linarith
  have h3 := (Real.le_log_iff_exp_le (by positivity)).1 h2
  rwa [le_inv_mul_iff₀ hN] at h3

end Cops

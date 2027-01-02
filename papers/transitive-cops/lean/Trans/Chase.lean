import Trans.Plans

/-!
# One attempt in stages

Stage `k` ends at time `v + k B`. In stage `k` the cop guesses the target `b - k`, knowing the walk up to
the end of the stage before.
-/

open Finset
open scoped Classical

namespace Cops

/-- The number of positions known when stage `k` begins. -/
def stg (v B k : ℕ) : ℕ := if k = 0 then 1 else v + (k - 1) * B + 1

/-- The index of the target at time `i`. -/
def tau (v B b i : ℕ) : ℕ := b - (i - v + B - 1) / B

lemma stg_succ {v B : ℕ} (k : ℕ) : stg v B (k + 1) = v + k * B + 1 := by simp [stg]

lemma stg_pos (v B k : ℕ) : 1 ≤ stg v B k := by unfold stg; split_ifs <;> omega

lemma stg_mono {v B : ℕ} : Monotone (stg v B) := by
  refine monotone_nat_of_le_succ fun k => ?_
  rw [stg_succ]
  cases k with
  | zero => simp [stg]
  | succ k => rw [stg_succ]; nlinarith

lemma tau_eq {v B : ℕ} (hB : 0 < B) (b : ℕ) {k i : ℕ} (h1 : stg v B k ≤ i) (h2 : i < stg v B (k + 1)) :
    tau v B b i = b - k := by
  unfold tau
  congr 1
  rw [stg_succ] at h2
  cases k with
  | zero => exact Nat.div_eq_of_lt (by omega)
  | succ k =>
    rw [stg_succ] at h1
    have e : (k + 1) * B = k * B + B := by ring
    refine Nat.div_eq_of_lt_le ?_ ?_
    · rw [e]; omega
    · have e' : (k + 1 + 1) * B = k * B + B + B := by ring
      rw [e']; omega

variable {Ω V : Type*} [Fintype Ω] {G : SimpleGraph V} (X Z : Ω → ℕ → V)

lemma gam_block (τ : ℕ → ℕ) (c s L : ℕ) (h : ∀ i, s ≤ i → i < s + L → τ i = c) :
    ∑ i ∈ range L, gamZ X Z (s + i) (τ (s + i)) = ent X Z s c - ent X Z (s + L) c := by
  induction L with
  | zero => simp
  | succ L ih =>
    rw [sum_range_succ, ih fun i h1 h2 => h i h1 (by omega), h (s + L) (by omega) (by omega), gamZ_ent]
    rw [show s + (L + 1) = s + L + 1 by omega]; ring

lemma stage_cost {v B : ℕ} (hB : 0 < B) (b n : ℕ) :
    ∑ i ∈ range (stg v B n - 1), gamZ X Z (1 + i) (tau v B b (1 + i)) =
      ∑ k ∈ range n, (ent X Z (stg v B k) (b - k) - ent X Z (stg v B (k + 1)) (b - k)) := by
  induction n with
  | zero => simp [stg]
  | succ n ih =>
    have h1 := stg_pos v B n
    have h2 : stg v B n ≤ stg v B (n + 1) := stg_mono (Nat.le_succ n)
    rw [sum_range_succ, ← ih, show stg v B (n + 1) - 1 =
      (stg v B n - 1) + (stg v B (n + 1) - stg v B n) by omega, sum_range_add]
    congr 1
    have := gam_block X Z (tau v B b) (b - n) (stg v B n) (stg v B (n + 1) - stg v B n)
      fun i h3 h4 => tau_eq hB b h3 (by omega)
    rw [show stg v B n + (stg v B (n + 1) - stg v B n) = stg v B (n + 1) by omega] at this
    rw [← this]
    refine sum_congr rfl fun i _ => ?_
    rw [show 1 + (stg v B n - 1 + i) = stg v B n + i by omega]

omit [Fintype Ω] in
/-- The cop can be at its guess of stage `n` from time `v + n B` on. -/
theorem chase {Z : Ω → ℕ → V} (hG : G.Connected) {v B b : ℕ} (hv : 0 < v) (hB : 0 < B) (x : V)
    (hx : ∀ ω, G.dist x (Z ω b) ≤ v) (hZ : ∀ ω j, G.dist (Z ω (j + 1)) (Z ω j) ≤ B)
    (g : GuessZ Z (tau v B b) 1) (n : ℕ) :
    ∃ P : Plan G, (∀ r, P.pos 0 r = x) ∧
      ∀ r t, v + n * B ≤ t → P.pos t r = g.y (stg v B n) r := by
  induction n with
  | zero =>
    obtain ⟨P, h1, h2⟩ := goto hG ⟨fun _ _ => x, fun _ _ _ _ => rfl, fun _ _ => .inl rfl⟩ 0 (g.y 1)
      (fun r r' h => g.adapted 1 le_rfl r r' h)
    refine ⟨P, fun r => h1 0 le_rfl r, fun r t ht => ?_⟩
    have h3 := h2 r v ?_ t (by omega)
    · simpa [stg] using h3
    · obtain ⟨ω, hω⟩ := g.init r
      rw [hω]
      have : tau v B b 1 = b := by
        have := tau_eq (v := v) hB b (k := 0) (i := 1) (by simp [stg]) (by rw [stg_succ]; omega)
        simpa using this
      rw [this]; exact hx ω
  | succ n ih =>
    obtain ⟨P, h1, h2⟩ := ih
    obtain ⟨P', h3, h4⟩ := goto hG P (v + n * B) (g.y (stg v B (n + 1)))
      (fun r r' h => g.adapted _ (stg_pos _ _ _) r r' (by rw [stg_succ]; exact h))
    refine ⟨P', fun r => by rw [h3 0 (by omega), h1], fun r t ht => ?_⟩
    have e : (n + 1) * B = n * B + B := by ring
    refine h4 r B ?_ t (by omega)
    rw [h2 r _ le_rfl]
    -- the guess does not change within a stage
    have hc : ∀ L, stg v B n + L < stg v B (n + 1) → g.y (stg v B n + L) r = g.y (stg v B n) r := by
      intro L
      induction L with
      | zero => intro _; rfl
      | succ L ih =>
        intro hL
        rw [← ih (by omega), ← add_assoc]
        have hp := stg_pos v B n
        rcases g.jump (stg v B n + L) (by omega) r with h | ⟨ω, h5, h6⟩
        · exact h
        · rw [h5, h6, tau_eq hB b (k := n) (by omega) (by omega),
            tau_eq hB b (k := n) (by omega) (by omega)]
    have hm : stg v B n ≤ stg v B (n + 1) := stg_mono (Nat.le_succ n)
    have hp := stg_pos v B n
    rcases hm.lt_or_eq with hlt | heq
    · have h5 := hc (stg v B (n + 1) - 1 - stg v B n) (by omega)
      rw [show stg v B n + (stg v B (n + 1) - 1 - stg v B n) = stg v B (n + 1) - 1 by omega] at h5
      rw [← h5]
      have h6 := g.jump (stg v B (n + 1) - 1) (by omega) r
      rw [show stg v B (n + 1) - 1 + 1 = stg v B (n + 1) by omega] at h6
      rcases h6 with h | ⟨ω, h7, h8⟩
      · rw [h]; simp
      · rw [h7, h8, tau_eq hB b (k := n) (by omega) (by omega),
          tau_eq hB b (k := n + 1) le_rfl (by rw [stg_succ, stg_succ, e]; omega)]
        by_cases hbn : n < b
        · have := hZ ω (b - (n + 1))
          rwa [show b - (n + 1) + 1 = b - n by omega] at this
        · rw [show b - (n + 1) = b - n by omega]; simp
    · rw [heq]; simp

end Cops

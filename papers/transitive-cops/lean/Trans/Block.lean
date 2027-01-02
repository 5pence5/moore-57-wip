import Cops.Game

/-!
# Plans that move in blocks, and plans lifted from a quotient graph
-/

open Finset
open scoped Classical

namespace Cops

variable {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}

lemma Step.dist_le {a b : V} (h : Step G a b) : G.dist a b ≤ 1 := by
  rcases h with rfl | h
  · simp
  · exact (SimpleGraph.dist_eq_one_iff_adj.2 h).le

/-- A robber walk moves at most `n` in `n` steps. -/
lemma dist_walk (hG : G.Connected) {r : ℕ → V} (hr : ∀ t, Step G (r t) (r (t + 1))) (s n : ℕ) :
    G.dist (r s) (r (s + n)) ≤ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    have := hG.dist_triangle (u := r s) (v := r (s + n)) (w := r (s + (n + 1)))
    have h := (hr (s + n)).dist_le
    rw [show s + n + 1 = s + (n + 1) by omega] at h
    omega

/-- A point of a fixed shortest path. -/
noncomputable def along (hG : G.Connected) (a b : V) (i : ℕ) : V :=
  (hG.exists_walk_length_eq_dist a b).choose.getVert i

lemma along_zero (hG : G.Connected) (a b : V) : along hG a b 0 = a := by simp [along]

lemma along_end (hG : G.Connected) {a b : V} {i : ℕ} (h : G.dist a b ≤ i) : along hG a b i = b := by
  unfold along
  exact SimpleGraph.Walk.getVert_of_length_le _
    (by rw [(hG.exists_walk_length_eq_dist a b).choose_spec]; exact h)

lemma along_step (hG : G.Connected) (a b : V) (i : ℕ) :
    Step G (along hG a b i) (along hG a b (i + 1)) := by
  unfold along
  set w := (hG.exists_walk_length_eq_dist a b).choose
  by_cases hi : i < w.length
  · exact .inr (w.adj_getVert_succ hi)
  · left; rw [w.getVert_of_length_le (by omega), w.getVert_of_length_le (by omega)]

/-- A cop can visit, at the times `m, 2m, 3m, ...`, vertices `p 0, p 1, ...` at mutual distance at most
`m`, if each `p j` depends on the walk up to time `j m` only. The walk takes place on any type. -/
theorem blockPlan {U : Type*} (hG : G.Connected) {m : ℕ} (hm : 0 < m) (p : ℕ → (ℕ → U) → V)
    (h0 : ∀ r r', p 0 r = p 0 r') (had : ∀ j r r', (∀ s ≤ j * m, r s = r' s) → p j r = p j r')
    (hd : ∀ j r, G.dist (p j r) (p (j + 1) r) ≤ m) :
    ∃ q : ℕ → (ℕ → U) → V, (∀ t r r', (∀ s < t, r s = r' s) → q t r = q t r') ∧
      (∀ t r, Step G (q t r) (q (t + 1) r)) ∧ (∀ r, q 0 r = p 0 r) ∧ ∀ j r, q ((j + 1) * m) r = p j r := by
  have key : ∀ j s, s < m → (j * m + s) / m = j ∧ (j * m + s) % m = s := by
    intro j s hs
    rw [mul_comm j m, Nat.mul_add_div hm, Nat.div_eq_of_lt hs, Nat.mul_add_mod, Nat.mod_eq_of_lt hs]
    simp
  -- the index `0` is used for the time before `m`
  set P : ℕ → (ℕ → U) → V := fun i r => p (i - 1) r with hP
  have hPd : ∀ i r, G.dist (P i r) (P (i + 1) r) ≤ m := by
    intro i r
    cases i with
    | zero => simp [hP]
    | succ i => simpa [hP] using hd i r
  set q : ℕ → (ℕ → U) → V := fun t r => along hG (P (t / m) r) (P (t / m + 1) r) (t % m) with hq
  have hqs : ∀ i s r, s ≤ m → q (i * m + s) r = along hG (P i r) (P (i + 1) r) s := by
    intro i s r hs
    rcases hs.lt_or_eq with h | rfl
    · rw [hq]; dsimp only; rw [(key i s h).1, (key i s h).2]
    · rw [along_end hG (hPd i r), show i * s + s = (i + 1) * s + 0 by ring, hq]
      dsimp only
      rw [(key (i + 1) 0 hm).1, (key (i + 1) 0 hm).2, along_zero]
  have hdm : ∀ t, t = t / m * m + t % m := fun t => by rw [mul_comm]; exact (Nat.div_add_mod t m).symm
  have hlt : ∀ t, t % m < m := fun t => Nat.mod_lt _ hm
  refine ⟨q, fun t r r' h => ?_, fun t r => ?_, fun r => ?_, fun j r => ?_⟩
  · have ht := hdm t
    rw [ht, hqs _ _ _ (hlt t).le, hqs _ _ _ (hlt t).le]
    have e1 : P (t / m) r = P (t / m) r' := by
      rcases Nat.eq_zero_or_pos (t / m) with h1 | h1
      · rw [h1]; exact h0 _ _
      · refine had _ _ _ fun s hs => h s ?_
        have : (t / m - 1) * m + m = t / m * m := by
          obtain ⟨c, hc⟩ := Nat.exists_eq_succ_of_ne_zero h1.ne'
          rw [hc]; simp; ring
        omega
    rcases Nat.eq_zero_or_pos (t % m) with h1 | h1
    · rw [h1, along_zero, along_zero, e1]
    · have e2 : P (t / m + 1) r = P (t / m + 1) r' := by
        refine had _ _ _ fun s hs => h s ?_
        simp only [Nat.add_sub_cancel] at hs
        omega
      rw [e1, e2]
  · have ht := hdm t
    have := hlt t
    rw [show t + 1 = t / m * m + (t % m + 1) by omega, hqs _ _ _ (by omega)]
    conv_lhs => rw [ht, hqs _ _ _ (by omega)]
    exact along_step _ _ _ _
  · have := hqs 0 0 r (by omega)
    simp only [Nat.zero_mul, Nat.zero_add] at this
    rw [this, along_zero]
  · have := hqs (j + 1) 0 r (by omega)
    rw [add_zero] at this
    rw [this, along_zero]; simp [hP]

/-- The same without a condition on the distances: the cop keeps to the vertices `p j` as long as they
are close enough. -/
theorem blockPlan' {U : Type*} (hG : G.Connected) {m : ℕ} (hm : 0 < m) (p : ℕ → (ℕ → U) → V)
    (h0 : ∀ r r', p 0 r = p 0 r') (had : ∀ j r r', (∀ s ≤ j * m, r s = r' s) → p j r = p j r') :
    ∃ q : ℕ → (ℕ → U) → V, (∀ t r r', (∀ s < t, r s = r' s) → q t r = q t r') ∧
      (∀ t r, Step G (q t r) (q (t + 1) r)) ∧ (∀ r, q 0 r = p 0 r) ∧
      ∀ r, (∀ j, G.dist (p j r) (p (j + 1) r) ≤ m) → ∀ j, q ((j + 1) * m) r = p j r := by
  let p' : ℕ → (ℕ → U) → V := fun j r =>
    Nat.rec (p 0 r) (fun j x => if G.dist x (p (j + 1) r) ≤ m then p (j + 1) r else x) j
  have e : ∀ j r, p' (j + 1) r =
      if G.dist (p' j r) (p (j + 1) r) ≤ m then p (j + 1) r else p' j r := fun _ _ => rfl
  obtain ⟨q, h1, h2, h2', h3⟩ := blockPlan hG hm p' h0 (fun j r r' h => by
    induction j with
    | zero => exact h0 _ _
    | succ j ih =>
      rw [e, e, ih fun s hs => h s (hs.trans (Nat.mul_le_mul_right _ (by omega))), had (j + 1) r r' h])
    (fun j r => by rw [e]; split_ifs with h <;> simp [h])
  refine ⟨q, h1, h2, h2', fun r hr j => ?_⟩
  rw [h3]
  induction j with
  | zero => rfl
  | succ j ih => rw [e, ih, ite_eq_left (hr j)]

/-- A plan on a quotient lifts to a plan on the graph. -/
theorem liftPlan {U : Type*} (π : V → W) (hl : ∀ x w, H.Adj (π x) w → ∃ y, G.Adj x y ∧ π y = w)
    (q : ℕ → (ℕ → U) → W) (had : ∀ t r r', (∀ s < t, r s = r' s) → q t r = q t r')
    (hs : ∀ t r, Step H (q t r) (q (t + 1) r)) (x₀ : V) (hx : ∀ r, q 0 r = π x₀) :
    ∃ p : ℕ → (ℕ → U) → V, (∀ t r r', (∀ s < t, r s = r' s) → p t r = p t r') ∧
      (∀ t r, Step G (p t r) (p (t + 1) r)) ∧ (∀ r, p 0 r = x₀) ∧ ∀ t r, π (p t r) = q t r := by
  have hl' : ∀ x w, ∃ y, Step H (π x) w → Step G x y ∧ π y = w := by
    intro x w
    by_cases h : Step H (π x) w
    · rcases h with h | h
      · exact ⟨x, fun _ => ⟨.inl rfl, h⟩⟩
      · obtain ⟨y, h1, h2⟩ := hl x w h
        exact ⟨y, fun _ => ⟨.inr h1, h2⟩⟩
    · exact ⟨x, fun h' => absurd h' h⟩
  choose f hf using hl'
  let p : ℕ → (ℕ → U) → V := fun t r => Nat.rec x₀ (fun t x => f x (q (t + 1) r)) t
  have hp : ∀ t r, p (t + 1) r = f (p t r) (q (t + 1) r) := fun _ _ => rfl
  have hπ : ∀ t r, π (p t r) = q t r := by
    intro t r
    induction t with
    | zero => exact (hx r).symm
    | succ t ih => rw [hp]; exact (hf _ _ (by rw [ih]; exact hs t r)).2
  refine ⟨p, fun t r r' h => ?_, fun t r => ?_, fun _ => rfl, hπ⟩
  · induction t with
    | zero => rfl
    | succ t ih => rw [hp, hp, ih fun s hs => h s (by omega), had (t + 1) r r' h]
  · rw [hp]; exact (hf _ _ (by rw [hπ]; exact hs t r)).1

end Cops

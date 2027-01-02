import Digraph.Near
import Digraph.Squads

/-! # Junctions at distance at most `2 ^ J` times the shortest road -/

namespace Chase
open Finset

section Stages
variable {V : Type} [Fintype V] [DecidableEq V]

open Classical in
/-- Everything within distance `t` of `S`, for a distance `δ`. -/
noncomputable def nb (δ : V → V → ℕ) (t : ℕ) (S : Finset V) : Finset V := univ.filter fun v => ∃ u ∈ S, δ u v ≤ t

lemma exists_core (δ : V → V → ℕ) (k t : ℕ) (A : Finset V) : ∃ S ⊆ A, #(nb δ t S) ≤ k * #S ∧
    ∀ S' ⊆ A, #(nb δ t S') ≤ k * #S' → #S' ≤ #S := by
  classical
  obtain ⟨S, hS, hmax⟩ := exists_max_image (A.powerset.filter fun S => #(nb δ t S) ≤ k * #S) (fun S => #S)
    ⟨∅, mem_filter.2 ⟨empty_mem_powerset _, by simp [nb]⟩⟩
  rw [mem_filter, mem_powerset] at hS
  exact ⟨S, hS.1, hS.2, fun S' h1 h2 => hmax S' (mem_filter.2 ⟨mem_powerset.2 h1, h2⟩)⟩

/-- A largest subset that does not expand. -/
noncomputable def core (δ : V → V → ℕ) (k t : ℕ) (A : Finset V) : Finset V := (exists_core δ k t A).choose

/-- Where the robber can first be at a junction at a time `≥ 2 ^ i m`. `F p` are the free moves at `p`. -/
noncomputable def stage (δ : V → V → ℕ) (k m : ℕ) (F : V → Finset V) (q : V) : ℕ → Finset V
  | 0 => F q
  | i + 1 => core δ k (2 ^ i * m) (stage δ k m F q i) ∪
      (nb δ (2 ^ i * m) (core δ k (2 ^ i * m) (stage δ k m F q i))).biUnion F

variable (δ : V → V → ℕ) (k m : ℕ) (F : V → Finset V) (q : V)

lemma core_sub (t : ℕ) (A : Finset V) : core δ k t A ⊆ A := (exists_core δ k t A).choose_spec.1

lemma core_nb (t : ℕ) (A : Finset V) : #(nb δ t (core δ k t A)) ≤ k * #(core δ k t A) :=
  (exists_core δ k t A).choose_spec.2.1

lemma stage_card {s : ℕ} (hk : 1 ≤ k) (hF : ∀ p, #(F p) ≤ s) : ∀ i, #(stage δ k m F q i) ≤ s * (k * (s + 1)) ^ i
  | 0 => by simpa [stage] using hF q
  | i + 1 => by
    obtain ⟨S, hS⟩ : ∃ S, S = core δ k (2 ^ i * m) (stage δ k m F q i) := ⟨_, rfl⟩
    have h1 : #S ≤ s * (k * (s + 1)) ^ i := hS ▸ (card_le_card (core_sub _ _ _ _)).trans (stage_card hk hF i)
    have h2 : #((nb δ (2 ^ i * m) S).biUnion F) ≤ (k * #S) * s :=
      (card_biUnion_le_card_mul _ _ _ fun p _ => hF p).trans (Nat.mul_le_mul_right _ (hS ▸ core_nb _ _ _ _))
    calc #(stage δ k m F q (i + 1)) ≤ #S + k * #S * s := by
          rw [stage, ← hS]; exact (card_union_le _ _).trans (by omega)
      _ ≤ k * #S + k * #S * s := by nlinarith
      _ = #S * (k * (s + 1)) := by ring
      _ ≤ s * (k * (s + 1)) ^ i * (k * (s + 1)) := Nat.mul_le_mul_right _ h1
      _ = _ := by rw [pow_succ]; ring

end Stages

section Main
variable {P : Type} {H : SimpleGraph P} {B : Set P} [Fintype B]

/-- **Theorem B.** All vertices outside `B` have exactly two neighbours, `n = |B|`. Every road between
junctions has at least `m` edges, and any two junctions are at distance at most `2 ^ J m`. If `κ ≥ 2` and
`κ ^ (2 J + 2) ≤ n`, then `((5 J + 9) / (κ - 1)) n ln n + J + 3` cops win. There is no bound on the lengths of
the roads. -/
theorem stages_copsWin [Fintype P] (hH : H.Connected) (h2 : TwoNbrs H B) {W : ℕ} (hW : RoadsLe H B W)
    (hB : B.Nonempty) {m J : ℕ} (hm : ∀ L p v, p ∈ B → Road H B L p v → m ≤ L)
    (hD : ∀ u ∈ B, ∀ v ∈ B, H.dist u v ≤ 2 ^ J * m) {κ : ℕ} (hκ : 2 ≤ κ)
    (hκn : κ ^ (2 * J + 2) ≤ Fintype.card B) {I : Type} [Fintype I]
    (hI : (5 * J + 9) / (κ - 1 : ℝ) * (Fintype.card B * Real.log (Fintype.card B)) + J + 3 ≤ (Fintype.card I : ℝ)) :
    CopsWin (fun a b => a = b ∨ H.Adj a b) I := by
  classical
  obtain ⟨b, hb⟩ := hB
  have : Nonempty B := ⟨⟨b, hb⟩⟩
  have hn2 : 2 ≤ Fintype.card B := hκ.trans ((Nat.le_self_pow (by omega) κ).trans hκn)
  have hm0 : 0 < m := by
    obtain ⟨u, v, huv⟩ := Fintype.exists_pair_of_one_lt_card (α := B) hn2
    have h3 := hH.pos_dist_of_ne (fun h => huv (Subtype.ext h))
    have h4 := hD _ u.2 _ v.2
    exact Nat.pos_of_ne_zero fun h => by subst h; omega
  have hκ1 : (0 : ℝ) < κ - 1 := by have : (2 : ℝ) ≤ κ := by exact_mod_cast hκ
                                   linarith
  have hs1 : ((κ - 1 : ℕ) : ℝ) = κ - 1 := by rw [Nat.cast_sub (by omega), Nat.cast_one]
  have hlog : 0 ≤ Real.log (Fintype.card B) := Real.log_natCast_nonneg _
  obtain ⟨C, hC, hfree⟩ := exists_guards (Jn H B) (len H B) (κ - 1)
    (⌊4 * Fintype.card B / (κ - 1 : ℕ) * Real.log (Fintype.card B)⌋₊ + 1) (by omega) (by
      push_cast; exact Nat.lt_floor_add_one _)
  set F := free (Jn H B) (len H B) C with hF
  let δ : B → B → ℕ := fun u v => H.dist (u : P) v
  let A : B → ℕ → Finset B := stage δ κ m F
  let S : B → ℕ → Finset B := fun q i => core δ κ (2 ^ i * m) (A q i)
  obtain ⟨r, hr⟩ : ∃ r, r = ⌈5 * Fintype.card B * Real.log (Fintype.card B) / (κ - 1 : ℝ)⌉₊ := ⟨_, rfl⟩
  have hr1 : 5 * Fintype.card B * Real.log (Fintype.card B) ≤ (κ - 1 : ℝ) * r := by
    have := Nat.le_ceil (5 * Fintype.card B * Real.log (Fintype.card B) / (κ - 1 : ℝ))
    rw [← hr, div_le_iff₀ hκ1] at this
    linarith
  have hsq := fun i : ℕ => exists_squad hn2 (fun _ u v => δ u v ≤ 2 ^ i * m) (fun q => A q i) (fun q => S q i)
    (k := κ) (by omega) hr1 (fun q => core_sub _ _ _ _) (fun q => by
      convert core_nb δ κ (2 ^ i * m) (A q i) using 2; ext; simp [nb, S])
    (fun q S' h1 h3 => (exists_core δ κ (2 ^ i * m) (A q i)).choose_spec.2.2 S' h1 (by
      convert h3 using 2; ext; simp [nb]))
  choose R f hf1 hf2 using hsq
  let Jx : Type := C ⊕ (Fin (J + 1) × Fin r)
  let h : Jx → P := Sum.elim (fun c => (c.1 : P)) (fun x => (R x.1 x.2 : P))
  have hwin : CopsWin (Mv H) (Option Jx) := by
    refine settle hH h2 hW ⟨b, hb⟩ h fun n hn z q₀ p ht hl hp => ?_
    set q : B := ⟨p, hp⟩ with hq
    -- targets of the squads
    have htar : ∀ (i : Fin (J + 1)) (j : Fin r), ∃ a : B, ∀ a' ∈ A q i \ S q i, f i q a' = some j → a = a' :=
      fun i j => by
        by_cases hex : ∃ a' ∈ A q i \ S q i, f i q a' = some j
        · obtain ⟨a, ha, ha'⟩ := hex
          exact ⟨a, fun a' h1 h3 => hf2 i q a ha a' h1 (ha'.trans h3.symm)⟩
        · push Not at hex
          exact ⟨q, fun a' h1 h3 => absurd h3 (hex a' h1)⟩
    choose g hg using htar
    let c : ℕ → Jx → P := fun t => Sum.elim (fun c => (c.1 : P)) (fun x => go hH (R x.1 x.2 : P) (g x.1 x.2) t)
    have hc0 : c 0 = h := by funext j; cases j <;> simp [c, h, go_zero]
    have := routes (B := B) hn c (fun t j => by
      cases j with
      | inl _ => exact Or.inl rfl
      | inr j => exact go_step hH _ _ t) ht hl fun σ hσ h3 h4 => by
        by_contra! hno
        -- a move from a junction is free
        have F1 : ∀ t (ht : σ (t + 1) ∈ B), ∃ r, ∃ hv : σ (t + 1 + r + 1) ∈ B, m ≤ r + 1 ∧
            (⟨_, hv⟩ : B) ∈ F ⟨_, ht⟩ ∧ ∀ j < r, σ (t + 1 + 1 + j) ∉ B := fun t htB => by
          obtain ⟨r, _, v, ha⟩ := hW _ _ (hσ (t + 1)).1
          obtain ⟨h5, h6, h7⟩ := hσ.arrive h2 r (t + 1) ha
          have h5' : σ (t + 1 + r + 1) = v := by rw [← h5]; congr 1; omega
          have hroad : Road H B (r + 1) (σ (t + 1)) (σ (t + 1 + r + 1)) :=
            ⟨r, _, rfl, (hσ (t + 1)).1, h5' ▸ ha⟩
          refine ⟨r, h5' ▸ h6, hm _ _ _ htB hroad, ?_, h7⟩
          by_contra hfr
          obtain ⟨c', hc', h8⟩ := guarded (p := ⟨_, htB⟩) (v := ⟨_, h5' ▸ h6⟩) hroad hfr
          obtain ⟨z', hz', hw⟩ := hno (t + 1)
          exact hw (chase hH h2 hn r hz' (hσ (t + 1)).1 ha ⟨Sum.inl ⟨c', hc'⟩, h5' ▸ h8⟩)
        -- no robber where a squad waits
        have F2 : ∀ i ≤ J, ∀ t (ht : σ (t + 1) ∈ B), 2 ^ i * m ≤ t → (⟨_, ht⟩ : B) ∈ A q i → (⟨_, ht⟩ : B) ∈ S q i :=
          fun i hi t htB hti hA => by
            by_contra hS
            obtain ⟨j, h5, h6⟩ := hf1 i q _ (mem_sdiff.2 ⟨hA, hS⟩)
            have h7 := hg ⟨i, by omega⟩ j _ (mem_sdiff.2 ⟨hA, hS⟩) h5
            obtain ⟨z', hz', hw⟩ := hno t
            refine hw ⟨0, some (Sum.inr (⟨i, by omega⟩, j)), ?_⟩
            show go hH (R i j : P) (g ⟨i, by omega⟩ j) t = σ (t + 1)
            rw [h7]
            refine go_end hH ?_
            rw [SimpleGraph.dist_comm]
            exact h6.trans hti
        have key : ∀ i ≤ J, ∃ t, ∃ ht : σ (t + 1) ∈ B, 2 ^ i * m ≤ t ∧ (⟨_, ht⟩ : B) ∈ S q i ∧
            ∀ t' < t, 2 ^ i * m ≤ t' → σ (t' + 1) ∉ B := fun i => by
          induction i with
          | zero =>
            intro hi
            have h0 : σ (0 + 1) ∈ B := by rw [zero_add, h4]; exact hp
            obtain ⟨r, hv, h5, h6, h7⟩ := F1 0 h0
            have h8 : (⟨_, h0⟩ : B) = q := Subtype.ext h4
            rw [h8] at h6
            have e : 0 + 1 + r + 1 = (r + 1) + 1 := by omega
            have hv' : σ (r + 1 + 1) ∈ B := e ▸ hv
            have h6' : (⟨_, hv'⟩ : B) ∈ F q := by convert h6 using 3; omega
            refine ⟨r + 1, hv', by simpa using h5, F2 0 hi _ hv' (by simpa using h5) h6', fun t' ht' h9 => ?_⟩
            rcases Nat.eq_zero_or_pos t' with rfl | h10
            · omega
            · have := h7 (t' - 1) (by omega)
              rwa [show 0 + 1 + 1 + (t' - 1) = t' + 1 by omega] at this
          | succ i ih =>
            intro hi
            obtain ⟨t, htB, h5, h6, h7⟩ := ih (by omega)
            have hdouble : 2 ^ (i + 1) * m = 2 ^ i * m + 2 ^ i * m := by rw [pow_succ]; ring
            by_cases hlt : 2 ^ (i + 1) * m ≤ t
            · exact ⟨t, htB, hlt, F2 (i + 1) hi t htB hlt (mem_union_left _ h6), fun t' h8 h9 =>
                h7 t' h8 (by omega)⟩
            · -- the last junction before the time `2 ^ (i+1) m`
              obtain ⟨u, ⟨hu1, hu2, huB⟩, humax⟩ : ∃ u, (t ≤ u ∧ u < 2 ^ (i + 1) * m ∧ σ (u + 1) ∈ B) ∧
                  ∀ u', u < u' → ¬ (t ≤ u' ∧ u' < 2 ^ (i + 1) * m ∧ σ (u' + 1) ∈ B) := by
                let U := (range (2 ^ (i + 1) * m)).filter fun u => t ≤ u ∧ σ (u + 1) ∈ B
                have hU : U.Nonempty := ⟨t, by simp only [U, mem_filter, mem_range]; exact ⟨by omega, le_rfl, htB⟩⟩
                have h8 := U.max'_mem hU
                simp only [U, mem_filter, mem_range] at h8
                refine ⟨U.max' hU, ⟨h8.2.1, h8.1, h8.2.2⟩, fun u' h9 h10 => ?_⟩
                exact absurd (U.le_max' u' (by simp only [U, mem_filter, mem_range]; exact ⟨h10.2.1, h10.1, h10.2.2⟩))
                  (by omega)
              obtain ⟨r, hv, -, h9, h10⟩ := F1 u huB
              have e : u + 1 + r + 1 = (u + 1 + r) + 1 := rfl
              have hge : 2 ^ (i + 1) * m ≤ u + 1 + r := by
                by_contra! hcon
                exact humax (u + 1 + r) (by omega) ⟨by omega, hcon, hv⟩
              have hnb : (⟨_, huB⟩ : B) ∈ nb δ (2 ^ i * m) (S q i) := by
                simp only [nb, mem_filter, mem_univ, true_and]
                refine ⟨_, h6, ?_⟩
                have h11 := dist_steps (hσ.steps (t + 1) (u - t))
                rw [show t + 1 + (u - t) = u + 1 by omega] at h11
                exact h11.trans (by omega)
              have hA : (⟨_, hv⟩ : B) ∈ A q (i + 1) := mem_union_right _ (mem_biUnion.2 ⟨_, hnb, h9⟩)
              refine ⟨u + 1 + r, hv, hge, F2 (i + 1) hi _ hv hge hA, fun t' h11 h12 => ?_⟩
              have := h10 (t' - (u + 1)) (by omega)
              rwa [show u + 1 + 1 + (t' - (u + 1)) = t' + 1 by omega] at this
        obtain ⟨t, htB, -, h5, -⟩ := key J le_rfl
        have h6 : nb δ (2 ^ J * m) (S q J) = univ := by
          ext v
          simp only [nb, mem_filter, mem_univ, true_and, iff_true]
          exact ⟨_, h5, hD _ htB _ v.2⟩
        have h7 := core_nb δ κ (2 ^ J * m) (A q J)
        rw [show core δ κ (2 ^ J * m) (A q J) = S q J from rfl, h6, card_univ] at h7
        have h8 : #(S q J) ≤ (κ - 1) * (κ * (κ - 1 + 1)) ^ J :=
          (card_le_card (core_sub _ _ _ _)).trans (stage_card δ κ m F q (by omega) hfree J)
        rw [Nat.sub_add_cancel (by omega), ← sq, ← pow_mul] at h8
        have h9 : κ * ((κ - 1) * κ ^ (2 * J)) < κ ^ (2 * J + 2) := by
          have : 0 < κ ^ (2 * J) := by positivity
          calc κ * ((κ - 1) * κ ^ (2 * J)) < κ * (κ * κ ^ (2 * J)) :=
                Nat.mul_lt_mul_of_pos_left (Nat.mul_lt_mul_of_pos_right (by omega) this) (by omega)
            _ = _ := by ring
        have := Nat.mul_le_mul_left κ h8
        omega
    rwa [hc0] at this
  refine hwin.more ?_
  have h3 : ((Fintype.card (Option Jx) : ℕ) : ℝ) ≤ Fintype.card I := by
    refine le_trans ?_ hI
    simp only [Jx, Fintype.card_option, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, Fintype.card_coe]
    have h4 : (#C : ℝ) ≤ ⌊4 * Fintype.card B / (κ - 1 : ℕ) * Real.log (Fintype.card B)⌋₊ + 1 := by exact_mod_cast hC
    have h5 := Nat.floor_le (show 0 ≤ 4 * Fintype.card B / (κ - 1 : ℕ) * Real.log (Fintype.card B) by positivity)
    have h6 := (Nat.ceil_lt_add_one (show 0 ≤ 5 * Fintype.card B * Real.log (Fintype.card B) / (κ - 1 : ℝ) by
      positivity)).le
    rw [← hr] at h6
    rw [hs1] at h4 h5
    push_cast
    have h7 := mul_le_mul_of_nonneg_left h6 (show (0 : ℝ) ≤ J + 1 by positivity)
    have h8 : (5 * J + 9) / (κ - 1 : ℝ) * (Fintype.card B * Real.log (Fintype.card B)) =
        4 * Fintype.card B / (κ - 1 : ℝ) * Real.log (Fintype.card B) +
        (J + 1) * (5 * Fintype.card B * Real.log (Fintype.card B) / (κ - 1 : ℝ)) := by ring
    rw [h8]
    linarith
  exact_mod_cast h3

end Main
end Chase

import Digraph.Clean

/-! # All junctions within twice the shortest road -/

namespace Chase
open Finset

section Near
variable {P : Type} {H : SimpleGraph P} {B : Set P}

/-- Length of the shortest road. -/
noncomputable def len (H : SimpleGraph P) (B : Set P) (p v : B) : ℝ :=
  ((sInf {L | Road H B L (p : P) v} : ℕ) : ℝ)

/-- Joined by a road. -/
def Jn (H : SimpleGraph P) (B : Set P) (p v : B) : Prop := ∃ L, Road H B L (p : P) v

lemma dist_arrive : ∀ {r : ℕ} {q p v : P}, Arrive H B r q p v → H.Reachable p v ∧ H.dist p v ≤ r
  | 0, _, _, _, h => by rw [h.2]; exact ⟨.refl _, by simp⟩
  | r + 1, _, _, _, ⟨_, y, hy, _, h⟩ => by
    obtain ⟨h1, h2⟩ := dist_arrive h
    obtain ⟨w, hw⟩ := h1.exists_walk_length_eq_dist
    have := SimpleGraph.dist_le (SimpleGraph.Walk.cons hy w)
    rw [SimpleGraph.Walk.length_cons] at this
    exact ⟨hy.reachable.trans h1, by omega⟩

lemma dist_road {L : ℕ} {p v : P} (h : Road H B L p v) : H.dist p v ≤ L := by
  obtain ⟨r, y, rfl, hy, ha⟩ := h
  obtain ⟨h1, h2⟩ := dist_arrive ha
  obtain ⟨w, hw⟩ := h1.exists_walk_length_eq_dist
  have := SimpleGraph.dist_le (SimpleGraph.Walk.cons hy w)
  rw [SimpleGraph.Walk.length_cons] at this
  omega

variable [Fintype B]

/-- A move that is not free is guarded. -/
lemma guarded {C : Finset B} {p v : B} {L : ℕ} (h : Road H B L (p : P) v)
    (hf : v ∉ free (Jn H B) (len H B) C p) : ∃ c ∈ C, H.dist (c : P) v ≤ L := by
  simp only [free, mem_filter, mem_univ, true_and, not_and, not_forall, not_not] at hf
  obtain ⟨c, hc, ⟨L', hL'⟩, h1⟩ := hf ⟨L, h⟩
  refine ⟨c, hc, ?_⟩
  have h2 : sInf {L | Road H B L (c : P) v} ≤ sInf {L | Road H B L (p : P) v} := by
    unfold len at h1; exact_mod_cast h1
  have h3 : sInf {L | Road H B L (p : P) v} ≤ L := Nat.sInf_le h
  have h4 := dist_road (Nat.sInf_mem (s := {L | Road H B L (c : P) v}) ⟨L', hL'⟩)
  omega

lemma Arrive.mem : ∀ {r : ℕ} {q p v : P}, Arrive H B r q p v → v ∈ B
  | 0, _, _, _, h => h.2 ▸ h.1
  | _ + 1, _, _, _, ⟨_, _, _, _, h⟩ => Arrive.mem h

/-- More cops do not hurt. -/
lemma CopsWin.more {V I J : Type} {M : V → V → Prop} [Fintype I] [Fintype J] [Nonempty I]
    (h : CopsWin M I) (hc : Fintype.card I ≤ Fintype.card J) : CopsWin M J := by
  obtain ⟨g⟩ : Nonempty (I ↪ J) := Function.Embedding.nonempty_of_card_le hc
  obtain ⟨c, hc⟩ := h
  exact ⟨c ∘ Function.invFun g, fun x => (hc x).imp fun t h =>
    h.reindex (Function.invFun_surjective g.injective) t⟩

/-- **Theorem A.** All vertices outside `B` have exactly two neighbours. Every road between junctions has
at least `m` edges, and any two junctions are at distance at most `2m`. Let `n = |B|`. For every `s ≥ 1`,
`(4n / s) ln n + s + 2` cops win. There is no bound on the lengths of the roads. -/
theorem near_copsWin [Fintype P] (hH : H.Connected) (h2 : TwoNbrs H B) {W : ℕ} (hW : RoadsLe H B W)
    (hB : B.Nonempty) {m : ℕ} (hm : ∀ L p v, p ∈ B → Road H B L p v → m ≤ L)
    (hD : ∀ u ∈ B, ∀ v ∈ B, H.dist u v ≤ 2 * m) {s : ℕ} (hs : 0 < s) {I : Type} [Fintype I]
    (hI : 4 * Fintype.card B / s * Real.log (Fintype.card B) + s + 2 ≤ (Fintype.card I : ℝ)) :
    CopsWin (fun a b => a = b ∨ H.Adj a b) I := by
  classical
  obtain ⟨b, hb⟩ := hB
  have : Nonempty B := ⟨⟨b, hb⟩⟩
  obtain ⟨C, hC, hfree⟩ := exists_guards (Jn H B) (len H B) s
    (⌊4 * Fintype.card B / s * Real.log (Fintype.card B)⌋₊ + 1) hs (by
      push_cast; exact Nat.lt_floor_add_one _)
  -- a squad covers all free moves at a junction
  have hsq : ∀ p : B, ∃ g : Fin s → B, ∀ v ∈ free (Jn H B) (len H B) C p, ∃ j, g j = v := fun p => by
    obtain ⟨e⟩ : Nonempty ({v // v ∈ free (Jn H B) (len H B) C p} ↪ Fin s) :=
      Function.Embedding.nonempty_of_card_le (by simpa using hfree p)
    by_cases hne : Nonempty {v // v ∈ free (Jn H B) (len H B) C p}
    · exact ⟨fun j => (Function.invFun e j).1, fun v hv => ⟨e ⟨v, hv⟩, by
        have := Function.leftInverse_invFun e.injective ⟨v, hv⟩
        exact congrArg Subtype.val this⟩⟩
    · exact ⟨fun _ => p, fun v hv => absurd ⟨⟨v, hv⟩⟩ hne⟩
  choose g hg using hsq
  let J : Type := C ⊕ Fin s
  let h : J → P := Sum.elim (fun c => (c.1 : P)) (fun _ => b)
  have hwin : CopsWin (Mv H) (Option J) := by
    refine settle hH h2 hW ⟨b, hb⟩ h fun n hn z q p ht hl hp => ?_
    refine routes (B := B) hn (fun _ => h) (fun _ _ => Or.inl rfl) ht hl fun ρ hρ h0 h1 => ⟨1, fun z' hz' => ?_⟩
    obtain ⟨r, _, v, ha⟩ := hW _ _ (hρ 1).1
    have hv := ha.mem
    -- the squad leaves for the free moves at `v`
    let c : ℕ → J → P := fun t => Sum.elim (fun c => (c.1 : P)) (fun j => go hH b (g ⟨v, hv⟩ j) t)
    have hc0 : c 0 = h := by funext j; cases j <;> simp [c, h, go_zero]
    have := routes (B := B) hn c (fun t j => by
      cases j with
      | inl _ => exact Or.inl rfl
      | inr j => exact go_step hH _ _ t) hz' (hρ 1).1 fun σ hσ h3 h4 => by
        rw [← h3, ← h4] at ha
        obtain ⟨h5, -, -⟩ := hσ.arrive h2 r 0 ha
        rw [zero_add] at h5
        obtain ⟨r', _, v', ha'⟩ := hW _ _ (hσ (1 + r)).1
        have hv' := ha'.mem
        have hroad : Road H B (r' + 1) v v' := 
          ⟨r', σ (1 + r + 1), rfl, by have := (hσ (1 + r)).1; rwa [h5] at this, by rwa [h5] at ha'⟩
        refine ⟨1 + r, fun z'' hz'' => chase hH h2 hn r' hz'' (hσ (1 + r)).1 ha' ?_⟩
        by_cases hfr : (⟨v', hv'⟩ : B) ∈ free (Jn H B) (len H B) C ⟨v, hv⟩
        · obtain ⟨j, hj⟩ := hg _ _ hfr
          refine ⟨Sum.inr j, ?_⟩
          have e1 := go_dist hH b (g ⟨v, hv⟩ j : P) (1 + r)
          rw [hj] at e1
          dsimp only at e1
          have e2 := hD b hb v' hv'
          have e3 := hm _ _ _ hv hroad
          have e4 : m ≤ r + 1 := hm (r + 1) (ρ 1) v (h1 ▸ hp) ⟨r, ρ 2, rfl, (hρ 1).1, by
            rw [h3, h4] at ha; exact ha⟩
          show H.dist (go hH b (g ⟨v, hv⟩ j : P) (1 + r)) v' ≤ r' + 1
          rw [hj]
          dsimp only
          omega
        · obtain ⟨c', hc', h6⟩ := guarded hroad hfr
          exact ⟨Sum.inl ⟨c', hc'⟩, h6⟩
    rwa [hc0] at this
  refine hwin.more ?_
  have h3 : ((Fintype.card (Option J) : ℕ) : ℝ) ≤ Fintype.card I := by
    refine le_trans ?_ hI
    simp only [J, Fintype.card_option, Fintype.card_sum, Fintype.card_fin, Fintype.card_coe]
    have h4 : (#C : ℝ) ≤ ⌊4 * Fintype.card B / s * Real.log (Fintype.card B)⌋₊ + 1 := by exact_mod_cast hC
    have h5 := Nat.floor_le (show 0 ≤ 4 * Fintype.card B / s * Real.log (Fintype.card B) from
      mul_nonneg (by positivity) (Real.log_natCast_nonneg _))
    push_cast
    linarith
  exact_mod_cast h3

end Near
end Chase

namespace Chase

/-- **Theorem A, one number.** `4 √(n ln n) + 3` cops win when any two junctions are at distance at most
twice the shortest road. -/
theorem near_copsWin_sqrt {P : Type} {H : SimpleGraph P} {B : Set P} [Fintype B] [Fintype P] (hH : H.Connected)
    (h2 : TwoNbrs H B) {W : ℕ} (hW : RoadsLe H B W)
    (hn : 2 ≤ Fintype.card B) {m : ℕ} (hm : ∀ L p v, p ∈ B → Road H B L p v → m ≤ L)
    (hD : ∀ u ∈ B, ∀ v ∈ B, H.dist u v ≤ 2 * m) {I : Type} [Fintype I]
    (hI : 4 * √(Fintype.card B * Real.log (Fintype.card B)) + 3 ≤ (Fintype.card I : ℝ)) :
    CopsWin (fun a b => a = b ∨ H.Adj a b) I := by
  have hB : B.Nonempty := by
    have : 0 < Fintype.card B := by omega
    obtain ⟨b⟩ := Fintype.card_pos_iff.1 this
    exact ⟨b, b.2⟩
  have hn' : (2 : ℝ) ≤ Fintype.card B := by exact_mod_cast hn
  have hl : 0 < Real.log (Fintype.card B) := Real.log_pos (by linarith)
  obtain ⟨y, hy⟩ : ∃ y, y = (Fintype.card B : ℝ) * Real.log (Fintype.card B) := ⟨_, rfl⟩
  have hy0 : 0 < y := by rw [hy]; positivity
  have hq : 0 < √y := Real.sqrt_pos.2 hy0
  have hs0 : 0 < ⌈2 * √y⌉₊ := Nat.ceil_pos.2 (by positivity)
  refine near_copsWin hH h2 hW hB hm hD hs0 (le_trans ?_ hI)
  have h3 := Nat.le_ceil (2 * √y)
  have h4 := (Nat.ceil_lt_add_one (show 0 ≤ 2 * √y by positivity)).le
  have h5 : 4 * (Fintype.card B : ℝ) / ⌈2 * √y⌉₊ * Real.log (Fintype.card B) ≤ 2 * √y := by
    rw [show 4 * (Fintype.card B : ℝ) / ⌈2 * √y⌉₊ * Real.log (Fintype.card B) = 4 * y / ⌈2 * √y⌉₊ by rw [hy]; ring,
      div_le_iff₀ (by positivity)]
    have := Real.mul_self_sqrt hy0.le
    nlinarith
  rw [← hy]
  linarith

end Chase

import Digraph.Paths
import Digraph.Stages

/-! # Roads of any lengths -/

namespace Chase
open Finset

section All
variable {P : Type} {H : SimpleGraph P} {B : Set P} [Fintype B]

open Classical in
/-- Junctions within distance `l` of `v`. -/
noncomputable def ball (H : SimpleGraph P) (B : Set P) [Fintype B] (v : B) (l : ℕ) : Finset B :=
  univ.filter fun u => H.dist (u : P) v ≤ l

lemma mem_ball {u v : B} {l : ℕ} : u ∈ ball H B v l ↔ H.dist (u : P) v ≤ l := by simp [ball]

/-- The first distance at which there are more than `k` junctions around `v`. -/
noncomputable def rho (H : SimpleGraph P) (B : Set P) [Fintype B] (k : ℕ) (v : B) : ℕ := sInf {l | k < #(ball H B v l)}

lemma rho_spec {k : ℕ} (hk : k < Fintype.card B) (v : B) : k < #(ball H B v (rho H B k v)) := by
  refine Nat.sInf_mem (s := {l | k < #(ball H B v l)}) ⟨univ.sup fun u : B => H.dist (u : P) v, ?_⟩
  have : ball H B v (univ.sup fun u : B => H.dist (u : P) v) = univ := by
    ext u; simpa [mem_ball] using le_sup (f := fun u : B => H.dist (u : P) v) (mem_univ u)
  rw [Set.mem_setOf_eq, this, card_univ]; exact hk

lemma ball_small {k : ℕ} {v : B} {l : ℕ} (h : l < rho H B k v) : #(ball H B v l) ≤ k :=
  not_lt.1 (Nat.notMem_of_lt_sInf h)

lemma rho_pos [Finite P] (hH : H.Connected) {k : ℕ} (h1 : 1 ≤ k) (hk : k < Fintype.card B) (v : B) :
    0 < rho H B k v := by
  by_contra! h
  have h2 := rho_spec (H := H) hk v
  rw [Nat.le_zero.1 h] at h2
  have : ball H B v 0 ⊆ {v} := fun u hu => by
    rw [mem_ball, Nat.le_zero, hH.dist_eq_zero_iff] at hu
    exact mem_singleton.2 (Subtype.ext hu)
  have := card_le_card this
  rw [card_singleton] at this
  omega

variable [DecidableEq B]

/-- Few places that come within `l` of `v` whenever more than `k` junctions do. -/
lemma exists_dense (hn : 2 ≤ Fintype.card B) {k r : ℕ} (hk1 : 1 ≤ k) (hk : k < Fintype.card B)
    (hr : 5 * Fintype.card B * Real.log (Fintype.card B) ≤ (k - 1) * r) :
    ∃ R : Fin r → B, ∀ v l, rho H B k v ≤ l → ∃ j, H.dist (R j : P) v ≤ l := by
  obtain ⟨R, hR⟩ := exists_places hn (fun q _ => ball H B q (rho H B k q)) hk1 hr
  refine ⟨R, fun v l hl => ?_⟩
  have h1 := hR v {v} (by rw [card_singleton, mul_one]; exact (rho_spec hk v).le)
  rw [card_singleton] at h1
  obtain ⟨u, hu⟩ := card_pos.1 h1
  obtain ⟨h2, h3⟩ := mem_inter.1 hu
  obtain ⟨j, -, rfl⟩ := mem_image.1 h3
  exact ⟨j, (mem_ball.1 h2).trans hl⟩

/-- Distance between junctions. -/
noncomputable abbrev del (H : SimpleGraph P) (B : Set P) (u v : B) : ℕ := H.dist (u : P) v

/-- Where a robber who starts from `x` can first be at a junction at a time `≥ 2 ^ i ρ`. -/
noncomputable def stg (H : SimpleGraph P) (B : Set P) [Fintype B] [DecidableEq B] (k : ℕ) (F : B → Finset B)
    (x : B) : ℕ → Finset B
  | 0 => (univ.filter fun p => del H B x p < rho H B k x).biUnion F
  | i + 1 => core (del H B) k (2 ^ i * rho H B k x) (stg H B k F x i) ∪
      (nb (del H B) (2 ^ i * rho H B k x) (core (del H B) k (2 ^ i * rho H B k x) (stg H B k F x i))).biUnion F

/-- The part of it that does not expand. -/
noncomputable def cor (H : SimpleGraph P) (B : Set P) [Fintype B] [DecidableEq B] (k : ℕ) (F : B → Finset B)
    (x : B) (i : ℕ) : Finset B := core (del H B) k (2 ^ i * rho H B k x) (stg H B k F x i)

lemma stg_card {k s : ℕ} {F : B → Finset B} (hk : 1 ≤ k) (hF : ∀ p, #(F p) ≤ s) (x : B) :
    ∀ i, #(stg H B k F x i) ≤ k * s * (k * (s + 1)) ^ i
  | 0 => by
    rw [pow_zero, mul_one, stg]
    refine (card_biUnion_le_card_mul _ _ _ fun p _ => hF p).trans (Nat.mul_le_mul_right _ ?_)
    rcases Nat.eq_zero_or_pos (rho H B k x) with h | h
    · rw [h]; simp
    · refine (card_le_card fun u hu => ?_).trans (ball_small (H := H) (v := x) (l := rho H B k x - 1) (by omega))
      rw [mem_filter] at hu
      rw [mem_ball, SimpleGraph.dist_comm]
      have := hu.2
      unfold del at this
      omega
  | i + 1 => by
    obtain ⟨S, hS⟩ : ∃ S, S = core (del H B) k (2 ^ i * rho H B k x) (stg H B k F x i) := ⟨_, rfl⟩
    have h1 : #S ≤ k * s * (k * (s + 1)) ^ i := hS ▸ (card_le_card (core_sub _ _ _ _)).trans (stg_card hk hF x i)
    have h2 : #((nb (del H B) (2 ^ i * rho H B k x) S).biUnion F) ≤ (k * #S) * s :=
      (card_biUnion_le_card_mul _ _ _ fun p _ => hF p).trans (Nat.mul_le_mul_right _ (hS ▸ core_nb _ _ _ _))
    calc #(stg H B k F x (i + 1)) ≤ #S + k * #S * s := by
          rw [stg, ← hS]; exact (card_union_le _ _).trans (by omega)
      _ ≤ k * #S + k * #S * s := by nlinarith
      _ = #S * (k * (s + 1)) := by ring
      _ ≤ k * s * (k * (s + 1)) ^ i * (k * (s + 1)) := Nat.mul_le_mul_right _ h1
      _ = _ := by rw [pow_succ]; ring

/-- What the cops remember: the colour of the squads that are out, where the phase began, the time since
then, the junction at which the stages were over, and the places of the cops. -/
structure Mm (P : Type) (B : Set P) (J r M m : ℕ) where
  col : Bool
  x : B
  e : ℕ
  a : Option B
  sq : Bool → Fin (J + 1) → Fin r → P
  rs : Fin M → P
  ix : Fin m → ℕ

/-- Everything that is fixed before the game. -/
structure Pl (H : SimpleGraph P) (B : Set P) (J r M m : ℕ) where
  T : B → ℕ
  Q : B → ℕ
  Big : B → ℕ
  R : ℕ → Fin r → B
  g : ℕ → Fin r → B → B
  en : B → B → Fin M → B
  b : P
  gd : Fin m → PG H B

variable {J r M m : ℕ}

/-- The new phase begins. -/
def Re (p : Pl H B J r M m) (σ : Mm P B J r M m) (L : ℕ) : Prop := p.Q σ.x < L ∨ p.Big σ.x ≤ σ.e + L

open Classical in
/-- Where a cop of the squads is going. -/
noncomputable def tg (p : Pl H B J r M m) (σ : Mm P B J r M m) (c : Bool) (i : Fin (J + 1)) (j : Fin r) : B :=
  if c = σ.col ∧ σ.e < p.T σ.x then p.g i j σ.x else p.R i j

omit [Fintype B] [DecidableEq B] in
lemma tg_out {p : Pl H B J r M m} {σ : Mm P B J r M m} (h : σ.e < p.T σ.x) (i j) : tg p σ σ.col i j = p.g i j σ.x :=
  if_pos ⟨rfl, h⟩

omit [Fintype B] [DecidableEq B] in
lemma tg_back {p : Pl H B J r M m} {σ : Mm P B J r M m} (h : ¬ σ.e < p.T σ.x) (i j) : tg p σ σ.col i j = p.R i j :=
  if_neg fun h' => h h'.2

omit [Fintype B] [DecidableEq B] in
lemma tg_other {p : Pl H B J r M m} {σ : Mm P B J r M m} (i j) : tg p σ (!σ.col) i j = p.R i j :=
  if_neg fun h' => by simp at h'

open Classical in
/-- One move of everybody. -/
noncomputable def nxt [Finite P] (hH : H.Connected) (p : Pl H B J r M m) (σ : Mm P B J r M m) (v : B) (L : ℕ) : Mm P B J r M m where
  col := if Re p σ L then !σ.col else σ.col
  x := if Re p σ L then v else σ.x
  e := if Re p σ L then 0 else σ.e + L
  a := if Re p σ L then none else if σ.a = none then (if p.T σ.x ≤ σ.e + L then some v else none) else σ.a
  sq := fun c i j => go hH (σ.sq c i j) (tg p σ c i j) L
  rs := fun j => go hH (σ.rs j) (σ.a.elim p.b fun y => p.en y σ.x j) L
  ix := fun t => tow (σ.ix t) ((p.gd t).f v) L

/-- What stays true during the game, for a robber at `v`. `k`, `F` are as above. -/
structure Inv (p : Pl H B J r M m) (k : ℕ) (F : B → Finset B) (W Dm : ℕ) (σ : Mm P B J r M m) (v : B) : Prop where
  out : ∀ i j, σ.e < p.T σ.x → H.dist (σ.sq σ.col i j) (p.g i j σ.x) ≤ 2 ^ (i : ℕ) * rho H B k σ.x - σ.e
  back : ∀ i j, p.T σ.x ≤ σ.e → H.dist (σ.sq σ.col i j) (p.R i j) ≤ 3 * p.T σ.x + W - σ.e
  near : ∀ i j, H.dist (σ.sq σ.col i j) (p.R i j) ≤ 2 * p.T σ.x
  other : ∀ i j, H.dist (σ.sq (!σ.col) i j) (p.R i j) ≤ p.Q σ.x - σ.e
  time : σ.e < p.Big σ.x
  first : σ.e < rho H B k σ.x → H.dist (σ.x : P) v ≤ σ.e
  later : ∀ i ≤ J, 2 ^ i * rho H B k σ.x ≤ σ.e →
    ∃ u ∈ cor H B k F σ.x i, H.dist (u : P) v ≤ σ.e - 2 ^ i * rho H B k σ.x
  early : σ.a = none → σ.e < p.T σ.x
  done : ∀ y, σ.a = some y → y ∈ cor H B k F σ.x J ∧
    ∀ j, H.dist (σ.rs j) (p.en y σ.x j) ≤ p.T σ.x + W + Dm - σ.e

omit [Fintype B] [DecidableEq B] in
lemma go_le [Finite P] (hH : H.Connected) {a b : P} {n L : ℕ} (h : H.dist a b ≤ n) : H.dist (go hH a b L) b ≤ n - L :=
  (go_dist hH a b L).trans (Nat.sub_le_sub_right h L)

/-- One step of the invariant, for a robber who is not caught. -/
lemma Inv.next [Finite P] (hH : H.Connected) {p : Pl H B J r M m} {k : ℕ} {F : B → Finset B} {W Dm h : ℕ} (hh : 0 < h)
    (hJ : 2 ^ J = h * (2 * h)) (hT : ∀ x, p.T x = 2 ^ J * rho H B k x) (hQ : ∀ x, p.Q x = 2 * h * rho H B k x)
    (hBig : ∀ x, p.Big x = 3 * p.T x + p.Q x + W + Dm + 1) (hDm : ∀ a b, H.dist a b ≤ Dm)
    (hρ : ∀ x, 0 < rho H B k x)
    (hg : ∀ i j x, H.dist (p.R i j : P) (p.g i j x) ≤ 2 ^ i * rho H B k x)
    (hsq : ∀ i x, ∀ a ∈ stg H B k F x i, a ∉ cor H B k F x i → ∃ j, p.g i j x = a)
    {σ : Mm P B J r M m} {v v' : B} {L : ℕ} (hI : Inv p k F W Dm σ v) (hLW : L ≤ W)
    (hd : H.dist (v : P) v' ≤ L) (hF : v' ∈ F v) (hsp : L < rho H B k v')
    (hU : ∀ c i j, L < H.dist (σ.sq c i j) v') : Inv p k F W Dm (nxt hH p σ v' L) v' := by
  have hJi : ∀ i : Fin (J + 1), 2 ^ (i : ℕ) * rho H B k σ.x ≤ p.T σ.x := fun i => by
    rw [hT]; exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by omega) (by omega))
  have hB := hBig σ.x
  have hTp : ∀ x, 0 < p.T x := fun x => by rw [hT]; exact Nat.mul_pos (by positivity) (hρ x)
  -- the squads that are out stay near their homes
  have Z : ∀ i j, H.dist (go hH (σ.sq σ.col i j) (tg p σ σ.col i j) L)
      (p.R i j) ≤ 2 * p.T σ.x := fun i j => by
    by_cases he : σ.e < p.T σ.x
    · rw [tg_out he]
      have h1 := go_le hH (L := L) (hI.out i j he)
      have h2 := hg i j σ.x
      have h3 := hH.dist_triangle (u := go hH (σ.sq σ.col i j) (p.g i j σ.x) L) (v := (p.g i j σ.x : P)) (w := p.R i j)
      rw [SimpleGraph.dist_comm] at h2
      have := hJi i
      omega
    · rw [tg_back he]
      exact (go_le hH (hI.near i j)).trans (Nat.sub_le _ _)
  have O : ∀ i j, H.dist (go hH (σ.sq (!σ.col) i j)
      (tg p σ (!σ.col) i j) L) (p.R i j) ≤ p.Q σ.x - σ.e - L :=
    fun i j => by rw [tg_other]; exact go_le hH (hI.other i j)
  by_cases hre : Re p σ L
  · -- a new phase
    have e1 : (nxt hH p σ v' L).col = !σ.col := by simp [nxt, hre]
    have e2 : (nxt hH p σ v' L).x = v' := by simp [nxt, hre]
    have e3 : (nxt hH p σ v' L).e = 0 := by simp [nxt, hre]
    have e4 : (nxt hH p σ v' L).a = none := by simp [nxt, hre]
    have O' : ∀ i j, H.dist ((nxt hH p σ v' L).sq (!σ.col) i j) (p.R i j) ≤ 0 := fun i j => by
      refine (O i j).trans ?_
      rcases hre with h | h <;> omega
    refine ⟨fun i j _ => ?_, fun i j _ => ?_, fun i j => ?_, fun i j => ?_, ?_, fun _ => ?_, fun i _ h => ?_,
      fun _ => ?_, fun y h => ?_⟩
    · rw [e1, e2, e3]
      have h1 := hH.dist_triangle (u := (nxt hH p σ v' L).sq (!σ.col) i j) (v := (p.R i j : P)) (w := p.g i j v')
      have h2 := O' i j
      have h3 := hg i j v'
      omega
    · rw [e1]; exact (O' i j).trans (Nat.zero_le _)
    · rw [e1]; exact (O' i j).trans (Nat.zero_le _)
    · rw [e1, e2, e3, Bool.not_not, Nat.sub_zero]
      rcases hre with h' | h'
      · refine (Z i j).trans ?_
        rw [hT, hQ, hJ]
        rw [hQ] at h'
        have h4 : 2 * h * rho H B k σ.x ≤ rho H B k v' := by omega
        calc 2 * (h * (2 * h) * rho H B k σ.x) = 2 * h * (2 * h * rho H B k σ.x) := by ring
          _ ≤ _ := Nat.mul_le_mul_left _ h4
      · have h5 : p.T σ.x ≤ σ.e := by omega
        have h6 : H.dist ((nxt hH p σ v' L).sq σ.col i j) (p.R i j) ≤ 3 * p.T σ.x + W - σ.e - L := by
          simp only [nxt]
          rw [tg_back (by omega)]
          exact go_le hH (hI.back i j h5)
        omega
    · rw [e2, e3, hBig]; omega
    · rw [e2, e3]; simp
    · rw [e2, e3] at h
      have := Nat.mul_pos (show 0 < 2 ^ i by positivity) (hρ v')
      omega
    · rw [e2, e3]; exact hTp v'
    · rw [e4] at h; exact absurd h (by simp)
  · -- the phase goes on
    have e1 : (nxt hH p σ v' L).col = σ.col := by simp [nxt, hre]
    have e2 : (nxt hH p σ v' L).x = σ.x := by simp [nxt, hre]
    have e3 : (nxt hH p σ v' L).e = σ.e + L := by simp [nxt, hre]
    have hre' : L ≤ p.Q σ.x ∧ σ.e + L < p.Big σ.x := by
      unfold Re at hre; push Not at hre; exact hre
    -- at the end of a stage the robber is in the part that does not expand
    have K : ∀ i ≤ J, σ.e < 2 ^ i * rho H B k σ.x → 2 ^ i * rho H B k σ.x ≤ σ.e + L → v' ∈ cor H B k F σ.x i := by
      intro i
      induction i with
      | zero =>
        intro _ h1 h2
        rw [pow_zero, one_mul] at h1 h2
        by_contra hS
        have hA : v' ∈ stg H B k F σ.x 0 := by
          rw [stg]
          exact mem_biUnion.2 ⟨v, mem_filter.2 ⟨mem_univ _, (hI.first h1).trans_lt h1⟩, hF⟩
        obtain ⟨j, hj⟩ := hsq 0 σ.x v' hA hS
        have h3 := hI.out ⟨0, by omega⟩ j (h1.trans_le (by have := hJi ⟨0, by omega⟩; simpa using this))
        have h4 := hU σ.col ⟨0, by omega⟩ j
        simp only [hj, pow_zero, one_mul] at h3
        omega
      | succ i ih =>
        intro hi h1 h2
        by_contra hS
        have hdbl : 2 ^ (i + 1) * rho H B k σ.x = 2 ^ i * rho H B k σ.x + 2 ^ i * rho H B k σ.x := by
          rw [pow_succ]; ring
        have hA : v' ∈ stg H B k F σ.x (i + 1) := by
          rw [stg]
          by_cases h3 : 2 ^ i * rho H B k σ.x ≤ σ.e
          · obtain ⟨u, hu, h4⟩ := hI.later i (by omega) h3
            refine mem_union_right _ (mem_biUnion.2 ⟨v, ?_, hF⟩)
            simp only [nb, mem_filter, mem_univ, true_and]
            exact ⟨u, hu, h4.trans (by omega)⟩
          · exact mem_union_left _ (ih (by omega) (by omega) (by omega))
        obtain ⟨j, hj⟩ := hsq (i + 1) σ.x v' hA hS
        have h3 := hI.out ⟨i + 1, by omega⟩ j (h1.trans_le (hJi ⟨i + 1, by omega⟩))
        have h4 := hU σ.col ⟨i + 1, by omega⟩ j
        simp only [hj] at h3
        omega
    refine ⟨fun i j h => ?_, fun i j h => ?_, fun i j => ?_, fun i j => ?_, ?_, fun h => ?_, fun i hi h => ?_,
      fun h => ?_, fun y h => ?_⟩
    · rw [e1, e2, e3] at *
      have h1 : σ.e < p.T σ.x := by omega
      simp only [nxt]
      rw [tg_out h1]
      have := go_le hH (L := L) (hI.out i j h1)
      omega
    · rw [e2, e3] at h
      rw [e1, e2, e3]
      by_cases h1 : p.T σ.x ≤ σ.e
      · simp only [nxt]
        rw [tg_back (by omega)]
        have := go_le hH (L := L) (hI.back i j h1)
        omega
      · have := Z i j
        simp only [nxt]
        omega
    · rw [e1, e2]; exact Z i j
    · rw [e1, e2, e3]
      have := O i j
      simp only [nxt]
      omega
    · rw [e2, e3]; exact hre'.2
    · rw [e2, e3] at *
      have h1 := hI.first (by omega)
      have h2 := hH.dist_triangle (u := (σ.x : P)) (v := (v : P)) (w := v')
      omega
    · rw [e2, e3] at *
      by_cases h1 : 2 ^ i * rho H B k σ.x ≤ σ.e
      · obtain ⟨u, hu, h2⟩ := hI.later i hi h1
        have h3 := hH.dist_triangle (u := (u : P)) (v := (v : P)) (w := v')
        exact ⟨u, hu, by omega⟩
      · exact ⟨v', K i hi (by omega) h, by simp⟩
    · rw [e2, e3]
      by_contra h1
      by_cases h2 : σ.a = none
      · simp [nxt, hre, h2] at h; omega
      · simp [nxt, hre, h2] at h
    · rw [e2, e3]
      by_cases h2 : σ.a = none
      · have h3 := hI.early h2
        have h4 : p.T σ.x ≤ σ.e + L ∧ v' = y := by
          by_cases h5 : p.T σ.x ≤ σ.e + L
          · simp [nxt, hre, h2, h5] at h; exact ⟨h5, h⟩
          · simp [nxt, hre, h2, h5] at h
        obtain ⟨h4, rfl⟩ := h4
        refine ⟨K J le_rfl (by rw [← hT]; exact h3) (by rw [← hT]; exact h4), fun j => (hDm _ _).trans (by omega)⟩
      · have h3 : σ.a = some y := by simpa [nxt, hre, h2] using h
        obtain ⟨h4, h5⟩ := hI.done y h3
        refine ⟨h4, fun j => ?_⟩
        simp only [nxt, h3, Option.elim_some]
        have := go_le hH (L := L) (h5 j)
        omega

omit [Fintype B] [DecidableEq B] in
/-- Every road ends at a junction, so the lengths of the roads are bounded by some number. -/
lemma roads_bounded [Finite P] (hH : H.Connected) (h2 : TwoNbrs H B) (hB : B.Nonempty) : ∃ W, RoadsLe H B W := by
  classical
  by_cases hall : ∀ z : P × P, ∃ r, H.Adj z.1 z.2 → ∃ v, Arrive H B r z.1 z.2 v
  · choose f hf using hall
    obtain ⟨W, hW⟩ := (Set.finite_range f).bddAbove
    exact ⟨W + 1, fun q p h => ⟨f (q, p), Nat.lt_succ_of_le (hW ⟨_, rfl⟩), hf (q, p) h⟩⟩
  exfalso
  push Not at hall
  let D := {z : P × P // H.Adj z.1 z.2 ∧ ∀ r v, ¬ Arrive H B r z.1 z.2 v}
  obtain ⟨z₀, hz₀⟩ := hall
  have out : ∀ z : D, z.1.2 ∉ B := fun z h => z.2.2 0 z.1.2 ⟨h, rfl⟩
  have step : ∀ z : D, ∃ z' : D, z'.1.1 = z.1.2 ∧ z'.1.2 ≠ z.1.1 := fun z => by
    obtain ⟨y, ⟨h3, h4⟩, -⟩ := h2 _ (out z) _ z.2.1
    exact ⟨⟨(z.1.2, y), h3, fun r v h => z.2.2 (r + 1) v ⟨out z, y, h3, h4, h⟩⟩, rfl, h4⟩
  choose nx hn1 hn2 using step
  have inj : Function.Injective nx := fun z z' h => by
    have e : z.1.2 = z'.1.2 := by rw [← hn1, ← hn1, h]
    have h3 : H.Adj z.1.2 (nx z).1.2 := by have := (nx z).2.1; rwa [hn1] at this
    have h4 := (h2 _ (out z) _ h3.symm).unique ⟨z.2.1.symm, (hn2 z).symm⟩
      ⟨by rw [e]; exact z'.2.1.symm, by rw [h]; exact (hn2 z').symm⟩
    exact Subtype.ext (Prod.ext h4 e)
  have sur := Finite.surjective_of_injective inj
  have cl : ∀ x y, H.Adj x y → (∃ z : D, z.1.2 = x) → ∃ z : D, z.1.2 = y := fun x y hxy ⟨z, hz⟩ => by
    subst hz
    by_cases h : y = z.1.1
    · obtain ⟨z', rfl⟩ := sur z
      exact ⟨z', by rw [h, hn1]⟩
    · refine ⟨nx z, (h2 _ (out z) _ z.2.1).unique ⟨?_, hn2 z⟩ ⟨hxy, h⟩⟩
      have := (nx z).2.1; rwa [hn1] at this
  obtain ⟨b, hb⟩ := hB
  have d0 : D := ⟨z₀, (hz₀ 0).1, fun r => (hz₀ r).2⟩
  obtain ⟨w⟩ := hH.preconnected d0.1.2 b
  have : ∀ {x y : P}, H.Walk x y → (∃ z : D, z.1.2 = x) → ∃ z : D, z.1.2 = y := fun w => by
    induction w with
    | nil => exact id
    | cons h _ ih => exact fun h' => ih (cl _ _ h h')
  obtain ⟨z, rfl⟩ := this w ⟨d0, rfl⟩
  exact out z hb

/-- **No endless run.** If nobody is ever caught, some phase goes on until the reserves have filled the
robber's surroundings, and this catches him. -/
lemma no_run [Finite P] (hH : H.Connected) {p : Pl H B J r M m} {k : ℕ} {F : B → Finset B} {W Dm h : ℕ} (hh : 0 < h)
    (hJ : 2 ^ J = h * (2 * h)) (hT : ∀ x, p.T x = 2 ^ J * rho H B k x) (hQ : ∀ x, p.Q x = 2 * h * rho H B k x)
    (hBig : ∀ x, p.Big x = 3 * p.T x + p.Q x + W + Dm + 1)
    (hen : ∀ x y, y ∈ cor H B k F x J → ∀ w : B, H.dist (y : P) w ≤ p.T x → ∃ j, p.en y x j = w)
    {gs : List (PG H B)} (hgs : Okl h gs) (hgl : ∀ L ≤ W, ∃ l', l' <:+ gs ∧ (∀ g ∈ l', L ≤ g.L) ∧ Small H B h L (cov l'))
    (hgd : ∀ g ∈ gs, ∃ t, p.gd t = g)
    {σ : ℕ → Mm P B J r M m} {v : ℕ → B} {L : ℕ → ℕ} (hσ : ∀ n, σ (n + 1) = nxt hH p (σ n) (v (n + 1)) (L n))
    (hr : ∀ n, Road H B (L n) (v n : P) (v (n + 1))) (hW : ∀ n, L n ≤ W) (hI : ∀ n, Inv p k F W Dm (σ n) (v n))
    (hsp : ∀ n, L n < rho H B k (v (n + 1)))
    (hU1 : ∀ n j, L n < H.dist ((σ n).rs j) (v (n + 1)))
    (hU2 : ∀ n t, L n < H.dist ((p.gd t).q ((σ n).ix t)) (v (n + 1))) : False := by
  classical
  have hE : ∀ n, Er H B (L n) (v n) (v (n + 1)) := fun n => Or.inl (hr n)
  -- the longest length that is used again and again
  obtain ⟨K, hK1, hK2, hK3⟩ : ∃ K ≤ W, (∃ N, ∀ n ≥ N, L n ≤ K) ∧ ∀ N, ∃ n ≥ N, L n = K := by
    have hex : ∃ K, ∃ N, ∀ n ≥ N, L n ≤ K := ⟨W, 0, fun n _ => hW n⟩
    refine ⟨Nat.find hex, Nat.find_min' hex ⟨0, fun n _ => hW n⟩, Nat.find_spec hex, fun N => ?_⟩
    by_contra! hno
    obtain ⟨N', hN'⟩ := Nat.find_spec hex
    have hpos : 0 < Nat.find hex := (hE N').pos.trans_le (hN' N' le_rfl)
    refine Nat.find_min hex (show Nat.find hex - 1 < Nat.find hex by omega) ⟨max N N', fun n hn => ?_⟩
    have := hN' n (by omega); have := hno n (by omega); omega
  obtain ⟨N₁, hN₁⟩ := hK2
  obtain ⟨l', hl1, hl2, hl3⟩ := hgl K hK1
  have hokl : ∀ {l l' : List (PG H B)}, l' <:+ l → Okl h l → Okl h l' := by
    intro l
    induction l with
    | nil => intro l' h1 _; rw [List.suffix_nil.1 h1]; trivial
    | cons g l ih =>
      intro l' h1 h2
      rcases List.suffix_cons_iff.1 h1 with rfl | h1
      · exact h2
      · exact ih h1 h2.2.2.2
  obtain ⟨N₂, hN₂⟩ := avoid hH hr hN₁ l' (hokl hl1 hgs) hl2 fun g hg => by
    obtain ⟨t, rfl⟩ := hgd g (hl1.subset hg)
    exact ⟨fun n => (σ n).ix t, fun n => by simp only [hσ]; rfl, fun n => hU2 n t⟩
  obtain ⟨N, hN⟩ : ∃ N, N = max N₁ N₂ := ⟨_, rfl⟩
  have walk : ∀ n ≥ N, ∀ i, ∃ m', Wk H B K (cov l') (v n) m' (v (n + i)) := fun n hn i => by
    induction i with
    | zero => exact ⟨0, .nil (hN₂ n (by omega))⟩
    | succ i ih =>
      obtain ⟨m', h1⟩ := ih
      exact ⟨_, .snoc h1 (hE (n + i)) (hN₁ _ (by omega)) (hN₂ _ (by omega))⟩
  -- steps without and with a new phase
  have go1 : ∀ n, ¬ Re p (σ n) (L n) → (σ (n + 1)).x = (σ n).x ∧ (σ (n + 1)).e = (σ n).e + L n ∧
      ∀ y, (σ (n + 1)).a = some y → (σ n).a = some y ∨ y = v (n + 1) := fun n h1 => by
    rw [hσ]
    refine ⟨by simp [nxt, h1], by simp [nxt, h1], fun y hy => ?_⟩
    by_cases h2 : (σ n).a = none
    · by_cases h3 : p.T (σ n).x ≤ (σ n).e + L n
      · simp [nxt, h1, h2, h3] at hy; exact Or.inr hy.symm
      · simp [nxt, h1, h2, h3] at hy
    · left; simpa [nxt, h1, h2] using hy
  have go2 : ∀ n, Re p (σ n) (L n) → (σ (n + 1)).x = v (n + 1) ∧ (σ (n + 1)).a = none := fun n h1 => by
    rw [hσ]; exact ⟨by simp [nxt, h1], by simp [nxt, h1]⟩
  -- phases begin again and again
  have again : ∀ n, ∃ n' ≥ n, Re p (σ n') (L n') := fun n => by
    by_contra! hno
    have h1 : ∀ i, (σ (n + i)).x = (σ n).x ∧ i ≤ (σ (n + i)).e := fun i => by
      induction i with
      | zero => exact ⟨rfl, Nat.zero_le _⟩
      | succ i ih =>
        obtain ⟨a, b, -⟩ := go1 (n + i) (hno _ (by omega))
        have := (hE (n + i)).pos
        exact ⟨a.trans ih.1, by rw [← add_assoc, b]; omega⟩
    have h2 := h1 (p.Big (σ n).x)
    have h3 := (hI (n + p.Big (σ n).x)).time
    rw [h2.1] at h3
    omega
  -- some phase has a large enough scale
  obtain ⟨n₀, hn₀, hs1, hs2⟩ : ∃ n ≥ N, Re p (σ n) (L n) ∧ K ≤ p.Q (v (n + 1)) := by
    by_contra! hno
    obtain ⟨n₁, h1, h2⟩ := again N
    have h3 : ∀ i, p.Q (σ (n₁ + 1 + i)).x < K := fun i => by
      induction i with
      | zero => rw [add_zero, (go2 n₁ h2).1]; exact hno n₁ h1 h2
      | succ i ih =>
        rw [← add_assoc]
        by_cases h4 : Re p (σ (n₁ + 1 + i)) (L (n₁ + 1 + i))
        · rw [(go2 _ h4).1]; exact hno _ (by omega) h4
        · rw [(go1 _ h4).1]; exact ih
    obtain ⟨n₂, h5, h6⟩ := hK3 (n₁ + 1)
    obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le h5
    have h7 := hno (n₁ + 1 + i) (by omega) (Or.inl (by rw [h6]; exact h3 i))
    have h8 := hsp (n₁ + 1 + i)
    rw [h6] at h8
    rw [hQ] at h7
    have : rho H B k (v (n₁ + 1 + i + 1)) ≤ 2 * h * rho H B k (v (n₁ + 1 + i + 1)) :=
      Nat.le_mul_of_pos_left _ (by omega)
    omega
  -- it lasts until the next one
  have hex : ∃ i, Re p (σ (n₀ + 1 + i)) (L (n₀ + 1 + i)) := by
    obtain ⟨n', h1, h2⟩ := again (n₀ + 1)
    obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le h1
    exact ⟨i, h2⟩
  have hsame : ∀ i ≤ Nat.find hex, (σ (n₀ + 1 + i)).x = v (n₀ + 1) ∧
      ∀ y, (σ (n₀ + 1 + i)).a = some y → ∃ i' ≤ i, y = v (n₀ + 1 + i') := fun i => by
    induction i with
    | zero =>
      intro _
      obtain ⟨a, b⟩ := go2 n₀ hs1
      exact ⟨a, fun y hy => by rw [add_zero, b] at hy; simp at hy⟩
    | succ i ih =>
      intro hi
      obtain ⟨a, b⟩ := ih (by omega)
      obtain ⟨c, -, d⟩ := go1 _ (Nat.find_min hex (show i < Nat.find hex by omega))
      refine ⟨c.trans a, fun y hy => ?_⟩
      rcases d y hy with h1 | h1
      · obtain ⟨i', h2, h3⟩ := b y h1; exact ⟨i', by omega, h3⟩
      · exact ⟨i + 1, le_rfl, h1⟩
  have hre := Nat.find_spec hex
  obtain ⟨i, hi⟩ : ∃ i, i = Nat.find hex := ⟨_, rfl⟩
  rw [← hi] at hre hsame
  obtain ⟨hx, ha⟩ := hsame i le_rfl
  have hinv := hI (n₀ + 1 + i)
  have hLK := hN₁ (n₀ + 1 + i) (by omega)
  have hbig : p.Big (σ (n₀ + 1 + i)).x ≤ (σ (n₀ + 1 + i)).e + L (n₀ + 1 + i) := by
    rcases hre with h1 | h1
    · rw [hx] at h1; omega
    · exact h1
  have hB := hBig (σ (n₀ + 1 + i)).x
  have hLW := hW (n₀ + 1 + i)
  rcases hay : (σ (n₀ + 1 + i)).a with _ | y
  · have := hinv.early hay; omega
  · obtain ⟨h1, h2⟩ := hinv.done y hay
    obtain ⟨i', h3, h4⟩ := ha y hay
    obtain ⟨m', h5⟩ := walk (n₀ + 1 + i') (by omega) (i + 1 - i')
    rw [show n₀ + 1 + i' + (i + 1 - i') = n₀ + 1 + i + 1 by omega, ← h4] at h5
    have h6 := hl3 _ _ _ h5
    have h7 : h * K ≤ p.T (σ (n₀ + 1 + i)).x := by
      rw [hQ] at hs2
      rw [hx, hT, hJ, mul_assoc]
      exact Nat.mul_le_mul_left _ hs2
    obtain ⟨j, hj⟩ := hen _ y h1 _ (h6.trans h7)
    have h8 := h2 j
    rw [hj] at h8
    have h9 := hU1 (n₀ + 1 + i) j
    omega

/-- **Theorem C.** `H` is a connected graph in which all vertices outside `B` have exactly two neighbours, and
`n = |B|`. Nothing is assumed about the lengths of the roads. Let `h, s ≥ 1`, `2 ≤ k < n` and `2 ^ J = 2 h ^ 2`. Then
`(4 n / s) ln n + n / h + (2 J + 3) (5 n ln n / (k - 1) + 1) + k ^ 2 s (k (s + 1)) ^ J + 2` cops win. -/
theorem all_copsWin [Fintype P] (hH : H.Connected) (h2 : TwoNbrs H B) {h k s J : ℕ} (hh : 0 < h) (hs : 0 < s)
    (hk : 2 ≤ k) (hkn : k < Fintype.card B) (hJ : 2 ^ J = h * (2 * h)) {I : Type} [Fintype I]
    (hc : 4 * Fintype.card B / s * Real.log (Fintype.card B) + Fintype.card B / h +
      (2 * J + 3) * (5 * Fintype.card B * Real.log (Fintype.card B) / (k - 1) + 1) +
      k * (k * s * (k * (s + 1)) ^ J) + 2 ≤ (Fintype.card I : ℝ)) :
    CopsWin (fun a b => a = b ∨ H.Adj a b) I := by
  classical
  have hn2 : 2 ≤ Fintype.card B := by omega
  have : Nonempty B := Fintype.card_pos_iff.1 (by omega)
  obtain ⟨b₀⟩ := ‹Nonempty B›
  have : Nonempty B := ⟨b₀⟩
  have hB : B.Nonempty := ⟨b₀, b₀.2⟩
  have hk1 : (0 : ℝ) < k - 1 := by have : (2 : ℝ) ≤ k := by exact_mod_cast hk
                                   linarith
  have hlog : 0 ≤ Real.log (Fintype.card B) := Real.log_natCast_nonneg _
  -- every road has an end, as every vertex outside `B` lies on the way to a junction
  obtain ⟨W, hW⟩ : ∃ W, RoadsLe H B W := roads_bounded hH h2 hB
  obtain ⟨C, hC, hfree⟩ := exists_guards (Jn H B) (len H B) s
    (⌊4 * Fintype.card B / s * Real.log (Fintype.card B)⌋₊ + 1) hs (by push_cast; exact Nat.lt_floor_add_one _)
  set F := free (Jn H B) (len H B) C with hFdef
  obtain ⟨r, hr⟩ : ∃ r, r = ⌈5 * Fintype.card B * Real.log (Fintype.card B) / (k - 1 : ℝ)⌉₊ := ⟨_, rfl⟩
  have hr1 : 5 * Fintype.card B * Real.log (Fintype.card B) ≤ (k - 1 : ℝ) * r := by
    have := Nat.le_ceil (5 * Fintype.card B * Real.log (Fintype.card B) / (k - 1 : ℝ))
    rw [← hr, div_le_iff₀ hk1] at this
    linarith
  obtain ⟨R₀, hR₀⟩ := exists_dense (H := H) hn2 (k := k) (by omega) hkn hr1
  have hρ := rho_pos hH (k := k) (by omega) hkn
  have hsq := fun i : ℕ => exists_squad hn2 (fun x u v => del H B u v ≤ 2 ^ i * rho H B k x)
    (fun x => stg H B k F x i) (fun x => cor H B k F x i) (k := k) (by omega) hr1 (fun x => core_sub _ _ _ _)
    (fun x => by
      have h4 := core_nb (del H B) k (2 ^ i * rho H B k x) (stg H B k F x i)
      unfold cor
      convert h4 using 2
      ext; simp [nb])
    (fun x S' h1 h3 => (exists_core (del H B) k (2 ^ i * rho H B k x) (stg H B k F x i)).choose_spec.2.2 S' h1 (by
      convert h3 using 2; ext; simp [nb]))
  choose R f hf1 hf2 using hsq
  have htar : ∀ (i : ℕ) (j : Fin r) (x : B), ∃ a : B, H.dist (R i j : P) a ≤ 2 ^ i * rho H B k x ∧
      ∀ a' ∈ stg H B k F x i \ cor H B k F x i, f i x a' = some j → a = a' := fun i j x => by
    by_cases hex : ∃ a' ∈ stg H B k F x i \ cor H B k F x i, f i x a' = some j
    · obtain ⟨a, ha, ha'⟩ := hex
      obtain ⟨j', h3, h4⟩ := hf1 i x a ha
      obtain rfl : j' = j := Option.some.inj (h3.symm.trans ha')
      exact ⟨a, by rw [SimpleGraph.dist_comm]; exact h4, fun a' h1 h5 => hf2 i x a ha a' h1 (ha'.trans h5.symm)⟩
    · push Not at hex
      exact ⟨R i j, by simp, fun a' h1 h3 => absurd h3 (hex a' h1)⟩
  choose g hg1 hg2 using htar
  obtain ⟨M, hM⟩ : ∃ M, M = k * (k * s * (k * (s + 1)) ^ J) := ⟨_, rfl⟩
  have hM0 : 0 < M := by rw [hM]; positivity
  have hen : ∀ y x : B, ∃ en : Fin M → B, y ∈ cor H B k F x J → ∀ w : B, H.dist (y : P) w ≤ 2 ^ J * rho H B k x →
      ∃ j, en j = w := fun y x => by
    by_cases hy : y ∈ cor H B k F x J
    · set S := nb (del H B) (2 ^ J * rho H B k x) (cor H B k F x J)
      have h3 : #S ≤ M := by
        rw [hM]
        exact (core_nb _ _ _ _).trans (Nat.mul_le_mul_left _
          ((card_le_card (core_sub _ _ _ _)).trans (stg_card (by omega) hfree x J)))
      have h4 : ∀ w : B, H.dist (y : P) w ≤ 2 ^ J * rho H B k x → w ∈ S := fun w hw => by
        simp only [S, nb, mem_filter, mem_univ, true_and]; exact ⟨y, hy, hw⟩
      have : Nonempty S := ⟨⟨y, h4 y (by simp)⟩⟩
      obtain ⟨e⟩ : Nonempty (S ↪ Fin M) := Function.Embedding.nonempty_of_card_le (by simpa using h3)
      refine ⟨fun j => (Function.invFun e j).1, fun _ w hw => ⟨e ⟨w, h4 w hw⟩, ?_⟩⟩
      exact congrArg Subtype.val (Function.leftInverse_invFun e.injective ⟨w, h4 w hw⟩)
    · exact ⟨fun _ => y, fun h => absurd h hy⟩
  choose en hen using hen
  obtain ⟨gs, hgs, hgl⟩ := exists_guard_list hH h W (B := B)
  set Dm := univ.sup fun a : P × P => H.dist a.1 a.2 with hDm
  let p : Pl H B J r M gs.length :=
    { T := fun x => 2 ^ J * rho H B k x
      Q := fun x => 2 * h * rho H B k x
      Big := fun x => 3 * (2 ^ J * rho H B k x) + 2 * h * rho H B k x + W + Dm + 1
      R := R, g := g, en := en, b := b₀, gd := fun t => gs.get t }
  let Jx : Type := (C ⊕ Fin r) ⊕ (Fin gs.length ⊕ ((Bool × Fin (J + 1) × Fin r) ⊕ Fin M))
  let ps : Mm P B J r M gs.length → Jx → P := fun σ => Sum.elim (Sum.elim (fun c => (c.1 : P)) fun j => (R₀ j : P))
    (Sum.elim (fun t => (gs.get t).q (σ.ix t)) (Sum.elim (fun z => σ.sq z.1 z.2.1 z.2.2) σ.rs))
  let init : B → Mm P B J r M gs.length := fun q =>
    { col := true, x := q, e := 0, a := none, sq := fun _ i j => R i j, rs := fun _ => b₀, ix := fun _ => 0 }
  have hwin : CopsWin (Mv H) (Option Jx) := by
    refine machine hH h2 hW hB ps init (ps (init b₀)) (fun _ => rfl) (nxt hH p) (fun σ v L i => ?_)
      fun σ v L h0 hσ hr hLW hU => ?_
    · rcases i with (c | j) | (t | (z | j))
      · simp [ps]
      · simp [ps]
      · have := tow_le (σ.ix t) ((gs.get t).f v) L
        exact (gs.get t).dist_le hH this.2 this.1
      · exact dist_go hH _ _ _
      · exact dist_go hH _ _ _
    · have hF : ∀ n, v (n + 1) ∈ F (v n) := fun n => by
        by_contra hfr
        obtain ⟨c, hc, h3⟩ := guarded (hr n) hfr
        have := hU n (Sum.inl (Sum.inl ⟨c, hc⟩))
        exact absurd h3 (not_le.2 this)
      have hsp : ∀ n, L n < rho H B k (v (n + 1)) := fun n => by
        by_contra! h3
        obtain ⟨j, h4⟩ := hR₀ _ _ h3
        exact absurd h4 (not_le.2 (hU n (Sum.inl (Sum.inr j))))
      have hI : ∀ n, Inv p k F W Dm (σ n) (v n) := fun n => by
        induction n with
        | zero =>
          rw [h0]
          refine ⟨fun i j _ => ?_, fun i j _ => ?_, fun i j => ?_, fun i j => ?_, ?_, fun _ => ?_, fun i _ h3 => ?_,
            fun _ => ?_, fun y h3 => ?_⟩
          · exact hg1 i j _
          · simp [init, p]
          · simp [init, p]
          · simp [init, p]
          · simp [init, p]
          · simp [init]
          · have := Nat.mul_pos (show 0 < 2 ^ i by positivity) (hρ (v 0))
            simp only [init] at h3
            omega
          · exact Nat.mul_pos (by positivity) (hρ (v 0))
          · simp [init] at h3
        | succ n ih =>
          rw [hσ]
          exact ih.next hH hh hJ (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
            (fun a b => le_sup (f := fun a : P × P => H.dist a.1 a.2) (mem_univ (a, b))) hρ hg1
            (fun i x a h3 h4 => by
              have h5 := mem_sdiff.2 ⟨h3, h4⟩
              obtain ⟨j, h6, -⟩ := hf1 i x a h5
              exact ⟨j, hg2 i j x a h5 h6⟩) (hLW n) (dist_road (hr n)) (hF n) (hsp n)
            fun c i j => hU n (Sum.inr (Sum.inr (Sum.inl (c, i, j))))
      exact no_run hH hh hJ (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun x y h3 w h4 => hen y x h3 w h4) hgs hgl
        (fun g hg => List.mem_iff_get.1 hg) hσ hr hLW hI hsp
        (fun n j => hU n (Sum.inr (Sum.inr (Sum.inr j)))) fun n t => hU n (Sum.inr (Sum.inl t))
  refine hwin.more ?_
  have h3 : ((Fintype.card (Option Jx) : ℕ) : ℝ) ≤ Fintype.card I := by
    refine le_trans ?_ hc
    simp only [Jx, Fintype.card_option, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, Fintype.card_coe,
      Fintype.card_bool]
    have h4 : (#C : ℝ) ≤ ⌊4 * Fintype.card B / s * Real.log (Fintype.card B)⌋₊ + 1 := by exact_mod_cast hC
    have h5 := Nat.floor_le (show 0 ≤ 4 * Fintype.card B / s * Real.log (Fintype.card B) by positivity)
    have h6 := (Nat.ceil_lt_add_one (show 0 ≤ 5 * Fintype.card B * Real.log (Fintype.card B) / (k - 1 : ℝ) by
      positivity)).le
    rw [← hr] at h6
    have h7 : (gs.length : ℝ) ≤ Fintype.card B / h := by
      rw [le_div_iff₀ (by exact_mod_cast hh)]
      have := hgs.card.trans (card_le_univ _)
      rw [mul_comm]; exact_mod_cast this
    have h8 := mul_le_mul_of_nonneg_left h6 (show (0 : ℝ) ≤ 2 * J + 3 by positivity)
    have h9 : (M : ℝ) = k * (k * s * (k * (s + 1)) ^ J) := by rw [hM]; push_cast; ring
    push_cast
    rw [← h9]
    linarith
  exact_mod_cast h3

end All
end Chase

import Digraph.Cover

/-! # Guarding a set, and moving along a tree of sets

A set `S` with `s` vertices in a connected graph of diameter at most `D` can be guarded for ever by about `D √s` cops, up to logarithms: after some
time the robber is caught whenever he enters `S`. With a plan that searches the graph by sets of at most `s` vertices, such as a tree
decomposition, twice as many cops win. -/

open Finset

namespace Chase
namespace TW

variable {V : Type} (G : SimpleGraph V)

/-- The robber can go from `x` to `y` without entering `S`. -/
def Free (S : Finset V) : V → V → Prop := Relation.ReflTransGen fun a b => G.Adj a b ∧ b ∉ S

/-- **A search plan** by sets of at most `s` vertices. `pos` numbers the situations: a set is guarded and the robber is at `x` outside it. Then a next set is
named, such that wherever he goes meanwhile without entering the guarded set, the situation after the change has a smaller rank. -/
structure Plan (s : ℕ) where
  ι : Type
  bag : ι → Finset V
  card : ∀ i, #(bag i) ≤ s
  start : ι
  next : ι → V → ι
  rank : ι → V → ℕ
  down : ∀ i x y, x ∉ bag i → Free G (bag i) x y → y ∉ bag (next i x) → rank (next i x) y < rank i x

variable {G}

open Classical in
noncomputable def lab (S : Finset V) (v : V) : Option S := if h : v ∈ S then some ⟨v, h⟩ else none

lemma lab_eq {S : Finset V} {a x : V} (hx : x ∈ S) (h : lab S a = lab S x) : a = x := by
  by_cases ha : a ∈ S
  · simpa [lab, ha, hx] using h
  · simp [lab, ha, hx] at h


lemma lab_surj {S : Finset V} (h : ∃ v, v ∉ S) : Function.Surjective (lab S) := by
  rintro (_ | ⟨x, hx⟩)
  · obtain ⟨v, hv⟩ := h
    exact ⟨v, by simp [lab, hv]⟩
  · exact ⟨x, by simp [lab, hx]⟩

abbrev We (G : SimpleGraph V) (S : Finset V) {A : Type} (m : ℕ) (c : A → V) (x : V) : Prop :=
  WinE (Lm (Mv G) (lab S)) (m + 1) c x

/-- From all places a team can name the robber's class after exactly `m` rounds. -/
def Ready (G : SimpleGraph V) (S : Finset V) (A : Type) (m : ℕ) : Prop := ∀ (c : A → V) (x : V), We G S m c x

lemma Ready.up {S : Finset V} {A : Type} {m m' : ℕ} (h : Ready G S A m) (hm : m ≤ m') : Ready G S A m' := by
  induction m', hm using Nat.le_induction with
  | base => exact h
  | succ k _ ih => exact fun c x y _ => ⟨c, fun i => (Or.inl rfl : Mv G (c i) (c i)), ih c y⟩

/-- Team `r` names the class after `τ r` rounds. Only the late teams are known to be on time. -/
def Gd (G : SimpleGraph V) (S : Finset V) {A : Type} (m j : ℕ) (c : Fin (m + 1) → A → V) (x : V) : Prop :=
  ∃ τ : Fin (m + 1) ≃ Fin (m + 1), ∀ r, m ≤ (τ r : ℕ) + j → We G S (τ r : ℕ) (c r) x

lemma Gd.zero {S : Finset V} {A : Type} {m : ℕ} (h : Ready G S A m) (c : Fin (m + 1) → A → V) (x : V) : Gd G S m 0 c x := by
  refine ⟨Equiv.refl _, fun r hr => ?_⟩
  have : ((Equiv.refl (Fin (m + 1)) r : Fin (m + 1)) : ℕ) = m := by
    have := (Equiv.refl (Fin (m + 1)) r).isLt; omega
  rw [this]; exact h _ _

lemma Gd.hit {S : Finset V} {A : Type} {m : ℕ} {c : Fin (m + 1) → A → V} {x : V} (h : Gd G S m m c x) (hx : x ∈ S) :
    ∃ r i, c r i = x := by
  obtain ⟨τ, hτ⟩ := h
  have h0 := hτ (τ.symm 0) (by omega)
  rw [Equiv.apply_symm_apply] at h0
  obtain ⟨c', h1, i, h2⟩ := h0 (lab S x) rfl
  exact ⟨_, i, lab_eq hx ((h1 i).trans h2)⟩

lemma Gd.step {S : Finset V} {A : Type} {m j : ℕ} (hR : Ready G S A m) {c : Fin (m + 1) → A → V} {x y : V} (h : Gd G S m j c x)
    (hxy : Mv G x y) : ∃ c' : Fin (m + 1) → A → V, (∀ r i, Mv G (c r i) (c' r i)) ∧ Gd G S m (j + 1) c' y := by
  obtain ⟨τ, hτ⟩ := h
  have key : ∀ r, ∃ c' : A → V, (∀ i, Mv G (c r i) (c' i)) ∧ ∀ k, (τ r : ℕ) = k + 1 → m ≤ k + 1 + j → We G S k c' y := by
    intro r
    by_cases hr : ∃ k, (τ r : ℕ) = k + 1 ∧ m ≤ k + 1 + j
    · obtain ⟨k, hk, hk'⟩ := hr
      have h1 := hτ r (by omega)
      rw [hk] at h1
      obtain ⟨c', h2, h3⟩ := h1 y hxy
      refine ⟨c', h2, fun k' hk1 _ => ?_⟩
      obtain rfl : k' = k := by omega
      exact h3
    · exact ⟨c r, fun i => Or.inl rfl, fun k h1 h2 => absurd ⟨k, h1, h2⟩ hr⟩
  choose c' h1 h2 using key
  refine ⟨c', h1, τ.trans (finRotate (m + 1)).symm, fun r hr => ?_⟩
  set q := (τ.trans (finRotate (m + 1)).symm) r with hq
  have e : τ r = finRotate (m + 1) q := by rw [hq]; simp
  by_cases hm : (q : ℕ) = m
  · rw [hm]; exact hR _ _
  · have hlt : q < Fin.last m := by
      rw [Fin.lt_def, Fin.val_last]; have := q.isLt; omega
    have e2 : (τ r : ℕ) = q + 1 := by rw [e, coe_finRotate_of_ne_last hlt.ne]
    exact h2 r q e2 (by omega)

/-- Two families of teams. -/
abbrev Fm (A : Type) (m : ℕ) : Type := Bool × Fin (m + 1) × A

abbrev fam {A : Type} {m : ℕ} (c : Fm A m → V) (b : Bool) : Fin (m + 1) → A → V := fun r i => c (b, r, i)

lemma caught {A : Type} [Finite V] {m : ℕ} {S : Finset V} {c : Fm A m → V} {b : Bool} {x : V} (h : Gd G S m m (fam c b) x)
    (hx : x ∈ S) : ∃ i, c i = x := by
  obtain ⟨r, i, h⟩ := h.hit hx
  exact ⟨_, h⟩

lemma both {A : Type} {m j k : ℕ} {S S' : Finset V} {b : Bool} {c : Fm A m → V} {x y : V} (hR : Ready G S A m) (hR' : Ready G S' A m)
    (h : Gd G S m j (fam c b) x) (h' : Gd G S' m k (fam c (!b)) x) (hxy : Mv G x y) :
    ∃ c' : Fm A m → V, (∀ i, Mv G (c i) (c' i)) ∧ Gd G S m (j + 1) (fam c' b) y ∧ Gd G S' m (k + 1) (fam c' (!b)) y := by
  obtain ⟨a, h1, h2⟩ := h.step hR hxy
  obtain ⟨a', h3, h4⟩ := h'.step hR' hxy
  refine ⟨fun i => if i.1 = b then a i.2.1 i.2.2 else a' i.2.1 i.2.2, ?_, ?_, ?_⟩
  · rintro ⟨b', r, i⟩
    by_cases hb : b' = b
    · subst hb; simpa using h1 r i
    · obtain rfl : b' = !b := by cases b <;> cases b' <;> simp_all
      simpa using h3 r i
  · have e : fam (fun i : Fm A m => if i.1 = b then a i.2.1 i.2.2 else a' i.2.1 i.2.2) b = a := by funext r i; simp [fam]
    rw [e]; exact h2
  · have e : fam (fun i : Fm A m => if i.1 = b then a i.2.1 i.2.2 else a' i.2.1 i.2.2) (!b) = a' := by funext r i; simp [fam]
    rw [e]; exact h4

lemma Gd.more {S : Finset V} {A : Type} {m j : ℕ} {c : Fin (m + 1) → A → V} {x : V} (h : Gd G S m (m + j) c x) : Gd G S m m c x := by
  obtain ⟨τ, h⟩ := h
  exact ⟨τ, fun r _ => h r (by omega)⟩

lemma hunt [Finite V] {A : Type} {m s : ℕ} (P : Plan G s) (hR : ∀ i, Ready G (P.bag i) A m) : ∀ (n : ℕ) (i : P.ι) (b : Bool) (c : Fm A m → V)
    (x : V), P.rank i x < n → Gd G (P.bag i) m m (fam c b) x → (∃ i, c i = x) ∨ ∀ y, Mv G x y → Wins (Mv G) c y := by
  intro n
  induction n with
  | zero => intro i b c x hn; omega
  | succ n ihn =>
    intro i b c x hn h
    by_cases hx : x ∈ P.bag i
    · exact Or.inl (caught h hx)
    have inner : ∀ (k j : ℕ), j + k = m → ∀ (c : Fm A m → V) (z : V), z ∉ P.bag i → Free G (P.bag i) x z → Gd G (P.bag i) m m (fam c b) z →
        Gd G (P.bag (P.next i x)) m j (fam c (!b)) z → (∃ i, c i = z) ∨ ∀ y, Mv G z y → Wins (Mv G) c y := by
      intro k
      induction k with
      | zero =>
        intro j hj c z hz hf h1 h2
        obtain rfl : j = m := by omega
        by_cases hz' : z ∈ P.bag (P.next i x)
        · exact Or.inl (caught h2 hz')
        · exact ihn _ _ c z (by have := P.down i x z hx hf hz'; omega) h2
      | succ k ih =>
        intro j hj c z hz hf h1 h2
        refine Or.inr fun y hy => ?_
        obtain ⟨c', a1, a2, a3⟩ := both (hR _) (hR _) h1 h2 hy
        refine wins_step c' a1 ?_
        by_cases hyS : y ∈ P.bag i
        · exact Or.inl (caught a2.more hyS)
        · refine ih (j + 1) (by omega) c' y hyS ?_ a2.more a3
          rcases hy with rfl | hy
          exacts [hf, hf.tail ⟨hy, hyS⟩]
    exact inner m 0 (by omega) c x hx .refl h (Gd.zero (hR _) _ _)

lemma warm [Finite V] {A : Type} {m s : ℕ} (P : Plan G s) (hR : ∀ i, Ready G (P.bag i) A m) : ∀ (k j : ℕ), j + k = m → ∀ (c : Fm A m → V)
    (x : V), Gd G (P.bag P.start) m j (fam c true) x → (∃ i, c i = x) ∨ ∀ y, Mv G x y → Wins (Mv G) c y := by
  intro k
  induction k with
  | zero =>
    intro j hj c x h
    obtain rfl : j = m := by omega
    exact hunt P hR _ _ true c x (Nat.lt_succ_self _) h
  | succ k ih =>
    intro j hj c x h
    refine Or.inr fun y hy => ?_
    obtain ⟨c', a1, a2, _⟩ := both (hR _) (hR P.start) h (Gd.zero (hR _) _ _) hy
    exact wins_step c' a1 (ih (j + 1) (by omega) c' y a2)

/-- **Cops, search plans and the diameter.** Let `G` be connected with `n` vertices, any two at distance at most `D`, where `D ≥ 1`, and let
there be a search plan by sets of at most `s < n` vertices. Let `r = (D + 1)(34 ln n + 2)`. Then `2 r (√(s+1) ln(s+1) + 544 (1 + ln n)² + 1)`
cops win. A tree decomposition of width `w` is such a plan with `s = w + 1`. -/
theorem plan_copsWin [Fintype V] (hG : G.Connected) {s D : ℕ} (P : Plan G s) (hs : s < Fintype.card V) (hD : 0 < D)
    (hd : ∀ a b, G.dist a b ≤ D) {I : Type} [Fintype I]
    (hI : 2 * ((D + 1) * (34 * Real.log (Fintype.card V) + 2)) *
      (√(s + 1) * Real.log (s + 1) + 544 * (1 + Real.log (Fintype.card V)) ^ 2 + 1) ≤ Fintype.card I) :
    CopsWin (Mv G) I := by
  classical
  have hV : Nonempty V := hG.nonempty
  set n := Fintype.card V with hn
  have hL : 0 ≤ Real.log (n : ℝ) := Real.log_natCast_nonneg n
  have hls : 0 ≤ Real.log ((s : ℝ) + 1) := Real.log_nonneg (by linarith [(Nat.cast_nonneg s : (0 : ℝ) ≤ s)])
  set K : ℝ := √(s + 1) * Real.log (s + 1) + 544 * (1 + Real.log n) ^ 2 with hK
  have hK0 : 0 ≤ K := by positivity
  set r : ℝ := (D + 1) * (34 * Real.log n + 2) with hr
  have hr2 : 2 ≤ r := by
    have : (1 : ℝ) ≤ D := by exact_mod_cast hD
    rw [hr]; nlinarith
  have hreach : ∀ a b, Steps (Mv G) D a b := fun a b => by
    obtain ⟨p, hp⟩ := hG.exists_walk_length_eq_dist a b
    exact steps_lazy p D (hp.trans_le (hd a b))
  obtain ⟨m, hm⟩ : ∃ m : ℕ, ⌊r⌋₊ = m + 1 := ⟨⌊r⌋₊ - 1, by have : 1 ≤ ⌊r⌋₊ := Nat.le_floor (by norm_num; linarith)
                                                          omega⟩
  have hR : ∀ i, Ready G (P.bag i) (Fin ⌈K⌉₊) m := by
    intro i
    have h1 : ∃ v, v ∉ P.bag i := by
      by_contra h
      push Not at h
      have := card_le_card (fun v _ => h v : (univ : Finset V) ⊆ P.bag i)
      rw [card_univ] at this
      have := P.card i
      omega
    obtain ⟨m', h2, h3⟩ := winE_classes (M := Mv G) (lab_surj h1) hD hreach (I := Fin ⌈K⌉₊) n le_rfl (by
      rw [Fintype.card_option, Fintype.card_coe, Fintype.card_fin]
      refine le_trans ?_ (Nat.le_ceil K)
      have h4 : ((#(P.bag i) + 1 : ℕ) : ℝ) ≤ s + 1 := by exact_mod_cast Nat.succ_le_succ (P.card i)
      have h5 : (0 : ℝ) < ((#(P.bag i) + 1 : ℕ) : ℝ) := by positivity
      have h6 := Real.log_le_log h5 h4
      have h7 := Real.sqrt_le_sqrt h4
      have h8 : 0 ≤ Real.log ((#(P.bag i) + 1 : ℕ) : ℝ) := Real.log_natCast_nonneg _
      have := mul_le_mul h7 h6 h8 (Real.sqrt_nonneg _)
      linarith)
    refine Ready.up (m := m') (fun c x => h3 c x) ?_
    have : m' + 1 ≤ ⌊r⌋₊ := Nat.le_floor (by push_cast; exact h2)
    omega
  have hw : CopsWin (Mv G) (Fm (Fin ⌈K⌉₊) m) := ⟨fun _ => Classical.arbitrary V, fun x =>
    wins_step _ (fun i => Or.inl rfl) (warm P hR m 0 (by omega) _ x (Gd.zero (hR _) _ _))⟩
  have hc : Fintype.card (Fm (Fin ⌈K⌉₊) m) ≤ Fintype.card I := by
    simp only [Fintype.card_prod, Fintype.card_fin, Fintype.card_bool]
    have h1 := (Nat.ceil_lt_add_one hK0).le
    have h2 : ((m + 1 : ℕ) : ℝ) ≤ r := by rw [← hm]; exact Nat.floor_le (by linarith)
    have h3 : ((m + 1 : ℕ) : ℝ) * ⌈K⌉₊ ≤ r * (K + 1) := mul_le_mul h2 h1 (Nat.cast_nonneg _) (by linarith)
    have h4 : ((2 * ((m + 1) * ⌈K⌉₊) : ℕ) : ℝ) ≤ Fintype.card I := by push_cast at h3 ⊢; linarith
    exact_mod_cast h4
  have hKp : 0 < ⌈K⌉₊ := Nat.ceil_pos.2 (by rw [hK]; positivity)
  have : Nonempty (Fm (Fin ⌈K⌉₊) m) := ⟨(true, 0, ⟨0, hKp⟩)⟩
  exact hw.more hc

end TW
end Chase

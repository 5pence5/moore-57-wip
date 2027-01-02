import Digraph.Roads
import Digraph.Guards

/-! # Roads of any length: from robber walks to the game

One cop follows the robber's trail. Each wait or return between junctions shortens it, so it is enough
to win against walks without them. The other cops follow routes fixed in advance. -/

namespace Chase
open Finset

section Clean
variable {P I : Type} [Finite P] {H : SimpleGraph P} {B : Set P}

/-- Tail at `z`, the other cops at `c`. -/
abbrev tl (z : P) (c : I → P) : Option I → P := fun o => o.elim z c

/-- All positions with a trail of length `n` are won. -/
def GoodP (H : SimpleGraph P) (I : Type) (n : ℕ) : Prop :=
  ∀ (z : P) (c : I → P) q p, Steps H.Adj n z q → H.Adj q p → Wins (Mv H) (tl z c) p

/-- One round. Either the trail gets shorter, or the robber goes forward. -/
lemma roundP {n : ℕ} (hn : ∀ n' < n, GoodP H I n') {z : P} {c c' : I → P} {q p : P}
    (ht : Steps H.Adj n z q) (hl : H.Adj q p) (hc : ∀ i, Mv H (c i) (c' i))
    (hnext : ∀ z' y, Steps H.Adj n z' p → H.Adj p y → (p ∈ B ∨ y ≠ q) → Wins (Mv H) (tl z' c') y) :
    Wins (Mv H) (tl z c) p := by
  cases n with
  | zero =>
    obtain rfl : z = q := ht
    exact wins_step (tl p c') (fun o => by
      cases o with
      | none => exact Or.inr hl
      | some i => exact hc i) (Or.inl ⟨none, rfl⟩)
  | succ n =>
    obtain ⟨z', hz, ht⟩ := ht
    refine wins_step (tl z' c') (fun o => by
      cases o with
      | none => exact Or.inr hz
      | some i => exact hc i) (Or.inr fun y hy => ?_)
    rcases hy with rfl | hy
    · exact hn n (Nat.lt_succ_self n) _ c' q p ht hl
    · by_cases hpy : p ∈ B ∨ y ≠ q
      · exact hnext _ y (ht.add n (Steps.single hl)) hy hpy
      · push Not at hpy
        obtain ⟨-, rfl⟩ := hpy
        cases n with
        | zero =>
          obtain rfl : z' = y := ht
          exact ⟨0, none, rfl⟩
        | succ n =>
          obtain ⟨q', h3, h4⟩ := steps_snoc ht
          exact hn n (by omega) _ c' q' y h3 h4

/-- A walk that never waits and never turns round between junctions. -/
def Path (H : SimpleGraph P) (B : Set P) (ρ : ℕ → P) : Prop :=
  ∀ t, H.Adj (ρ t) (ρ (t + 1)) ∧ (ρ (t + 1) ∈ B ∨ ρ (t + 2) ≠ ρ t)

/-- The cops follow fixed routes `c`. If every robber walk leads to a won position at some time, then the
starting position is won. -/
lemma routes {n : ℕ} (hn : ∀ n' < n, GoodP H I n') (c : ℕ → I → P) (hc : ∀ t i, Mv H (c t i) (c (t + 1) i))
    {q p z : P} (ht : Steps H.Adj n z q) (hl : H.Adj q p)
    (h : ∀ ρ, Path H B ρ → ρ 0 = q → ρ 1 = p →
      ∃ t, ∀ z, Steps H.Adj n z (ρ t) → Wins (Mv H) (tl z (c t)) (ρ (t + 1))) :
    Wins (Mv H) (tl z (c 0)) p := by
  by_contra hcon
  let Bad : ℕ → P × P → Prop := fun t d => H.Adj d.1 d.2 ∧ ∃ z, Steps H.Adj n z d.1 ∧
    ¬ Wins (Mv H) (tl z (c t)) d.2
  have step : ∀ t (d : {d // Bad t d}), ∃ y, (d.1.2 ∈ B ∨ y ≠ d.1.1) ∧ Bad (t + 1) (d.1.2, y) := by
    rintro t ⟨⟨q, p⟩, hl, z, hz, hw⟩
    by_contra! hno
    refine hw (roundP (B := B) hn hz hl (hc t) fun z' y h1 h2 h3 => ?_)
    by_contra h4
    exact hno y h3 ⟨h2, z', h1, h4⟩
  choose nx h1 h2 using step
  let f : ∀ t, {d // Bad t d} := fun t => Nat.rec ⟨(q, p), hl, z, ht, hcon⟩
    (fun t d => ⟨(d.1.2, nx t d), h2 t d⟩) t
  obtain ⟨t, h3⟩ := h (fun t => (f t).1.1) (fun t => ⟨(f t).2.1, h1 t (f t)⟩) rfl rfl
  obtain ⟨-, z', h4, h5⟩ := (f t).2
  exact h5 (h3 z' h4)

/-! ### Distances -/

variable (hH : H.Connected)

/-- The position after `j` steps on a shortest way from `a` to `b`. -/
noncomputable def go (hH : H.Connected) (a b : P) (j : ℕ) : P :=
  (hH.exists_walk_length_eq_dist a b).choose.getVert j

lemma go_zero (a b : P) : go hH a b 0 = a := by simp [go]

lemma go_end {a b : P} {j : ℕ} (h : H.dist a b ≤ j) : go hH a b j = b :=
  SimpleGraph.Walk.getVert_of_length_le _
    ((hH.exists_walk_length_eq_dist a b).choose_spec.trans_le h)

lemma go_step (a b : P) (j : ℕ) : Mv H (go hH a b j) (go hH a b (j + 1)) := by
  rcases lt_or_ge j (H.dist a b) with h | h
  · exact Or.inr (SimpleGraph.Walk.adj_getVert_succ _
      (h.trans_eq (hH.exists_walk_length_eq_dist a b).choose_spec.symm))
  · exact Or.inl (by rw [go_end hH h, go_end hH (h.trans (Nat.le_succ j))])

lemma go_dist (a b : P) (j : ℕ) : H.dist (go hH a b j) b ≤ H.dist a b - j := by
  have h1 := (hH.exists_walk_length_eq_dist a b).choose_spec
  have h2 := SimpleGraph.dist_le ((hH.exists_walk_length_eq_dist a b).choose.drop j)
  rw [SimpleGraph.Walk.drop_length, h1] at h2
  exact h2

lemma Steps.reach : ∀ {n : ℕ} {a b : P}, Steps H.Adj n a b → H.Reachable a b
  | 0, _, _, h => by cases h; exact .refl _
  | _ + 1, _, _, ⟨_, h1, h2⟩ => h1.reachable.trans (Steps.reach h2)

lemma dist_steps {n : ℕ} : ∀ {a b : P}, Steps H.Adj n a b → H.dist a b ≤ n := by
  induction n with
  | zero => rintro a b h; cases h; simp
  | succ n ih =>
    rintro a b ⟨z, h1, h2⟩
    have h3 := ih h2
    obtain ⟨w, hw⟩ := (Steps.reach h2).exists_walk_length_eq_dist
    have := SimpleGraph.dist_le (SimpleGraph.Walk.cons h1 w)
    rw [SimpleGraph.Walk.length_cons] at this
    omega

lemma Path.steps {ρ : ℕ → P} (h : Path H B ρ) (a : ℕ) : ∀ m, Steps H.Adj m (ρ a) (ρ (a + m))
  | 0 => rfl
  | m + 1 => (h.steps a m).add m (Steps.single (h (a + m)).1)

/-! ### Chasing -/

include hH in
/-- A cop who can be at the robber's next junction in time catches him. -/
lemma chase (h2 : TwoNbrs H B) {n : ℕ} (hn : ∀ n' < n, GoodP H I n') : ∀ (r : ℕ) {z : P} {c : I → P} {q p v : P},
    Steps H.Adj n z q → H.Adj q p → Arrive H B r q p v → (∃ i, H.dist (c i) v ≤ r + 1) →
    Wins (Mv H) (tl z c) p := by
  classical
  intro r
  induction r with
  | zero =>
    rintro z c q p v ht hl ⟨_, rfl⟩ ⟨i, hi⟩
    refine wins_step (Function.update (tl z c) (some i) p) (fun o => ?_)
      (Or.inl ⟨some i, by rw [Function.update_self]⟩)
    by_cases ho : o = some i
    · subst ho; rw [Function.update_self]
      have := go_step hH (c i) p 0
      rwa [go_zero, go_end hH hi] at this
    · rw [Function.update_of_ne ho]; exact Or.inl rfl
  | succ r ih =>
    rintro z c q p v ht hl ⟨hp, y, hy, hyq, ha⟩ ⟨i, hi⟩
    refine roundP (B := B) hn ht hl (c' := Function.update c i (go hH (c i) v 1)) (fun j => ?_) ?_
    · by_cases hj : j = i
      · subst hj; rw [Function.update_self]
        have := go_step hH (c j) v 0
        rwa [go_zero] at this
      · rw [Function.update_of_ne hj]; exact Or.inl rfl
    · intro z' y' h3 h4 h5
      obtain rfl := (h2 p hp q hl).unique ⟨hy, hyq⟩ ⟨h4, h5.resolve_left hp⟩
      refine ih h3 h4 ha ⟨i, ?_⟩
      rw [Function.update_self]
      have := go_dist hH (c i) v 1
      omega

/-! ### Roads -/

/-- There is a road with `L` edges from the junction `p` to the junction `v`. -/
def Road (H : SimpleGraph P) (B : Set P) (L : ℕ) (p v : P) : Prop :=
  ∃ r y, L = r + 1 ∧ H.Adj p y ∧ Arrive H B r p y v

/-- Along a walk, the next junction comes up as `Arrive` says. -/
lemma Path.arrive {ρ : ℕ → P} (h2 : TwoNbrs H B) (h : Path H B ρ) : ∀ (r t : ℕ) {v : P},
    Arrive H B r (ρ t) (ρ (t + 1)) v → ρ (t + 1 + r) = v ∧ v ∈ B ∧ ∀ j < r, ρ (t + 1 + j) ∉ B
  | 0, t, v, ha => ⟨ha.2, ha.2 ▸ ha.1, fun j hj => absurd hj (Nat.not_lt_zero j)⟩
  | r + 1, t, v, ⟨hp, y, hy, hyq, ha⟩ => by
    obtain rfl := (h2 _ hp _ (h t).1).unique ⟨hy, hyq⟩ ⟨(h (t + 1)).1, (h t).2.resolve_left hp⟩
    obtain ⟨h3, h4, h5⟩ := Path.arrive h2 h r (t + 1) ha
    refine ⟨by rw [← h3]; congr 1; omega, h4, fun j hj => ?_⟩
    cases j with
    | zero => exact hp
    | succ j => have := h5 j (by omega); rwa [show t + 1 + (j + 1) = t + 1 + 1 + j by omega]

include hH in
/-- From arbitrary places the cops first go to their homes `h`, and then wait until the robber is at a
junction. -/
lemma settle (h2 : TwoNbrs H B) {W : ℕ} (hW : RoadsLe H B W) (hB : B.Nonempty) (h : I → P)
    (hwin : ∀ n, (∀ n' < n, GoodP H I n') → ∀ z q p, Steps H.Adj n z q → H.Adj q p → p ∈ B →
      Wins (Mv H) (tl z h) p) : CopsWin (Mv H) (Option I) := by
  have hgood : ∀ n, GoodP H I n := fun n => by
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      intro z c q p ht hl
      have := Fintype.ofFinite P
      have h0 := routes (B := B) ih (fun t i => go hH (c i) (h i) t) (fun t i => go_step hH _ _ t) ht hl
        fun ρ hρ _ _ => by
          set M := univ.sup fun a : P × P => H.dist a.1 a.2 with hM
          obtain ⟨r, _, v, ha⟩ := hW _ _ (hρ M).1
          obtain ⟨h3, h4, -⟩ := hρ.arrive h2 r M ha
          refine ⟨M + r, fun z' hz' => ?_⟩
          have h5 : (fun i => go hH (c i) (h i) (M + r)) = h := funext fun i => go_end hH (by
            have : H.dist (c i) (h i) ≤ M := le_sup (f := fun a : P × P => H.dist a.1 a.2) (mem_univ (c i, h i))
            omega)
          rw [h5]
          have h6 : ρ (M + r + 1) = v := by rw [← h3]; congr 1; omega
          exact hwin n ih z' _ _ hz' (hρ _).1 (h6 ▸ h4)
      simpa only [go_zero] using h0
  obtain ⟨b, hb⟩ := hB
  refine ⟨fun _ => b, fun x => ?_⟩
  by_cases hx : x = b
  · exact ⟨0, none, hx.symm⟩
  obtain ⟨w⟩ := hH.preconnected b x
  have hw : Steps H.Adj w.length b x := steps_of_walk H w
  obtain ⟨n, hn⟩ : ∃ n, w.length = n + 1 := Nat.exists_eq_succ_of_ne_zero fun h0 => by
    rw [h0] at hw; exact hx hw.symm
  rw [hn] at hw
  obtain ⟨q, h6, h7⟩ := steps_snoc hw
  have := hgood n b (fun _ => b) q x h6 h7
  have e : tl b (fun _ : I => b) = fun _ => b := by funext o; cases o <;> rfl
  rwa [e] at this

end Clean
end Chase

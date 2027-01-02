import Digraph.Near

/-! # The game from junction to junction

The robber goes from junction to junction. In the time he needs for a road of length `L`, every cop may
move by at most `L`. He is caught if a cop is within `L` of the junction he is heading for. -/

namespace Chase
open Finset

section Machine
variable {P I : Type} [Finite P] {H : SimpleGraph P} {B : Set P} (hH : H.Connected)
include hH

lemma dist_go (a b : P) : ∀ j, H.dist a (go hH a b j) ≤ j
  | 0 => by rw [go_zero]; simp
  | j + 1 => by
    have h1 := dist_go a b j
    have h2 := hH.dist_triangle (u := a) (v := go hH a b j) (w := go hH a b (j + 1))
    have h3 : H.dist (go hH a b j) (go hH a b (j + 1)) ≤ 1 := by
      rcases go_step hH a b j with h | h
      · rw [← h]; simp
      · exact (SimpleGraph.dist_eq_one_iff_adj.2 h).le
    omega

/-- While the robber travels along a road, the cops move to new places. -/
lemma ride (h2 : TwoNbrs H B) {n : ℕ} (hn : ∀ n' < n, GoodP H I n') {c' : I → P} : ∀ (r : ℕ) {z : P} {c : I → P}
    {q p v : P}, Steps H.Adj n z q → H.Adj q p → Arrive H B r q p v → (∀ i, H.dist (c i) (c' i) ≤ r + 1) →
    (∀ z' y, Steps H.Adj n z' v → H.Adj v y → Wins (Mv H) (tl z' c') y) → Wins (Mv H) (tl z c) p
  | 0, z, c, q, p, v, ht, hl, ⟨_, h⟩, hc, hw => by
    subst h
    refine roundP (B := B) hn ht hl (c' := c') (fun i => ?_) fun z' y h3 h4 _ => hw z' y h3 h4
    have := go_step hH (c i) (c' i) 0
    rwa [go_zero, go_end hH (hc i)] at this
  | r + 1, z, c, q, p, v, ht, hl, ⟨hp, y, hy, hyq, ha⟩, hc, hw => by
    refine roundP (B := B) hn ht hl (c' := fun i => go hH (c i) (c' i) 1) (fun i => ?_) fun z' y' h3 h4 h5 => ?_
    · have := go_step hH (c i) (c' i) 0
      rwa [go_zero] at this
    · obtain rfl := (h2 p hp q hl).unique ⟨hy, hyq⟩ ⟨h4, h5.resolve_left hp⟩
      refine ride h2 hn r h3 h4 ha (fun i => ?_) hw
      have := go_dist hH (c i) (c' i) 1
      have := hc i
      omega

/-- **Strategies with memory.** `ps σ` are the places of the cops in the state `σ`, and `nx σ v L` is the
state after the robber has gone to `v` along a road of length `L`. If no endless run avoids all cops, they
win. -/
lemma machine {Mem : Type} (h2 : TwoNbrs H B) {W : ℕ} (hW : RoadsLe H B W) (hB : B.Nonempty)
    (ps : Mem → I → P) (init : B → Mem) (h : I → P) (h0 : ∀ q, ps (init q) = h) (nx : Mem → B → ℕ → Mem)
    (legal : ∀ σ v L i, H.dist (ps σ i) (ps (nx σ v L) i) ≤ L)
    (hwin : ∀ (σ : ℕ → Mem) (v : ℕ → B) (L : ℕ → ℕ), σ 0 = init (v 0) →
      (∀ n, σ (n + 1) = nx (σ n) (v (n + 1)) (L n)) → (∀ n, Road H B (L n) (v n : P) (v (n + 1))) →
      (∀ n, L n ≤ W) → (∀ n i, L n < H.dist (ps (σ n) i) (v (n + 1))) → False) :
    CopsWin (Mv H) (Option I) := by
  have := Fintype.ofFinite B
  refine settle hH h2 hW hB h fun n hn z q p ht hl hp => ?_
  refine roundP (B := B) hn ht hl (c' := h) (fun i => Or.inl rfl) fun z₀ y₀ h3 h4 _ => ?_
  by_contra hcon
  let Bad : Mem × B → Prop := fun d => ∃ y z, Steps H.Adj n z (d.2 : P) ∧ H.Adj (d.2 : P) y ∧
    ¬ Wins (Mv H) (tl z (ps d.1)) y
  have step : ∀ d : {d // Bad d}, ∃ (v : B) (L : ℕ), L ≤ W ∧ Road H B L (d.1.2 : P) v ∧
      (∀ i, L < H.dist (ps d.1.1 i) v) ∧ Bad (nx d.1.1 v L, v) := by
    rintro ⟨⟨σ, q⟩, y, z, h5, h6, h7⟩
    obtain ⟨r, hr, v, ha⟩ := hW _ _ h6
    refine ⟨⟨v, ha.mem⟩, r + 1, hr, ⟨r, y, rfl, h6, ha⟩, fun i => ?_, ?_⟩
    · by_contra! h8
      exact h7 (chase hH h2 hn r h5 h6 ha ⟨i, h8⟩)
    · by_contra hno
      refine h7 (ride hH h2 hn r h5 h6 ha (legal σ ⟨v, ha.mem⟩ (r + 1)) fun z' y' h8 h9 => ?_)
      by_contra h10
      exact hno ⟨y', z', h8, h9, h10⟩
  choose v L h5 h6 h7 h8 using step
  let d₀ : {d // Bad d} := ⟨(init ⟨p, hp⟩, ⟨p, hp⟩), y₀, z₀, h3, h4, by rw [h0]; exact hcon⟩
  let f : ℕ → {d // Bad d} := fun t => Nat.rec d₀ (fun _ d => ⟨_, h8 d⟩) t
  exact hwin (fun t => (f t).1.1) (fun t => (f t).1.2) (fun t => L (f t)) rfl (fun _ => rfl)
    (fun t => h6 (f t)) (fun t => h5 (f t)) (fun t => h7 (f t))

end Machine
end Chase

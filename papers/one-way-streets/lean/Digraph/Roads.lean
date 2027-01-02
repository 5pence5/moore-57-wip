import Digraph.Final

/-! # Few junctions, many vertices

`H` is a connected graph and `B` a set of vertices ("junctions") such that every other vertex has
exactly two neighbours. A player who never turns round between junctions is a player on a directed
graph whose vertices are pairs (next junction, steps to go). One more cop, who follows the robber's
trail, makes sure that the robber turns round only finitely often. -/

namespace Chase
open Finset

variable {P : Type} (H : SimpleGraph P) (B : Set P)

/-- Whoever has just stepped from `q` to `p`, and does not turn round, first stands on a junction
after `r` more steps, and that junction is `v`. -/
def Arrive : ℕ → P → P → P → Prop
  | 0, _, p, v => p ∈ B ∧ p = v
  | r + 1, q, p, v => p ∉ B ∧ ∃ y, H.Adj p y ∧ y ≠ q ∧ Arrive r p y v

/-- Every vertex that is not a junction has exactly two neighbours. -/
def TwoNbrs : Prop := ∀ x ∉ B, ∀ q, H.Adj q x → ∃! y, H.Adj x y ∧ y ≠ q

/-- Every road between junctions has at most `W` edges. -/
def RoadsLe (W : ℕ) : Prop := ∀ q p, H.Adj q p → ∃ r < W, ∃ v, Arrive H B r q p v

/-- A last step, or standing on a junction. -/
def Ok (q p : P) : Prop := H.Adj q p ∨ (q = p ∧ p ∈ B)

/-- The pairs (next junction, steps to go) that occur. -/
abbrev St : Type := {s : P × ℕ // ∃ q p, Ok H B q p ∧ Arrive H B s.2 q p s.1}

/-- One step without turning round between junctions. -/
def Fwd (s s' : St H B) : Prop := ∃ q p p', Ok H B q p ∧ Arrive H B s.1.2 q p s.1.1 ∧ H.Adj p p' ∧
  (p ∈ B ∨ p' ≠ q) ∧ Arrive H B s'.1.2 p p' s'.1.1

variable {H B}

lemma Arrive.unique (h2 : TwoNbrs H B) : ∀ {r r' q p v v'}, Ok H B q p → Arrive H B r q p v →
    Arrive H B r' q p v' → r = r' ∧ v = v'
  | 0, 0, _, _, _, _, _, h, h' => ⟨rfl, h.2.symm.trans h'.2⟩
  | 0, _ + 1, _, _, _, _, _, h, h' => absurd h.1 h'.1
  | _ + 1, 0, _, _, _, _, _, h, h' => absurd h'.1 h.1
  | r + 1, r' + 1, q, p, v, v', ho, ⟨hp, y, hy, hyq, h⟩, ⟨_, y', hy', hyq', h'⟩ => by
    have hq : H.Adj q p := ho.resolve_right fun e => hp e.2
    obtain rfl := (h2 p hp q hq).unique ⟨hy, hyq⟩ ⟨hy', hyq'⟩
    obtain ⟨rfl, rfl⟩ := Arrive.unique h2 (Or.inl hy) h h'
    exact ⟨rfl, rfl⟩

lemma Arrive.junction : ∀ {r q p v}, Arrive H B r q p v → p ∈ B → r = 0 ∧ v = p
  | 0, _, _, _, h, _ => ⟨rfl, h.2.symm⟩
  | _ + 1, _, _, _, h, hp => absurd hp h.1

/-- A player in state `s` can follow every move of the directed graph. -/
lemma lift (h2 : TwoNbrs H B) {s s' : St H B} (h : Fwd H B s s') {q p : P} (ho : Ok H B q p)
    (ha : Arrive H B s.1.2 q p s.1.1) : ∃ p', H.Adj p p' ∧ Arrive H B s'.1.2 p p' s'.1.1 := by
  obtain ⟨q₀, p₀, p', ho₀, h1, h3, h4, h5⟩ := h
  obtain ⟨⟨v, r⟩, hs⟩ := s
  obtain ⟨⟨v', r'⟩, hs'⟩ := s'
  cases r with
  | zero =>
    obtain ⟨_, rfl⟩ := h1
    obtain ⟨_, rfl⟩ := ha
    exact ⟨p', h3, h5⟩
  | succ r =>
    obtain ⟨hp, y, hy, hyq, h6⟩ := h1
    obtain ⟨hp', y', hy', hyq', h7⟩ := ha
    have hq : H.Adj q₀ p₀ := ho₀.resolve_right fun e => hp e.2
    obtain rfl := (h2 p₀ hp q₀ hq).unique ⟨hy, hyq⟩ ⟨h3, h4.resolve_left hp⟩
    obtain ⟨rfl, rfl⟩ := Arrive.unique h2 (Or.inl hy) h6 h5
    exact ⟨y', hy', h7⟩

/-- Moves of the real game: step to a neighbour or stay. -/
abbrev Mv (H : SimpleGraph P) (a b : P) : Prop := a = b ∨ H.Adj a b

abbrev MS (H : SimpleGraph P) (B : Set P) (s s' : St H B) : Prop := s = s' ∨ Fwd H B s s'

/-- The cops (one per index) are in the states `c`, the tail is at `z`, with a trail of length `n`
to the robber, whose last step gives him the state `x`. -/
structure Cfg {I : Type} (k : Option I → P) (c : I → St H B) (n : ℕ) (q p : P) (x : St H B) : Prop where
  cops : ∀ i, ∃ q', Ok H B q' (k (some i)) ∧ Arrive H B (c i).1.2 q' (k (some i)) (c i).1.1
  trail : Steps H.Adj n (k none) q
  last : H.Adj q p
  state : Arrive H B x.1.2 q p x.1.1

/-- Winning in some number of rounds, the cops to move. -/
def Wins {I : Type} (M : P → P → Prop) (c : I → P) (x : P) : Prop := ∃ t, Win M t c x

lemma Win.mono {V I : Type} {M : V → V → Prop} : ∀ {t t'} {c : I → V} {x}, (∀ a, ∃ b, M a b) → t ≤ t' →
    Win M t c x → Win M t' c x
  | 0, 0, _, _, _, _, h => h
  | 0, _ + 1, _, _, _, _, h => Or.inl h
  | t + 1, 0, _, _, _, h0, _ => absurd h0 (by omega)
  | t + 1, t' + 1, _, _, ho, h0, h => h.imp id fun ⟨c', h1, h2⟩ =>
    ⟨c', h1, h2.imp id fun h3 y hy => (h3 y hy).mono ho (by omega)⟩

lemma wins_step {I : Type} [Finite P] {c : I → P} {x : P} (c' : I → P) (h1 : ∀ i, Mv H (c i) (c' i))
    (h2 : (∃ i, c' i = x) ∨ ∀ y, Mv H x y → Wins (Mv H) c' y) : Wins (Mv H) c x := by
  rcases h2 with h2 | h2
  · exact ⟨1, Or.inr ⟨c', h1, Or.inl h2⟩⟩
  · have := Fintype.ofFinite P
    classical
    choose! t ht using h2
    exact ⟨univ.sup t + 1, Or.inr ⟨c', h1, Or.inr fun y hy =>
      (ht y hy).mono (fun a => ⟨a, Or.inl rfl⟩) (le_sup (mem_univ y))⟩⟩

lemma steps_snoc {M : P → P → Prop} : ∀ {n a b}, Steps M (n + 1) a b → ∃ q, Steps M n a q ∧ M q b
  | 0, a, b, ⟨z, h, h'⟩ => ⟨a, rfl, by cases h'; exact h⟩
  | n + 1, a, b, ⟨z, h, h'⟩ => by
    obtain ⟨q, h1, h2⟩ := steps_snoc h'
    exact ⟨q, ⟨z, h, h1⟩, h2⟩

section Play
variable {I : Type} [Finite P] (h2 : TwoNbrs H B) {W : ℕ} (hW : RoadsLe H B W)
include h2 hW

/-- All configurations with a trail of this length are won. -/
def Good (H : SimpleGraph P) (B : Set P) (I : Type) (n : ℕ) : Prop :=
  ∀ (k : Option I → P) (c : I → St H B) q p x, Cfg k c n q p x → Wins (Mv H) k p

lemma state_exists {q p : P} (h : H.Adj q p) : ∃ x : St H B, Arrive H B x.1.2 q p x.1.1 := by
  obtain ⟨r, _, v, hv⟩ := hW q p h
  exact ⟨⟨(v, r), q, p, Or.inl h, hv⟩, hv⟩

/-- One round. The cops change states as they like; the tail follows. Either the trail gets shorter,
or the robber makes a move of the directed graph. -/
lemma round {n : ℕ} (hn : ∀ n' < n, Good H B I n') {k : Option I → P} {c c' : I → St H B} {q p x}
    (h : Cfg k c n q p x) (hc : ∀ i, MS H B (c i) (c' i))
    (hnext : ∀ k' q' p' x', Cfg k' c' n q' p' x' → Fwd H B x x' → Wins (Mv H) k' p') :
    Wins (Mv H) k p := by
  have hco : ∀ i, ∃ b, Mv H (k (some i)) b ∧ ∃ q', Ok H B q' b ∧
      Arrive H B (c' i).1.2 q' b (c' i).1.1 := fun i => by
    obtain ⟨q', h1, h3⟩ := h.cops i
    rcases hc i with e | e
    · exact ⟨_, Or.inl rfl, q', h1, e ▸ h3⟩
    · obtain ⟨b, h4, h5⟩ := lift h2 e h1 h3
      exact ⟨b, Or.inr h4, _, Or.inl h4, h5⟩
  choose b hb hb' using hco
  cases n with
  | zero =>
    obtain rfl : k none = q := h.trail
    exact wins_step (fun o => o.elim p b) (fun o => by
      cases o with
      | none => exact Or.inr h.last
      | some i => exact hb i) (Or.inl ⟨none, rfl⟩)
  | succ n =>
    obtain ⟨z, hz, ht⟩ := h.trail
    refine wins_step (fun o => o.elim z b) (fun o => by
      cases o with
      | none => exact Or.inr hz
      | some i => exact hb i) (Or.inr fun y hy => ?_)
    rcases hy with rfl | hy
    · exact hn n (Nat.lt_succ_self n) _ c' q p x ⟨hb', ht, h.last, h.state⟩
    · by_cases hpy : p ∈ B ∨ y ≠ q
      · obtain ⟨x', hx'⟩ := state_exists h2 hW hy
        exact hnext _ p y x' ⟨hb', ht.add n (Steps.single h.last), hy, hx'⟩
          ⟨q, p, y, Or.inl h.last, h.state, hy, hpy, hx'⟩
      · push Not at hpy
        obtain ⟨-, rfl⟩ := hpy
        cases n with
        | zero =>
          obtain rfl : z = y := ht
          exact ⟨0, none, rfl⟩
        | succ n =>
          obtain ⟨q', h3, h4⟩ := steps_snoc ht
          obtain ⟨x', hx'⟩ := state_exists h2 hW h4
          exact hn n (by omega) _ c' q' y x' ⟨hb', h3, h4, hx'⟩

/-- A cop in the robber's state catches him at the next junction. -/
lemma same {n : ℕ} (hn : ∀ n' < n, Good H B I n') : ∀ (r : ℕ) {k : Option I → P} {c : I → St H B} {q p x},
    Cfg k c n q p x → (∃ i, c i = x) → x.1.2 = r → Wins (Mv H) k p := by
  classical
  intro r
  induction r with
  | zero =>
    rintro k c q p ⟨⟨v, r⟩, hx⟩ h ⟨i, hi⟩ rfl
    obtain ⟨q', -, h3⟩ := h.cops i
    rw [hi] at h3
    exact ⟨0, some i, h3.2.trans h.state.2.symm⟩
  | succ r ih =>
    rintro k c q p ⟨⟨v, r'⟩, hx⟩ h ⟨i, hi⟩ rfl
    obtain ⟨hp, y, hy, hyq, h4⟩ := h.state
    have hf : Fwd H B ⟨(v, r + 1), hx⟩ ⟨(v, r), p, y, Or.inl hy, h4⟩ :=
      ⟨q, p, y, Or.inl h.last, h.state, hy, Or.inr hyq, h4⟩
    refine round h2 hW hn h (c' := Function.update c i ⟨(v, r), p, y, Or.inl hy, h4⟩) (fun j => ?_) ?_
    · by_cases hj : j = i
      · subst hj; rw [Function.update_self, hi]; exact Or.inr hf
      · rw [Function.update_of_ne hj]; exact Or.inl rfl
    · rintro k' q' p' ⟨⟨v', r'⟩, hx'⟩ hcfg hx2
      have : (v', r') = (v, r) := by
        obtain ⟨q₀, p₀, p₁, ho₀, h7, h8, h9, h10⟩ := hx2
        obtain ⟨hp₀, y₀, hy₀, hyq₀, h11⟩ := h7
        have hq : H.Adj q₀ p₀ := ho₀.resolve_right fun e => hp₀ e.2
        obtain rfl := (h2 p₀ hp₀ q₀ hq).unique ⟨hy₀, hyq₀⟩ ⟨h8, h9.resolve_left hp₀⟩
        obtain ⟨e1, e2⟩ := Arrive.unique h2 (Or.inl hy₀) h11 h10
        exact Prod.ext e2.symm e1.symm
      obtain ⟨rfl, rfl⟩ := Prod.ext_iff.1 this
      exact ih hcfg ⟨i, by rw [Function.update_self]⟩ rfl

lemma fwd_dec {v : P} {r : ℕ} {hx} {x' : St H B} (h : Fwd H B ⟨(v, r + 1), hx⟩ x') : x'.1.2 = r := by
  clear hW
  obtain ⟨q₀, p₀, p₁, ho₀, h7, h8, h9, h10⟩ := h
  obtain ⟨hp₀, y₀, hy₀, hyq₀, h11⟩ := h7
  have hq : H.Adj q₀ p₀ := ho₀.resolve_right fun e => hp₀ e.2
  obtain rfl := (h2 p₀ hp₀ q₀ hq).unique ⟨hy₀, hyq₀⟩ ⟨h8, h9.resolve_left hp₀⟩
  exact (Arrive.unique h2 (Or.inl hy₀) h11 h10).1.symm

/-- A cop one move behind the robber catches him at the next junction. -/
lemma behind {n : ℕ} (hn : ∀ n' < n, Good H B I n') : ∀ (r : ℕ) {k : Option I → P} {c : I → St H B} {q p x},
    Cfg k c n q p x → (∃ i, Fwd H B (c i) x) → x.1.2 = r → Wins (Mv H) k p := by
  classical
  intro r
  induction r with
  | zero =>
    rintro k c q p ⟨⟨v, r⟩, hx⟩ h ⟨i, hi⟩ rfl
    obtain ⟨q', h1, h3⟩ := h.cops i
    obtain ⟨b, h4, h5⟩ := lift h2 hi h1 h3
    refine wins_step (Function.update k (some i) b) (fun o => ?_) (Or.inl ⟨some i, ?_⟩)
    · by_cases ho : o = some i
      · subst ho; rw [Function.update_self]; exact Or.inr h4
      · rw [Function.update_of_ne ho]; exact Or.inl rfl
    · rw [Function.update_self]; exact h5.2.trans h.state.2.symm
  | succ r ih =>
    rintro k c q p ⟨⟨v, r'⟩, hx⟩ h ⟨i, hi⟩ rfl
    refine round h2 hW hn h (c' := Function.update c i ⟨(v, r + 1), hx⟩) (fun j => ?_) ?_
    · by_cases hj : j = i
      · subst hj; rw [Function.update_self]; exact Or.inr hi
      · rw [Function.update_of_ne hj]; exact Or.inl rfl
    · intro k' q' p' x' hcfg hx2
      exact ih hcfg ⟨i, by rw [Function.update_self]; exact hx2⟩ (fwd_dec h2 hW hx2)

/-- The cops play their winning strategy on the directed graph. -/
lemma play {n : ℕ} (hn : ∀ n' < n, Good H B I n') : ∀ (t : ℕ) {k : Option I → P} {c : I → St H B} {q p x},
    Cfg k c n q p x → Win (MS H B) t c x → Wins (Mv H) k p
  | 0, _, _, _, _, _, h, hw => same h2 hW hn _ h hw rfl
  | t + 1, k, c, q, p, x, h, hw => by
    rcases hw with hw | ⟨c', h1, ⟨i, hi⟩ | hw⟩
    · exact same h2 hW hn _ h hw rfl
    · rcases h1 i with e | e
      · exact same h2 hW hn _ h ⟨i, e.trans hi⟩ rfl
      · exact behind h2 hW hn _ h ⟨i, hi ▸ e⟩ rfl
    · exact round h2 hW hn h h1 fun k' q' p' x' hcfg hx => play hn t hcfg (hw x' (Or.inr hx))

/-- First the cops go to the starting states of their strategy, then they play it. -/
lemma travel {n : ℕ} (hn : ∀ n' < n, Good H B I n') {c₀ : I → St H B}
    (hc₀ : ∀ x, ∃ t, Win (MS H B) t c₀ x) : ∀ (d : ℕ) {k : Option I → P} {c : I → St H B} {q p x},
    (∀ i, Steps (MS H B) d (c i) (c₀ i)) → Cfg k c n q p x → Wins (Mv H) k p
  | 0, k, c, q, p, x, hs, h => by
    obtain rfl : c = c₀ := funext hs
    obtain ⟨t, ht⟩ := hc₀ x
    exact play h2 hW hn t h ht
  | d + 1, k, c, q, p, x, hs, h => by
    choose c' h1 h3 using hs
    exact round h2 hW hn h h1 fun k' q' p' x' hcfg _ => travel hn hc₀ d h3 hcfg

lemma good (hS : StronglyConnected (Fwd H B)) [Finite (St H B)] (hc : CopsWin (MS H B) I) (n : ℕ) :
    Good H B I n := by
  obtain ⟨c₀, hc₀⟩ := hc
  obtain ⟨d, -, -, hd⟩ := common_length (M := MS H B) one_pos (fun _ _ => True) (fun a b _ => by
    obtain ⟨e, he⟩ := steps_of_rtg (M := MS H B) (a := a) (b := b) (by
      have h := hS a b
      induction h with
      | refl => exact .refl
      | tail _ h ih => exact ih.tail (Or.inr h))
    refine ⟨e, fun m => ?_⟩
    rw [one_mul]
    refine he.add e ?_
    induction m with
    | zero => rfl
    | succ m ih => exact ⟨b, Or.inl rfl, ih⟩)
  induction n using Nat.strong_induction_on with
  | _ n ih => exact fun k c q p x h => travel h2 hW ih hc₀ d (fun i => hd _ _ trivial) h

end Play

/-! ### The directed graph is strongly connected -/

section Strong
variable [Finite P] (hH : H.Connected) (h2 : TwoNbrs H B) {W : ℕ} (hW : RoadsLe H B W)
include h2 hW hH

/-- From every state one gets to the next junction. -/
lemma to_junction : ∀ (r : ℕ) (v : P) (h : ∃ q p, Ok H B q p ∧ Arrive H B r q p v),
    ∃ hv, Relation.ReflTransGen (Fwd H B) ⟨(v, r), h⟩ ⟨(v, 0), hv⟩
  | 0, v, h => ⟨h, .refl⟩
  | r + 1, v, ⟨q, p, ho, ha⟩ => by
    obtain ⟨hp, y, hy, hyq, h'⟩ := ha
    obtain ⟨hv, h3⟩ := to_junction r v ⟨p, y, Or.inl hy, h'⟩
    exact ⟨hv, .head ⟨q, p, y, ho, ⟨hp, y, hy, hyq, h'⟩, hy, Or.inr hyq, h'⟩ h3⟩

/-- `(q, p)` can be the last step of somebody who started at the junction `v`. -/
def FromJ (H : SimpleGraph P) (B : Set P) (s : St H B) (q p : P) : Prop :=
  ∃ x : St H B, Arrive H B x.1.2 q p x.1.1 ∧ Relation.ReflTransGen (Fwd H B) s x

/-- Everybody who can be reached by turning round is reached: walk along the reversed road. -/
lemma from_rev {s : St H B} {v : P} (hall : ∀ p, H.Adj v p → FromJ H B s v p) :
    ∀ (r : ℕ) (q p : P), H.Adj q p → Arrive H B r p q v → FromJ H B s q p
  | 0, q, p, h, ha => by obtain ⟨_, rfl⟩ := ha; exact hall p h
  | r + 1, q, p, h, ⟨hq, y, hy, hyp, ha⟩ => by
    obtain ⟨x, h3, h4⟩ := from_rev hall r y q hy.symm ha
    obtain ⟨x', hx'⟩ := state_exists h2 hW h
    exact ⟨x', hx', h4.tail ⟨y, q, p, Or.inl hy.symm, h3, h, Or.inr (Ne.symm hyp), hx'⟩⟩

/-- From a reached junction one gets to every step that starts there. -/
lemma from_junction {s : St H B} {v : P} {hv} (h : Relation.ReflTransGen (Fwd H B) s ⟨(v, 0), hv⟩)
    (p : P) (hp : H.Adj v p) : FromJ H B s v p := by
  obtain ⟨x, hx⟩ := state_exists h2 hW hp
  have hvB : v ∈ B := by obtain ⟨_, _, _, h'⟩ := hv; have := h'.2; dsimp only at this; rw [← this]; exact h'.1
  exact ⟨x, hx, h.tail ⟨v, v, p, Or.inr ⟨rfl, hvB⟩, ⟨hvB, rfl⟩, hp, Or.inl hvB, hx⟩⟩

lemma strong : StronglyConnected (Fwd H B) := by
  intro s
  obtain ⟨⟨v, r⟩, hs⟩ := s
  obtain ⟨hv, h0⟩ := to_junction hH h2 hW r v hs
  set s : St H B := ⟨(v, r), hs⟩
  have hvB : v ∈ B := by obtain ⟨_, _, _, h'⟩ := hv; have := h'.2; dsimp only at this; rw [← this]; exact h'.1
  let R : P → Prop := fun b => (∀ hb : b ∈ B, Relation.ReflTransGen (Fwd H B) s
    ⟨(b, 0), b, b, Or.inr ⟨rfl, hb⟩, hb, rfl⟩) ∧ (b ∉ B → ∀ a, H.Adj a b → FromJ H B s a b)
  have hstep : ∀ b b', H.Adj b b' → R b → R b' := fun b b' hbb ⟨h3, h4⟩ => by
    have h5 : FromJ H B s b b' := by
      by_cases hb : b ∈ B
      · exact from_junction hH h2 hW (h3 hb) b' hbb
      · obtain ⟨y, ⟨hy, hyb⟩, -⟩ := h2 b hb b' hbb.symm
        obtain ⟨x, hx, hx'⟩ := h4 hb y hy.symm
        obtain ⟨x', hx2⟩ := state_exists h2 hW hbb
        exact ⟨x', hx2, hx'.tail ⟨y, b, b', Or.inl hy.symm, hx, hbb, Or.inr hyb.symm, hx2⟩⟩
    refine ⟨fun hb => ?_, fun hb a ha => ?_⟩
    · obtain ⟨⟨⟨w, r⟩, hw⟩, h6, h7⟩ := h5
      obtain ⟨rfl, rfl⟩ := h6.junction hb
      exact h7
    · by_cases hab : a = b
      · exact hab ▸ h5
      · obtain ⟨x, h6, h7⟩ := h5
        obtain ⟨⟨⟨u, e⟩, hx⟩, hx2⟩ := state_exists h2 hW ha.symm
        have h8 := h7.tail ⟨b, b', a, Or.inl hbb, h6, ha.symm, Or.inr hab, hx2⟩
        obtain ⟨hu, h9⟩ := to_junction hH h2 hW e u hx
        exact from_rev hH h2 hW (from_junction hH h2 hW (h8.trans h9)) e a b' ha hx2
  have hR : ∀ b, R b := fun b => by
    obtain ⟨w⟩ := hH.preconnected v b
    have : ∀ {a b : P}, H.Walk a b → R a → R b := fun w => by
      induction w with
      | nil => exact id
      | cons h _ ih => exact fun h' => ih (hstep _ _ h h')
    exact this w ⟨fun _ => h0, fun h => absurd hvB h⟩
  rintro ⟨⟨u, e⟩, q, p, ho, ha⟩
  rcases ho with ho | ⟨rfl, hp⟩
  · have : FromJ H B s q p := by
      by_cases hp : p ∈ B
      · obtain ⟨y, hy⟩ : ∃ y, y = q := ⟨q, rfl⟩
        by_cases hq : q ∈ B
        · exact from_junction hH h2 hW ((hR q).1 hq) p ho
        · obtain ⟨y, ⟨hy, hyb⟩, -⟩ := h2 q hq p ho.symm
          obtain ⟨x, hx, hx'⟩ := (hR q).2 hq y hy.symm
          obtain ⟨x', hx2⟩ := state_exists h2 hW ho
          exact ⟨x', hx2, hx'.tail ⟨y, q, p, Or.inl hy.symm, hx, ho, Or.inr hyb.symm, hx2⟩⟩
      · exact (hR p).2 hp q ho
    obtain ⟨⟨⟨u', e'⟩, hx⟩, h6, h7⟩ := this
    obtain ⟨rfl, rfl⟩ := Arrive.unique h2 (Or.inl ho) h6 ha
    exact h7
  · obtain ⟨rfl, rfl⟩ := ha.junction hp
    exact (hR _).1 hp

/-- **Few junctions.** `H` is a connected graph in which all vertices outside `B` have exactly two
neighbours, and all roads between junctions have at most `W` edges. Put `N = |B| W`. Then
`√N ln N + 544 (1 + ln N)² + 2` cops win the ordinary game on `H`. -/
theorem roads_copsWin [Fintype P] (hB : B.Nonempty) (hW0 : 0 < W) {I : Type} [Fintype I]
    (hI : √(Nat.card B * W : ℕ) * Real.log (Nat.card B * W : ℕ) +
      544 * (1 + Real.log (Nat.card B * W : ℕ)) ^ 2 + 1 ≤ Fintype.card I) :
    CopsWin (fun a b => a = b ∨ H.Adj a b) (Option I) := by
  classical
  have hlt : ∀ x : St H B, x.1.1 ∈ B ∧ x.1.2 < W := by
    have hr : ∀ r q p v, Arrive H B r q p v → v ∈ B := fun r => by
      induction r with
      | zero => rintro q p v ⟨h, rfl⟩; exact h
      | succ r ih => rintro q p v ⟨_, y, _, _, h⟩; exact ih _ _ _ h
    rintro ⟨⟨v, r⟩, q, p, ho, ha⟩
    refine ⟨hr _ _ _ _ ha, ?_⟩
    rcases ho with ho | ⟨rfl, hp⟩
    · obtain ⟨r', h3, v', h4⟩ := hW q p ho
      obtain ⟨rfl, -⟩ := Arrive.unique h2 (Or.inl ho) ha h4
      exact h3
    · obtain ⟨h3, -⟩ := ha.junction hp
      exact h3 ▸ hW0
  let f : St H B → B × Fin W := fun x => (⟨x.1.1, (hlt x).1⟩, ⟨x.1.2, (hlt x).2⟩)
  have hf : Function.Injective f := fun x y h => by
    simp only [f, Prod.mk.injEq, Subtype.mk.injEq, Fin.mk.injEq] at h
    exact Subtype.ext (Prod.ext h.1 h.2)
  have : Finite (St H B) := Finite.of_injective f hf
  let _ := Fintype.ofFinite (St H B)
  obtain ⟨b, hb⟩ := hB
  have : Nonempty (St H B) := ⟨⟨(b, 0), b, b, Or.inr ⟨rfl, hb⟩, hb, rfl⟩⟩
  have hcard : Fintype.card (St H B) ≤ Nat.card B * W := by
    have := Fintype.card_le_of_injective f hf
    rwa [Fintype.card_prod, Fintype.card_fin, ← Nat.card_eq_fintype_card (α := B)] at this
  have hS := strong hH h2 hW
  have h1 : (1 : ℝ) ≤ Fintype.card (St H B) := by exact_mod_cast Fintype.card_pos
  have h3 : (Fintype.card (St H B) : ℝ) ≤ (Nat.card B * W : ℕ) := by exact_mod_cast hcard
  have h4 := Real.log_le_log (by linarith) h3
  have h5 := Real.log_nonneg h1
  have hc : CopsWin (MS H B) I := digraph_copsWin (Fwd H B) hS (le_trans (by gcongr) hI)
  -- starting places
  have hIne : Nonempty I := by
    have : (0 : ℝ) < Fintype.card I := lt_of_lt_of_le (by positivity) hI
    exact Fintype.card_pos_iff.1 (by exact_mod_cast this)
  refine ⟨fun _ => b, fun x => ?_⟩
  by_cases hx : x = b
  · exact ⟨0, none, hx.symm⟩
  obtain ⟨w⟩ := hH.preconnected b x
  have hw : Steps H.Adj w.length b x := steps_of_walk H w
  obtain ⟨n, hn⟩ : ∃ n, w.length = n + 1 := Nat.exists_eq_succ_of_ne_zero fun h0 => by
    rw [h0] at hw; exact hx hw.symm
  rw [hn] at hw
  obtain ⟨q, h6, h7⟩ := steps_snoc hw
  obtain ⟨s, hs⟩ := state_exists h2 hW h7
  exact good h2 hW hS hc n _ (fun _ => ⟨(b, 0), b, b, Or.inr ⟨rfl, hb⟩, hb, rfl⟩) q x s
    ⟨fun _ => ⟨b, Or.inr ⟨rfl, hb⟩, hb, rfl⟩, h6, h7, hs⟩

end Strong
end Chase

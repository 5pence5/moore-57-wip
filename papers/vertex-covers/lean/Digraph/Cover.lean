import Digraph.Few
import Digraph.Rules

/-! # Cops and the vertex cover number

If `X` is a set of `k` vertices that meets every edge of a connected graph, then about `2 √k ln k` cops win. The number of all
vertices does not matter. -/

open Finset

namespace Chase
namespace VC

variable {V : Type} (G : SimpleGraph V) (X : Finset V)

/-- A vertex, or a promise to go to a vertex of `X` in the next move. -/
abbrev U : Type := V ⊕ X

def M : U X → U X → Prop
  | .inl u, .inl v => Mv G u v
  | .inl u, .inr y => ∃ w, Mv G u w ∧ Mv G w y
  | .inr y, .inl v => v = y
  | .inr _, .inr _ => False

/-- The moves of a robber who never waits. -/
def Rb : U X → U X → Prop
  | .inl u, .inl v => G.Adj u v
  | .inr y, .inl v => v = y
  | _, .inr _ => False

open Classical in
noncomputable def g : U X → Option X
  | .inl v => if h : v ∈ X then some ⟨v, h⟩ else none
  | .inr _ => none

variable {G X}

lemma rb_m {a b : U X} (h : Rb G X a b) : M G X a b := by
  rcases a with a | a <;> rcases b with b | b
  exacts [Or.inr h, h.elim, h, h.elim]

lemma g_some {p : U X} {x : V} (hx : x ∈ X) (h : g X p = g X (.inl x)) : p = .inl x := by
  rcases p with v | y
  · by_cases hv : v ∈ X
    · simpa [g, hv, hx] using h
    · simp [g, hv, hx] at h
  · simp [g, hx] at h

lemma g_surj (hX : X.Nonempty) : Function.Surjective (g X) := by
  rintro (_ | ⟨x, hx⟩)
  · obtain ⟨x, hx⟩ := hX
    exact ⟨.inr ⟨x, hx⟩, rfl⟩
  · exact ⟨.inl x, by simp [g, hx]⟩

lemma steps_inl : ∀ {n : ℕ} {a b : V}, Steps (Mv G) n a b → Steps (M G X) n (.inl a) (.inl b)
  | 0, _, _, h => by obtain rfl := h; rfl
  | _ + 1, _, _, ⟨z, hz, h⟩ => ⟨.inl z, hz, steps_inl h⟩

lemma reach [Fintype V] (hG : G.Connected) (a b : U X) : Steps (M G X) (Fintype.card V + 2) a b := by
  have key : ∀ (u v : V) n, Fintype.card V ≤ n → Steps (M G X) n (.inl u) (.inl v) := fun u v n hn => by
    obtain ⟨p, hp⟩ := hG.exists_isPath u v
    exact steps_inl (steps_lazy p n (hp.length_lt.le.trans hn))
  have last : ∀ y : X, Steps (M G X) 1 (.inl (y : V)) (.inr y) := fun y => ⟨.inr y, ⟨y, Or.inl rfl, Or.inl rfl⟩, rfl⟩
  have first : ∀ y : X, Steps (M G X) 1 (.inr y) (.inl (y : V)) := fun y => ⟨.inl y, rfl, rfl⟩
  rcases a with a | a <;> rcases b with b | b
  · exact key _ _ _ (by omega)
  · exact Steps.add (Fintype.card V + 1) (key a b _ (by omega)) (last b)
  · rw [show Fintype.card V + 2 = 1 + (Fintype.card V + 1) by omega]
    exact Steps.add 1 (first a) (key a b _ (by omega))
  · rw [show Fintype.card V + 2 = 1 + (Fintype.card V + 1) by omega]
    exact Steps.add 1 (first a) (Steps.add (Fintype.card V) (key a b _ le_rfl) (last b))

/-- The robber's moves, round by round. -/
def Rm (G : SimpleGraph V) (X : Finset V) : ∀ m, Lb (U X) (Option X) (m + 1) → Lb (U X) (Option X) m → Prop
  | 0, x, y => g X x = y
  | _ + 1, x, y => Rb G X x y

/-- The places that matter. -/
def ev (X : Finset V) : ∀ m, X ⊕ X → Lb (U X) (Option X) m
  | 0, _ => none
  | _ + 1, .inl x => (.inl (x : V) : U X)
  | _ + 1, .inr x => (.inr x : U X)

lemma cov (hX : ∀ a b, G.Adj a b → a ∈ X ∨ b ∈ X) (m : ℕ) (x : U X) :
    Cov (Lm (M G X) (g X)) (Rm G X) (ev X) (m + 2) x := by
  rcases x with v | y
  · by_cases hv : v ∈ X
    · exact Or.inl ⟨.inl ⟨v, hv⟩, rfl⟩
    · refine Or.inr fun y hy => ?_
      change U X at y
      rcases y with y | y
      · have hy' : G.Adj v y := hy
        have hyX : y ∈ X := (hX _ _ hy').resolve_left hv
        refine ⟨.inr ⟨y, hyX⟩, rfl, fun z hz => ?_⟩
        change U X at z
        rcases z with z | z
        · have : z = y := hz
          rw [this]
        · exact hz.elim
      · exact hy.elim
  · exact Or.inl ⟨.inr y, rfl⟩

abbrev WR (G : SimpleGraph V) (X : Finset V) (m : ℕ) {I : Type} (c : I → Lb (U X) (Option X) m) (x : Lb (U X) (Option X) m) : Prop :=
  WinR (Lm (M G X) (g X)) (Rm G X) m c x

theorem engine [Fintype V] (hG : G.Connected) (hX : ∀ a b, G.Adj a b → a ∈ X ∨ b ∈ X) (hne : X.Nonempty)
    {I : Type} [Fintype I] (hI : √(#X + 1) * Real.log (#X + 1) + 544 * (1 + Real.log (2 * #X)) ^ 2 ≤ Fintype.card I) :
    ∃ m : ℕ, ∀ (c : I → U X) (x : U X), WR G X (m + 1) c x := by
  classical
  set d := Fintype.card V + 2 with hd
  have hreach := reach (X := X) hG
  have hV : Nonempty V := hG.nonempty
  have hXn : Nonempty X := hne.to_subtype
  have hout : ∀ a, ∃ b, M G X a b := fun a => by
    obtain ⟨z, h, _⟩ := hreach a a
    exact ⟨z, h⟩
  have hmore : ∀ e a b, Steps (M G X) (d + e) a b := fun e => by
    induction e with
    | zero => exact hreach
    | succ e ih =>
      intro a b
      obtain ⟨z, hz⟩ := hout a
      exact ⟨z, hz, ih z b⟩
  have hT : ∀ h, T (d + 1) h = (d + 1) * (h + 1) := fun h => by
    induction h with
    | zero => simp [T]
    | succ h ih => rw [T, ih]; ring
  have hTpos : ∀ h, ∃ m, T (d + 1) h = d + m + 1 := fun h => ⟨(d + 1) * h, by rw [hT]; ring⟩
  set h := ⌊34 * Real.log ((2 * #X : ℕ) : ℝ)⌋₊ + 1 with hh
  obtain ⟨m, hm⟩ := hTpos h
  refine ⟨d + m, fun c x => ?_⟩
  have e1 : Lb (U X) (Option X) (T (d + 1) h) = U X := by rw [hm]; rfl
  choose o ho using hout
  have hf := g_surj hne
  have c1 : 1 ≤ #X := hne.card_pos
  have key := winR_of_card (V := Lb (U X) (Option X)) (E := Lm (M G X) (g X)) (Rb := Rm G X) (ev X) ?_ (d + 1) ?_ ?_ ?_ ?_
    (2 * #X) ?_ ?_ (I := I) ?_ (fun i => cast e1.symm (c i)) (cast e1.symm x)
  · have gen : ∀ n (_ : n = d + m + 1) (e1 : Lb (U X) (Option X) n = U X), WR G X n (fun i : I => cast e1.symm (c i))
        (cast e1.symm x) → WR G X (d + m + 1) c x := by
      rintro n rfl e1 h; exact h
    exact gen _ hm e1 key
  · rintro (_ | m) x y hxy
    exacts [hxy, rb_m hxy]
  · rintro (_ | m) b
    · exact ⟨g X b, rfl⟩
    · exact ⟨o b, ho b⟩
  · intro h x
    obtain ⟨m, hm⟩ := hTpos h
    have gen : ∀ n (_ : n = (Fintype.card V + m + 1) + 2) (x : Lb (U X) (Option X) n),
        Cov (Lm (M G X) (g X)) (Rm G X) (ev X) n x := by
      rintro n rfl x; exact cov hX _ x
    exact gen _ (by omega) x
  · intro h x j
    obtain ⟨m, hm⟩ := hTpos h
    have gen : ∀ n (_ : n = d + m + 1) (x : Lb (U X) (Option X) n) (j : Option X), Last (Lm (M G X) (g X)) n x j := by
      rintro n rfl x j
      obtain ⟨z, rfl⟩ := hf j
      exact last_lb _ _ _ (hmore m x z)
    exact gen _ hm x j
  · intro h a b
    obtain ⟨m, hm⟩ := hTpos h
    have gen : ∀ n (_ : n = d + m + 1) (a : Lb (U X) (Option X) (n + (d + 1))) (b : Lb (U X) (Option X) n),
        Walk (Lm (M G X) (g X)) n (d + 1) a b := by
      rintro n rfl a b
      have e2 : Lb (U X) (Option X) (d + m + 1 + (d + 1)) = U X := by
        rw [show d + m + 1 + (d + 1) = (d + m + (d + 1)) + 1 by omega]; rfl
      exact walk_lb (d + m) (d + 1) a b (cast e2 a) b (cast_heq _ _).symm HEq.rfl (hmore 1 _ _)
    exact gen _ hm a b
  · rw [Fintype.card_sum, Fintype.card_coe]; omega
  · change Fintype.card (Option X) ≤ _
    rw [Fintype.card_option, Fintype.card_coe]; omega
  · change √(Fintype.card (Option X) : ℝ) * Real.log (Fintype.card (Option X)) + _ ≤ _
    rw [Fintype.card_option, Fintype.card_coe]; push_cast; exact hI

/-- The real cop `a` stands for the player `p`. -/
def Sim (G : SimpleGraph V) : U X → V → Prop
  | .inl u, a => a = u
  | .inr y, a => Mv G a y

lemma Sim.move {p p' : U X} {a : V} (h : Sim G p a) (hm : M G X p p') : ∃ a', Mv G a a' ∧ Sim G p' a' := by
  rcases p with u | y <;> rcases p' with v | z
  · obtain rfl : a = u := h
    exact ⟨v, hm, rfl⟩
  · obtain rfl : a = u := h
    obtain ⟨w, h1, h2⟩ := hm
    exact ⟨w, h1, h2⟩
  · obtain rfl : v = y := hm
    exact ⟨y, h, rfl⟩
  · exact hm.elim

/-- Two teams and one cop who follows the robber. -/
abbrev Tm (A : Type) : Type := (A ⊕ A) ⊕ Unit

def Good (G : SimpleGraph V) (A : Type) (n : ℕ) : Prop :=
  ∀ (c : Tm A → V) (x : V), G.dist (c (.inr ())) x ≤ n → Wins (Mv G) c x

lemma play [Finite V] (hG : G.Connected) (hX : ∀ a b, G.Adj a b → a ∈ X ∨ b ∈ X) {A : Type} {n : ℕ} (hn : Good G A n) :
    ∀ (m : ℕ) (p q : A → U X) (c : Tm A → V) (x : V), (∀ i, Sim G (p i) (c (.inl (.inl i)))) → (∀ i, Sim G (q i) (c (.inl (.inr i)))) →
      WR G X (m + 1) p (.inl x : U X) → WR G X (m + 2) q (.inl x : U X) → G.dist (c (.inr ())) x ≤ n →
      (∃ i, c i = x) ∨ ∀ y, Mv G x y → Wins (Mv G) c y := by
  have hit : ∀ (p : A → U X) (x : V), x ∈ X → WR G X 1 p (.inl x : U X) → ∃ i, p i = .inl x := by
    intro p x hx h
    obtain ⟨c', h1, i, h2⟩ := h (g X (.inl x)) rfl
    exact ⟨i, g_some hx ((h1 i).trans h2)⟩
  have fol : ∀ (f x y : V), G.Adj x y → G.dist f x ≤ n → ∃ f', Mv G f f' ∧ G.dist f' y ≤ n := by
    intro f x y hxy h
    obtain ⟨b, h1, h2⟩ := toward hG f y
    refine ⟨b, h1, h2.trans ?_⟩
    have := hG.dist_triangle (u := f) (v := x) (w := y)
    have := SimpleGraph.dist_eq_one_iff_adj.2 hxy
    omega
  intro m
  induction m with
  | zero =>
    intro p q c x hp hq h1 h2 hf
    by_cases hx : x ∈ X
    · obtain ⟨i, hi⟩ := hit p x hx h1
      have := hp i
      rw [hi] at this
      exact Or.inl ⟨_, this⟩
    · refine Or.inr fun y hy => ?_
      rcases hy with rfl | hy
      · exact hn c x hf
      · obtain ⟨q', h3, h4⟩ := h2 (.inl y : U X) hy
        obtain ⟨i, hi⟩ := hit q' y ((hX _ _ hy).resolve_left hx) h4
        choose a ha ha' using fun i => (hq i).move (h3 i)
        refine wins_step (fun | .inl (.inr i) => a i | j => c j) ?_ (Or.inl ⟨.inl (.inr i), ?_⟩)
        · rintro ((j | j) | j)
          exacts [Or.inl rfl, ha j, Or.inl rfl]
        · have := ha' i
          rw [hi] at this
          exact this
  | succ m ih =>
    intro p q c x hp hq h1 h2 hf
    refine Or.inr fun y hy => ?_
    rcases hy with rfl | hy
    · exact hn c x hf
    · obtain ⟨p', p1, p2⟩ := h1 (.inl y : U X) hy
      obtain ⟨q', q1, q2⟩ := h2 (.inl y : U X) hy
      obtain ⟨f, f1, f2⟩ := fol _ _ _ hy hf
      choose a ha ha' using fun i => (hp i).move (p1 i)
      choose b hb hb' using fun i => (hq i).move (q1 i)
      refine wins_step (fun | .inl (.inl i) => a i | .inl (.inr i) => b i | .inr _ => f) ?_ (ih p' q' _ y ha' hb' p2 q2 f2)
      rintro ((j | j) | j)
      exacts [ha j, hb j, f1]

lemma good [Finite V] (hG : G.Connected) (hX : ∀ a b, G.Adj a b → a ∈ X ∨ b ∈ X) {A : Type} {m : ℕ}
    (h : ∀ (c : A → U X) (x : U X), WR G X (m + 1) c x) : ∀ n, Good G A n
  | 0 => fun c x hx => ⟨0, .inr (), hG.dist_eq_zero_iff.1 (by omega)⟩
  | n + 1 => fun c x hx => by
    obtain ⟨b, h1, h2⟩ := toward hG (c (.inr ())) x
    refine wins_step (fun | .inl i => c (.inl i) | .inr _ => b) ?_ (play hG hX (good hG hX h n) m (fun i => .inl (c (.inl (.inl i))))
      (fun i => .inl (c (.inl (.inr i)))) _ x (fun _ => rfl) (fun _ => rfl) (h _ _) ?_ (by dsimp only; omega))
    · rintro (j | j)
      exacts [Or.inl rfl, h1]
    · intro y _
      exact ⟨fun i => (.inl (c (.inl (.inr i))) : U X), fun i => (Or.inl rfl : Mv G _ _), h _ _⟩

/-- **Cops and the vertex cover number.** If `X` meets every edge of a connected graph and `|X| = k ≥ 1`, then
`2 √(k+1) ln(k+1) + 1088 (1 + ln 2k)² + 3` cops win. The number of vertices of the graph plays no role. -/
theorem cover_copsWin [Fintype V] (hG : G.Connected) (hX : ∀ a b, G.Adj a b → a ∈ X ∨ b ∈ X) (hne : X.Nonempty)
    {I : Type} [Fintype I] (hI : 2 * (√(#X + 1) * Real.log (#X + 1)) + 1088 * (1 + Real.log (2 * #X)) ^ 2 + 3 ≤ Fintype.card I) :
    CopsWin (Mv G) I := by
  set r : ℝ := √(#X + 1) * Real.log (#X + 1) + 544 * (1 + Real.log (2 * #X)) ^ 2 with hr
  have hr0 : 0 ≤ r := by
    have : 0 ≤ Real.log ((#X : ℝ) + 1) := Real.log_nonneg (by linarith [(Nat.cast_nonneg #X : (0 : ℝ) ≤ #X)])
    positivity
  obtain ⟨m, hm⟩ := engine hG hX hne (I := Fin ⌈r⌉₊) (by simpa using Nat.le_ceil r)
  have hV : Nonempty V := hG.nonempty
  have hw : CopsWin (Mv G) (Tm (Fin ⌈r⌉₊)) := ⟨fun _ => Classical.arbitrary V, fun x => good hG hX hm _ _ x le_rfl⟩
  have hc : Fintype.card (Tm (Fin ⌈r⌉₊)) ≤ Fintype.card I := by
    simp only [Fintype.card_sum, Fintype.card_fin, Fintype.card_unit]
    have := Nat.ceil_lt_add_one hr0
    have h2 : ((⌈r⌉₊ + ⌈r⌉₊ + 1 : ℕ) : ℝ) ≤ Fintype.card I := by push_cast; linarith
    exact_mod_cast h2
  exact hw.more hc

end VC
end Chase

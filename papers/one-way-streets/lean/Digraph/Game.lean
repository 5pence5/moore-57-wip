import Digraph.Main

/-! The games. `M a b` says that a player at `a` may be at `b` one turn later, for cops and robber
alike. Passing is allowed exactly where `M a a` holds. -/

namespace Chase
open Finset

section
variable {V I : Type} (M : V → V → Prop)

/-- The cops, at `c` and about to move, can catch the robber at `x` within `t` rounds. In a round
the cops move, then the robber. The game stops as soon as a cop and the robber share a vertex. -/
def Win : ℕ → (I → V) → V → Prop
  | 0, c, x => ∃ i, c i = x
  | t + 1, c, x => (∃ i, c i = x) ∨ ∃ c' : I → V, (∀ i, M (c i) (c' i)) ∧
      ((∃ i, c' i = x) ∨ ∀ y, M x y → Win t c' y)

/-- The cops `I` choose starting vertices, then the robber chooses one, and the cops win. -/
def CopsWin (I : Type) : Prop := ∃ c : I → V, ∀ x, ∃ t, Win M t c x

/-- There is a walk of exactly `e` moves from `a` to `b`. -/
def Steps : ℕ → V → V → Prop
  | 0, a, b => a = b
  | e + 1, a, b => ∃ z, M a z ∧ Steps e z b

variable {M}

lemma Win.reindex {J : Type} {f : J → I} (hf : Function.Surjective f) :
    ∀ t {c : I → V} {x}, Win M t c x → Win M t (c ∘ f) x
  | 0, c, x, ⟨i, hi⟩ => by obtain ⟨j, rfl⟩ := hf i; exact ⟨j, hi⟩
  | t + 1, c, x, h => by
    rcases h with ⟨i, hi⟩ | ⟨c', h1, h2⟩
    · obtain ⟨j, rfl⟩ := hf i; exact Or.inl ⟨j, hi⟩
    · refine Or.inr ⟨c' ∘ f, fun i => h1 _, ?_⟩
      rcases h2 with ⟨i, hi⟩ | h2
      · obtain ⟨j, rfl⟩ := hf i; exact Or.inl ⟨j, hi⟩
      · exact Or.inr fun y hy => Win.reindex hf t (h2 y hy)

lemma Steps.add : ∀ e {f a b c}, Steps M e a b → Steps M f b c → Steps M (e + f) a c
  | 0, f, a, b, c, h, h' => by cases h; simpa using h'
  | e + 1, f, a, b, c, ⟨z, h1, h2⟩, h' => by
    rw [show e + 1 + f = (e + f) + 1 by ring]; exact ⟨z, h1, Steps.add e h2 h'⟩

end

section Periodic
variable {V : Type} {M : V → V → Prop} {p : ℕ} (col : V → ZMod p) (s : ZMod p)

/-- The vertices where a player can be with `m` rounds left, if the last class is `s`. -/
abbrev Lay (m : ℕ) : Type := {v : V // col v = s - m}

/-- The moves between layers. -/
def LE (M : V → V → Prop) (m : ℕ) (a : Lay col s (m + 1)) (b : Lay col s m) : Prop := M a.1 b.1

variable {col s} (hstep : ∀ a b, M a b → col b = col a + 1)
include hstep

lemma lay_next {m : ℕ} {a z : V} (ha : col a = s - ((m + 1 : ℕ) : ZMod p)) (h : M a z) :
    col z = s - m := by rw [hstep a z h, ha]; push_cast; ring

lemma walk_of_steps (m : ℕ) : ∀ e (a : Lay col s (m + e)) (b : Lay col s m),
    Steps M e a.1 b.1 → Walk (LE col s M) m e a b
  | 0, a, b, h => Subtype.ext h
  | e + 1, a, b, ⟨z, h1, h2⟩ =>
    ⟨⟨z, lay_next hstep a.2 h1⟩, h1, walk_of_steps m e ⟨z, _⟩ b h2⟩

lemma last_of_steps : ∀ m (a : Lay col s m) (b : Lay col s 0),
    Steps M m a.1 b.1 → Last (LE col s M) m a b
  | 0, a, b, h => Subtype.ext h
  | m + 1, a, b, ⟨z, h1, h2⟩ => ⟨⟨z, lay_next hstep a.2 h1⟩, h1, last_of_steps m ⟨z, _⟩ b h2⟩

open Classical in
/-- One team wins on its layers, so all cops together win the game. -/
lemma win_of_team {I J : Type} (hout : ∀ a, ∃ b, M a b) {e : J → I} (he : Function.Injective e) :
    ∀ m (c : J → Lay col s m) (x : Lay col s m) (c₁ : I → V), (∀ j, c₁ (e j) = (c j).1) →
      WinE (LE col s M) m c x → (∃ i, c₁ i = x.1) ∨ ∀ y, M x.1 y → Win M m c₁ y
  | 0, c, x, c₁, h, ⟨j, hj⟩ => Or.inl ⟨e j, by rw [h, hj]⟩
  | m + 1, c, x, c₁, h, hw => Or.inr fun y hy => by
    obtain ⟨c', h1, h2⟩ := hw ⟨y, lay_next hstep x.2 hy⟩ hy
    choose o ho using hout
    refine Or.inr ⟨fun i => if hi : ∃ j, e j = i then (c' hi.choose).1 else o (c₁ i), fun i => ?_, ?_⟩
    · by_cases hi : ∃ j, e j = i
      · simp only [dif_pos hi]
        have := h1 hi.choose
        rw [LE, ← h, hi.choose_spec] at this
        exact this
      · simp only [dif_neg hi]; exact ho _
    · refine win_of_team (fun a => ⟨o a, ho a⟩) he m c' ⟨y, lay_next hstep x.2 hy⟩ _ (fun j => ?_) h2
      have hj : ∃ j', e j' = e j := ⟨j, rfl⟩
      simp only [dif_pos hj]
      rw [he hj.choose_spec]

/-- **Periodic form.** Every move raises the class `col` by one in `ZMod p`, and for some `d`, a
positive multiple of `p`, any two vertices of one class are joined by a walk of exactly `d` moves.
Then `∑ (√nᵢ ln nᵢ + 544 (1 + ln n)² + 1)` cops win, where the classes have sizes `nᵢ`. -/
theorem copsWin_periodic [Fintype V] [Nonempty V] [NeZero p] {d : ℕ} (hd : 0 < d) (hpd : p ∣ d)
    (hreach : ∀ a b, col a = col b → Steps M d a b) {I : Type} [Fintype I]
    (hI : ∑ i : ZMod p, (√(Nat.card {v // col v = i}) * Real.log (Nat.card {v // col v = i}) +
      544 * (1 + Real.log (Fintype.card V)) ^ 2 + 1) ≤ (Fintype.card I : ℝ)) : CopsWin M I := by
  classical
  have hout : ∀ a, ∃ b, M a b := fun a => by
    obtain ⟨e, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hd.ne'
    obtain ⟨z, h, _⟩ := hreach a a rfl
    exact ⟨z, h⟩
  have hd0 : (d : ZMod p) = 0 := (ZMod.natCast_eq_zero_iff _ _).2 hpd
  have hT0 : ∀ h, (T d h : ZMod p) = 0 := fun h => by
    induction h with
    | zero => exact hd0
    | succ h ih => rw [T]; push_cast; rw [ih, hd0, add_zero]
  have hT : ∀ h a b, col a = col b → Steps M (T d h) a b := fun h => by
    induction h with
    | zero => exact hreach
    | succ h ih => exact fun a b hab => Steps.add _ (ih a a rfl) (hreach a b hab)
  have hsurj : ∀ i : ZMod p, ∃ v, col v = i := by
    have : ∀ k : ℕ, ∃ v, col v = col (Classical.arbitrary V) + k := fun k => by
      induction k with
      | zero => exact ⟨Classical.arbitrary V, by simp⟩
      | succ k ih =>
        obtain ⟨v, hv⟩ := ih
        obtain ⟨w, hw⟩ := hout v
        exact ⟨w, by rw [hstep v w hw, hv]; push_cast; ring⟩
    intro i
    obtain ⟨v, hv⟩ := this (i - col (Classical.arbitrary V)).val
    exact ⟨v, by rw [hv, ZMod.natCast_zmod_val]; ring⟩
  set t := T d (⌊34 * Real.log (Fintype.card V)⌋₊ + 1) with ht
  set K : ZMod p → ℕ := fun i => ⌈√(Nat.card {v // col v = i}) *
    Real.log (Nat.card {v // col v = i}) + 544 * (1 + Real.log (Fintype.card V)) ^ 2⌉₊ with hK
  have hpos : ∀ i : ZMod p, 0 ≤ √(Nat.card {v // col v = i}) *
      Real.log (Nat.card {v // col v = i}) + 544 * (1 + Real.log (Fintype.card V)) ^ 2 := fun i =>
    add_nonneg (mul_nonneg (Real.sqrt_nonneg _) (Real.log_natCast_nonneg _)) (by positivity)
  have hKpos : ∀ i, 0 < K i := fun i => by
    have h0 : 0 ≤ Real.log (Fintype.card V) := Real.log_natCast_nonneg _
    refine Nat.ceil_pos.2 ?_
    have := mul_nonneg (Real.sqrt_nonneg (Nat.card {v // col v = i} : ℝ))
      (Real.log_natCast_nonneg (Nat.card {v // col v = i}))
    positivity
  let J : Type := Σ i : ZMod p, Fin (K i)
  have hJ : Fintype.card J ≤ Fintype.card I := by
    have : ((Fintype.card J : ℕ) : ℝ) ≤ Fintype.card I := by
      refine le_trans ?_ hI
      simp only [J, Fintype.card_sigma, Fintype.card_fin, Nat.cast_sum]
      exact sum_le_sum fun i _ => (Nat.ceil_lt_add_one (hpos i)).le
    exact_mod_cast this
  have : Nonempty J := ⟨⟨0, ⟨0, hKpos 0⟩⟩⟩
  obtain ⟨g⟩ : Nonempty (J ↪ I) := Function.Embedding.nonempty_of_card_le hJ
  have hf : Function.Surjective (Function.invFun g) := Function.invFun_surjective g.injective
  have key : ∃ c : J → V, ∀ x, ∃ t, Win M t c x := by
    choose v hv using hsurj
    choose o ho using hout
    -- the team of class `i` starts in class `i - 1`, so that it is in class `i` after one move
    refine ⟨fun j => v (j.1 - 1), fun x => ⟨t + 1, Or.inr ⟨fun j => o (v (j.1 - 1)), fun _ => ho _, ?_⟩⟩⟩
    have hlay : ∀ m (s : ZMod p), Nonempty (Lay col s m) := fun m s => ⟨⟨v (s - m), hv _⟩⟩
    have e0 : ∀ a : ZMod p, a - ((0 : ℕ) : ZMod p) = a := by simp
    refine win_of_team (s := col x) (J := Fin (K (col x))) hstep (fun a => ⟨o a, ho a⟩)
      (e := fun j => (⟨col x, j⟩ : J)) (fun a b h => by simpa using h) t
      (fun _ => ⟨o (v (col x - 1)), by rw [hstep _ _ (ho _), hv, ht, hT0]; ring⟩)
      ⟨x, by rw [ht, hT0, sub_zero]⟩ _ (fun _ => rfl) ?_
    have := fun m => hlay m (col x)
    have hc : (Fintype.card (Lay col (col x) 0)) = Nat.card {v // col v = col x} := by
      rw [← Nat.card_eq_fintype_card]; simp only [Lay, e0]
    refine winE_of_card (V := Lay col (col x)) (E := LE col (col x) M) d (fun m b => ?_) (fun h a b => ?_) (fun h a b => ?_) (Fintype.card V)
      (fun m => Fintype.card_subtype_le _) ?_ _ _
    · exact ⟨⟨o b.1, lay_next hstep b.2 (ho _)⟩, ho _⟩
    · exact last_of_steps hstep _ _ _ (hT h _ _ (by rw [a.2, b.2, hT0]; simp))
    · exact walk_of_steps hstep _ _ _ _ (hreach _ _ (by rw [a.2, b.2]; push_cast; rw [hd0, add_zero]))
    · rw [hc, Fintype.card_fin]; exact Nat.le_ceil _
  obtain ⟨c, hc⟩ := key
  exact ⟨c ∘ Function.invFun g, fun x => (hc x).imp fun t h => h.reindex hf t⟩

end Periodic
end Chase

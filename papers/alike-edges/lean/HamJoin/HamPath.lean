import HamExp.Halves

/-! From the Hamilton cycle theorem for two sides to a Hamilton path with given ends. -/
open Finset
namespace HamJoin
open HamExp
set_option linter.unusedSectionVars false

/-- a Hamilton cycle, cut open at one vertex -/
lemma cut_open {T : Type*} [Fintype T] [DecidableEq T] {H : SimpleGraph (Option T)} {x y : T}
    (hT : 2 ≤ Fintype.card T) (hH : H.IsHamiltonian) (hn : ∀ u, H.Adj none (some u) → u = x ∨ u = y) :
    ∃ l : List T, l.IsChain (fun u v => H.Adj (some u) (some v)) ∧ l.head? = some x ∧
      l.getLast? = some y ∧ l.Nodup ∧ ∀ v, v ∈ l := by
  have : Nonempty T := Fintype.card_pos_iff.1 (by omega)
  obtain ⟨c, hc⟩ := hH.exists_isHamiltonianCycle (none : Option T)
  obtain ⟨l, h1, h2, h3, h4⟩ : ∃ l : List T, (l.map some).IsChain H.Adj ∧ l.Nodup ∧ (∀ v, v ∈ l) ∧
      (∀ u, l.head? = some u ∨ l.getLast? = some u → H.Adj none (some u)) := by
    cases c with
    | nil => exact absurd hc.isCycle (by simp)
    | @cons _ w _ h p =>
      have hp := (SimpleGraph.Walk.cons_isCycle_iff p h).1 hc.isCycle
      have hall : ∀ v, v ∈ p.support := by
        intro v
        have := hc.mem_support v
        rw [SimpleGraph.Walk.support_cons, List.mem_cons] at this
        rcases this with rfl | h
        · exact p.end_mem_support
        · exact h
      have e0 : p.support = p.support.dropLast ++ [none] := by
        conv_lhs => rw [← List.dropLast_append_getLast p.support_ne_nil]
        rw [SimpleGraph.Walk.getLast_support]
      have nd := hp.1.support_nodup
      have hno : none ∉ p.support.dropLast := by
        rw [e0] at nd; intro h; exact (List.nodup_append.1 nd).2.2 _ h _ (by simp) rfl
      obtain ⟨l, hl⟩ : ∃ l : List T, l.map some = p.support.dropLast := by
        generalize p.support.dropLast = L at hno
        induction L with
        | nil => exact ⟨[], rfl⟩
        | cons a L ih =>
          rw [List.mem_cons, not_or] at hno
          obtain ⟨l, hl⟩ := ih hno.2
          cases a with
          | none => exact absurd rfl hno.1
          | some a => exact ⟨a :: l, by simp [hl]⟩
      have ch := p.isChain_adj_support
      rw [e0, ← hl] at ch nd hall
      rw [List.isChain_append] at ch
      refine ⟨l, ch.1, (List.nodup_append.1 nd).1.of_map _, fun v => ?_, ?_⟩
      · have := hall (some v); simpa using this
      · rintro u (hu | hu)
        · have : p.support.head? = some w := by cases p <;> rfl
          rw [e0, ← hl, List.head?_append, List.head?_map, hu] at this
          simp at this; rw [this]; exact h
        · exact (ch.2.2 (some u) (by rw [List.getLast?_map, hu]; rfl) none (by simp)).symm
  have hlen : 2 ≤ l.length := by
    have : Fintype.card T ≤ l.toFinset.card := by
      rw [← card_univ]; exact card_le_card fun v _ => List.mem_toFinset.2 (h3 v)
    exact hT.trans (this.trans (List.toFinset_card_le _))
  have h1' : l.IsChain (fun u v => H.Adj (some u) (some v)) := (List.isChain_map some).1 h1
  obtain ⟨a, l', rfl⟩ : ∃ a l', l = a :: l' := by
    cases l with
    | nil => simp at hlen
    | cons a l' => exact ⟨a, l', rfl⟩
  have hl' : l' ≠ [] := by rintro rfl; simp at hlen
  have ea : (a :: l').getLast? = some (l'.getLast hl') := by
    rw [List.getLast?_eq_getLast_of_ne_nil (by simp), List.getLast_cons hl']
  have hne : a ≠ l'.getLast hl' := fun h => (List.nodup_cons.1 h2).1 (h ▸ List.getLast_mem hl')
  have b1 := hn a (h4 a (Or.inl rfl))
  have b2 := hn _ (h4 _ (Or.inr ea))
  rcases b1 with rfl | rfl
  · refine ⟨_, h1', rfl, ?_, h2, h3⟩
    rw [ea]; rcases b2 with h | h
    · exact absurd h.symm hne
    · rw [h]
  · refine ⟨(a :: l').reverse, ?_, ?_, ?_, List.nodup_reverse.2 h2, fun v => List.mem_reverse.2 (h3 v)⟩
    · rw [List.isChain_reverse]
      exact h1'.imp fun u v h => h.symm
    · rw [List.head?_reverse, ea]; rcases b2 with h | h
      · rw [h]
      · exact absurd h.symm hne
    · rw [List.getLast?_reverse]; rfl

variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

/-- the graph on `T ⊆ V` with a new vertex next to `x0` and `y0` only -/
def addV (G : SimpleGraph V) (P : V → Prop) (x0 y0 : V) : SimpleGraph (Option {v // P v}) where
  Adj a b := match a, b with
    | some u, some v => G.Adj u v
    | none, some v => (v : V) = x0 ∨ (v : V) = y0
    | some v, none => (v : V) = x0 ∨ (v : V) = y0
    | none, none => False
  symm := ⟨fun a b h => by cases a <;> cases b <;> first | exact h.symm | exact h⟩
  loopless := ⟨fun a h => by cases a; exact h; exact G.loopless.irrefl _ h⟩

theorem ham_path {X Y : Finset V} {β γ : ℝ} {m p D : ℕ} {x0 y0 : V}
    (hX : X.card = m + 1) (hY : Y.card = m + 1) (hXY : Disjoint X Y) (hβ : 0 < β) (hγ0 : 0 < γ) (hγ : γ ≤ 1)
    (hbil : ∀ f g : V → ℝ, |∑ x ∈ X, ∑ y ∈ Y, f x * (ad G x y - β) * g y|
      ≤ (1 - γ) * (β * m) * (√(∑ x ∈ X, f x ^ 2) * √(∑ y ∈ Y, g y ^ 2)))
    (dX : ∀ x ∈ X, β * m * (1 - γ / 1024) + 1 ≤ dg G x Y ∧ dg G x Y ≤ β * m * (1 + γ / 1024))
    (dY : ∀ y ∈ Y, β * m * (1 - γ / 1024) + 1 ≤ dg G y X ∧ dg G y X ≤ β * m * (1 + γ / 1024))
    (hp : 8 * (Fintype.card V + 1) ^ 2 < 4 ^ p) (hD : 1 / γ ≤ D)
    (hbig : 2 * 10 ^ 34 * (p:ℝ) ^ 8 * (D:ℝ) ^ 12 ≤ β * m) (hx0 : x0 ∈ X) (hy0 : y0 ∈ Y) :
    ∃ l : List V, l.IsChain G.Adj ∧ l.head? = some x0 ∧ l.getLast? = some y0 ∧ l.Nodup ∧
      ∀ v, v ∈ l ↔ v ∈ X ∨ v ∈ Y := by
  classical
  let P : V → Prop := fun v => v ∈ X ∨ v ∈ Y
  let H := addV G P x0 y0
  let E : Finset V → Finset (Option {v // P v}) := fun S => (S.subtype P).map .some
  have mE : ∀ S (u : {v // P v}), some u ∈ E S ↔ u.1 ∈ S := fun S u => by simp [E]
  have nE : ∀ S, none ∉ E S := fun S => by simp [E]
  have cE : ∀ S, (∀ v ∈ S, P v) → (E S).card = S.card := fun S hS => by
    rw [card_map, card_subtype, filter_true_of_mem hS]
  have pX : ∀ v ∈ X, P v := fun v h => Or.inl h
  have pY : ∀ v ∈ Y, P v := fun v h => Or.inr h
  let ex : (Option {v // P v} → ℝ) → V → ℝ := fun f v => if h : P v then f (some ⟨v, h⟩) else 0
  have exs : ∀ f (u : {v // P v}), ex f u.1 = f (some u) := fun f u => by simp [ex, u.2]
  have sE : ∀ S, (∀ v ∈ S, P v) → ∀ (f : Option {v // P v} → ℝ) (g : V → ℝ),
      (∀ u : {v // P v}, f (some u) = g u.1) → ∑ x ∈ E S, f x = ∑ x ∈ S, g x := by
    intro S hS f g h
    rw [sum_map, ← sum_subtype_of_mem g hS]
    exact sum_congr rfl fun u _ => h u
  have adE : ∀ u v : {v // P v}, ad H (some u) (some v) = ad G u.1 v.1 := fun u v => by
    unfold ad; exact if_congr Iff.rfl rfl rfl
  have dE : ∀ S, (∀ v ∈ S, P v) → ∀ u : {v // P v}, dg H (some u) (E S) = dg G u.1 S := by
    intro S hS u
    have : (dg H (some u) (E S) : ℝ) = dg G u.1 S := by
      rw [← sum_ad, ← sum_ad]
      refine sE S hS _ _ fun v => ?_
      exact adE u v
    exact_mod_cast this
  have hcT : Fintype.card {v // P v} ≤ Fintype.card V := Fintype.card_subtype_le _
  have hcO : Fintype.card (Option {v // P v}) ≤ Fintype.card V + 1 := by
    rw [Fintype.card_option]; omega
  have hham : H.IsHamiltonian := by
    refine ham_halves (X := E X) (Y := E Y) (Z := {none}) (β := β) (γ := γ) (m := m) (p := p) (D := D)
      (x0 := some ⟨x0, pX _ hx0⟩) (y0 := some ⟨y0, pY _ hy0⟩)
      ((cE X pX).trans hX) ((cE Y pY).trans hY) ?_ ?_ ?_ hβ hγ0 hγ ?_ ?_ ?_
      (lt_of_le_of_lt (by gcongr) hp) hD hbig
      ((mE _ _).2 hx0) ((mE _ _).2 hy0) (Or.inr ⟨none, rfl, Or.inl rfl, Or.inr rfl⟩)
    · rw [Finset.disjoint_left]; rintro (_ | u) h1 h2
      · exact nE _ h1
      · exact Finset.disjoint_left.1 hXY ((mE _ _).1 h1) ((mE _ _).1 h2)
    · rintro (_ | u)
      · simp
      · rcases u.2 with h | h
        · exact Or.inl ((mE _ _).2 h)
        · exact Or.inr (Or.inl ((mE _ _).2 h))
    · intro z hz; rw [mem_singleton.1 hz]; exact ⟨nE _, nE _⟩
    · intro f g
      have h := hbil (ex f) (ex g)
      rw [← sE X pX (fun x => f x ^ 2) (fun x => ex f x ^ 2) fun u => by rw [exs],
        ← sE Y pY (fun x => g x ^ 2) (fun x => ex g x ^ 2) fun u => by rw [exs]] at h
      refine le_trans (le_of_eq ?_) h
      congr 1
      refine sE X pX _ _ fun u => sE Y pY _ _ fun v => ?_
      rw [exs, exs, adE]
    · rintro (_ | u) hu
      · exact absurd hu (nE _)
      · rw [dE Y pY]; exact dX _ ((mE _ _).1 hu)
    · rintro (_ | u) hu
      · exact absurd hu (nE _)
      · rw [dE X pX]; exact dY _ ((mE _ _).1 hu)
  have hne : x0 ≠ y0 := fun h => Finset.disjoint_left.1 hXY hx0 (h ▸ hy0)
  obtain ⟨l, h1, h2, h3, h4, h5⟩ := cut_open (x := (⟨x0, pX _ hx0⟩ : {v // P v})) (y := ⟨y0, pY _ hy0⟩)
    (Fintype.one_lt_card_iff.2 ⟨⟨x0, pX _ hx0⟩, ⟨y0, pY _ hy0⟩, fun h => hne (congrArg Subtype.val h)⟩) hham
    (fun u hu => by
      rcases hu with h | h
      · exact Or.inl (Subtype.ext h)
      · exact Or.inr (Subtype.ext h))
  refine ⟨l.map Subtype.val, (List.isChain_map _).2 h1, by rw [List.head?_map, h2]; rfl,
    by rw [List.getLast?_map, h3]; rfl, h4.map Subtype.val_injective, fun v => ?_⟩
  simp only [List.mem_map, Subtype.exists, exists_and_right, exists_eq_right]
  exact ⟨fun ⟨h, _⟩ => h, fun h => ⟨h, h5 _⟩⟩

end HamJoin

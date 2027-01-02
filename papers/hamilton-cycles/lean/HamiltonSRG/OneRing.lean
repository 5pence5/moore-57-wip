import HamiltonSRG.Cycle

/-! # Closed lists, cut and joined

A closed list is kept up to rotation. `Lk l x y` says that `y` follows `x` in the closed list `l`. -/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace HamSRG
open SimpleGraph

variable {V : Type*} {G : SimpleGraph V}

/-- `y` follows `x` in the closed list `l`. -/
def Lk (l : List V) (x y : V) : Prop := ∃ m, l.IsRotated m ∧ m.head? = some y ∧ m.getLast? = some x

/-- `x` and `y` are next to each other in the closed list `l`. -/
def Nx (l : List V) (x y : V) : Prop := Lk l x y ∨ Lk l y x

theorem lk_inside {p q : List V} {x y : V} : Lk (p ++ x :: y :: q) x y :=
  ⟨y :: q ++ (p ++ [x]), by
    have := List.isRotated_append (l := p ++ [x]) (l' := y :: q)
    simpa using this, by simp, by
    rw [List.getLast?_append_of_ne_nil _ (by simp)]; simp⟩

theorem lk_iff {l : List V} {x y : V} : Lk l x y ↔
    (∃ p q, l = p ++ x :: y :: q) ∨ (l.head? = some y ∧ l.getLast? = some x) := by
  constructor
  · rintro ⟨m, ⟨n, rfl⟩, h1, h2⟩
    rw [List.rotate_eq_drop_append_take_mod] at h1 h2
    set r := n % l.length
    have e := List.take_append_drop r l
    rcases hp : l.take r with _ | ⟨a, p⟩
    · rw [hp] at e h1 h2
      right; simp only [List.nil_append] at e; rw [e] at h1 h2; simp only [List.append_nil] at h1 h2; exact ⟨h1, h2⟩
    rcases hq : l.drop r with _ | ⟨b, q⟩
    · rw [hq] at e h1 h2
      right; simp only [List.append_nil] at e; rw [e] at h1 h2; simp only [List.nil_append] at h1 h2; exact ⟨h1, h2⟩
    left
    rw [hp, hq] at h1 h2
    simp only [List.cons_append, List.head?_cons, Option.some_inj] at h1
    rw [List.getLast?_append_of_ne_nil _ (by simp)] at h2
    obtain ⟨z, hz⟩ := List.getLast?_eq_some_iff.1 h2
    refine ⟨z, q, ?_⟩
    rw [← e, hp, hq, hz, h1]; simp
  · rintro (⟨p, q, rfl⟩ | ⟨h1, h2⟩)
    · exact lk_inside
    · exact ⟨l, List.IsRotated.refl _, h1, h2⟩

theorem Lk.rot {l m : List V} {x y : V} (h : Lk l x y) (r : l.IsRotated m) : Lk m x y := by
  obtain ⟨n, a, b⟩ := h
  exact ⟨n, r.symm.trans a, b⟩

theorem lk_reverse {l : List V} {x y : V} (h : Lk l x y) : Lk l.reverse y x := by
  rw [lk_iff] at h ⊢
  rcases h with ⟨p, q, rfl⟩ | ⟨h1, h2⟩
  · exact Or.inl ⟨q.reverse, p.reverse, by simp⟩
  · exact Or.inr ⟨by simpa using h2, by simpa using h1⟩

theorem nx_reverse {l : List V} {x y : V} (h : Nx l x y) : Nx l.reverse x y :=
  h.symm.imp lk_reverse lk_reverse

theorem Nx.symm {l : List V} {x y : V} (h : Nx l x y) : Nx l y x := Or.symm h

theorem Nx.rot {l m : List V} {x y : V} (h : Nx l x y) (r : l.IsRotated m) : Nx m x y :=
  h.imp (·.rot r) (·.rot r)

theorem Nx.mem {l : List V} {x y : V} (h : Nx l x y) : x ∈ l := by
  rcases h with ⟨m, r, h1, h2⟩ | ⟨m, r, h1, h2⟩
  · exact r.mem_iff.2 (List.mem_of_getLast? h2)
  · exact r.mem_iff.2 (List.mem_of_mem_head? h1)

/-- `x` and `y` are next to each other inside the list `l`. -/
def In (l : List V) (x y : V) : Prop := (∃ p q, l = p ++ x :: y :: q) ∨ ∃ p q, l = p ++ y :: x :: q

theorem In.symm {l : List V} {x y : V} (h : In l x y) : In l y x := Or.symm h

theorem In.nx {l : List V} {x y : V} (h : In l x y) : Nx l x y := by
  rcases h with ⟨p, q, rfl⟩ | ⟨p, q, rfl⟩
  · exact Or.inl lk_inside
  · exact Or.inr lk_inside

theorem In.left {l : List V} {x y : V} (h : In l x y) (m : List V) : In (l ++ m) x y := by
  rcases h with ⟨p, q, rfl⟩ | ⟨p, q, rfl⟩
  · exact Or.inl ⟨p, q ++ m, by simp⟩
  · exact Or.inr ⟨p, q ++ m, by simp⟩

theorem In.right {l : List V} {x y : V} (h : In l x y) (m : List V) : In (m ++ l) x y := by
  rcases h with ⟨p, q, rfl⟩ | ⟨p, q, rfl⟩
  · exact Or.inl ⟨m ++ p, q, by simp⟩
  · exact Or.inr ⟨m ++ p, q, by simp⟩

theorem In.reverse {l : List V} {x y : V} (h : In l x y) : In l.reverse x y := by
  rcases h with ⟨p, q, rfl⟩ | ⟨p, q, rfl⟩
  · exact Or.inr ⟨q.reverse, p.reverse, by simp⟩
  · exact Or.inl ⟨q.reverse, p.reverse, by simp⟩

/-- A closed list, each vertex adjacent to the next. -/
def Ring (G : SimpleGraph V) (l : List V) : Prop := l ≠ [] ∧ ∀ x y, Lk l x y → G.Adj x y

theorem Ring.rot {l m : List V} (h : Ring G l) (r : l.IsRotated m) : Ring G m :=
  ⟨fun e => h.1 (by subst e; exact List.isRotated_nil_iff.1 r), fun x y k => h.2 x y (k.rot r.symm)⟩

theorem Pth.ring {l : List V} {a b : V} (p : Pth G l a b) (e : G.Adj b a) : Ring G l := by
  refine ⟨fun h => by have := p.head; simp [h] at this, fun x y h => ?_⟩
  rcases lk_iff.1 h with ⟨s, t, rfl⟩ | ⟨h1, h2⟩
  · have := p.chain
    rw [List.isChain_append] at this
    exact (List.isChain_cons_cons.1 this.2.1).1
  · rw [p.head] at h1; rw [p.last] at h2; cases h1; cases h2; exact e

/-- Cut a closed list between two neighbours `x` and `y`: a list from `y` to `x` is left,
in which all other neighbours are still neighbours. -/
theorem Ring.cut {l : List V} (h : Ring G l) {x y : V} (k : Nx l x y) :
    ∃ m, m.Perm l ∧ Pth G m y x ∧ ∀ u w, Nx l u w → (u = x ∧ w = y) ∨ (u = y ∧ w = x) ∨ In m u w := by
  have key : ∀ {x y : V}, Lk l x y → ∃ m, m.Perm l ∧ Pth G m y x ∧
      ∀ u w, Nx l u w → (u = x ∧ w = y) ∨ (u = y ∧ w = x) ∨ In m u w := by
    intro x y k
    obtain ⟨m, r, h1, h2⟩ := k
    have hm := h.rot r
    refine ⟨m, r.perm.symm, ⟨?_, h1, h2⟩, ?_⟩
    · rw [List.isChain_iff_forall_rel_of_append_cons_cons]
      intro a b p q e
      exact hm.2 a b (e ▸ lk_inside)
    · intro u w n
      rcases n.rot r with n | n <;> rcases lk_iff.1 n with ⟨p, q, e⟩ | ⟨e1, e2⟩
      · exact Or.inr (Or.inr (Or.inl ⟨p, q, e⟩))
      · rw [h1] at e1; rw [h2] at e2; cases e1; cases e2; exact Or.inl ⟨rfl, rfl⟩
      · exact Or.inr (Or.inr (Or.inr ⟨p, q, e⟩))
      · rw [h1] at e1; rw [h2] at e2; cases e1; cases e2; exact Or.inr (Or.inl ⟨rfl, rfl⟩)
  rcases k with k | k
  · exact key k
  · obtain ⟨m, a, b, c⟩ := key k
    refine ⟨m.reverse, (List.reverse_perm m).trans a, b.reverse, fun u w n => ?_⟩
    rcases c u w n with h | h | h
    · exact Or.inr (Or.inl h)
    · exact Or.inl h
    · exact Or.inr (Or.inr h.reverse)

/-- Cut a closed list at two places. If `y` follows `x` in both, the two lists left run from `y₁`
to `x₂` and from `y₂` to `x₁`. -/
theorem Ring.cut₂ {l : List V} (h : Ring G l) (nd : l.Nodup) {x₁ y₁ x₂ y₂ : V} (ne : x₁ ≠ x₂)
    (k₁ : Lk l x₁ y₁) (k₂ : Lk l x₂ y₂) :
    ∃ m₁ m₂, (m₁ ++ m₂).Perm l ∧ Pth G m₁ y₁ x₂ ∧ Pth G m₂ y₂ x₁ ∧
      ∀ u w, Nx l u w → (u = x₁ ∧ w = y₁) ∨ (u = y₁ ∧ w = x₁) ∨ (u = x₂ ∧ w = y₂) ∨
        (u = y₂ ∧ w = x₂) ∨ In m₁ u w ∨ In m₂ u w := by
  obtain ⟨m, r, h1, h2⟩ := k₁
  have hm := h.rot r
  have ndm := (r.nodup_iff).1 nd
  rcases lk_iff.1 (k₂.rot r) with ⟨p, q, e⟩ | ⟨e1, e2⟩
  swap
  · rw [h2] at e2; cases e2; exact absurd rfl ne
  have ch : m.IsChain G.Adj := by
    rw [List.isChain_iff_forall_rel_of_append_cons_cons]
    intro a b p q e
    exact hm.2 a b (e ▸ lk_inside)
  have e' : m = (p ++ [x₂]) ++ (y₂ :: q) := by rw [e]; simp
  rw [e', List.isChain_append] at ch
  refine ⟨p ++ [x₂], y₂ :: q, e' ▸ r.perm.symm, ⟨ch.1, ?_, by simp⟩, ⟨ch.2.1, by simp, ?_⟩, ?_⟩
  · rw [e'] at h1; rwa [List.head?_append_of_ne_nil _ (by simp)] at h1
  · rw [e'] at h2; rwa [List.getLast?_append_of_ne_nil _ (by simp)] at h2
  · have sp : ∀ u w, (∃ s t, m = s ++ u :: w :: t) → (u = x₂ ∧ w = y₂) ∨
        (∃ s t, p ++ [x₂] = s ++ u :: w :: t) ∨ ∃ s t, y₂ :: q = s ++ u :: w :: t := by
      rintro u w ⟨s, t, h⟩
      rw [e'] at h
      have h' : (p ++ [x₂]) ++ (y₂ :: q) = (s ++ [u]) ++ (w :: t) := by rw [h]; simp
      rcases List.append_eq_append_iff.1 h' with ⟨a, h3, h4⟩ | ⟨a, h3, h4⟩
      · rcases List.eq_nil_or_concat a with rfl | ⟨b, c, rfl⟩
        · simp at h3 h4; left; constructor <;> simp_all
        · right; right
          have : c = u := by
            have := congrArg List.getLast? h3
            rw [List.concat_eq_append, ← List.append_assoc, List.getLast?_concat, List.getLast?_concat] at this
            exact (Option.some_inj.1 this).symm
          subst this
          exact ⟨b, t, by rw [h4]; simp⟩
      · rcases a with _ | ⟨c, a⟩
        · simp at h3 h4; left; constructor <;> simp_all
        · right; left
          simp only [List.cons_append, List.cons.injEq] at h4
          exact ⟨s, a, by rw [h3, h4.1]; simp⟩
    intro u w n
    rcases n.rot r with n | n <;> rcases lk_iff.1 n with h | ⟨e1, e2⟩
    · rcases sp _ _ h with h | h | h
      · tauto
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (Or.inl h)))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))
    · rw [h1] at e1; rw [h2] at e2; cases e1; cases e2; exact Or.inl ⟨rfl, rfl⟩
    · rcases sp _ _ h with h | h | h
      · tauto
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (Or.inr h)))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h)))))
    · rw [h1] at e1; rw [h2] at e2; cases e1; cases e2; exact Or.inr (Or.inl ⟨rfl, rfl⟩)

/-- A closed list through all vertices is a Hamilton cycle. -/
theorem Ring.isHamiltonian [Fintype V] [DecidableEq V] {l : List V} (h : Ring G l) (nd : l.Nodup)
    (all : ∀ x, x ∈ l) (h3 : 3 ≤ Fintype.card V) : G.IsHamiltonian := by
  have len : l.length = Fintype.card V := by
    rw [← List.toFinset_card_of_nodup nd, ← Finset.card_univ]
    congr 1; ext x; simp [all x]
  obtain ⟨a, ha⟩ : ∃ a, l.head? = some a := by
    rcases l with _ | ⟨a, l⟩
    · exact absurd rfl h.1
    · exact ⟨a, rfl⟩
  obtain ⟨b, hb⟩ : ∃ b, l.getLast? = some b := ⟨_, List.getLast?_eq_some_getLast h.1⟩
  have p : Pth G l a b := by
    refine ⟨?_, ha, hb⟩
    rw [List.isChain_iff_forall_rel_of_append_cons_cons]
    intro a b p q e
    exact h.2 a b (e ▸ lk_inside)
  have e := h.2 b a ⟨l, List.IsRotated.refl _, ha, hb⟩
  obtain ⟨c, L, hc⟩ := exists_long nd (by omega) p e
  refine hc.isHamiltonian fun x => ?_
  have hL := hc.max l a b (fun t => all _) nd (by omega) p e
  have inj : Function.Injective fun i : Fin L => c i := fun i j e => Fin.ext (hc.inj _ _ i.2 j.2 e)
  have := (Fintype.bijective_iff_injective_and_card (fun i : Fin L => c i)).2
    ⟨inj, by
      have := Fintype.card_le_of_injective _ inj
      simp at this ⊢; omega⟩
  obtain ⟨i, hi⟩ := this.2 x
  exact ⟨i, hi⟩

end HamSRG

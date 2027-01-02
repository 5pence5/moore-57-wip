import HamiltonSRG.MooreGraphs

/-! # The Petersen graph -/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace HamSRG
open SimpleGraph Finset

/-- `(false, i)` is place `i` of the outer pentagon, `(true, i)` is place `i` of the inner
pentagram. -/
abbrev PV := Bool × ZMod 5

def pAdj (x y : PV) : Prop :=
  match x, y with
  | (false, i), (false, j) => j = i + 1 ∨ i = j + 1
  | (true, i), (true, j) => j = i + 2 ∨ i = j + 2
  | (false, i), (true, j) => i = j
  | (true, i), (false, j) => i = j

instance : DecidableRel pAdj := fun x y => by
  unfold pAdj; rcases x with ⟨_ | _, i⟩ <;> rcases y with ⟨_ | _, j⟩ <;> infer_instance

/-- The Petersen graph. -/
def Petersen : SimpleGraph PV where
  Adj := pAdj
  symm := ⟨by decide⟩
  loopless := ⟨by decide⟩

instance : DecidableRel Petersen.Adj := fun x y => inferInstanceAs (Decidable (pAdj x y))

theorem petersen_srg : Petersen.IsSRGWith 10 3 0 1 where
  card := by decide
  regular := by intro x; revert x; decide
  of_adj := by decide
  of_not_adj := by unfold Pairwise; decide

/-- The path `p`, which ends at `x`, cannot be continued through `n` more vertices and closed at
`s`. -/
def stuck (s : PV) : ℕ → PV → List PV → Bool
  | 0, x, _ => !decide (Petersen.Adj x s)
  | n + 1, x, p => [(x.1, x.2 + 1), (x.1, x.2 + 2), (x.1, x.2 + 3), (x.1, x.2 + 4), (!x.1, x.2)].all
      fun y => !decide (Petersen.Adj x y) || decide (y ∈ p) || stuck s n y (y :: p)

theorem nbs : ∀ x y, Petersen.Adj x y →
    y ∈ [(x.1, x.2 + 1), (x.1, x.2 + 2), (x.1, x.2 + 3), (x.1, x.2 + 4), (!x.1, x.2)] := by decide

theorem stuck_spec (s : PV) : ∀ n x p q, stuck s n x p = true → q.length = n →
    (x :: q).IsChain Petersen.Adj → q.Nodup → (∀ y ∈ q, y ∉ p) →
    ¬ Petersen.Adj ((x :: q).getLast (by simp)) s := by
  intro n
  induction n with
  | zero =>
    intro x p q h hq _ _ _
    obtain rfl := List.length_eq_zero_iff.1 hq
    simpa [stuck] using h
  | succ n ih =>
    intro x p q h hq ch nd dis
    rcases q with _ | ⟨y, q⟩
    · simp at hq
    obtain ⟨a, ch⟩ := List.isChain_cons_cons.1 ch
    have := List.all_eq_true.1 h y (nbs x y a)
    simp only [a, decide_true, Bool.not_true, Bool.false_or, Bool.or_eq_true, decide_eq_true_eq]
      at this
    obtain ⟨ny, nd⟩ := List.nodup_cons.1 nd
    rw [List.getLast_cons_cons]
    refine ih y (y :: p) q (this.resolve_left (dis y (by simp))) (by simpa using hq) ch nd ?_
    intro z hz hc
    rcases List.mem_cons.1 hc with rfl | hc
    · exact ny hz
    · exact dis z (by simp [hz]) hc

theorem stuck_all : ∀ s, stuck s 9 s [s] = true := by decide +kernel

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}

/-- The Petersen graph has no Hamilton cycle. -/
theorem petersen_not (e : Petersen ≃g G) : ¬ G.IsHamiltonian := by
  intro h
  have c10 : Fintype.card V = 10 := by rw [← Fintype.card_congr e.toEquiv]; decide
  obtain ⟨a, w, hw⟩ := h (by omega)
  have hl := hw.isHamiltonian_tail
  have nd := hw.isCycle.support_nodup
  have ch := w.isChain_adj_support
  have len := hw.length_eq
  rw [← w.cons_tail_support] at ch
  have sl : w.support.tail.length = 10 := by simp [len, c10]
  have la : w.support.getLast? = some a := by
    rw [List.getLast?_eq_some_getLast w.support_ne_nil, w.getLast_support]
  rw [← w.cons_tail_support] at la
  rcases hq : w.support.tail with _ | ⟨b, q⟩
  · rw [hq] at sl; simp at sl
  rw [hq] at ch nd sl la
  obtain ⟨ab, ch⟩ := List.isChain_cons_cons.1 ch
  rw [List.getLast?_cons_cons] at la
  have fin := stuck_spec (e.symm b) 9 (e.symm b) [e.symm b] (q.map e.symm) (stuck_all _)
    (by simpa using sl) (by
      rw [← List.map_cons, List.isChain_map]
      exact ch.imp fun _ _ h => e.symm.map_adj_iff.2 h)
    ((List.nodup_cons.1 nd).2.map e.symm.injective) (by
      intro y hy hc
      obtain ⟨z, hz, rfl⟩ := List.mem_map.1 hy
      have := e.symm.injective (List.mem_singleton.1 hc)
      subst this
      exact (List.nodup_cons.1 nd).1 hz)
  apply fin
  have : ((e.symm b :: q.map e.symm).getLast (by simp)) = e.symm a := by
    rw [← Option.some_inj, ← List.getLast?_eq_some_getLast, ← List.map_cons, List.getLast?_map, la]
    rfl
  rw [this]
  exact e.symm.map_adj_iff.2 ab

/-- A Moore graph of degree three is the Petersen graph. -/
theorem petersen_unique [DecidableRel G.Adj] (h : HSUnique.Moore G 3) (c : Fintype.card V = 10) :
    Nonempty (Petersen ≃g G) := by
  have : Nonempty V := Fintype.card_pos_iff.1 (by omega)
  obtain ⟨c0, c1, c2, c3, c4, p⟩ := h.exists_pent (by omega)
  let C : ZMod 5 → V := fun i => match i with | 0 => c0 | 1 => c1 | 2 => c2 | 3 => c3 | 4 => c4
  have cc : ∀ i, G.Adj (C i) (C (i + 1)) := by
    intro i; fin_cases i
    exacts [p.h01, p.h12, p.h23, p.h34, p.h40]
  have two : ∀ i : ZMod 5, C i ≠ C (i + 2) := fun i e => by
    have a := cc (i + 2)
    have b := cc (i + 3)
    have b' := cc (i + 4)
    rw [show i + 2 + 1 = i + 3 by ring, ← e] at a
    rw [show i + 3 + 1 = i + 4 by ring] at b
    rw [(by decide : ∀ i : ZMod 5, i + 4 + 1 = i) i] at b'
    exact h.tri a b b'
  have dif : ∀ i j : ZMod 5, i ≠ j → j = i + 1 ∨ i = j + 1 ∨ j = i + 2 ∨ i = j + 2 := by decide
  have Cinj : ∀ i j, C i = C j → i = j := by
    intro i j e
    by_contra ne
    rcases dif i j ne with rfl | rfl | rfl | rfl
    · exact (cc _).ne e
    · exact (cc _).ne e.symm
    · exact two _ e
    · exact two _ e.symm
  -- the third neighbour of each vertex of the pentagon
  have third : ∀ i, ∃ d, G.neighborFinset (C i) = {C (i + 1), C (i - 1), d} ∧ d ≠ C (i + 1) ∧
      d ≠ C (i - 1) := by
    intro i
    have h1 : C (i + 1) ∈ G.neighborFinset (C i) := by simpa using cc i
    have h2 : C (i - 1) ∈ (G.neighborFinset (C i)).erase (C (i + 1)) := by
      have := cc (i - 1)
      rw [sub_add_cancel] at this
      refine mem_erase.2 ⟨fun e => ?_, by simpa using this.symm⟩
      exact (by decide : ∀ i : ZMod 5, i - 1 ≠ i + 1) i (Cinj _ _ e)
    have c3 : #(G.neighborFinset (C i)) = 3 := by
      rw [G.card_neighborFinset_eq_degree, h.regular.degree_eq]
    have c1 : #(((G.neighborFinset (C i)).erase (C (i + 1))).erase (C (i - 1))) = 1 := by
      rw [card_erase_of_mem h2, card_erase_of_mem h1, c3]
    obtain ⟨d, hd⟩ := card_eq_one.1 c1
    have dm : d ∈ ((G.neighborFinset (C i)).erase (C (i + 1))).erase (C (i - 1)) := by
      rw [hd]; exact mem_singleton_self d
    refine ⟨d, ?_, (mem_erase.1 (mem_erase.1 dm).2).1, (mem_erase.1 dm).1⟩
    rw [← insert_erase h1, ← insert_erase h2, hd]
  choose D hD D1 D2 using third
  have cd : ∀ i, G.Adj (C i) (D i) := fun i => by
    rw [← G.mem_neighborFinset, hD]; simp
  have nC : ∀ i x, G.Adj (C i) x → x = C (i + 1) ∨ x = C (i - 1) ∨ x = D i := by
    intro i x hx
    rw [← G.mem_neighborFinset, hD] at hx; simpa using hx
  have CD : ∀ i j, C i ≠ D j := by
    intro i j e
    have a := cd j
    rw [← e] at a
    by_cases ij : i = j
    · subst ij; exact a.ne rfl
    rcases dif i j ij with rfl | rfl | rfl | rfl
    · exact D2 _ (by rw [← e, add_sub_cancel_right])
    · exact D1 _ e.symm
    · exact h.tri (cc i) (by have := cc (i + 1); rwa [add_assoc, show (1 : ZMod 5) + 1 = 2 by decide] at this) a
    · exact h.tri (cc j) (by have := cc (j + 1); rwa [add_assoc, show (1 : ZMod 5) + 1 = 2 by decide] at this) a.symm
  have Dinj : ∀ i j, D i = D j → i = j := by
    intro i j e
    by_contra ne
    have a := cd i
    have b := cd j
    rw [← e] at b
    have key : ∀ i : ZMod 5, ∀ x, G.Adj (C i) x → G.Adj (C (i + 2)) x → x = C (i + 1) := by
      intro i x h1 h2
      refine h.uniq (two i) h1.symm h2.symm (cc i).symm ?_
      have := cc (i + 1); rwa [add_assoc, show (1 : ZMod 5) + 1 = 2 by decide] at this
    rcases dif i j ne with rfl | rfl | rfl | rfl
    · exact h.tri a b.symm (cc i).symm
    · exact h.tri b a.symm (cc j).symm
    · exact CD _ _ (key i _ a b).symm
    · exact CD _ _ (key j _ b a).symm
  let f : PV → V := fun x => if x.1 then D x.2 else C x.2
  have finj : Function.Injective f := by
    rintro ⟨_ | _, i⟩ ⟨_ | _, j⟩ e <;> simp only [f, Bool.false_eq_true, ite_true, ite_false] at e
    · rw [Cinj _ _ e]
    · exact absurd e (CD _ _)
    · exact absurd e.symm (CD _ _)
    · rw [Dinj _ _ e]
  have fbij : Function.Bijective f := (Fintype.bijective_iff_injective_and_card f).2
    ⟨finj, by rw [c]; decide⟩
  have nd1 : ∀ i, ¬ G.Adj (D i) (D (i + 1)) := by
    intro i e
    have n : ¬ G.Adj (C i) (D (i + 1)) := fun a => by
      rcases nC _ _ a with h | h | h
      · exact CD _ _ h.symm
      · exact CD _ _ h.symm
      · exact (by decide : ∀ i : ZMod 5, i + 1 ≠ i) i (Dinj _ _ h)
    exact CD _ _ (h.uniq (CD i (i + 1)) (cc i).symm (cd (i + 1)) (cd i).symm e)
  have fwd : ∀ x y, G.Adj (f x) (f y) → Petersen.Adj x y := by
    rintro ⟨_ | _, i⟩ ⟨_ | _, j⟩ e <;> simp only [f, Bool.false_eq_true, ite_true, ite_false] at e
    · rcases nC _ _ e with h | h | h
      · exact Or.inl (Cinj _ _ h)
      · exact Or.inr (by rw [Cinj _ _ h]; ring)
      · exact absurd h (CD _ _)
    · rcases nC _ _ e with h | h | h
      · exact absurd h.symm (CD _ _)
      · exact absurd h.symm (CD _ _)
      · exact (Dinj _ _ h).symm
    · rcases nC _ _ e.symm with h | h | h
      · exact absurd h.symm (CD _ _)
      · exact absurd h.symm (CD _ _)
      · exact Dinj _ _ h
    · have ne : i ≠ j := fun q => e.ne (by rw [q])
      rcases dif i j ne with rfl | rfl | h | h
      · exact absurd e (nd1 _)
      · exact absurd e.symm (nd1 _)
      · exact Or.inl h
      · exact Or.inr h
  let E := Equiv.ofBijective f fbij
  have iff : ∀ x y, G.Adj (f x) (f y) ↔ Petersen.Adj x y := by
    intro x y
    refine ⟨fwd x y, fun a => ?_⟩
    have sub : (G.neighborFinset (f x)).map E.symm.toEmbedding ⊆ Petersen.neighborFinset x := by
      intro z hz
      rw [mem_map_equiv, mem_neighborFinset] at hz
      rw [mem_neighborFinset]
      exact fwd x z hz
    have eq := eq_of_subset_of_card_le sub (by
      rw [card_map, G.card_neighborFinset_eq_degree, h.regular.degree_eq,
        Petersen.card_neighborFinset_eq_degree, petersen_srg.regular.degree_eq])
    have : y ∈ Petersen.neighborFinset x := by rwa [mem_neighborFinset]
    rw [← eq, mem_map_equiv, mem_neighborFinset] at this
    exact this
  exact ⟨⟨E, fun {x y} => iff x y⟩⟩

end HamSRG

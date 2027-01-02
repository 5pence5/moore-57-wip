import Countable.Forced
/-! # Graphs from surfaces cut into four-sided tiles

Take tiles with corners `c t 0, c t 1, c t 2, c t 3`. In each tile put an edge `P t, Q t`, and join `P t` to the corners 0 and 2, and `Q t` to the corners 1 and 3.
Suppose that the sides 01 and 23 of all tiles are the same pairs as the sides 12 and 30 of all tiles. Then the graph is not countable.
One tiling of the projective plane by three tiles gives the Petersen graph, and the surface of a cube gives the graph of the configuration of Desargues. -/
set_option linter.unusedSectionVars false
set_option maxRecDepth 10000
namespace Countable
open Finset

/-- The value of `b + b' - a a'` at a pair. -/
def form {W K : Type*} [Field K] (a b : W → K) : Sym2 W → K := Sym2.lift ⟨fun u v => b u + b v - a u * a v, fun u v => by ring⟩

structure Tiles (W T : Type) [Fintype T] [DecidableEq T] (F : SimpleGraph W) where
  c : T → Fin 4 → W
  P : T → W
  Q : T → W
  /-- The tile that closes last. -/
  o : T
  p0 : ∀ t, F.Adj (P t) (c t 0)
  p2 : ∀ t, F.Adj (P t) (c t 2)
  q1 : ∀ t, F.Adj (Q t) (c t 1)
  q3 : ∀ t, F.Adj (Q t) (c t 3)
  pq : ∀ t, F.Adj (P t) (Q t)
  pc : ∀ t i, P t ≠ c t i ∧ Q t ≠ c t i
  ne : c o 0 ≠ c o 2 ∧ c o 1 ≠ c o 3
  /-- The middle edge of the last tile is not used elsewhere. -/
  once : ∀ t, (∀ i, s(P t, c t i) ≠ s(P o, Q o) ∧ s(Q t, c t i) ≠ s(P o, Q o)) ∧ (t ≠ o → s(P t, Q t) ≠ s(P o, Q o))
  sides : ∑ t, ({s(c t 0, c t 1), s(c t 2, c t 3)} : Multiset (Sym2 W)) = ∑ t, {s(c t 1, c t 2), s(c t 3, c t 0)}

/-- The middle edge of a tile against its four sides. -/
theorem tile_identity {K : Type*} [Field K] {a0 b0 a1 b1 a2 b2 a3 b3 a b a' b' : K} (h0 : b + b0 = a * a0) (h2 : b + b2 = a * a2) (h1 : b' + b1 = a' * a1) (h3 : b' + b3 = a' * a3) :
    (b0 + b1 - a0 * a1) * (b2 + b3 - a2 * a3) - (b1 + b2 - a1 * a2) * (b3 + b0 - a3 * a0) = (a0 - a2) * (a1 - a3) * (b + b' - a * a') := by
  obtain rfl : b0 = a * a0 - b := by linear_combination h0
  obtain rfl : b2 = a * a2 - b := by linear_combination h2
  obtain rfl : b1 = a' * a1 - b' := by linear_combination h1
  obtain rfl : b3 = a' * a3 - b' := by linear_combination h3
  ring

/-- There are no 4-cycles, so a side of a tile is not an edge. -/
theorem side_ne {K : Type*} [Field K] {a0 b0 a1 b1 a b a' b' : K} (h0 : b + b0 = a * a0) (h1 : b' + b1 = a' * a1) (h : b + b' = a * a') (n : a' - a0 ≠ 0) (m : a - a1 ≠ 0) :
    b0 + b1 - a0 * a1 ≠ 0 := by
  have : b0 + b1 - a0 * a1 = - ((a' - a0) * (a - a1)) := by linear_combination h0 + h1 - h
  rw [this]; exact neg_ne_zero.2 (mul_ne_zero n m)

theorem Tiles.forced {W T : Type} [Fintype T] [DecidableEq T] {F : SimpleGraph W} (S : Tiles W T F) : Forced F (S.P S.o) (S.Q S.o) := by
  refine ⟨0, fun p pp _ => ⟨1, fun a b inj e l => ?_⟩⟩
  have := Fact.mk pp
  have n : ∀ i j, i ≠ j → a i - a j ≠ 0 := fun i j h => sub_ne_zero.2 (inj.ne h)
  have e' : ∀ u v, F.Adj u v → s(u, v) ≠ s(S.P S.o, S.Q S.o) → b u + b v = a u * a v := fun u v h k => e u v h (by simpa [Sym2.eq_iff] using k)
  let L : T → ZMod p := fun t => form a b s(S.c t 0, S.c t 1) * form a b s(S.c t 2, S.c t 3)
  let R : T → ZMod p := fun t => form a b s(S.c t 1, S.c t 2) * form a b s(S.c t 3, S.c t 0)
  have all : ∏ t, L t = ∏ t, R t := by
    have h := congrArg (fun m : Multiset (Sym2 W) => (m.map (form a b)).prod) S.sides
    have g : ∀ f : T → Multiset (Sym2 W), ((∑ t, f t).map (form a b)).prod = ∏ t, ((f t).map (form a b)).prod := fun f => by
      induction (univ : Finset T) using Finset.induction_on with
      | empty => simp
      | insert x s hx ih => rw [sum_insert hx, prod_insert hx, Multiset.map_add, Multiset.prod_add, ih]
    simp only [g] at h
    simpa [L, R] using h
  have E0 := fun t => e' _ _ (S.p0 t) ((S.once t).1 0).1
  have E2 := fun t => e' _ _ (S.p2 t) ((S.once t).1 2).1
  have E1 := fun t => e' _ _ (S.q1 t) ((S.once t).1 1).2
  have E3 := fun t => e' _ _ (S.q3 t) ((S.once t).1 3).2
  have id := fun t => tile_identity (E0 t) (E2 t) (E1 t) (E3 t)
  have rest : ∀ t, t ≠ S.o → L t = R t ∧ R t ≠ 0 := fun t ht => by
    have m := e' _ _ (S.pq t) ((S.once t).2 ht)
    refine ⟨?_, mul_ne_zero ?_ ?_⟩
    · have := id t; rw [m, sub_self, mul_zero] at this; exact sub_eq_zero.1 this
    · have := side_ne (E2 t) (E1 t) m (n _ _ (S.pc t 2).2) (n _ _ (S.pc t 1).1)
      simp only [form, Sym2.lift_mk]; rw [add_comm (b (S.c t 1)), mul_comm (a (S.c t 1))]; exact this
    · have := side_ne (E0 t) (E3 t) m (n _ _ (S.pc t 0).2) (n _ _ (S.pc t 3).1)
      simp only [form, Sym2.lift_mk]; rw [add_comm (b (S.c t 3)), mul_comm (a (S.c t 3))]; exact this
  have last : L S.o = R S.o := by
    rw [← mul_prod_erase univ L (mem_univ S.o), ← mul_prod_erase univ R (mem_univ S.o), prod_congr rfl fun t ht => (rest t (ne_of_mem_erase ht)).1] at all
    exact mul_right_cancel₀ (prod_ne_zero_iff.2 fun t ht => (rest t (ne_of_mem_erase ht)).2) all
  have := id S.o
  rw [show b (S.P S.o) + b (S.Q S.o) - a (S.P S.o) * a (S.Q S.o) = 1 by rw [l]; ring, mul_one] at this
  exact mul_ne_zero (n _ _ S.ne.1) (n _ _ S.ne.2) (this.symm.trans (sub_eq_zero.2 last))

/-- **A graph without 4-cycles that contains the graph of such a tiling is not countable.** -/
theorem tiles_not_countable {U W T : Type} [Fintype W] [Fintype T] [DecidableEq T] {F₀ : SimpleGraph U} {F : SimpleGraph W} (hF : NoFour F) (hP : F₀.IsContained F) (S : Tiles U T F₀) :
    ¬ IsCountable F := forced_not_countable hF hP (S.pq S.o) S.forced
end Countable

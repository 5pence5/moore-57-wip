import Mathlib
/-! # Polarity graphs of Desarguesian planes contain no induced Petersen graph minus an edge

The polarity graph over a field `F` joins two different points of the projective plane when their dot product is zero.
It has no four-cycles, and over a finite field it has the largest possible number of edges asymptotically. Whenever it contains
a Petersen graph minus an edge, the missing edge is there as well. This is a theorem of Chasles: a triangle and its polar triangle are in perspective.
The proof is the Jacobi identity for the cross product. -/
set_option linter.unusedSectionVars false
open Matrix Projectivization
open scoped LinearAlgebra.Projectivization
namespace PetersenParity.Polarity
variable {F : Type*} [Field F] [DecidableEq F]

/-- The polarity graph. -/
def graph (F : Type*) [Field F] : SimpleGraph (ℙ F (Fin 3 → F)) where
  Adj p q := p ≠ q ∧ orthogonal p q
  symm := ⟨fun _ _ h => ⟨h.1.symm, orthogonal_comm.1 h.2⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

theorem prop_cross {a b p : Fin 3 → F} (h : a ⨯₃ b ≠ 0) (hp : p ≠ 0) (ha : p ⬝ᵥ a = 0) (hb : p ⬝ᵥ b = 0) :
    ∃ c : F, c ≠ 0 ∧ a ⨯₃ b = c • p := by
  have h0 : (a ⨯₃ b) ⨯₃ p = 0 := by
    rw [cross_cross_eq_smul_sub_smul, dotProduct_comm a p, dotProduct_comm b p, ha, hb]; simp
  obtain ⟨c, hc⟩ := (mk_eq_mk_iff' F _ _ h hp).1 ((mk_eq_mk_iff_crossProduct_eq_zero h hp).2 h0)
  exact ⟨c, fun e => h (by rw [← hc, e, zero_smul]), hc.symm⟩

/-- Chasles: the last edge of a Petersen graph. The cycle `u β γ v β' γ'` has opposite points `u v`, `β β'` and `γ γ'`, with common
neighbours `x`, `b` and `c`, and `r` is a common neighbour of `b` and `c`. Then `x` is orthogonal to `r`. -/
theorem vectors {u v β β' γ γ' x b c r : Fin 3 → F} (hv : v ≠ 0) (hβ : β ≠ 0) (hγ' : γ' ≠ 0) (hx : x ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0)
    (n1 : u ⨯₃ γ ≠ 0) (n2 : γ ⨯₃ β' ≠ 0) (n3 : β' ⨯₃ u ≠ 0) (m1 : u ⨯₃ v ≠ 0) (m2 : β' ⨯₃ β ≠ 0) (m3 : γ ⨯₃ γ' ≠ 0)
    (e1 : β ⬝ᵥ u = 0) (e2 : β ⬝ᵥ γ = 0) (e3 : v ⬝ᵥ γ = 0) (e4 : v ⬝ᵥ β' = 0) (e5 : γ' ⬝ᵥ β' = 0) (e6 : γ' ⬝ᵥ u = 0)
    (x1 : x ⬝ᵥ u = 0) (x2 : x ⬝ᵥ v = 0) (b1 : b ⬝ᵥ β = 0) (b2 : b ⬝ᵥ β' = 0) (c1 : c ⬝ᵥ γ = 0) (c2 : c ⬝ᵥ γ' = 0)
    (r1 : b ⬝ᵥ r = 0) (r2 : c ⬝ᵥ r = 0) : x ⬝ᵥ r = 0 := by
  obtain ⟨p, p0, hp⟩ := prop_cross n1 hβ e1 e2
  obtain ⟨q, q0, hq⟩ := prop_cross n2 hv e3 e4
  obtain ⟨s, s0, hs⟩ := prop_cross n3 hγ' e5 e6
  obtain ⟨i, i0, hi⟩ := prop_cross m1 hx x1 x2
  obtain ⟨j, j0, hj⟩ := prop_cross m2 hb b2 b1
  obtain ⟨l, l0, hl⟩ := prop_cross m3 hc c1 c2
  have J := jacobi_cross u γ β'
  rw [hp, hq, hs, map_smul, map_smul, map_smul, hi, hj, hl] at J
  have := congrArg (· ⬝ᵥ r) J
  simp only [add_dotProduct, smul_dotProduct, r1, r2, zero_dotProduct, smul_eq_mul, mul_zero, add_zero] at this
  simpa [q0, i0] using this

/-- In a polarity graph every Petersen graph minus an edge can be completed: `x r` is an edge, or `x = r`. -/
theorem closes {u v β β' γ γ' x b c r : ℙ F (Fin 3 → F)}
    (h1 : (graph F).Adj u β) (h2 : (graph F).Adj β γ) (h3 : (graph F).Adj γ v) (h4 : (graph F).Adj v β')
    (h5 : (graph F).Adj β' γ') (h6 : (graph F).Adj γ' u) (x1 : (graph F).Adj x u) (x2 : (graph F).Adj x v)
    (b1 : (graph F).Adj b β) (b2 : (graph F).Adj b β') (c1 : (graph F).Adj c γ) (c2 : (graph F).Adj c γ')
    (r1 : (graph F).Adj r b) (r2 : (graph F).Adj r c)
    (n1 : u ≠ γ) (n2 : γ ≠ β') (n3 : β' ≠ u) (m1 : u ≠ v) (m2 : β ≠ β') (m3 : γ ≠ γ') (hr : x ≠ r) : (graph F).Adj x r := by
  refine ⟨hr, ?_⟩
  replace h1 := h1.2; replace h2 := h2.2; replace h3 := orthogonal_comm.1 h3.2; replace h4 := h4.2
  replace h5 := orthogonal_comm.1 h5.2; replace h6 := h6.2
  replace h1 := orthogonal_comm.1 h1
  replace x1 := x1.2; replace x2 := x2.2; replace b1 := b1.2; replace b2 := b2.2; replace c1 := c1.2; replace c2 := c2.2
  replace r1 := orthogonal_comm.1 r1.2; replace r2 := orthogonal_comm.1 r2.2
  replace m2 := m2.symm
  clear hr
  induction u with | h u hu => ?_
  induction v with | h v hv => ?_
  induction β with | h β hβ => ?_
  induction β' with | h β' hβ' => ?_
  induction γ with | h γ hγ => ?_
  induction γ' with | h γ' hγ' => ?_
  induction x with | h x hx => ?_
  induction b with | h b hb => ?_
  induction c with | h c hc => ?_
  induction r with | h r hr => ?_
  rw [ne_eq, mk_eq_mk_iff_crossProduct_eq_zero] at n1 n2 n3 m1 m2 m3
  rw [orthogonal_mk] at h1 h2 h3 h4 h5 h6 x1 x2 b1 b2 c1 c2 r1 r2 ⊢
  exact vectors hv hβ hγ' hx hb hc n1 n2 n3 m1 m2 m3 h1 h2 h3 h4 h5 h6 x1 x2 b1 b2 c1 c2 r1 r2

/-- The Petersen graph minus the edge `0 9`: the cycle `1 2 3 4 5 6`, the points `0 ~ 1 4`, `7 ~ 2 5`, `8 ~ 3 6`, and `9 ~ 7 8`. -/
def minusEdge : SimpleGraph (Fin 10) := SimpleGraph.fromRel fun i j =>
  (i, j) ∈ ([(1, 2), (2, 3), (3, 4), (4, 5), (5, 6), (6, 1), (0, 1), (0, 4), (7, 2), (7, 5), (8, 3), (8, 6), (9, 7), (9, 8)] : List (Fin 10 × Fin 10))

instance : DecidableRel minusEdge.Adj := fun a b => by unfold minusEdge; infer_instance

/-- No polarity graph over a field has an induced Petersen graph minus an edge. -/
theorem no_induced_minusEdge : IsEmpty (minusEdge ↪g graph F) := by
  refine ⟨fun f => ?_⟩
  have a : ∀ i j, minusEdge.Adj i j → (graph F).Adj (f i) (f j) := fun i j h => f.map_adj_iff.2 h
  have n : ∀ i j, i ≠ j → f i ≠ f j := fun i j h e => h (f.injective e)
  have n1 := n 1 3 (by decide)
  have n2 := n 3 5 (by decide)
  have n3 := n 5 1 (by decide)
  have m1 := n 1 4 (by decide)
  have m2 := n 2 5 (by decide)
  have m3 := n 3 6 (by decide)
  have hr := n 0 9 (by decide)
  have e1 := a 1 2 (by decide)
  have e2 := a 2 3 (by decide)
  have e3 := a 3 4 (by decide)
  have e4 := a 4 5 (by decide)
  have e5 := a 5 6 (by decide)
  have e6 := a 6 1 (by decide)
  have x1 := a 0 1 (by decide)
  have x2 := a 0 4 (by decide)
  have b1 := a 7 2 (by decide)
  have b2 := a 7 5 (by decide)
  have c1 := a 8 3 (by decide)
  have c2 := a 8 6 (by decide)
  have r1 := a 9 7 (by decide)
  have r2 := a 9 8 (by decide)
  have h : ¬ (graph F).Adj (f 0) (f 9) := fun h => absurd (f.map_adj_iff.1 h) (by decide)
  clear a n
  generalize f 0 = p0 at *
  generalize f 1 = p1 at *
  generalize f 2 = p2 at *
  generalize f 3 = p3 at *
  generalize f 4 = p4 at *
  generalize f 5 = p5 at *
  generalize f 6 = p6 at *
  generalize f 7 = p7 at *
  generalize f 8 = p8 at *
  generalize f 9 = p9 at *
  exact h (closes e1 e2 e3 e4 e5 e6 x1 x2 b1 b2 c1 c2 r1 r2 n1 n2 n3 m1 m2 m3 hr)
end PetersenParity.Polarity

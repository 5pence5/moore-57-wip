import MetricDimension.Half
import Mathlib.LinearAlgebra.Projectivization.Cardinality

/-! The random half for the plane over a finite field, with the vertices `A` on a conic. -/

open Finset Configuration Projectivization
open scoped LinearAlgebra.Projectivization Matrix

namespace MetricDimension

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]

lemma conic_ne (t : F) : (![1, t, t ^ 2] : Fin 3 → F) ≠ 0 := fun e => by
  have := congrFun e 0; simp at this

/-- The point `(1, t, t²)` of the plane. -/
def conic (t : F) : ℙ F (Fin 3 → F) := .mk F ![1, t, t ^ 2] (conic_ne t)

lemma conic_inj : Function.Injective (conic : F → ℙ F (Fin 3 → F)) := fun s t e => by
  rw [conic, conic, Projectivization.mk_eq_mk_iff'] at e
  obtain ⟨a, ha⟩ := e
  have h0 := congrFun ha 0
  have h1 := congrFun ha 1
  simp at h0 h1
  rw [← h1, h0, one_mul]

/-- At most two points of the conic are on a line. -/
lemma conic_line [DecidableEq (ℙ F (Fin 3 → F))] [∀ u v : ℙ F (Fin 3 → F), Decidable (u ∈ v)]
    (T : Finset F) (u : ℙ F (Fin 3 → F)) : ((T.image conic).filter fun p => u ∈ p).card ≤ 2 := by
  induction u using Projectivization.ind with
  | h v hv =>
    let p : Polynomial F := .C (v 2) * .X ^ 2 + .C (v 1) * .X + .C (v 0)
    have p0 : p ≠ 0 := fun e => hv (by
      have c := fun i => congrArg (fun P : Polynomial F => P.coeff i) e
      have c0 := c 0; have c1 := c 1; have c2 := c 2
      simp [p, Polynomial.coeff_X, Polynomial.coeff_C] at c0 c1 c2
      ext i; fin_cases i <;> simp [c0, c1, c2])
    have : (T.image conic).filter (fun q => Projectivization.mk F v hv ∈ q) ⊆ p.roots.toFinset.image conic := by
      intro q hq
      obtain ⟨h1, h2⟩ := mem_filter.mp hq
      obtain ⟨t, _, rfl⟩ := mem_image.mp h1
      refine mem_image.mpr ⟨t, ?_, rfl⟩
      change Projectivization.orthogonal (Projectivization.mk F v hv) (conic t) at h2
      rw [conic, Projectivization.orthogonal_mk] at h2
      rw [Multiset.mem_toFinset, Polynomial.mem_roots p0, Polynomial.IsRoot.def]
      simp [dotProduct, Fin.sum_univ_three] at h2
      simp [p]
      linear_combination h2
    calc _ ≤ _ := card_le_card this
      _ ≤ _ := card_image_le
      _ ≤ _ := Multiset.toFinset_card_le _
      _ ≤ _ := p.card_roots'
      _ ≤ 2 := by simp only [p]; compute_degree

/-- **Theorem.** Let `F` be a field with `q ≥ 97` elements and `m ≤ q` a number with
`4 (q + 1) ^ 8 ≤ 2 ^ (m - 7)`. There is a graph without 4-cycles, with all degrees at least `q / 4` and
diameter at most three, that has a resolving set of `m` vertices. -/
theorem half_plane {m : ℕ} (hq : 97 ≤ Fintype.card F) (mq : m ≤ Fintype.card F)
    (hm : 4 * (Fintype.card F + 1) ^ 8 ≤ 2 ^ (m - 7)) :
    ∃ (W : Finset (ℙ F (Fin 3 → F))) (H : SimpleGraph {v // v ∈ W}) (_ : DecidableRel H.Adj),
      (∀ x y z w, x ≠ y → H.Adj x z → H.Adj y z → H.Adj x w → H.Adj y w → z = w) ∧
      (∀ x, Fintype.card F ≤ 4 * H.degree x) ∧
      (∀ x y, H.Reachable x y ∧ H.dist x y ≤ 3) ∧
      ∃ S : Finset {v // v ∈ W}, S.card = m ∧ Resolves H S := by
  classical
  have : Fintype (ℙ F (Fin 3 → F)) := Fintype.ofFinite _
  have pol : IsPolarity (Equiv.refl (ℙ F (Fin 3 → F))) := fun x y => by
    change Projectivization.orthogonal _ _ ↔ Projectivization.orthogonal _ _
    exact Projectivization.orthogonal_comm
  have h := pol.polar
  have ho : ProjectivePlane.order (ℙ F (Fin 3 → F)) (ℙ F (Fin 3 → F)) = Fintype.card F := by
    have e1 := ProjectivePlane.card_points (ℙ F (Fin 3 → F)) (ℙ F (Fin 3 → F))
    have e2 := Projectivization.card_of_finrank F (Fin 3 → F) (n := 3) (by simp)
    rw [Nat.card_eq_fintype_card, e1, Nat.card_eq_fintype_card] at e2
    simp only [Finset.sum_range_succ, Finset.sum_range_zero] at e2
    nlinarith
  rw [ho] at h
  obtain ⟨T, -, cT⟩ := Finset.exists_subset_card_eq (s := (univ : Finset F)) (n := m) (by simpa using mq)
  have cA : (T.image conic).card = m := by rw [card_image_of_injective _ conic_inj, cT]
  obtain ⟨W, AW, h1, h2, h3, h4⟩ := h.exists_half hq (A := T.image conic) (fun u => conic_line T u)
    (by rw [cA]; exact hm)
  refine ⟨W, _, Classical.decRel _, h1, fun x => ?_, h3, _, ?_, h4⟩
  · refine (h2 x).trans_eq ?_
    rw [← SimpleGraph.card_neighborFinset_eq_degree]
    refine congrArg (4 * Finset.card ·) ?_
    ext y; rw [SimpleGraph.mem_neighborFinset, mem_filter]; simp
  · rw [← cA, ← Finset.card_map (Function.Embedding.subtype (· ∈ W))]
    congr 1; ext v
    simp only [mem_map, mem_filter, mem_univ, true_and, Function.Embedding.subtype_apply]
    exact ⟨fun ⟨a, ha, e⟩ => e ▸ ha, fun hv => ⟨⟨v, AW hv⟩, hv, rfl⟩⟩

end MetricDimension

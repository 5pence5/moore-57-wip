import DiameterTwo.Copies
import DiameterTwo.Choice
/-! Brown's graph over a finite field, and the parabolas `y = x² + c`. -/
open Finset Projectivization Configuration
open scoped LinearAlgebra.Projectivization
open scoped Classical
namespace Copies
set_option linter.unusedSectionVars false
variable (K : Type*) [Field K] [Fintype K] [DecidableEq K]

abbrev Pt := ℙ K (Fin 3 → K)
noncomputable instance : Fintype (Pt K) := Fintype.ofFinite _
noncomputable instance : DecidableEq (Pt K) := Classical.decEq _

/-- Brown's graph: distinct points of the projective plane, linked when orthogonal. -/
def brown : SimpleGraph (Pt K) where
  Adj u v := u ≠ v ∧ orthogonal u v
  symm := ⟨fun _ _ h => ⟨h.1.symm, orthogonal_comm.1 h.2⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩
noncomputable instance : DecidableRel (brown K).Adj := Classical.decRel _

theorem diamTwo_brown : DiamTwo (brown K) := by
  intro u v h
  have hu : orthogonal u (cross u v) := orthogonal_cross_left h
  have hv : orthogonal (cross u v) v := cross_orthogonal_right h
  by_cases a : u = cross u v
  · left; refine ⟨h, ?_⟩; rw [← a] at hv; exact hv
  by_cases b : cross u v = v
  · left; refine ⟨h, ?_⟩; rw [b] at hu; exact hu
  exact Or.inr ⟨cross u v, ⟨a, hu⟩, ⟨b, hv⟩⟩

theorem card_pt : Fintype.card (Pt K) = Fintype.card K ^ 2 + Fintype.card K + 1 := by
  have h := Projectivization.card_of_finrank (k := K) (V := Fin 3 → K) (n := 3) (by simp)
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card] at h
  rw [h]; simp [sum_range_succ]; ring

theorem order_pt : ProjectivePlane.order (Pt K) (Pt K) = Fintype.card K := by
  have h := ProjectivePlane.card_points (Pt K) (Pt K)
  rw [card_pt] at h
  nlinarith

theorem card_line (v : Pt K) : (univ.filter fun u => orthogonal v u).card = Fintype.card K + 1 := by
  have h := ProjectivePlane.pointCount_eq (P := Pt K) (L := Pt K) v
  rw [order_pt, Configuration.pointCount, Nat.card_eq_fintype_card, Fintype.card_subtype] at h
  rw [← h]
  congr 1; ext u
  simp only [mem_filter, mem_univ, true_and]
  exact orthogonal_comm.trans Iff.rfl

theorem degree_brown (v : Pt K) : (brown K).degree v ≤ Fintype.card K + 1 := by
  rw [← card_line K v, ← SimpleGraph.card_neighborFinset_eq_degree]
  apply card_le_card
  intro u hu
  rw [SimpleGraph.mem_neighborFinset] at hu
  simpa using hu.2

theorem brown_no_isolated (v : Pt K) : ∃ z, (brown K).Adj v z := by
  have h := card_line K v
  have : 1 < (univ.filter fun u => orthogonal v u).card := by
    rw [h]; have := Fintype.card_pos (α := K); omega
  obtain ⟨z, hz, hne⟩ := exists_mem_ne this v
  exact ⟨z, hne.symm, (mem_filter.1 hz).2⟩

/-- The point `(x : x² + c : 1)`. -/
def par (c x : K) : Pt K := mk K ![x, x ^ 2 + c, 1] (fun h => by simpa using congrFun h 2)

theorem par_inj (c : K) : Function.Injective (par K c) := by
  intro x y h
  rw [par, par, mk_eq_mk_iff'] at h
  obtain ⟨a, ha⟩ := h
  have h2 := congrFun ha 2
  have h0 := congrFun ha 0
  simp at h2 h0
  rw [h2, one_mul] at h0
  exact h0.symm

/-- Number of points of the parabola `c` on the line of `l`. -/
noncomputable def meet (l : Pt K) (c : K) : ℕ := (univ.filter fun x => orthogonal l (par K c x)).card

theorem orth_par (a : Fin 3 → K) (ha : a ≠ 0) (c x : K) :
    orthogonal (mk K a ha) (par K c x) ↔ a 0 * x + a 1 * (x ^ 2 + c) + a 2 = 0 := by
  rw [par, orthogonal_mk]
  simp [dotProduct, Fin.sum_univ_three]

theorem meet_le_two (l : Pt K) (c : K) : meet K l c ≤ 2 := by
  induction l using Projectivization.ind with | h a ha =>
  unfold meet
  simp only [orth_par]
  by_contra h
  push Not at h
  obtain ⟨x, y, z, hx, hy, hz, hxy, hxz, hyz⟩ := two_lt_card_iff.1 h
  simp only [mem_filter, mem_univ, true_and] at hx hy hz
  have e1 : a 0 + a 1 * (x + y) = 0 := by
    have : (x - y) * (a 0 + a 1 * (x + y)) = 0 := by linear_combination hx - hy
    exact (mul_eq_zero.1 this).resolve_left (sub_ne_zero.2 hxy)
  have e2 : a 0 + a 1 * (x + z) = 0 := by
    have : (x - z) * (a 0 + a 1 * (x + z)) = 0 := by linear_combination hx - hz
    exact (mul_eq_zero.1 this).resolve_left (sub_ne_zero.2 hxz)
  have a1 : a 1 = 0 := by
    have : (y - z) * a 1 = 0 := by linear_combination e1 - e2
    exact (mul_eq_zero.1 this).resolve_left (sub_ne_zero.2 hyz)
  have a0 : a 0 = 0 := by simpa [a1] using e1
  have a2 : a 2 = 0 := by simpa [a1, a0] using hx
  apply ha; ext i; fin_cases i <;> simp [a0, a1, a2]

theorem sum_meet_le (l : Pt K) : ∑ c, meet K l c ≤ Fintype.card K := by
  induction l using Projectivization.ind with | h a ha =>
  unfold meet
  simp only [orth_par]
  by_cases a1 : a 1 = 0
  · have : ∀ c ∈ (univ : Finset K),
        (univ.filter fun x => a 0 * x + a 1 * (x ^ 2 + c) + a 2 = 0).card ≤ 1 := by
      intro c _
      rw [card_le_one]
      intro x hx y hy
      simp only [mem_filter, mem_univ, true_and, a1] at hx hy
      by_contra hxy
      have a0 : a 0 = 0 := by
        have : (x - y) * a 0 = 0 := by linear_combination hx - hy
        exact (mul_eq_zero.1 this).resolve_left (sub_ne_zero.2 hxy)
      have a2 : a 2 = 0 := by simpa [a0] using hx
      apply ha; ext i; fin_cases i <;> simp [a0, a1, a2]
    calc _ ≤ ∑ _c : K, 1 := sum_le_sum this
      _ = _ := by simp
  · simp_rw [card_filter]
    rw [sum_comm]
    simp_rw [← card_filter]
    have : ∀ x ∈ (univ : Finset K),
        (univ.filter fun c => a 0 * x + a 1 * (x ^ 2 + c) + a 2 = 0).card ≤ 1 := by
      intro x _
      rw [card_le_one]
      intro c hc e he
      simp only [mem_filter, mem_univ, true_and] at hc he
      have : a 1 * (c - e) = 0 := by linear_combination hc - he
      exact sub_eq_zero.1 ((mul_eq_zero.1 this).resolve_left a1)
    calc _ ≤ ∑ _c : K, 1 := sum_le_sum this
      _ = _ := by simp
end Copies

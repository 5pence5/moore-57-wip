import Plane
import Rigid

/-!
# The plane over a field
-/

open Finset Classical Configuration Configuration.ofField Projectivization Matrix
open scoped LinearAlgebra.Projectivization

set_option linter.unusedSectionVars false

namespace DesarguesGap

noncomputable section

universe u

/-- a projective plane as a relation -/
lemma pl_of (P L : Type*) [Membership P L] [ProjectivePlane P L] [Fintype P] [Fintype L] :
    Pl (fun (x : P) (m : L) => x ∈ m) (ProjectivePlane.order P L) where
  jn := fun x y h => ⟨jn L x y, jl h, jr h⟩
  mt := fun l m h => ⟨mt P l m, ml h, mr h⟩
  uq := fun h1 h2 h3 h4 => Nondegenerate.eq_or_eq h1 h2 h3 h4
  on := fun m => by convert card_on (P := P) m
  th := fun x => by
    rw [← ProjectivePlane.lineCount_eq (L := L) x, lineCount, Nat.card_eq_fintype_card, Fintype.card_subtype]
  cP := ProjectivePlane.card_points P L
  cL := ProjectivePlane.card_lines P L
  two := ProjectivePlane.one_lt_order P L

variable (K : Type u) [Field K] [Fintype K]

/-- points (and lines) of the plane over `K` -/
abbrev PK : Type u := ℙ K (Fin 3 → K)

instance : Fintype (PK K) := Fintype.ofFinite _

/-- incidence -/
def IK (q m : PK K) : Prop := q ∈ m

lemma pl_K : Pl (IK K) (Fintype.card K) := by
  have h := pl_of (PK K) (PK K)
  have h1 := h.cP
  have h2 : Nat.card (PK K) = ∑ i ∈ range 3, Nat.card K ^ i :=
    Projectivization.card_of_finrank K (Fin 3 → K) (by simp)
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, h1] at h2
  simp only [sum_range_succ, range_zero, sum_empty, pow_zero, pow_one, zero_add] at h2
  have : ProjectivePlane.order (PK K) (PK K) = Fintype.card K := by
    set a := ProjectivePlane.order (PK K) (PK K)
    set b := Fintype.card K
    rcases lt_trichotomy a b with h | h | h
    · nlinarith
    · exact h
    · nlinarith
  rw [← this]; exact h

lemma coord_K : Coord (IK K) (fun q => q.rep) (fun m => m.rep) where
  mem := fun x m => by
    have h1 : orthogonal x m ↔ x.rep ⬝ᵥ m.rep = 0 := by
      conv_lhs => rw [← mk_rep x, ← mk_rep m]
      exact orthogonal_mk _ _
    rw [dotProduct_comm]; exact h1
  inj := fun x y k h => by
    have hk : k ≠ 0 := by
      rintro rfl; exact x.rep_ne_zero (by rw [h, zero_smul])
    rw [← mk_rep x, ← mk_rep y]
    exact (mk_eq_mk_iff' K _ _ x.rep_ne_zero y.rep_ne_zero).2 ⟨k, h.symm⟩
  surj := fun v hv => by
    obtain ⟨a, ha⟩ := (mk_eq_mk_iff' K _ _ (mk K v hv).rep_ne_zero hv).1 (mk_rep _)
    exact ⟨mk K v hv, a, by rintro rfl; rw [zero_smul] at ha; exact (mk K v hv).rep_ne_zero ha.symm, ha.symm⟩
  span := fun x w y m hx hw hy hne => by
    have mem : ∀ x m : PK K, IK K x m → m.rep ⬝ᵥ x.rep = 0 := fun x m h => by
      have h1 : orthogonal x m ↔ x.rep ⬝ᵥ m.rep = 0 := by
        conv_lhs => rw [← mk_rep x, ← mk_rep m]
        exact orthogonal_mk _ _
      rw [dotProduct_comm]; exact h1.1 h
    let f : (Fin 3 → K) →ₗ[K] K :=
      { toFun := fun z => m.rep ⬝ᵥ z
        map_add' := fun a b => dotProduct_add _ _ _
        map_smul' := fun a b => dotProduct_smul _ _ _ }
    have hf : ∀ z, f z = m.rep ⬝ᵥ z := fun _ => rfl
    have li : LinearIndependent K ![x.rep, w.rep] := by
      rw [LinearIndependent.pair_iff' x.rep_ne_zero]
      intro a ha
      refine hne ?_
      rw [← mk_rep x, ← mk_rep w]
      exact ((mk_eq_mk_iff' K _ _ w.rep_ne_zero x.rep_ne_zero).2 ⟨a, ha⟩).symm
    have h1 : Module.finrank K (Submodule.span K (Set.range ![x.rep, w.rep])) = 2 := by
      rw [finrank_span_eq_card li]; simp
    have h2 : Submodule.span K (Set.range ![x.rep, w.rep]) ≤ LinearMap.ker f := by
      rw [Submodule.span_le]
      rintro _ ⟨i, rfl⟩
      fin_cases i
      · exact mem x m hx
      · exact mem w m hw
    have h3 : Module.finrank K (LinearMap.ker f) ≤ 2 := by
      have h4 := LinearMap.finrank_range_add_finrank_ker f
      have h5 : 0 < Module.finrank K (LinearMap.range f) := by
        rw [Module.finrank_pos_iff_exists_ne_zero]
        obtain ⟨i, hi⟩ := Function.ne_iff.1 m.rep_ne_zero
        refine ⟨⟨f (Pi.single i 1), ⟨_, rfl⟩⟩, fun h => hi ?_⟩
        have := congrArg Subtype.val h
        simpa [hf] using this
      have h6 : Module.finrank K (Fin 3 → K) = 3 := by simp
      omega
    have h4 := Submodule.eq_of_le_of_finrank_le h2 (by rw [h1]; exact h3)
    have h5 : y.rep ∈ Submodule.span K (Set.range ![x.rep, w.rep]) := by
      rw [h4]; exact mem y m hy
    have h6 : Set.range ![x.rep, w.rep] = {x.rep, w.rep} := by
      ext z; simp [or_comm]
    rw [h6, Submodule.mem_span_pair] at h5
    obtain ⟨a, b, e⟩ := h5
    exact ⟨a, b, e.symm⟩

variable {K} {Q : Type u} [AddCommGroup Q] [Fintype Q] [Module K Q]

/-- a two-dimensional space sits in the plane, and its lines are lines -/
lemma exists_em (h : Fintype.card Q = Fintype.card K * Fintype.card K) :
    ∃ em : Q → PK K, Function.Injective em ∧
      ∀ v : Q, v ≠ 0 → ∀ q, ∃ m, ∀ k : K, IK K (em (q + k • v)) m := by
  have hf : Module.finrank K Q = 2 := by
    have h1 := Module.card_eq_pow_finrank (K := K) (V := Q)
    rw [h, ← sq] at h1
    exact (Nat.pow_right_injective (Fintype.one_lt_card (α := K)) h1).symm
  let θ : Q ≃ₗ[K] (Fin 2 → K) := LinearEquiv.ofFinrankEq _ _ (by rw [hf]; simp)
  have nz : ∀ q, ![1, θ q 0, θ q 1] ≠ 0 := fun q e => one_ne_zero (congrFun e 0)
  refine ⟨fun q => mk K ![1, θ q 0, θ q 1] (nz q), ?_, ?_⟩
  · intro q q' e
    obtain ⟨a, ha⟩ := (mk_eq_mk_iff' K _ _ (nz q) (nz q')).1 e
    have h0 := congrFun ha 0
    have h1 := congrFun ha 1
    have h2 := congrFun ha 2
    simp at h0 h1 h2
    subst h0
    refine θ.injective (funext fun i => ?_)
    fin_cases i
    · simpa using h1.symm
    · simpa using h2.symm
  · intro v hv q
    have hm : ![θ q 0 * θ v 1 - θ q 1 * θ v 0, - θ v 1, θ v 0] ≠ 0 := by
      intro e
      have h1 := congrFun e 1
      have h2 := congrFun e 2
      simp at h1 h2
      refine hv (θ.injective (funext fun i => ?_))
      fin_cases i
      · simpa using h2
      · simpa using h1
    refine ⟨mk K _ hm, fun k => ?_⟩
    refine (orthogonal_mk (nz _) hm).2 ?_
    simp [dotProduct, Fin.sum_univ_three]
    ring

end

end DesarguesGap

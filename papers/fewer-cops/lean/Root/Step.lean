import Mathlib

/-!
# One small step of a random matching

`E` is the set of edges of a hypergraph on `V`. A state is a set of pairwise disjoint edges, and a
distribution on states is a positive linear functional. We follow, for every set `A` of vertices,
the probability `free A` that no edge of the matching meets `A`.
-/

open Finset

set_option linter.unusedSectionVars false

namespace Nib

variable {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]

/-- Pairwise disjoint sets of edges. -/
abbrev St (vs : E → Finset V) := {M : Finset E // ∀ e ∈ M, ∀ f ∈ M, e ≠ f → Disjoint (vs e) (vs f)}

variable {vs : E → Finset V}

/-- No edge of the matching meets `A`. -/
def Fr (M : St vs) (A : Finset V) : Prop := ∀ e ∈ M.1, Disjoint (vs e) A

instance (M : St vs) (A : Finset V) : Decidable (Fr M A) := by unfold Fr; infer_instance

/-- Add `e` if it is free. -/
def ins (e : E) (M : St vs) : St vs :=
  if h : Fr M (vs e) then ⟨insert e M.1, by
    intro a ha b hb hab
    rw [mem_insert] at ha hb
    rcases ha with rfl | ha <;> rcases hb with rfl | hb
    · exact absurd rfl hab
    · exact (h b hb).symm
    · exact h a ha
    · exact M.2 a ha b hb hab⟩ else M

/-- A distribution on states. -/
structure Dist (vs : E → Finset V) where
  L : (St vs → ℝ) →ₗ[ℝ] ℝ
  mono : ∀ f g, (∀ M, f M ≤ g M) → L f ≤ L g
  one : L (fun _ => 1) = 1

/-- The indicator that `A` is free. -/
def fr (A : Finset V) (M : St vs) : ℝ := if Fr M A then 1 else 0

def Dist.a (D : Dist vs) (A : Finset V) : ℝ := D.L (fr A)

/-- The probability that `e` is in the matching. -/
def Dist.b (D : Dist vs) (e : E) : ℝ := D.L (fun M => if e ∈ M.1 then 1 else 0)

def start : Dist vs where
  L := LinearMap.proj ⟨∅, by simp⟩
  mono f g h := h _
  one := rfl

lemma start_a (A : Finset V) : (start : Dist vs).a A = 1 := by
  simp [Dist.a, start, fr, Fr]

lemma start_b (e : E) : (start : Dist vs).b e = 0 := by
  simp [Dist.b, start]

/-- One step: with probability `p e` try to add `e`; only one edge is tried. -/
def Dist.next (D : Dist vs) (p : E → ℝ) (hp : ∀ e, 0 ≤ p e) (hs : ∑ e, p e ≤ 1) : Dist vs where
  L := 
    { toFun := fun f => D.L (fun M => f M + ∑ e, p e * (f (ins e M) - f M))
      map_add' := fun f g => by
        rw [← map_add]; congr 1; funext M
        simp only [Pi.add_apply]
        rw [add_add_add_comm, ← sum_add_distrib]
        congr 1
        exact sum_congr rfl fun e _ => by ring
      map_smul' := fun c f => by
        rw [RingHom.id_apply, ← map_smul]; congr 1; funext M
        simp only [Pi.smul_apply, smul_eq_mul, mul_add, mul_sum]
        congr 1
        exact sum_congr rfl fun e _ => by ring }
  mono f g h := by
    apply D.mono
    intro M
    have key : ∀ f : St vs → ℝ, f M + ∑ e, p e * (f (ins e M) - f M)
        = (1 - ∑ e, p e) * f M + ∑ e, p e * f (ins e M) := by
      intro f
      simp only [mul_sub, sum_sub_distrib, ← sum_mul]; ring
    rw [key, key]
    refine add_le_add (mul_le_mul_of_nonneg_left (h M) (by linarith)) ?_
    exact sum_le_sum fun e _ => mul_le_mul_of_nonneg_left (h _) (hp e)
  one := by
    show D.L (fun _ => 1 + ∑ e, p e * ((1 : ℝ) - 1)) = 1
    simpa using D.one

lemma fr_ins (e : E) (M : St vs) (A : Finset V) :
    fr A (ins e M) - fr A M = - (if Disjoint (vs e) A then 0 else fr (A ∪ vs e) M) := by
  have hU : Fr M (A ∪ vs e) ↔ Fr M A ∧ Fr M (vs e) := by
    simp only [Fr, disjoint_union_right]
    exact ⟨fun h => ⟨fun e he => (h e he).1, fun e he => (h e he).2⟩,
      fun h e he => ⟨h.1 e he, h.2 e he⟩⟩
  unfold fr ins
  by_cases h1 : Fr M (vs e)
  · have h2 : Fr (⟨insert e M.1, (by
        intro a ha b hb hab
        rw [mem_insert] at ha hb
        rcases ha with rfl | ha <;> rcases hb with rfl | hb
        · exact absurd rfl hab
        · exact (h1 b hb).symm
        · exact h1 a ha
        · exact M.2 a ha b hb hab)⟩ : St vs) A ↔ Disjoint (vs e) A ∧ Fr M A := by
      simp [Fr]
    rw [dite_eq_left h1]
    simp only [h2, hU, h1, and_true]
    by_cases h3 : Disjoint (vs e) A <;> by_cases h4 : Fr M A <;> simp [h3, h4]
  · rw [dite_eq_right h1]
    simp [hU, h1]

lemma next_a (D : Dist vs) (p : E → ℝ) (hp : ∀ e, 0 ≤ p e) (hs : ∑ e, p e ≤ 1) (A : Finset V) :
    (D.next p hp hs).a A = D.a A - ∑ e with ¬ Disjoint (vs e) A, p e * D.a (A ∪ vs e) := by
  show D.L (fun M => fr A M + ∑ e, p e * (fr A (ins e M) - fr A M)) = _
  have : (fun M : St vs => fr A M + ∑ e, p e * (fr A (ins e M) - fr A M))
      = fr A - ∑ e with ¬ Disjoint (vs e) A, p e • fr (A ∪ vs e) := by
    funext M
    simp only [Pi.sub_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, fr_ins, sum_filter]
    rw [sub_eq_add_neg, ← sum_neg_distrib]
    congr 1
    refine sum_congr rfl fun e _ => ?_
    by_cases h : Disjoint (vs e) A <;> simp [h]
  rw [this, map_sub, map_sum]
  simp only [map_smul, smul_eq_mul, Dist.a]

lemma next_b (D : Dist vs) (p : E → ℝ) (hp : ∀ e, 0 ≤ p e) (hs : ∑ e, p e ≤ 1) (e : E) :
    (D.next p hp hs).b e ≤ D.b e + p e * D.a (vs e) := by
  show D.L (fun M => (if e ∈ M.1 then (1:ℝ) else 0) + ∑ f, p f *
    ((if e ∈ (ins f M).1 then (1:ℝ) else 0) - if e ∈ M.1 then 1 else 0)) ≤ _
  have h2 : D.b e + p e * D.a (vs e)
      = D.L (fun M => (if e ∈ M.1 then (1:ℝ) else 0) + p e * fr (vs e) M) := by
    unfold Dist.b Dist.a
    rw [← smul_eq_mul, ← map_smul, ← map_add]; rfl
  rw [h2]
  apply D.mono
  intro M
  gcongr
  rw [← sum_erase_add _ _ (mem_univ e)]
  have h0 : ∑ f ∈ univ.erase e, p f *
      ((if e ∈ (ins f M).1 then (1:ℝ) else 0) - if e ∈ M.1 then 1 else 0) = 0 := by
    refine sum_eq_zero fun f hf => ?_
    have hne : e ≠ f := (ne_of_mem_erase hf).symm
    unfold ins
    split_ifs with h1 h2 h3 h3 <;> simp_all
  rw [h0, zero_add]
  refine mul_le_mul_of_nonneg_left ?_ (hp e)
  unfold ins fr
  split_ifs <;> simp_all

lemma a_nonneg (D : Dist vs) (A : Finset V) : 0 ≤ D.a A := by
  have := D.mono 0 (fr A) (fun M => by unfold fr; split_ifs <;> simp)
  simpa [Dist.a] using this

lemma a_anti (D : Dist vs) {A B : Finset V} (h : A ⊆ B) : D.a B ≤ D.a A := by
  refine D.mono _ _ fun M => ?_
  have : Fr M B → Fr M A := fun hB e he => (hB e he).mono_right h
  unfold fr
  split_ifs <;> simp_all

lemma a_le_one (D : Dist vs) (A : Finset V) : D.a A ≤ 1 := by
  rw [← D.one]
  refine D.mono _ _ fun M => ?_
  unfold fr; split_ifs <;> simp

end Nib

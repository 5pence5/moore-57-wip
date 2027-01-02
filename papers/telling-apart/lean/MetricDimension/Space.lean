import MetricDimension.ProbeGeneral
import Mathlib.LinearAlgebra.Projectivization.Cardinality
import Mathlib.LinearAlgebra.Projectivization.Constructions

/-! The orthogonality graph on the points of a projective space over a finite field. -/

open Finset Projectivization
open scoped LinearAlgebra.Projectivization Matrix

namespace MetricDimension

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F] {n : ℕ}

/-- Different points are joined if they are orthogonal for the standard bilinear form. -/
def spaceGraph (F : Type*) [Field F] (n : ℕ) : SimpleGraph (ℙ F (Fin n → F)) where
  Adj x y := x ≠ y ∧ orthogonal x y
  symm := ⟨fun _ _ h => ⟨h.1.symm, orthogonal_comm.mp h.2⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

lemma orth_rep {x y : ℙ F (Fin n → F)} : orthogonal x y ↔ x.rep ⬝ᵥ y.rep = 0 := by
  conv_lhs => rw [← x.mk_rep, ← y.mk_rep]
  exact orthogonal_mk _ _

/-- The points orthogonal to `r` independent vectors. -/
lemma orth_card [Fintype (ℙ F (Fin n → F))] {r : ℕ} (A : Matrix (Fin r) (Fin n) F)
    (hA : LinearIndependent F A.row) (P : ℙ F (Fin n → F) → Prop) [DecidablePred P]
    (hP : ∀ x, P x ↔ ∀ i, A i ⬝ᵥ x.rep = 0) :
    (univ.filter P).card = ∑ i ∈ range (n - r), Fintype.card F ^ i := by
  classical
  let W := LinearMap.ker A.mulVecLin
  have fr : Module.finrank F W = n - r := by
    have e := LinearMap.finrank_range_add_finrank_ker A.mulVecLin
    have e2 : Module.finrank F (LinearMap.range A.mulVecLin) = r := by
      have := hA.rank_matrix; rw [Fintype.card_fin, ← Matrix.finrank_range_mulVecLin] at this; exact this
    have e3 : Module.finrank F (Fin n → F) = n := by simp
    rw [e2, e3] at e; change Module.finrank F (LinearMap.ker A.mulVecLin) = _; omega
  have c := Projectivization.card_of_finrank F W fr
  rw [Nat.card_eq_fintype_card (α := F)] at c
  have : Fintype (ℙ F W) := Fintype.ofFinite _
  rw [← c, Nat.card_eq_fintype_card, ← card_univ]
  have inj := Projectivization.map_injective W.subtype W.injective_subtype
  rw [← Finset.card_image_of_injective univ inj]
  congr 1; ext x
  simp only [mem_filter, mem_univ, true_and, mem_image, hP]
  have mW : ∀ v, v ∈ W ↔ ∀ i, A i ⬝ᵥ v = 0 := fun v => by
    simp only [W, LinearMap.mem_ker, Matrix.mulVecLin_apply]
    exact ⟨fun h i => congrFun h i, fun h => funext h⟩
  constructor
  · intro h
    have hx : x.rep ∈ W := (mW _).mpr h
    refine ⟨.mk F ⟨x.rep, hx⟩ fun e => x.rep_ne_zero (congrArg Subtype.val e), ?_⟩
    rw [Projectivization.map_mk]; exact x.mk_rep
  · rintro ⟨y, rfl⟩
    induction y using Projectivization.ind with
    | h v hv =>
      have hv' : v.val ≠ 0 := fun e => hv (Subtype.ext e)
      obtain ⟨a, ha⟩ := Projectivization.exists_smul_eq_mk_rep F v.val hv'
      have : (Projectivization.map W.subtype W.injective_subtype (.mk F v hv)).rep ∈ W := by
        rw [Projectivization.map_mk]
        change (Projectivization.mk F v.val hv').rep ∈ W
        rw [← ha]; exact W.smul_mem _ v.2
      exact (mW _).mp this

section
variable [Fintype (ℙ F (Fin n → F))] [DecidableEq (ℙ F (Fin n → F))] [DecidableRel (spaceGraph F n).Adj]

lemma orth_one (x : ℙ F (Fin n → F)) [DecidablePred (orthogonal x)] :
    (univ.filter (orthogonal x)).card = ∑ i ∈ range (n - 1), Fintype.card F ^ i :=
  orth_card (r := 1) (Matrix.of ![x.rep]) (by
    have : LinearIndependent F ![x.rep] := by
      rw [linearIndependent_unique_iff]; exact x.rep_ne_zero
    exact this) _ fun y => by rw [orth_rep, Fin.forall_fin_one]; rfl

lemma orth_two {x y : ℙ F (Fin n → F)} (xy : x ≠ y) [DecidablePred fun z => orthogonal x z ∧ orthogonal y z] :
    (univ.filter fun z => orthogonal x z ∧ orthogonal y z).card = ∑ i ∈ range (n - 2), Fintype.card F ^ i :=
  orth_card (r := 2) (Matrix.of ![x.rep, y.rep]) (by
    have := (independent_pair_iff_ne x y).mpr xy
    rw [independent_iff] at this
    convert this using 1
    ext i; fin_cases i <;> rfl) _ fun z => by rw [orth_rep, orth_rep, Fin.forall_fin_two]; rfl

lemma space_diamTwo (hn : 3 ≤ n) : DiamTwo (spaceGraph F n) := by
  classical
  intro x y xy na
  have nz : 0 < (univ.filter fun z => orthogonal x z ∧ orthogonal y z).card := by
    rw [orth_two xy]
    exact Finset.sum_pos (fun i _ => by have := Fintype.card_pos (α := F); positivity) ⟨0, by simp; omega⟩
  obtain ⟨z, hz⟩ := Finset.card_pos.mp nz
  obtain ⟨-, h1, h2⟩ := mem_filter.mp hz
  exact ⟨z, ⟨fun e => na ⟨xy, orthogonal_comm.mp (e ▸ h2)⟩, h1⟩, ⟨fun e => na ⟨xy, e ▸ h1⟩, h2⟩⟩

lemma space_degree (x : ℙ F (Fin n → F)) :
    ∑ i ∈ range (n - 1), Fintype.card F ^ i ≤ (spaceGraph F n).degree x + 1 ∧
    (spaceGraph F n).degree x ≤ ∑ i ∈ range (n - 1), Fintype.card F ^ i := by
  classical
  have e : (spaceGraph F n).neighborFinset x = (univ.filter (orthogonal x)).erase x := by
    ext y; rw [SimpleGraph.mem_neighborFinset]; simp [spaceGraph, ne_comm]
  rw [← orth_one x, ← SimpleGraph.card_neighborFinset_eq_degree, e]
  have := Finset.pred_card_le_card_erase (s := univ.filter (orthogonal x)) (a := x)
  have := Finset.card_erase_le (s := univ.filter (orthogonal x)) (a := x)
  omega

lemma space_common {x y : ℙ F (Fin n → F)} (xy : x ≠ y) :
    (univ.filter fun z => (spaceGraph F n).Adj z x ∧ (spaceGraph F n).Adj z y).card
      ≤ ∑ i ∈ range (n - 2), Fintype.card F ^ i := by
  classical
  rw [← orth_two xy]
  exact card_le_card fun z hz => by
    obtain ⟨-, h1, h2⟩ := mem_filter.mp hz
    exact mem_filter.mpr ⟨mem_univ _, orthogonal_comm.mp h1.2, orthogonal_comm.mp h2.2⟩

/-- **Moving target.** With `k` points on a hyperplane and `l` on a subspace of codimension two,
`m` probes in each round are not enough unless `(k-1)(w-1)(k-1-w) < l w m (k+1)`. -/
theorem space_probes (hn : 3 ≤ n) {m w : ℕ} (w2 : 2 ≤ w)
    (wk : w + 1 ≤ ∑ i ∈ range (n - 1), Fintype.card F ^ i) (hw : m ∈ probeNumbers (spaceGraph F n)) :
    ((∑ i ∈ range (n - 1), Fintype.card F ^ i) - 1) * (w - 1) *
      ((∑ i ∈ range (n - 1), Fintype.card F ^ i) - 1 - w)
      < (∑ i ∈ range (n - 2), Fintype.card F ^ i) * w * m * ((∑ i ∈ range (n - 1), Fintype.card F ^ i) + 1) := by
  have q1 : 1 ≤ Fintype.card F := Fintype.card_pos
  have : Nonempty (ℙ F (Fin n → F)) := by
    have : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
    have : Nontrivial (Fin n → F) := inferInstance
    infer_instance
  have split : ∑ i ∈ range (n - 1), Fintype.card F ^ i
      = ∑ i ∈ range (n - 2), Fintype.card F ^ i + Fintype.card F ^ (n - 2) := by
    rw [show n - 1 = n - 2 + 1 by omega, Finset.sum_range_succ]
  refine probes_diam_two (space_diamTwo hn) (fun x => by have := (space_degree x).1; omega)
    (fun x => (space_degree x).2) (fun u v uv => space_common uv) ?_ ?_ w2 (by omega) hw
  · exact Finset.sum_pos (fun i _ => Nat.pow_pos q1) ⟨0, mem_range.mpr (by omega)⟩
  · have := Nat.one_le_pow (n - 2) _ q1; omega

/-- **Fixed target.** The points with at most two nonzero coordinates determine every point. -/
theorem space_resolving (hn : 3 ≤ n) : ∃ S : Finset (ℙ F (Fin n → F)),
    S.card ≤ n + n * (n - 1) / 2 * (Fintype.card F - 1) ∧ Resolves (spaceGraph F n) S := by
  classical
  have n1 : ∀ i : Fin n, (Pi.single i 1 : Fin n → F) ≠ 0 := fun i e => by
    have := congrFun (show (Pi.single i 1 : Fin n → F) = 0 from e) i
    rw [Pi.single_eq_same] at this; exact one_ne_zero this
  have n2 : ∀ (j i : Fin n) (c : F), i < j → (Pi.single i 1 + Pi.single j c : Fin n → F) ≠ 0 :=
    fun j i c h e => by
      have := congrFun e i; simp [h.ne] at this
  let g : (Σ _ : Fin n, Fin n) × Fˣ → ℙ F (Fin n → F) := fun p =>
    if h : p.1.2 < p.1.1 then .mk F _ (n2 p.1.1 p.1.2 p.2 h) else .mk F _ (n1 p.1.1)
  let S := univ.image (fun i => Projectivization.mk F _ (n1 i)) ∪
    ((univ.sigma fun j : Fin n => Iio j) ×ˢ (univ : Finset Fˣ)).image g
  refine ⟨S, ?_, ?_⟩
  · refine (card_union_le _ _).trans (Nat.add_le_add (card_image_le.trans (by simp)) ?_)
    refine card_image_le.trans ?_
    rw [card_product, card_sigma, card_univ, Fintype.card_units]
    refine Nat.mul_le_mul_right _ (le_of_eq ?_)
    simp only [Fin.card_Iio]
    rw [Fin.sum_univ_eq_sum_range (fun i => i) n, Finset.sum_range_id]
  · intro x y hxy
    by_contra ne
    have dt := space_diamTwo (F := F) hn
    have zero : ∀ u v : ℙ F (Fin n → F), (spaceGraph F n).dist u v = 0 → u = v := fun u v e => by
      by_contra k
      by_cases a : (spaceGraph F n).Adj u v
      · rw [SimpleGraph.dist_eq_one_iff_adj.mpr a] at e; omega
      · rw [dist_eq_two dt k a] at e; omega
    have xS : ∀ s ∈ S, x ≠ s := fun s hs e => by
      have := hxy s hs; rw [← e, SimpleGraph.dist_self] at this; exact ne (zero _ _ this.symm).symm
    have yS : ∀ s ∈ S, y ≠ s := fun s hs e => by
      have := hxy s hs; rw [← e, SimpleGraph.dist_self] at this; exact ne (zero _ _ this)
    have iff : ∀ s ∈ S, orthogonal x s ↔ orthogonal y s := fun s hs => by
      have a : (spaceGraph F n).Adj x s ↔ (spaceGraph F n).Adj y s := by
        rw [← SimpleGraph.dist_eq_one_iff_adj, ← SimpleGraph.dist_eq_one_iff_adj, hxy s hs]
      exact ⟨fun k => (a.mp ⟨xS s hs, k⟩).2, fun k => (a.mpr ⟨yS s hs, k⟩).2⟩
    have mo : ∀ (u : ℙ F (Fin n → F)) (v : Fin n → F) (hv : v ≠ 0),
        orthogonal u (.mk F v hv) ↔ u.rep ⬝ᵥ v = 0 := fun u v hv => by
      conv_lhs => rw [← u.mk_rep]
      exact orthogonal_mk _ _
    have z1 : ∀ i, x.rep i = 0 ↔ y.rep i = 0 := fun i => by
      have := iff _ (mem_union_left _ (mem_image_of_mem _ (mem_univ i)))
      rwa [mo, mo, dotProduct_single_one, dotProduct_single_one] at this
    have z2 : ∀ i j, i < j → y.rep i * x.rep j = x.rep i * y.rep j := fun i j ij => by
      by_cases a : x.rep i = 0
      · rw [a, (z1 i).mp a]; ring
      by_cases b : x.rep j = 0
      · rw [b, (z1 j).mp b]; ring
      have cn : -(x.rep i / x.rep j) ≠ 0 := neg_ne_zero.mpr (div_ne_zero a b)
      have mem : g (⟨j, i⟩, Units.mk0 _ cn) ∈ S := mem_union_right _ (mem_image_of_mem _ (by simp [ij]))
      have := iff _ mem
      simp only [g, ij, dite_true] at this
      rw [mo, mo, dotProduct_add, dotProduct_add, dotProduct_single_one, dotProduct_single_one,
        dotProduct_single, dotProduct_single] at this
      have e := this.mp (by rw [Units.val_mk0]; field_simp; ring)
      rw [Units.val_mk0] at e
      field_simp at e
      linear_combination e
    have z3 : ∀ i j, y.rep i * x.rep j = x.rep i * y.rep j := fun i j => by
      rcases lt_trichotomy i j with k | k | k
      · exact z2 i j k
      · subst k; ring
      · have := z2 j i k; linear_combination -this
    obtain ⟨j, hj⟩ : ∃ j, x.rep j ≠ 0 := by
      by_contra k; push Not at k; exact x.rep_ne_zero (funext k)
    refine ne ?_
    rw [← x.mk_rep, ← y.mk_rep, Projectivization.mk_eq_mk_iff']
    refine ⟨x.rep j / y.rep j, funext fun i => ?_⟩
    have yj : y.rep j ≠ 0 := fun e => hj ((z1 j).mpr e)
    simp only [Pi.smul_apply, smul_eq_mul]
    field_simp
    linear_combination z3 i j

end

end MetricDimension

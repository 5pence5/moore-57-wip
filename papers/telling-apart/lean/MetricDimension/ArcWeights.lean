import MetricDimension.Types

/-! Weights on triples of integers with a given sum and given loads, and weights on triples of residues
modulo `p` that hit all classes outside three arcs. -/

open Finset

set_option linter.unusedSectionVars false

namespace MetricDimension

/-- There are weights of total `M` on triples with property `P`, with load `f d v` on value `v` in direction `d`. -/
def Sys (M : ℝ) (f : Fin 3 → ℤ → ℝ) (P : (Fin 3 → ℤ) → Prop) : Prop :=
  ∃ w : (Fin 3 → ℤ) →₀ ℝ, (∀ t, 0 ≤ w t) ∧ (∀ t ∈ w.support, P t) ∧
    (∀ d v, (w.mapDomain fun t => t d) v = f d v) ∧ (w.sum fun _ x => x) = M

namespace Sys
variable {M M' : ℝ} {f g : Fin 3 → ℤ → ℝ} {P Q : (Fin 3 → ℤ) → Prop}

lemma add (h : Sys M f P) (k : Sys M' g P) : Sys (M + M') (fun d v => f d v + g d v) P := by
  obtain ⟨w, w0, w1, w2, w3⟩ := h
  obtain ⟨u, u0, u1, u2, u3⟩ := k
  classical
  refine ⟨w + u, fun t => add_nonneg (w0 t) (u0 t), fun t ht => ?_, fun d v => ?_, ?_⟩
  · rcases mem_union.mp (Finsupp.support_add ht) with h | h
    · exact w1 t h
    · exact u1 t h
  · rw [Finsupp.mapDomain_add, Finsupp.add_apply, w2, u2]
  · rw [Finsupp.sum_add_index' (fun _ => rfl) fun _ _ _ => rfl, w3, u3]

lemma smul (h : Sys M f P) {c : ℝ} (hc : 0 ≤ c) : Sys (c * M) (fun d v => c * f d v) P := by
  obtain ⟨w, w0, w1, w2, w3⟩ := h
  refine ⟨c • w, fun t => mul_nonneg hc (w0 t), fun t ht => w1 t (Finsupp.support_smul ht), fun d v => ?_, ?_⟩
  · rw [Finsupp.mapDomain_smul, Finsupp.smul_apply, w2, smul_eq_mul]
  · rw [Finsupp.sum_smul_index fun _ => rfl, ← w3, Finsupp.mul_sum]

lemma congr (h : Sys M f P) (e : ∀ d v, f d v = g d v) (e' : M = M') : Sys M' g P := by
  have : f = g := by funext d v; exact e d v
  exact this ▸ e' ▸ h

lemma weaken (h : Sys M f P) (k : ∀ t, P t → Q t) : Sys M f Q := by
  obtain ⟨w, w0, w1, w2⟩ := h
  exact ⟨w, w0, fun t ht => k t (w1 t ht), w2⟩

/-- Change of triples, where direction `d` of the new triple is a function of direction `σ d` of the old one. -/
lemma image (h : Sys M f P) (F : (Fin 3 → ℤ) → Fin 3 → ℤ) (σ : Fin 3 → Fin 3) (e : Fin 3 → ℤ ≃ ℤ) (hF : ∀ t d, F t d = e d (t (σ d))) :
    Sys M (fun d v => f (σ d) ((e d).symm v)) fun t => ∃ t', P t' ∧ F t' = t := by
  obtain ⟨w, w0, w1, w2, w3⟩ := h
  classical
  refine ⟨w.mapDomain F, fun t => ?_, fun t ht => ?_, fun d v => ?_, ?_⟩
  · rw [Finsupp.mapDomain, Finsupp.sum_apply]
    exact sum_nonneg fun t' _ => by dsimp only; rw [Finsupp.single_apply]; split_ifs <;> [exact w0 _; exact le_rfl]
  · obtain ⟨t', h1, rfl⟩ := mem_image.mp (Finsupp.mapDomain_support ht)
    exact ⟨t', w1 t' h1, rfl⟩
  · rw [← Finsupp.mapDomain_comp]
    have : ((fun t : Fin 3 → ℤ => t d) ∘ F) = (e d) ∘ fun t => t (σ d) := by funext t; exact hF t d
    show _ = f (σ d) ((e d).symm v)
    rw [this, Finsupp.mapDomain_comp, ← w2]
    have q := Finsupp.mapDomain_apply_of_injective (e d).injective (w.mapDomain fun t => t (σ d)) ((e d).symm v)
    rwa [Equiv.apply_symm_apply] at q
  · rw [Finsupp.sum_mapDomain_index (fun _ => rfl) fun _ _ _ => rfl, w3]

/-- Turn the directions. -/
lemma turn (h : Sys M f P) (e : Fin 3) : Sys M (fun d v => f (d + e) v) fun t => P fun d => t (d - e) :=
  (h.image (fun t d => t (d + e)) (fun d => d + e) (fun _ => Equiv.refl ℤ) (fun _ _ => rfl)).weaken fun t ⟨t', h1, h2⟩ => by
      have : (fun d => t (d - e)) = t' := by funext d; rw [← h2]; simp
      rw [this]; exact h1

/-- Shift. -/
lemma shift (h : Sys M f P) (c : Fin 3 → ℤ) : Sys M (fun d v => f d (v - c d)) fun t => P fun d => t d - c d :=
  (h.image (fun t d => t d + c d) id (fun d => Equiv.addRight (c d)) (fun _ _ => rfl)).weaken fun t ⟨t', h1, h2⟩ => by
      have : (fun d => t d - c d) = t' := by funext d; rw [← h2]; simp
      rw [this]; exact h1

/-- Reflection. -/
lemma reflect (h : Sys M f P) (c : ℤ) : Sys M (fun d v => f d (c - v)) fun t => P fun d => c - t d :=
  ((h.image (fun t d => c - t d) id (fun _ => Equiv.subLeft c) (fun _ _ => rfl)).weaken fun t ⟨t', h1, h2⟩ => by
      have : (fun d => c - t d) = t' := by funext d; rw [← h2]; simp
      rw [this]; exact h1).congr (fun d v => by
    show f d ((Equiv.subLeft c).symm v) = _
    rw [Equiv.subLeft_symm_apply]; congr 1; ring) rfl

/-- One triple. -/
lemma one (t : Fin 3 → ℤ) : Sys 1 (fun d v => if v = t d then 1 else 0) fun t' => t' = t :=
  ⟨Finsupp.single t 1, fun t' => by rw [Finsupp.single_apply]; split_ifs <;> norm_num, fun t' ht => by
    have := Finsupp.support_single_subset ht
    rw [mem_singleton] at this; exact this, fun d v => by
      rw [Finsupp.mapDomain_single, Finsupp.single_apply], Finsupp.sum_single_index rfl⟩

/-- A family of triples, different in each direction. -/
lemma family (n : ℕ) (φ : ℤ → Fin 3 → ℤ) (inj : ∀ d i j, φ i d = φ j d → i = j)
    (c : Fin 3 → ℤ → Prop) [∀ d v, Decidable (c d v)] (hc : ∀ d v, c d v ↔ ∃ i : ℤ, 0 ≤ i ∧ i < n ∧ φ i d = v) :
    Sys n (fun d v => if c d v then 1 else 0) fun t => ∃ i : ℤ, 0 ≤ i ∧ i < n ∧ φ i = t := by
  classical
  refine ⟨∑ i ∈ range n, Finsupp.single (φ i) 1, fun t => ?_, fun t ht => ?_, fun d v => ?_, ?_⟩
  · rw [Finsupp.finsetSum_apply]
    exact sum_nonneg fun i _ => by rw [Finsupp.single_apply]; split_ifs <;> norm_num
  · obtain ⟨i, hi, h⟩ := mem_biUnion.mp (Finsupp.support_finsetSum ht)
    have := Finsupp.support_single_subset h
    rw [mem_singleton] at this
    have hi := mem_range.mp hi
    exact ⟨i, by omega, by omega, this.symm⟩
  · rw [Finsupp.mapDomain_finsetSum, Finsupp.finsetSum_apply]
    simp only [Finsupp.mapDomain_single, Finsupp.single_apply]
    split_ifs with h
    · obtain ⟨i, i0, i1, e⟩ := (hc d v).mp h
      obtain ⟨m, rfl⟩ := Int.eq_ofNat_of_zero_le i0
      rw [sum_eq_single_of_mem m (mem_range.mpr (by omega)) fun j _ jm => ite_eq_right fun e' => jm (by
        have := inj d _ _ (e'.symm.trans e.symm); omega)]
      exact ite_eq_left e.symm
    · exact sum_eq_zero fun i hi => ite_eq_right fun e => h ((hc d v).mpr ⟨i, by omega, by have := mem_range.mp hi; omega, e.symm⟩)
  · rw [← Finsupp.sum_finsetSum_index (fun _ => rfl) fun _ _ _ => rfl]
    simp [Finsupp.sum_single_index]

/-- **Odd piece**: loads one on `1, …, 2k+1` in each direction. The middle triple is not used. -/
lemma odd (k : ℕ) : Sys (2 * k + 1) (fun _ v => if 1 ≤ v ∧ v ≤ 2 * k + 1 then 1 else 0)
    fun t => t 0 + t 1 + t 2 = 3 * k + 3 ∧ (1 ≤ k → ¬ (t 0 = k + 1 ∧ t 1 = k + 1)) ∧ (t 1 - t 0 = k ∨ t 0 - t 1 = k + 1) := by
  have a := family (k + 1) (fun i => ![i + 1, i + 1 + k, 2 * k + 1 - 2 * i])
    (fun d i j h => by fin_cases d <;> simp at h <;> omega)
    (fun d v => if d = 0 then 1 ≤ v ∧ v ≤ k + 1 else if d = 1 then k + 1 ≤ v ∧ v ≤ 2 * k + 1 else 1 ≤ v ∧ v ≤ 2 * k + 1 ∧ v % 2 = 1)
    (fun d v => by
      fin_cases d <;> simp
      · exact ⟨fun h => ⟨v - 1, by omega, by omega, by omega⟩, fun ⟨i, h1, h2, h3⟩ => by omega⟩
      · exact ⟨fun h => ⟨v - 1 - k, by omega, by omega, by omega⟩, fun ⟨i, h1, h2, h3⟩ => by omega⟩
      · exact ⟨fun h => ⟨(2 * k + 1 - v) / 2, by omega, by omega, by omega⟩, fun ⟨i, h1, h2, h3⟩ => by omega⟩)
  have b := family k (fun i => ![i + k + 2, i + 1, 2 * k - 2 * i])
    (fun d i j h => by fin_cases d <;> simp at h <;> omega)
    (fun d v => if d = 0 then k + 2 ≤ v ∧ v ≤ 2 * k + 1 else if d = 1 then 1 ≤ v ∧ v ≤ k else 1 ≤ v ∧ v ≤ 2 * k + 1 ∧ v % 2 = 0)
    (fun d v => by
      fin_cases d <;> simp
      · exact ⟨fun h => ⟨v - k - 2, by omega, by omega, by omega⟩, fun ⟨i, h1, h2, h3⟩ => by omega⟩
      · exact ⟨fun h => ⟨v - 1, by omega, by omega, by omega⟩, fun ⟨i, h1, h2, h3⟩ => by omega⟩
      · exact ⟨fun h => ⟨(2 * k - v) / 2, by omega, by omega, by omega⟩, fun ⟨i, h1, h2, h3⟩ => by omega⟩)
  refine ((a.weaken ?_).add (b.weaken ?_)).congr (fun d v => ?_) ?_
  · rintro t ⟨i, h1, h2, rfl⟩
    refine ⟨by simp; ring, fun k1 h => ?_, by simp; try omega⟩
    simp at h; omega
  · rintro t ⟨i, h1, h2, rfl⟩
    refine ⟨by simp; ring, fun k1 h => ?_, by simp; try omega⟩
    simp at h; omega
  · fin_cases d <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue, one_ne_zero, Fin.reduceEq, ↓reduceIte] <;> split_ifs <;> first | (exfalso; omega) | norm_num
  · push_cast; ring

/-- **Even piece**: the loads in the two last directions are one on `1, …, 2k`, and the first direction has
load one on `1, …, 2k-1` and one half on `0` and `2k`. -/
lemma even (k : ℕ) (k1 : 1 ≤ k) : Sys (2 * k)
    (fun d v => if d = 0 then (if 1 ≤ v ∧ v ≤ 2 * k - 1 then 1 else if v = 0 ∨ v = 2 * k then 1 / 2 else 0) else if 1 ≤ v ∧ v ≤ 2 * k then 1 else 0)
    fun t => t 0 + t 1 + t 2 = 3 * k + 1 ∧ (t 1 - t 2 = k ∨ t 1 - t 2 = -k ∨ t 1 - t 2 = 1 - k ∨ t 1 - t 2 = k + 1) := by
  have a := family k (fun i => ![2 * k - 1 - 2 * i, i + 1, i + 1 + k])
    (fun d i j h => by fin_cases d <;> simp at h <;> omega)
    (fun d v => if d = 0 then 1 ≤ v ∧ v ≤ 2 * k - 1 ∧ v % 2 = 1 else if d = 1 then 1 ≤ v ∧ v ≤ k else k + 1 ≤ v ∧ v ≤ 2 * k)
    (fun d v => by
      fin_cases d <;> simp
      · exact ⟨fun h => ⟨(2 * k - 1 - v) / 2, by omega, by omega, by omega⟩, fun ⟨i, h1, h2, h3⟩ => by omega⟩
      · exact ⟨fun h => ⟨v - 1, by omega, by omega, by omega⟩, fun ⟨i, h1, h2, h3⟩ => by omega⟩
      · exact ⟨fun h => ⟨v - 1 - k, by omega, by omega, by omega⟩, fun ⟨i, h1, h2, h3⟩ => by omega⟩)
  have b := family k (fun i => ![2 * k - 1 - 2 * i, i + 1 + k, i + 1])
    (fun d i j h => by fin_cases d <;> simp at h <;> omega)
    (fun d v => if d = 0 then 1 ≤ v ∧ v ≤ 2 * k - 1 ∧ v % 2 = 1 else if d = 1 then k + 1 ≤ v ∧ v ≤ 2 * k else 1 ≤ v ∧ v ≤ k)
    (fun d v => by
      fin_cases d <;> simp
      · exact ⟨fun h => ⟨(2 * k - 1 - v) / 2, by omega, by omega, by omega⟩, fun ⟨i, h1, h2, h3⟩ => by omega⟩
      · exact ⟨fun h => ⟨v - 1 - k, by omega, by omega, by omega⟩, fun ⟨i, h1, h2, h3⟩ => by omega⟩
      · exact ⟨fun h => ⟨v - 1, by omega, by omega, by omega⟩, fun ⟨i, h1, h2, h3⟩ => by omega⟩)
  have c := family (k + 1) (fun i => ![2 * k - 2 * i, i + 1, i + k])
    (fun d i j h => by fin_cases d <;> simp at h <;> omega)
    (fun d v => if d = 0 then 0 ≤ v ∧ v ≤ 2 * k ∧ v % 2 = 0 else if d = 1 then 1 ≤ v ∧ v ≤ k + 1 else k ≤ v ∧ v ≤ 2 * k)
    (fun d v => by
      fin_cases d <;> simp
      · exact ⟨fun h => ⟨(2 * k - v) / 2, by omega, by omega, by omega⟩, fun ⟨i, h1, h2, h3⟩ => by omega⟩
      · exact ⟨fun h => ⟨v - 1, by omega, by omega, by omega⟩, fun ⟨i, h1, h2, h3⟩ => by omega⟩
      · exact ⟨fun h => ⟨v - k, by omega, by omega, by omega⟩, fun ⟨i, h1, h2, h3⟩ => by omega⟩)
  have e := family (k - 1) (fun i => ![2 * k - 2 - 2 * i, i + k + 2, i + 1])
    (fun d i j h => by fin_cases d <;> simp at h <;> omega)
    (fun d v => if d = 0 then 2 ≤ v ∧ v ≤ 2 * k - 2 ∧ v % 2 = 0 else if d = 1 then k + 2 ≤ v ∧ v ≤ 2 * k else 1 ≤ v ∧ v ≤ k - 1)
    (fun d v => by
      fin_cases d <;> simp
      · exact ⟨fun h => ⟨(2 * k - 2 - v) / 2, by omega, by omega, by omega⟩, fun ⟨i, h1, h2, h3⟩ => by omega⟩
      · exact ⟨fun h => ⟨v - k - 2, by omega, by omega, by omega⟩, fun ⟨i, h1, h2, h3⟩ => by omega⟩
      · exact ⟨fun h => ⟨v - 1, by omega, by omega, by omega⟩, fun ⟨i, h1, h2, h3⟩ => by omega⟩)
  have h2 : (0 : ℝ) ≤ 1 / 2 := by norm_num
  refine ((((a.weaken ?_).smul h2).add ((b.weaken ?_).smul h2)).add (((c.weaken ?_).smul h2).add ((e.weaken ?_).smul h2))).congr (fun d v => ?_) ?_
  · rintro t ⟨i, h1, h2, rfl⟩; exact ⟨by simp; ring, by simp⟩
  · rintro t ⟨i, h1, h2, rfl⟩; exact ⟨by simp; ring, by simp⟩
  · rintro t ⟨i, h1, h2, rfl⟩; exact ⟨by simp; ring, by simp⟩
  · rintro t ⟨i, h1, h2, rfl⟩; exact ⟨by simp; ring, by simp; omega⟩
  · fin_cases d <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue, one_ne_zero, Fin.reduceEq, ↓reduceIte] <;> split_ifs <;> first | (exfalso; omega) | norm_num
  · push_cast [Nat.cast_sub k1]; ring

end Sys

end MetricDimension

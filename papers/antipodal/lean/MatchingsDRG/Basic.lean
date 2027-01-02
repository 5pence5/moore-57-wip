import Mathlib

/-!
# Antipodal covers of complete graphs, and the counting rules used for vertex cuts
-/

open Finset

set_option linter.unusedSectionVars false
set_option warning.simp.varHead false

namespace MatchingsDRG

variable {V I : Type*} [Fintype V] [DecidableEq V] [Fintype I] [DecidableEq I]

/-- `G` is an antipodal distance-regular cover of a complete graph: `φ` sends a vertex to its
fibre, every fibre has `r` vertices, two fibres are joined by a perfect matching, and two
nonadjacent vertices of different fibres have exactly `μ` common neighbours. -/
structure IsCover (G : SimpleGraph V) (φ : V → I) (r μ : ℕ) : Prop where
  fibre : ∀ i, (univ.filter fun v => φ v = i).card = r
  ne : ∀ {u v}, G.Adj u v → φ u ≠ φ v
  nbr : ∀ u j, j ≠ φ u → ∃! v, φ v = j ∧ G.Adj u v
  common : ∀ u v, φ u ≠ φ v → ¬ G.Adj u v → (G.commonNeighbors u v).ncard = μ

variable {G : SimpleGraph V} {φ : V → I} {r μ : ℕ}

namespace IsCover

/-- The neighbour of `u` in the fibre `j`, or `u` itself if `u` lies in that fibre. -/
noncomputable def nb (h : IsCover G φ r μ) (u : V) (j : I) : V :=
  if hj : j = φ u then u else (h.nbr u j hj).choose

variable (h : IsCover G φ r μ)
include h

@[simp] lemma nb_self (u : V) : h.nb u (φ u) = u := by simp [nb]

lemma nb_spec {u : V} {j : I} (hj : j ≠ φ u) : φ (h.nb u j) = j ∧ G.Adj u (h.nb u j) := by
  have := (h.nbr u j hj).choose_spec.1
  simpa [nb, hj] using this

@[simp] lemma φ_nb (u : V) (j : I) : φ (h.nb u j) = j := by
  by_cases hj : j = φ u
  · subst hj; simp
  · exact (h.nb_spec hj).1

lemma nb_eq {u v : V} (ha : G.Adj u v) : h.nb u (φ v) = v := by
  have hj : φ v ≠ φ u := (h.ne ha).symm
  have h1 := (h.nbr u (φ v) hj).choose_spec.2 v ⟨rfl, ha⟩
  simp only [nb, hj, dif_neg, not_false_eq_true]; exact h1.symm

lemma nb_nb (u : V) (j : I) : h.nb (h.nb u j) (φ u) = u := by
  by_cases hj : j = φ u
  · subst hj; simp
  · exact h.nb_eq (h.nb_spec hj).2.symm

/-- `nb` is a bijection between fibres. -/
lemma nb_inj {u v : V} {j : I} (huv : φ u = φ v) (he : h.nb u j = h.nb v j) : u = v := by
  have h1 := h.nb_nb u j
  rw [he, huv, h.nb_nb] at h1
  exact h1.symm

lemma adj_iff {u v : V} : G.Adj u v ↔ φ u ≠ φ v ∧ h.nb u (φ v) = v := by
  constructor
  · intro ha; exact ⟨h.ne ha, h.nb_eq ha⟩
  · rintro ⟨h1, h2⟩
    have := (h.nb_spec (u := u) (j := φ v) h1.symm).2
    rwa [h2] at this

/-- `u = nb v i` exactly when `v = nb u (φ v)` and `φ u = i`. -/
lemma nb_eq_iff {u v : V} {i : I} : h.nb v i = u ↔ φ u = i ∧ h.nb u (φ v) = v := by
  constructor
  · rintro rfl; exact ⟨by simp, h.nb_nb v i⟩
  · rintro ⟨rfl, h2⟩
    have := h.nb_nb u (φ v)
    rwa [h2] at this

/-- The fibres in which `u` and `v` have the same neighbour. -/
noncomputable def agr (u v : V) : Finset I := univ.filter fun i => h.nb u i = h.nb v i

lemma mem_agr {u v : V} {i : I} : i ∈ h.agr u v ↔ h.nb u i = h.nb v i := by simp [agr]

lemma agr_same {u v : V} (huv : φ u = φ v) (hne : u ≠ v) : h.agr u v = ∅ := by
  ext i; simp only [mem_agr, notMem_empty, iff_false]
  exact fun he => hne (h.nb_inj huv he)

lemma agr_card {u v : V} (huv : φ u ≠ φ v) (ha : ¬ G.Adj u v) : (h.agr u v).card = μ := by
  refine Eq.trans ?_ (h.common u v huv ha)
  rw [← Set.ncard_coe_finset]
  refine Set.ncard_congr (fun i _ => h.nb u i) ?_ ?_ ?_
  · intro i hi
    have hi : h.nb u i = h.nb v i := by simpa [agr] using hi
    have h1 : i ≠ φ u := by
      rintro rfl
      rw [nb_self] at hi
      exact ha ((h.adj_iff).2 ⟨huv.symm, hi.symm⟩).symm
    have h2 : i ≠ φ v := by
      rintro rfl
      rw [nb_self] at hi
      exact ha ((h.adj_iff).2 ⟨huv, hi⟩)
    refine ⟨(h.nb_spec h1).2, ?_⟩
    change G.Adj v (h.nb u i)
    rw [hi]; exact (h.nb_spec h2).2
  · intro i j _ _ hij
    have := congrArg φ hij
    simpa using this
  · intro z hz
    refine ⟨φ z, ?_, h.nb_eq hz.1⟩
    simp [agr, h.nb_eq hz.1, h.nb_eq hz.2]

/-- Each fibre `i` is an agreement of `u` with exactly one vertex of the fibre `j`. -/
lemma sum_agr (u : V) (j : I) :
    ∑ v ∈ univ.filter (fun v => φ v = j), (h.agr u v).card = Fintype.card I := by
  have : ∀ v, (h.agr u v).card = ∑ i : I, if h.nb u i = h.nb v i then 1 else 0 := by
    intro v; simp [agr]
  simp_rw [this]
  rw [sum_comm, ← card_univ, card_eq_sum_ones]
  refine sum_congr rfl fun i _ => ?_
  rw [sum_eq_single (h.nb (h.nb u i) j)]
  · have := h.nb_nb (h.nb u i) j
    rw [h.φ_nb] at this; simp [this]
  · intro v hv hne
    have hv : φ v = j := by simpa using hv
    rw [ite_eq_right]
    intro he
    apply hne
    rw [he, ← hv, h.nb_nb]
  · intro hn; simp at hn

/-- Two adjacent vertices agree in `n - (r-1)μ` fibres (their own two among them). -/
lemma agr_adj {u v : V} (ha : G.Adj u v) :
    (h.agr u v).card + (r - 1) * μ = Fintype.card I := by
  rw [← h.sum_agr u (φ v), ← add_sum_erase _ _ (show v ∈ univ.filter (fun w => φ w = φ v) by simp)]
  congr 1
  rw [sum_const_nat (m := μ), card_erase_of_mem (by simp), h.fibre]
  intro w hw
  simp only [mem_erase, mem_filter, mem_univ, true_and] at hw
  apply h.agr_card
  · rw [hw.2]; exact h.ne ha
  · intro haw
    apply hw.1
    rw [← h.nb_eq haw, hw.2, h.nb_eq ha]

lemma card_V : Fintype.card V = Fintype.card I * r := by
  rw [← card_univ, card_eq_sum_card_fiberwise (f := φ) (t := univ) (by simp)]
  simp [h.fibre]

/-- `(r-1)μ ≤ n-2`. -/
lemma rmu_le (hr : 1 ≤ r) (hn : 2 ≤ Fintype.card I) : (r - 1) * μ + 2 ≤ Fintype.card I := by
  obtain ⟨i, j, hij⟩ := Fintype.exists_pair_of_one_lt_card (by omega : 1 < Fintype.card I)
  obtain ⟨u, hu⟩ : ∃ u, φ u = i := by
    have := h.fibre i
    obtain ⟨u, hu⟩ := card_pos.1 (by omega : 0 < (univ.filter fun v => φ v = i).card)
    exact ⟨u, by simpa using hu⟩
  have hs := h.nb_spec (u := u) (j := j) (by rw [hu]; exact hij.symm)
  have h1 := h.agr_adj hs.2
  have h2 : ({φ u, j} : Finset I) ⊆ h.agr u (h.nb u j) := by
    intro x hx
    simp only [mem_insert, mem_singleton] at hx
    rcases hx with rfl | rfl
    · rw [mem_agr, h.nb_nb, nb_self]
    · rw [mem_agr]
      have := h.nb_self (h.nb u x)
      rw [h.φ_nb] at this; exact this.symm
  have h3 := card_le_card h2
  rw [card_pair (by rw [hu]; exact hij)] at h3
  omega

end IsCover
end MatchingsDRG

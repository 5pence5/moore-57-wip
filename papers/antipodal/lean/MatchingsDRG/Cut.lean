import MatchingsDRG.Basic
import MatchingsDRG.Numeric

/-!
# Vertex cuts of a cover: the three counting inequalities
-/

open Finset

set_option linter.unusedSectionVars false

namespace MatchingsDRG

variable {V I C : Type*} [Fintype V] [DecidableEq V] [Fintype I] [DecidableEq I]
  [Fintype C] [DecidableEq C]

/-- `S` is a set of vertices and `p` divides the other vertices into nonempty classes with no
edges between different classes. -/
structure IsCut (G : SimpleGraph V) (S : Finset V) (p : V → C) : Prop where
  closed : ∀ u v, u ∉ S → v ∉ S → G.Adj u v → p u = p v
  surj : ∀ c, ∃ v, v ∉ S ∧ p v = c

variable {G : SimpleGraph V} {φ : V → I} {r μ : ℕ} {S : Finset V} {p : V → C}

namespace IsCover
variable (h : IsCover G φ r μ) (hS : IsCut G S p)
include h hS

lemma p_nb {u : V} {i : I} (hu : u ∉ S) (hi : h.nb u i ∉ S) : p (h.nb u i) = p u := by
  by_cases he : i = φ u
  · subst he; simp
  · exact (hS.closed _ _ hu hi (h.nb_spec he).2).symm

lemma nb_mem {u v : V} {i : I} (hu : u ∉ S) (hv : v ∉ S) (hp : p u ≠ p v)
    (hi : h.nb u i = h.nb v i) : h.nb u i ∈ S := by
  by_contra hn
  have h1 := h.p_nb hS hu hn
  rw [hi] at hn h1
  exact hp (h1.symm.trans (h.p_nb hS hv hn))

lemma agr_cut {u v : V} (hu : u ∉ S) (hv : v ∉ S) (hp : p u ≠ p v) (hf : φ u ≠ φ v) :
    (h.agr u v).card = μ :=
  h.agr_card hf fun ha => hp (hS.closed u v hu hv ha)

lemma agr_cut_le {u v : V} (hu : u ∉ S) (hv : v ∉ S) (hp : p u ≠ p v) :
    (h.agr u v).card ≤ μ := by
  by_cases hf : φ u = φ v
  · rw [h.agr_same hf (fun e => hp (by rw [e]))]; simp
  · exact (h.agr_cut hS hu hv hp hf).le

omit hS in
/-- The number of neighbours in `S` of a vertex outside `S`. -/
noncomputable def tt (S : Finset V) (u : V) : ℕ := (univ.filter fun i => h.nb u i ∈ S).card

omit h hS in
/-- The number of vertices in a class. -/
def size (S : Finset V) (p : V → C) (c : C) : ℕ := (univ.filter fun v => v ∉ S ∧ p v = c).card

omit h hS in
lemma sum_size : ∑ c, size S p c + S.card = Fintype.card V := by
  unfold size
  have h1 : (univ.filter fun v => v ∉ S).card = ∑ c, size S p c := by
    rw [card_eq_sum_card_fiberwise (f := p) (t := univ) (by simp)]
    simp [size, filter_filter]
  have h2 : (univ.filter fun v => v ∉ S) = Sᶜ := by ext; simp
  rw [h2] at h1
  unfold size at h1
  rw [← h1]; exact card_compl_add_card S

lemma size_pos (c : C) : 1 ≤ size S p c := by
  obtain ⟨v, hv, hc⟩ := hS.surj c
  exact card_pos.2 ⟨v, by simp [hv, hc]⟩

/-- First bound: the neighbours outside `S` lie in the same class. -/
lemma tt_size {u : V} (hu : u ∉ S) : Fintype.card I ≤ h.tt S u + size S p (p u) := by
  have h1 : (univ.filter fun i => h.nb u i ∉ S).card ≤ size S p (p u) := by
    refine card_le_card_of_injOn (fun i => h.nb u i) ?_ ?_
    · intro i hi
      have hi : h.nb u i ∉ S := by simpa using hi
      simp [hi, h.p_nb hS hu hi]
    · intro i _ j _ hij
      have := congrArg φ hij
      simpa using this
  have h2 := card_filter_add_card_filter_not (s := (univ : Finset I)) (fun i => h.nb u i ∈ S)
  rw [card_univ] at h2
  unfold tt
  omega

/-- Second bound: the vertices of the other classes are reached through `S`. -/
lemma tt_far (hμ : 1 ≤ μ) {u : V} (hu : u ∉ S) :
    (univ.filter fun w => (w ∉ S ∧ p w ≠ p u) ∧ φ w ≠ φ u).card ≤ h.tt S u * (r - 1) := by
  set Q := univ.filter fun w => (w ∉ S ∧ p w ≠ p u) ∧ φ w ≠ φ u with hQ
  have h1 : ∑ w ∈ Q, (h.agr u w).card = Q.card * μ := by
    rw [sum_const_nat]
    intro w hw
    simp only [hQ, mem_filter, mem_univ, true_and] at hw
    exact h.agr_cut hS hu hw.1.1 hw.1.2.symm hw.2.symm
  have h2 : ∑ w ∈ Q, (h.agr u w).card =
      ∑ i : I, (Q.filter fun w => h.nb u i = h.nb w i).card := by
    simp only [agr, card_filter]
    exact sum_comm
  have h3 : ∀ i : I, (Q.filter fun w => h.nb u i = h.nb w i).card ≤
      if h.nb u i ∈ S then (r - 1) * μ else 0 := by
    intro i
    split_ifs with hi
    · have hne : i ≠ φ u := by rintro rfl; rw [nb_self] at hi; exact hu hi
      have ha := h.agr_adj (h.nb_spec hne).2
      have h4 : (Q.filter fun w => h.nb u i = h.nb w i).card ≤ (h.agr u (h.nb u i))ᶜ.card := by
        refine card_le_card_of_injOn φ ?_ ?_
        · intro w hw
          simp only [hQ, coe_filter, mem_filter, mem_univ, true_and, Set.mem_ofPred_eq] at hw
          obtain ⟨⟨⟨hw1, hw2⟩, hw3⟩, hw4⟩ := hw
          simp only [coe_compl, Set.mem_compl_iff, mem_coe, mem_agr]
          rw [hw4, h.nb_nb]
          intro he
          apply hw2
          have := h.p_nb hS (i := φ w) hu (by rw [he]; exact hw1)
          rw [he] at this; exact this
        · intro w hw w' hw' he
          simp only [coe_filter, Set.mem_ofPred_eq] at hw hw'
          exact h.nb_inj he (hw.2.symm.trans hw'.2)
      rw [card_compl] at h4
      omega
    · rw [Nat.le_zero, card_eq_zero, filter_eq_empty_iff]
      intro w hw he
      simp only [hQ, mem_filter, mem_univ, true_and] at hw
      exact hi (h.nb_mem hS hu hw.1.1 hw.1.2.symm he)
  have h5 : Q.card * μ ≤ h.tt S u * (r - 1) * μ := by
    rw [← h1, h2]
    refine (sum_le_sum fun i _ => h3 i).trans ?_
    rw [← sum_filter, sum_const, smul_eq_mul, tt, mul_assoc]
  exact Nat.le_of_mul_le_mul_right h5 hμ

/-- The second bound in numbers, for a vertex whose fibre meets `S`. -/
lemma tt_far' (hμ : 1 ≤ μ) {u : V} (hu : u ∉ S) (hit : ∃ y ∈ S, φ y = φ u) :
    Fintype.card V + 1 ≤ h.tt S u * (r - 1) + S.card + size S p (p u) + (r - 1) := by
  have h1 := h.tt_far hS hμ hu
  have h2 : (univ.filter fun w => (w ∉ S ∧ p w ≠ p u) ∧ φ w = φ u).card + 2 ≤ r := by
    obtain ⟨y, hy, hyu⟩ := hit
    rw [← h.fibre (φ u)]
    have : insert y (insert u (univ.filter fun w => (w ∉ S ∧ p w ≠ p u) ∧ φ w = φ u)) ⊆
        univ.filter fun v => φ v = φ u := by
      intro w hw
      simp only [mem_insert, mem_filter, mem_univ, true_and] at hw ⊢
      rcases hw with rfl | rfl | hw
      · exact hyu
      · rfl
      · exact hw.2
    refine le_trans (le_of_eq ?_) (card_le_card this)
    rw [card_insert_of_notMem, card_insert_of_notMem]
    · simp
    · simp only [mem_insert, mem_filter, mem_univ, true_and, not_or, not_and]
      exact ⟨fun e => hu (e ▸ hy), fun e => absurd hy e.1⟩
  have h3 := card_filter_add_card_filter_not (s := univ.filter fun w => w ∉ S ∧ p w ≠ p u)
    (fun w => φ w = φ u)
  rw [filter_filter, filter_filter] at h3
  have h4 := card_filter_add_card_filter_not (s := univ.filter fun w => w ∉ S)
    (fun w => p w = p u)
  rw [filter_filter, filter_filter] at h4
  have h5 : (univ.filter fun v => v ∉ S) = Sᶜ := by ext; simp
  rw [h5] at h4
  have h6 := card_compl_add_card S
  unfold size
  simp only [ne_eq] at *
  omega

/-- Third bound: pairs of chosen vertices and their common neighbours in `S`. -/
lemma pairs (u : C → V) (hu : ∀ c, u c ∉ S ∧ p (u c) = c) :
    ∃ j : V → ℕ, ∑ y ∈ S, j y = ∑ c, h.tt S (u c) ∧
      ∑ y ∈ S, j y * j y ≤ ∑ c, h.tt S (u c) + μ * (Fintype.card C * (Fintype.card C - 1)) := by
  have hcnt : ∀ c c', (S.filter fun y => h.nb (u c) (φ y) = y ∧ h.nb (u c') (φ y) = y).card =
      (univ.filter fun i => h.nb (u c) i ∈ S ∧ h.nb (u c) i = h.nb (u c') i).card := by
    intro c c'
    refine card_bij (fun y _ => φ y) ?_ ?_ ?_
    · intro y hy
      simp only [mem_filter, mem_univ, true_and] at hy ⊢
      rw [hy.2.1, hy.2.2]; exact ⟨hy.1, rfl⟩
    · intro y hy y' hy' he
      simp only [mem_filter] at hy hy'
      rw [← hy.2.1, ← hy'.2.1, he]
    · intro i hi
      simp only [mem_filter, mem_univ, true_and] at hi
      exact ⟨h.nb (u c) i, by simp [hi.1, hi.2.symm], by simp⟩
  refine ⟨fun y => (univ.filter fun c => h.nb (u c) (φ y) = y).card, ?_, ?_⟩
  · simp only [card_filter]
    rw [sum_comm]
    refine sum_congr rfl fun c _ => ?_
    rw [← card_filter]
    have := hcnt c c
    simpa [tt] using this
  · have h1 : ∀ y, (univ.filter fun c => h.nb (u c) (φ y) = y).card *
        (univ.filter fun c => h.nb (u c) (φ y) = y).card =
        ∑ c, ∑ c', if h.nb (u c) (φ y) = y ∧ h.nb (u c') (φ y) = y then 1 else 0 := by
      intro y
      simp only [card_filter, sum_mul_sum]
      refine sum_congr rfl fun c _ => sum_congr rfl fun c' _ => ?_
      by_cases a : h.nb (u c) (φ y) = y <;> by_cases b : h.nb (u c') (φ y) = y <;> simp [a, b]
    simp only [h1]
    rw [sum_comm]
    have h2 : ∀ c, ∑ y ∈ S, ∑ c', (if h.nb (u c) (φ y) = y ∧ h.nb (u c') (φ y) = y then 1 else 0)
        ≤ h.tt S (u c) + (Fintype.card C - 1) * μ := by
      intro c
      rw [sum_comm]
      simp only [← card_filter, hcnt]
      rw [← add_sum_erase _ _ (mem_univ c)]
      refine add_le_add (by simp [tt]) ?_
      rw [← card_univ, ← card_erase_of_mem (mem_univ c), ← smul_eq_mul]
      refine sum_le_card_nsmul _ _ _ fun c' hc' => ?_
      refine (card_le_card ?_).trans (h.agr_cut_le hS (hu c).1 (hu c').1 ?_)
      · intro i hi
        simp only [mem_filter, mem_univ, true_and] at hi
        rw [mem_agr]; exact hi.2
      · rw [(hu c).2, (hu c').2]; exact (ne_of_mem_erase hc').symm
    refine (sum_le_sum fun c _ => h2 c).trans ?_
    rw [sum_add_distrib, sum_const, card_univ, smul_eq_mul]
    apply le_of_eq; ring

/-- The third bound in the two forms used by the counting test. -/
lemma pairs' (u : C → V) (hu : ∀ c, u c ∉ S ∧ p (u c) = c) :
    (∑ c, h.tt S (u c)) * (∑ c, h.tt S (u c)) ≤ S.card *
      (∑ c, h.tt S (u c) + μ * (Fintype.card C * (Fintype.card C - 1))) ∧
    ∀ j : ℕ, 2 * j * (∑ c, h.tt S (u c)) ≤ μ * (Fintype.card C * (Fintype.card C - 1)) +
      S.card * (j * (j + 1)) := by
  obtain ⟨f, h1, h2⟩ := h.pairs hS u hu
  constructor
  · have h3 := sq_sum_le_card_mul_sum_sq (s := S) (f := f)
    rw [h1] at h3
    have h4 : ∑ y ∈ S, f y ^ 2 = ∑ y ∈ S, f y * f y := sum_congr rfl fun y _ => by ring
    rw [h4, sq] at h3
    exact h3.trans (Nat.mul_le_mul_left _ h2)
  · intro j
    have h3 : ∀ y ∈ S, (2 * j + 1) * f y ≤ f y * f y + j * (j + 1) := by
      intro y _
      rcases Nat.le_or_ge (f y) j with hle | hge
      · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hle; nlinarith [Nat.zero_le (d * d)]
      · obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hge
        rw [hd]
        have : d ≤ d * d := Nat.le_mul_self d
        nlinarith
    have h4 := sum_le_sum h3
    rw [← mul_sum, sum_add_distrib, sum_const, smul_eq_mul, h1] at h4
    linarith

end IsCover
end MatchingsDRG

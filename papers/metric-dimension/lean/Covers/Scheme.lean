import Covers.Main

/-!
# The constants of a distance-regular graph

For vertices `x, y` of a distance-regular graph, the number `N i j x y` of vertices at distance `i`
from `x` and `j` from `y` depends only on `i`, `j` and the distance from `x` to `y`.
-/

open Finset

set_option linter.unusedSectionVars false

namespace Covers

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- The vertices at distance `i` from `x`. -/
noncomputable def sph (i : ℕ) (x : V) : Finset V := univ.filter (fun z => G.dist x z = i)

/-- The number of vertices at distance `i` from `x` and `j` from `y`. -/
noncomputable def N (i j : ℕ) (x y : V) : ℕ :=
  (univ.filter (fun z => G.dist x z = i ∧ G.dist z y = j)).card

/-- The distance-`i` matrix. -/
noncomputable def DM (i : ℕ) : Matrix V V ℝ := fun x y => if G.dist x y = i then 1 else 0

/-- The entry depends only on the distance. -/
def Con (M : Matrix V V ℝ) : Prop := ∀ x y x' y', G.dist x y = G.dist x' y' → M x y = M x' y'

variable {G}

@[simp] lemma mem_sph {i : ℕ} {x z : V} : z ∈ sph G i x ↔ G.dist x z = i := by simp [sph]

lemma Con.add {M M' : Matrix V V ℝ} (h : Con G M) (h' : Con G M') : Con G (M + M') :=
  fun x y x' y' e => by simp [h x y x' y' e, h' x y x' y' e]

lemma Con.sub {M M' : Matrix V V ℝ} (h : Con G M) (h' : Con G M') : Con G (M - M') :=
  fun x y x' y' e => by simp [h x y x' y' e, h' x y x' y' e]

lemma Con.smul {M : Matrix V V ℝ} (c : ℝ) (h : Con G M) : Con G (c • M) :=
  fun x y x' y' e => by simp [h x y x' y' e]

lemma con_DM (i : ℕ) : Con G (DM G i) := fun x y x' y' e => by simp [DM, e]

lemma DM_zero (hc : G.Connected) : DM G 0 = 1 := by
  ext x y
  simp [DM, hc.dist_eq_zero_iff, Matrix.one_apply]

lemma DM_mul_DM (i j : ℕ) (x y : V) : (DM G i * DM G j) x y = N G i j x y := by
  simp only [Matrix.mul_apply, DM, N, card_filter, ite_and, Nat.cast_sum]
  refine sum_congr rfl fun z _ => ?_
  split_ifs <;> simp

section
variable {p : ℕ → ℕ → ℕ}
  (hp : ∀ x y i, (univ.filter (fun z => G.Adj x z ∧ G.dist z y = i)).card = p (G.dist x y) i)
include hp

lemma N_one (x y : V) (i : ℕ) : N G 1 i x y = p (G.dist x y) i := by
  rw [← hp, N]; congr 1; ext z; simp [SimpleGraph.dist_eq_one_iff_adj]

/-- The distance changes by at most one along an edge. -/
lemma p_zero (hc : G.Connected) {x y : V} {i : ℕ}
    (h : i + 1 < G.dist x y ∨ G.dist x y + 1 < i) : p (G.dist x y) i = 0 := by
  rw [← hp, card_eq_zero, filter_eq_empty_iff]
  rintro z - ⟨h1, h2⟩
  have h3 := hc.dist_triangle (u := x) (v := z) (w := y)
  have h4 := hc.dist_triangle (u := z) (v := x) (w := y)
  rw [SimpleGraph.dist_eq_one_iff_adj.mpr h1] at h3
  rw [SimpleGraph.dist_eq_one_iff_adj.mpr h1.symm] at h4
  omega

lemma con_one_mul (hc : G.Connected) {M : Matrix V V ℝ} (h : Con G M) : Con G (DM G 1 * M) := by
  classical
  intro x y x' y' e
  have key : ∀ x y : V, (DM G 1 * M) x y =
      ∑ i ∈ range (Fintype.card V + 1), ∑ z ∈ univ.filter (fun z => G.Adj x z ∧ G.dist z y = i),
        M z y := by
    intro x y
    have hlt : ∀ z : V, G.dist z y ∈ range (Fintype.card V + 1) := by
      intro z
      obtain ⟨w, hw, hw'⟩ := hc.exists_path_of_dist z y
      have := hw.length_lt
      simp; omega
    simp only [Matrix.mul_apply, DM, ite_mul, one_mul, zero_mul, SimpleGraph.dist_eq_one_iff_adj]
    rw [← sum_filter, ← sum_fiberwise_of_maps_to (s := univ.filter (fun z => G.Adj x z))
      (t := range (Fintype.card V + 1)) (g := fun z => G.dist z y) (fun z _ => hlt z)]
    refine sum_congr rfl fun i _ => ?_
    rw [filter_filter]
  rw [key, key]
  refine sum_congr rfl fun i _ => ?_
  by_cases h0 : p (G.dist x y) i = 0
  · have h1 := hp x y i
    have h2 := hp x' y' i
    rw [← e, h0, card_eq_zero] at h2
    rw [h0, card_eq_zero] at h1
    rw [h1, h2]; simp
  · have h1 := Nat.pos_of_ne_zero h0
    rw [← hp, card_pos] at h1
    obtain ⟨t, ht⟩ := h1
    simp only [mem_filter, mem_univ, true_and] at ht
    have h4 : ∀ a b : V, G.dist a b = G.dist x y →
        ∑ z ∈ univ.filter (fun z => G.Adj a z ∧ G.dist z b = i), M z b =
          p (G.dist x y) i * M t y := by
      intro a b hab
      rw [sum_congr rfl (g := fun _ => M t y), sum_const, hp, hab, nsmul_eq_mul]
      intro z hz
      simp only [mem_filter, mem_univ, true_and] at hz
      exact h _ _ _ _ (hz.2.trans ht.2.symm)
    rw [h4 x y rfl, h4 x' y' e.symm]

/-- The three-term rule. -/
lemma three_term (hc : G.Connected) (i : ℕ) :
    DM G 1 * DM G (i + 1) =
      (p i (i + 1) : ℝ) • DM G i + (p (i + 1) (i + 1) : ℝ) • DM G (i + 1)
        + (p (i + 2) (i + 1) : ℝ) • DM G (i + 2) := by
  ext x y
  rw [DM_mul_DM, N_one hp]
  simp only [Matrix.add_apply, Matrix.smul_apply, DM, smul_eq_mul, mul_ite, mul_one, mul_zero]
  by_cases h : G.dist x y = i ∨ G.dist x y = i + 1 ∨ G.dist x y = i + 2
  · rcases h with h | h | h <;> simp [h]
  · push Not at h
    rw [p_zero hp hc (by omega)]
    simp [h.1, h.2.1, h.2.2]

lemma c_pos (hc : G.Connected) {x y : V} {i : ℕ} (h : G.dist x y = i + 1) : 0 < p (i + 1) i := by
  obtain ⟨w, hw⟩ := hc.exists_walk_length_eq_dist x y
  rw [h] at hw
  cases w with
  | nil => simp at hw
  | @cons _ s _ e w =>
    have h1 : G.dist s y ≤ i := (G.dist_le w).trans (by simp at hw; omega)
    have h2 := hc.dist_triangle (u := x) (v := s) (w := y)
    rw [h, SimpleGraph.dist_eq_one_iff_adj.mpr e] at h2
    rw [← h, ← hp, card_pos]
    exact ⟨s, by simp [e]; omega⟩

lemma con_mul (hc : G.Connected) (i : ℕ) :
    ∀ {M : Matrix V V ℝ}, Con G M → Con G (DM G i * M) := by
  induction i using Nat.strong_induction_on with
  | _ i ih =>
    intro M h
    match i, ih with
    | 0, _ => rwa [DM_zero hc, Matrix.one_mul]
    | 1, _ => exact con_one_mul hp hc h
    | i + 2, ih =>
      by_cases h0 : p (i + 2) (i + 1) = 0
      · have : DM G (i + 2) = 0 := by
          ext x y
          have : G.dist x y ≠ i + 2 := fun q => (c_pos hp hc (i := i + 1) q).ne' h0
          simp [DM, this]
        rw [this, Matrix.zero_mul]; intro _ _ _ _ _; rfl
      · have h1 : (p (i + 2) (i + 1) : ℝ) ≠ 0 := by exact_mod_cast h0
        have h2 : DM G (i + 2) = (p (i + 2) (i + 1) : ℝ)⁻¹ • (DM G 1 * DM G (i + 1)
            - (p i (i + 1) : ℝ) • DM G i - (p (i + 1) (i + 1) : ℝ) • DM G (i + 1)) := by
          rw [three_term hp hc i, add_sub_right_comm, add_sub_cancel_left]
          rw [add_sub_right_comm, sub_self, zero_add, smul_smul, inv_mul_cancel₀ h1, one_smul]
        rw [h2, Matrix.smul_mul, Matrix.sub_mul, Matrix.sub_mul, Matrix.smul_mul, Matrix.smul_mul,
          Matrix.mul_assoc]
        exact (((con_one_mul hp hc (ih (i + 1) (by omega) h)).sub ((ih i (by omega) h).smul _)).sub
          ((ih (i + 1) (by omega) h).smul _)).smul _

end

/-- The counts `N i j x y` depend only on the distance from `x` to `y`. -/
theorem N_const (hd : IsDistanceRegular G) (i j : ℕ) {x y x' y' : V}
    (h : G.dist x y = G.dist x' y') : N G i j x y = N G i j x' y' := by
  obtain ⟨hc, p, hp⟩ := hd
  have := con_mul hp hc i (con_DM j) x y x' y' h
  rw [DM_mul_DM, DM_mul_DM] at this
  exact_mod_cast this

lemma N_diag (i : ℕ) (x : V) : N G i i x x = (sph G i x).card := by
  rw [N, sph]; congr 1; ext z; simp [SimpleGraph.dist_comm]

lemma sph_const (hd : IsDistanceRegular G) (i : ℕ) (x y : V) :
    (sph G i x).card = (sph G i y).card := by
  rw [← N_diag, ← N_diag]; exact N_const hd i i (by simp)

lemma N_comm (i j : ℕ) (x y : V) : N G i j x y = N G j i y x := by
  rw [N, N]; congr 1; ext z; simp only [mem_filter, mem_univ, true_and]
  rw [G.dist_comm (u := x), G.dist_comm (u := z) (v := y), and_comm]

/-- Counting the pairs `(y, z)` with `d(x,y) = h`, `d(x,z) = i`, `d(z,y) = j` in two ways. -/
lemma double_count (hd : IsDistanceRegular G) {x y z : V} {h i j : ℕ} (hy : G.dist x y = h)
    (hz : G.dist x z = i) : (sph G h x).card * N G i j x y = (sph G i x).card * N G h j x z := by
  have h1 : ∑ t ∈ sph G h x, N G i j x t = ∑ t ∈ sph G i x, N G h j x t := by
    have e : ∀ a b t, N G a b x t = ∑ s ∈ sph G a x, if G.dist s t = b then 1 else 0 := by
      intro a b t
      rw [N, ← card_filter, sph, filter_filter]
    simp only [e]
    rw [sum_comm]
    refine sum_congr rfl fun s _ => sum_congr rfl fun t _ => ?_
    rw [G.dist_comm]
  rw [sum_congr rfl (g := fun _ => N G i j x y), sum_const, smul_eq_mul,
    sum_congr rfl (g := fun _ => N G h j x z), sum_const, smul_eq_mul] at h1
  · exact h1
  · intro t ht; exact N_const hd _ _ ((mem_sph.mp ht).trans hz.symm)
  · intro t ht; exact N_const hd _ _ ((mem_sph.mp ht).trans hy.symm)

end Covers

import Mathlib

/-!
# Vectors of one cop, in a game whose positions and moves may change from round to round

`V m` is the set of positions when `m` rounds are left and `E m a b` says that a player may go from
`a` to `b` in the round after which `m` rounds are left. The same moves are open to the robber and to
all cops. Nothing is assumed about `E`: moves need not be reversible and players need not be able to wait.

The argument is that of S. Siebertz and A. Wesolek, "Meyniel's conjecture up to a logarithmic factor"
(24 December 2026), Sections 3 and 4, who treat connected undirected graphs.
-/

open Finset

namespace Chase

variable {V : ℕ → Type} [∀ m, Fintype (V m)] (E : ∀ m, V (m + 1) → V m → Prop)

/-- `j` can be the last position of a player who is at `x` with `m` rounds left. -/
def Last : ∀ m, V m → V 0 → Prop
  | 0, x, j => x = j
  | m + 1, x, j => ∃ y, E m x y ∧ Last m y j

/-- Scalar product. -/
def dot (w g : V 0 → ℝ) : ℝ := ∑ j, w j * g j

/-- Vectors allowed for a cop at `b` when the robber is at `x` and `m` rounds are left. -/
def H : ∀ m, V m → V m → Set (V 0 → ℝ)
  | 0, x, b => {g | (∀ j, 0 ≤ g j ∧ g j ≤ 1) ∧ (x ≠ b → g x = 0)}
  | m + 1, x, b => {g | (∀ j, 0 ≤ g j ∧ g j ≤ 1) ∧ ∀ y, E m x y → ∀ w : V 0 → ℝ, (∀ j, 0 ≤ w j) →
      (∀ j, ¬ Last E m y j → w j = 0) → ∀ B : ℝ, 0 < B →
      (∀ z, E m b z → ∀ f ∈ H m y z, dot w f ≤ B) → dot w g ≤ B}

variable {E}

lemma H_box {m : ℕ} {x b : V m} {g : V 0 → ℝ} (h : g ∈ H E m x b) (j : V 0) : 0 ≤ g j ∧ g j ≤ 1 := by
  cases m with
  | zero => exact h.1 j
  | succ m => exact h.1 j

lemma dot_zero' (w : V 0 → ℝ) : dot w 0 = 0 := by simp [dot]

lemma H_zero (m : ℕ) (x b : V m) : (0 : V 0 → ℝ) ∈ H E m x b := by
  cases m with
  | zero => exact ⟨fun j => by simp, fun _ => rfl⟩
  | succ m => exact ⟨fun j => by simp, fun y _ w _ _ B hB _ => by rw [dot_zero']; exact hB.le⟩

lemma dot_cont (w : V 0 → ℝ) : Continuous (dot w) := by unfold dot; fun_prop

lemma box_closed : IsClosed {g : V 0 → ℝ | ∀ j, 0 ≤ g j ∧ g j ≤ 1} := by
  simp only [Set.ofPred_forall, Set.ofPred_and]
  exact isClosed_iInter fun j => (isClosed_le continuous_const (continuous_apply j)).inter
    (isClosed_le (continuous_apply j) continuous_const)

lemma H_closed (m : ℕ) (x b : V m) : IsClosed (H E m x b) := by
  cases m with
  | zero =>
    have h : H E 0 x b = {g : V 0 → ℝ | ∀ j, 0 ≤ g j ∧ g j ≤ 1} ∩ {g : V 0 → ℝ | x ≠ b → g x = 0} := by
      ext g; exact Iff.rfl
    rw [h]
    refine box_closed.inter ?_
    simp only [Set.ofPred_forall]
    exact isClosed_iInter fun _ => isClosed_eq (continuous_apply x) continuous_const
  | succ m =>
    have h : H E (m + 1) x b = {g : V 0 → ℝ | ∀ j, 0 ≤ g j ∧ g j ≤ 1} ∩
        {g : V 0 → ℝ | ∀ y, E m x y → ∀ w : V 0 → ℝ, (∀ j, 0 ≤ w j) →
          (∀ j, ¬ Last E m y j → w j = 0) → ∀ B : ℝ, 0 < B →
          (∀ z, E m b z → ∀ f ∈ H E m y z, dot w f ≤ B) → dot w g ≤ B} := by
      ext g; exact Iff.rfl
    rw [h]
    refine box_closed.inter ?_
    simp only [Set.ofPred_forall]
    exact isClosed_iInter fun y => isClosed_iInter fun _ => isClosed_iInter fun w =>
      isClosed_iInter fun _ => isClosed_iInter fun _ => isClosed_iInter fun B =>
      isClosed_iInter fun _ => isClosed_iInter fun _ => isClosed_le (dot_cont w) continuous_const

lemma H_compact (m : ℕ) (x b : V m) : IsCompact (H E m x b) := by
  refine (isCompact_univ_pi fun _ : V 0 => isCompact_Icc (a := (0 : ℝ)) (b := 1)).of_isClosed_subset
    (H_closed m x b) fun g hg j _ => ?_
  exact H_box hg j

lemma dot_comb (w g f : V 0 → ℝ) (s t : ℝ) : dot w (s • g + t • f) = s * dot w g + t * dot w f := by
  simp only [dot, mul_sum, ← sum_add_distrib, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  exact sum_congr rfl fun j _ => by ring

lemma box_comb {g f : V 0 → ℝ} (hg : ∀ j, 0 ≤ g j ∧ g j ≤ 1) (hf : ∀ j, 0 ≤ f j ∧ f j ≤ 1) {s t : ℝ}
    (hs : 0 ≤ s) (ht : 0 ≤ t) (h : s + t = 1) (j : V 0) :
    0 ≤ (s • g + t • f) j ∧ (s • g + t • f) j ≤ 1 := by
  have := hg j; have := hf j
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  constructor <;> nlinarith

lemma H_convex (m : ℕ) (x b : V m) : Convex ℝ (H E m x b) := by
  intro g hg f hf s t hs ht h
  cases m with
  | zero =>
    refine ⟨box_comb hg.1 hf.1 hs ht h, fun hx => ?_⟩
    simp [hg.2 hx, hf.2 hx]
  | succ m =>
    refine ⟨box_comb hg.1 hf.1 hs ht h, fun y hy w hw hs' B hB hz => ?_⟩
    have a := hg.2 y hy w hw hs' B hB hz
    have b := hf.2 y hy w hw hs' B hB hz
    rw [dot_comb]
    nlinarith

open Classical in
/-- The vector with a one at `j`. -/
noncomputable def unit (j : V 0) : V 0 → ℝ := fun i => if i = j then 1 else 0

lemma dot_unit (w : V 0 → ℝ) (j : V 0) : dot w (unit j) = w j := by
  classical
  simp only [dot, unit, mul_ite, mul_one, mul_zero]
  rw [sum_eq_single j (fun i _ h => if_neg h) (by simp), if_pos rfl]

/-- A cop who can end at `j` may use the vector with a one at `j`. -/
lemma unit_mem : ∀ {m : ℕ} (x b : V m) {j : V 0}, Last E m b j → unit j ∈ H E m x b := by
  intro m
  have box : ∀ j : V 0, ∀ i, 0 ≤ unit j i ∧ unit j i ≤ 1 := fun j i => by
    unfold unit; split_ifs <;> norm_num
  induction m with
  | zero =>
    intro x b j h
    obtain rfl : b = j := h
    exact ⟨box b, fun hx => by simp [unit, hx]⟩
  | succ m ih =>
    rintro x b j ⟨z, hz, hj⟩
    exact ⟨box j, fun y _ w _ _ B _ h => h z hz _ (ih y z hj)⟩

/-- **Exchange of the two starting positions.** -/
lemma exchange : ∀ {m : ℕ} (x b : V m) (w : V 0 → ℝ), (∀ j, 0 ≤ w j) →
    (∀ j, ¬ Last E m b j → w j = 0) → ∀ A : ℝ, 0 < A → (∀ g ∈ H E m b x, dot w g ≤ A) →
    (fun j => min 1 (w j / A)) ∈ H E m x b := by
  intro m
  induction m with
  | zero =>
    intro x b w hw hs A hA _
    refine ⟨fun j => ⟨le_min zero_le_one (div_nonneg (hw j) hA.le), min_le_left _ _⟩, fun hx => ?_⟩
    simp [hs x fun h => hx h.symm]
  | succ m ih =>
    intro x b w hw hs A hA hmax
    refine ⟨fun j => ⟨le_min zero_le_one (div_nonneg (hw j) hA.le), min_le_left _ _⟩, ?_⟩
    intro y hy t ht hts B hB hz
    have h1 : (fun j => min 1 (t j / B)) ∈ H E (m + 1) b x := by
      refine ⟨fun j => ⟨le_min zero_le_one (div_nonneg (ht j) hB.le), min_le_left _ _⟩, ?_⟩
      intro z hbz w' _ _ B' _ hB'
      exact hB' y hy _ (ih z y t ht hts B hB (hz z hbz))
    have h2 := hmax _ h1
    have h3 : dot w (fun j => min 1 (t j / B)) = dot w t / B := by
      simp only [dot, sum_div]
      refine sum_congr rfl fun j _ => ?_
      by_cases hj : Last E (m + 1) b j
      · obtain ⟨z, hbz, hl⟩ := hj
        have := hz z hbz _ (unit_mem y z hl)
        rw [dot_unit] at this
        rw [min_eq_right ((div_le_one hB).2 this), mul_div_assoc]
      · simp [hs j hj]
    rw [h3, div_le_iff₀ hB] at h2
    calc dot t (fun j => min 1 (w j / A)) ≤ dot w t / A := by
          simp only [dot, sum_div]
          refine sum_le_sum fun j _ => ?_
          calc t j * min 1 (w j / A) ≤ t j * (w j / A) :=
                mul_le_mul_of_nonneg_left (min_le_right _ _) (ht j)
            _ = w j * t j / A := by ring
      _ ≤ B := by rw [div_le_iff₀ hA]; linarith

/-- If every last position is open to both players, the two best scores have product at least
`dot w t`. -/
lemma product {m : ℕ} (x b : V m) (hb : ∀ j, Last E m b j) (hx : ∀ j, Last E m x j)
    {w t : V 0 → ℝ} (hw : ∀ j, 0 < w j) (ht : ∀ j, 0 < t j) [Nonempty (V 0)] {g h : V 0 → ℝ}
    (hg : ∀ f ∈ H E m x b, dot w f ≤ dot w g) (hh : ∀ f ∈ H E m b x, dot t f ≤ dot t h) :
    dot w t ≤ dot w g * dot t h := by
  obtain ⟨j₀⟩ := ‹Nonempty (V 0)›
  have hj : ∀ j, t j ≤ dot t h := fun j => by simpa [dot_unit] using hh _ (unit_mem b x (hx j))
  have hA : 0 < dot t h := (ht j₀).trans_le (hj j₀)
  have h1 := hg _ (exchange x b t (fun j => (ht j).le) (fun j hj => absurd (hb j) hj) _ hA hh)
  have h2 : dot w (fun j => min 1 (t j / dot t h)) = dot w t / dot t h := by
    generalize dot t h = A at *
    rw [dot, dot, sum_div]
    refine sum_congr rfl fun j _ => ?_
    rw [min_eq_right ((div_le_one hA).2 (hj j)), mul_div_assoc]
  rwa [h2, div_le_iff₀ hA] at h1

end Chase

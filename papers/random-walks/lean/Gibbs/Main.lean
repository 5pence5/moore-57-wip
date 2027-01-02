import Gibbs.Graph

/-! Final statements. -/
namespace Gibbs
open Finset

variable {V : Type*} [Fintype V] [DecidableEq V]
variable {G : SimpleGraph V} {d : ℕ} {b α β : ℝ}

/-- the distance count from any vertex is the first eigenvalue polynomial -/
lemma count_eq (h : IsClassical G d b α β) (hb : 0 < b) (ha : 0 ≤ α) (u : V) (x : ℝ) :
    count G u x = ev (g b α 1 β d) d x := by
  classical
  have hf := rec_Fc (b := b) (α := α) hb ha 0 d β
  rw [Nat.zero_add] at hf
  have hw : ∀ v, adj G (fun _ => (1 : ℝ)) v = th b α β 0 d * 1 := by
    intro v
    have e : adj G (fun _ => (1 : ℝ)) v = _ := nbr_sum h (fun _ => (1 : ℝ)) v v
    rw [e]; simp [bb, th]
  have := congrFun (gibbs_eig h hb ha hw hf x) u
  simpa [count, gibbs, Matrix.mulVec, dotProduct, Fc] using this

lemma params (hb : 1 ≤ b) (ha : 0 ≤ α) (hβ : α * qn b (d - 1) < β) :
    ∀ i < d, α * qn b i < β := by
  intro i hi
  have := (qn_strictMono (show 0 < b by linarith)).monotone (show i ≤ d - 1 by omega)
  nlinarith

lemma psd_iff' (h : IsClassical G d b α β) (hb : 1 ≤ b) (ha : 0 ≤ α)
    (hβ : α * qn b (d - 1) < β) (x : ℝ) :
    (gibbs G x).PosSemidef ↔ ∀ j ≤ d, 0 ≤ (∏ m ∈ range j, (1 - b ^ m * x))
      * ev (g b α (b ^ j) (β - α * qn b j) (d - j)) (d - j) x := by
  have hb0 : 0 < b := by linarith
  rw [psd_iff h hb0 ha (params hb ha hβ)]
  refine forall₂_congr fun j hj => ?_
  have := ev_Fc hb0 ha j (d - j) β x
  rw [show j + (d - j) = d by omega] at this
  rw [this]

lemma G_pos (hb : 1 ≤ b) (ha : 0 ≤ α) (hβ : α * qn b (d - 1) < β) {x : ℝ} (hx : 0 ≤ x)
    {j : ℕ} (hj : j ≤ d) : 0 < ev (g b α (b ^ j) (β - α * qn b j) (d - j)) (d - j) x := by
  have hb0 : 0 < b := by linarith
  have gp : ∀ i ≤ d - j, 0 < g b α (b ^ j) (β - α * qn b j) (d - j) i := by
    intro i hi
    apply g_pos hb0 ha _ i hi
    intro l hl
    have h1 := params hb ha hβ (j + l) (by omega)
    have h2 : qn b (j + l) = qn b j + b ^ j * qn b l := by
      clear hl h1
      induction l with
      | zero => simp
      | succ l ih => rw [← Nat.add_assoc, qn_succ', ih, qn_succ', pow_add]; ring
    rw [h2] at h1; linarith
  rw [ev, sum_range_succ']
  apply add_pos_of_nonneg_of_pos
  · apply sum_nonneg
    intro i hi
    have := gp (i + 1) (by have := mem_range.mp hi; omega)
    positivity
  · rw [g_zero]; simp

/-- **`x ≥ 0`.** -/
theorem psd_nonneg (h : IsClassical G d b α β) (hd : 0 < d) (hb : 1 ≤ b) (ha : 0 ≤ α)
    (hβ : α * qn b (d - 1) < β) {x : ℝ} (hx : 0 ≤ x) :
    (gibbs G x).PosSemidef ↔ (x ≤ 1 / b ^ (d - 1) ∨ ∃ m < d, x = 1 / b ^ m) := by
  have hb0 : 0 < b := by linarith
  rw [psd_iff' h hb ha hβ]
  have : (∀ j ≤ d, 0 ≤ (∏ m ∈ range j, (1 - b ^ m * x))
      * ev (g b α (b ^ j) (β - α * qn b j) (d - j)) (d - j) x)
      ↔ ∀ j ≤ d, 0 ≤ ∏ m ∈ range j, (1 - b ^ m * x) :=
    forall₂_congr fun j hj => mul_nonneg_iff_of_pos_right (G_pos hb ha hβ hx hj)
  rw [this, prod_signs hb hd]
  apply or_congr
  · rw [le_div_iff₀ (by positivity), mul_comm]
  · refine exists_congr fun m => and_congr_right fun _ => ?_
    rw [eq_div_iff (by positivity), mul_comm]

lemma P_pos (hb : 0 < b) {x : ℝ} (hx : x < 0) (j : ℕ) : 0 < ∏ m ∈ range j, (1 - b ^ m * x) := by
  apply prod_pos; intro m _
  have : 0 < b ^ m * (-x) := by have : 0 < -x := by linarith
                                positivity
  linarith

/-- **Main theorem, `α > 0`** (Johnson, Grassmann graphs, ...). There are positive numbers
`r 0 < r 1 < ...` such that `∑_v y ^ dist u v = ∏ (1 + y / r k)` for every vertex `u`, and
`x ^ dist` is positive semidefinite exactly for `-r 0 ≤ x ≤ b^-(d-1)` and the points `b^-m`. -/
theorem main_pos (h : IsClassical G d b α β) (hd : 0 < d) (hb : 1 ≤ b) (ha : 0 < α)
    (hβ : α * qn b (d - 1) < β) :
    ∃ r : ℕ → ℝ, (∀ k < d, 0 < r k) ∧ (∀ k, k + 1 < d → r k < r (k + 1)) ∧
      (∀ u y, count G u y = ∏ k ∈ range d, (1 + y / r k)) ∧
      ∀ x, (gibbs G x).PosSemidef ↔
        ((-r 0 ≤ x ∧ x ≤ 1 / b ^ (d - 1)) ∨ ∃ m < d, x = 1 / b ^ m) := by
  have hb0 : 0 < b := by linarith
  obtain ⟨D, rfl⟩ : ∃ D, d = D + 1 := ⟨d - 1, by omega⟩
  obtain ⟨σ, H, hs⟩ := chain hb ha D 1 β one_pos (by simpa using hβ)
  have r0 : 0 < -σ 0 := by linarith [H.neg 0 (by omega)]
  refine ⟨fun k => -σ k, fun k hk => by linarith [H.neg k hk],
    fun k hk => by linarith [H.anti k hk], fun u y => ?_, fun x => ?_⟩
  · rw [count_eq h hb0 ha.le, H.prod]
    apply prod_congr rfl; intro k _; rw [div_neg]; ring
  · rcases le_or_gt 0 x with hx | hx
    · rw [psd_nonneg h hd hb ha.le hβ hx]
      constructor
      · rintro (h1 | h1)
        · exact Or.inl ⟨by linarith, h1⟩
        · exact Or.inr h1
      · rintro (h1 | h1)
        · exact Or.inl h1.2
        · exact Or.inr h1
    · rw [psd_iff' h hb ha.le hβ]
      have e : (∀ j ≤ D + 1, 0 ≤ (∏ m ∈ range j, (1 - b ^ m * x))
          * ev (g b α (b ^ j) (β - α * qn b j) (D + 1 - j)) (D + 1 - j) x) ↔ σ 0 ≤ x := by
        rw [hs x hx]
        refine forall₂_congr fun j hj => ?_
        rw [mul_nonneg_iff_of_pos_left (P_pos hb0 hx j), mul_one, mul_one]
      rw [e, neg_neg]
      constructor
      · intro h1
        exact Or.inl ⟨h1, hx.le.trans (by positivity)⟩
      · rintro (h1 | ⟨m, _, h1⟩)
        · exact h1.1
        · have : 0 < 1 / b ^ m := by positivity
          linarith

/-- **Main theorem, `α = 0`** (Hamming, dual polar, forms graphs, ...). -/
theorem main_zero (h : IsClassical G d b 0 β) (hd : 0 < d) (hb : 1 ≤ b) (hβ : 0 < β) :
    (∀ u y, count G u y = ∏ l ∈ range d, (1 + b ^ l * β * y)) ∧
      ∀ x, (gibbs G x).PosSemidef ↔
        ((-(1 / (b ^ (d - 1) * β)) ≤ x ∧ x ≤ 1 / b ^ (d - 1)) ∨
          (∃ m < d, x = 1 / b ^ m) ∨ ∃ m < d, x = -(1 / (b ^ m * β))) := by
  have hb0 : 0 < b := by linarith
  have hβ' : 0 * qn b (d - 1) < β := by simpa using hβ
  refine ⟨fun u y => by rw [count_eq h hb0 le_rfl, ev_g_zero hb0 hβ], fun x => ?_⟩
  rcases le_or_gt 0 x with hx | hx
  · rw [psd_nonneg h hd hb le_rfl hβ' hx]
    have n : ∀ m : ℕ, 0 < 1 / (b ^ m * β) := fun m => by positivity
    constructor
    · rintro (h1 | h1)
      · exact Or.inl ⟨by linarith [n (d - 1)], h1⟩
      · exact Or.inr (Or.inl h1)
    · rintro (h1 | h1 | ⟨m, _, h1⟩)
      · exact Or.inl h1.2
      · exact Or.inr h1
      · linarith [n m]
  · rw [psd_iff' h hb le_rfl hβ']
    have e : (∀ j ≤ d, 0 ≤ (∏ m ∈ range j, (1 - b ^ m * x))
        * ev (g b 0 (b ^ j) (β - 0 * qn b j) (d - j)) (d - j) x)
        ↔ ∀ j ≤ d, 0 ≤ ∏ l ∈ range j, (1 - b ^ l * (-(β * x))) := by
      have e1 : ∀ j ≤ d, (0 ≤ (∏ m ∈ range j, (1 - b ^ m * x))
          * ev (g b 0 (b ^ j) (β - 0 * qn b j) (d - j)) (d - j) x)
          ↔ 0 ≤ ∏ l ∈ range (d - j), (1 - b ^ l * (-(β * x))) := by
        intro j _
        rw [mul_nonneg_iff_of_pos_left (P_pos hb0 hx j), zero_mul, sub_zero, ev_g_zero hb0 hβ]
        have : ∀ l : ℕ, 1 + b ^ l * β * x = 1 - b ^ l * (-(β * x)) := by intro l; ring
        rw [prod_congr rfl fun l _ => this l]
      constructor
      · intro h1 j hj
        have := (e1 (d - j) (by omega)).mp (h1 _ (by omega))
        rwa [show d - (d - j) = j by omega] at this
      · intro h1 j hj
        exact (e1 j hj).mpr (h1 _ (by omega))
    rw [e, prod_signs hb hd]
    have p : ∀ m : ℕ, 0 < b ^ m := fun m => by positivity
    have a1 : b ^ (d - 1) * (-(β * x)) ≤ 1 ↔ -(1 / (b ^ (d - 1) * β)) ≤ x := by
      have q := mul_pos (p (d - 1)) hβ
      rw [neg_le, le_div_iff₀ q]
      constructor <;> intro h1 <;> linarith
    have a2 : ∀ m : ℕ, b ^ m * (-(β * x)) = 1 ↔ x = -(1 / (b ^ m * β)) := by
      intro m
      have q := mul_pos (p m) hβ
      rw [← neg_eq_iff_eq_neg, eq_div_iff q.ne']
      constructor <;> intro h1 <;> linarith
    rw [a1]
    simp only [a2]
    constructor
    · rintro (h1 | h1)
      · exact Or.inl ⟨h1, hx.le.trans (by positivity)⟩
      · exact Or.inr (Or.inr h1)
    · rintro (h1 | ⟨m, _, h1⟩ | h1)
      · exact Or.inl h1.1
      · have : 0 < 1 / b ^ m := by positivity
        linarith
      · exact Or.inr h1

/-- In every case the distance count is a product of real linear factors: the distance from `u`
to a uniformly random vertex is distributed as a sum of `d` independent yes/no variables. -/
theorem coin_tosses (h : IsClassical G d b α β) (hd : 0 < d) (hb : 1 ≤ b) (ha : 0 ≤ α)
    (hβ : α * qn b (d - 1) < β) :
    ∃ p : ℕ → ℝ, (∀ k < d, 0 < p k ∧ p k < 1) ∧
      ∀ u y, count G u y / Fintype.card V = ∏ k ∈ range d, (1 - p k + p k * y) := by
  have key : ∃ s : ℕ → ℝ, (∀ k < d, 0 < s k) ∧ ∀ u y, count G u y = ∏ k ∈ range d, (1 + s k * y) := by
    rcases ha.eq_or_lt with h0 | h0
    · subst h0
      have hβ : 0 < β := by simpa using hβ
      refine ⟨fun l => b ^ l * β, fun k _ => ?_, (main_zero h hd hb hβ).1⟩
      have : 0 < b := by linarith
      positivity
    · obtain ⟨r, r0, -, hr, -⟩ := main_pos h hd hb h0 hβ
      refine ⟨fun k => 1 / r k, fun k hk => by have := r0 k hk; positivity, fun u y => ?_⟩
      rw [hr]; apply prod_congr rfl; intros; ring
  obtain ⟨s, s0, hs⟩ := key
  refine ⟨fun k => s k / (1 + s k), fun k hk => ?_, fun u y => ?_⟩
  · have := s0 k hk
    exact ⟨by positivity, by rw [div_lt_one (by positivity)]; linarith⟩
  · have c : (Fintype.card V : ℝ) = ∏ k ∈ range d, (1 + s k) := by
      have := hs u 1
      simpa [count] using this
    rw [hs, c, ← prod_div_distrib]
    apply prod_congr rfl; intro k hk
    have := s0 k (mem_range.mp hk)
    have : 1 + s k ≠ 0 := by positivity
    field_simp; ring

end Gibbs

#print axioms Gibbs.main_pos
#print axioms Gibbs.main_zero
#print axioms Gibbs.coin_tosses

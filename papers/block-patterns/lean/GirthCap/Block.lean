import GirthCap.Basic
import GirthCap.Core

/-! **Block theorem.** A graph without 4-cycles whose vertices split into `O(√n)` blocks, such that
the pattern of blocks has no closed walk of length 3, has `2e ≤ (1/√2 + o(1)) n^{3/2}`. -/

open Finset Matrix

namespace GirthCap

/-- The matrix inequality with explicit quantifiers. With `ρ = (∑ B) / n^{3/2}` and
`trace B³ ≤ τ n^{3/2}` it says `2ρ³ ≤ ρ + τ + o(1)`. -/
theorem core_tri (C a ε : ℝ) (hC : 0 < C) (ha : 0 ≤ a) (hε : 0 < ε) : ∃ N : ℕ,
    ∀ (V : Type*) [Fintype V] [DecidableEq V], N ≤ Fintype.card V → ∀ (B : Matrix V V ℝ) (τ ρ : ℝ),
      B.IsSymm → (∀ x y, 0 ≤ B x y) → (∀ x y, |(B ^ 2) x y| ≤ C) → 0 ≤ τ →
      trace (B ^ 3) ≤ τ * (Fintype.card V * √(Fintype.card V)) →
      (∀ X : Finset V, ∑ x, (B *ᵥ fun y => if y ∈ X then 1 else 0) x ^ 2 ≤
        (#X : ℝ) ^ 2 + a * √(Fintype.card V) * #X) →
      ∑ x, ∑ y, B x y = ρ * (Fintype.card V * √(Fintype.card V)) →
      2 * ρ ^ 3 ≤ ρ + τ + ε := by
  -- `e` is the error allowed in the energy, `M` bounds the top eigenvalue over `√n`
  set M : ℝ := C + 1 with hM
  have hM0 : 0 < M := by positivity
  set e : ℝ := min (ε / (6 * M)) 1 with he
  have he0 : 0 < e := by positivity
  have he1 : e * (6 * M) ≤ ε := (le_div_iff₀ (by positivity)).1 (min_le_left _ _)
  have he2 : e ≤ 1 := min_le_right _ _
  set δ : ℝ := min (ε / (2 * C)) (1 / 2) with hδ
  have hδ0 : 0 < δ := by positivity
  have hδ1 : δ * C ≤ ε / 2 := by
    have : δ * (2 * C) ≤ ε := (le_div_iff₀ (by positivity)).1 (min_le_left _ _)
    linarith
  set K : ℕ := ⌈(1 + e) / e⌉₊ + 2 with hK
  have hK1 : (1 + e) / e ≤ (K : ℝ) ^ 2 := by
    have h1 : (1 + e) / e ≤ K := (Nat.le_ceil _).trans (by push_cast [hK]; linarith)
    have h2 : (2 : ℝ) ≤ K := by push_cast [hK]; linarith [Nat.cast_nonneg (α := ℝ) ⌈(1 + e) / e⌉₊]
    nlinarith
  set T : ℕ := (2 * (⌈C * K / δ ^ 2⌉₊ + 1) + 1) ^ ⌊C / δ ^ 2⌋₊ with hT
  refine ⟨⌈(T * a / e) ^ 2⌉₊ + 1, ?_⟩
  intro V _ _ hN B τ ρ hS h0 hsq hτ htri hE hρ
  by_cases hρs : ρ ≤ 7 / 10
  · have hV : 0 < Fintype.card V := by omega
    have hρ0 : 0 ≤ ρ := by
      have : 0 ≤ ∑ x, ∑ y, B x y := sum_nonneg fun x _ => sum_nonneg fun y _ => h0 x y
      rw [hρ] at this
      have hn0 : 0 < (Fintype.card V : ℝ) := Nat.cast_pos.2 hV
      exact nonneg_of_mul_nonneg_left this (by positivity)
    have : ρ ^ 2 ≤ 1 / 2 := by nlinarith
    have h : ρ * ρ ^ 2 ≤ ρ * (1 / 2) := mul_le_mul_of_nonneg_left this hρ0
    have h' : ρ ^ 3 = ρ * ρ ^ 2 := by ring
    linarith
  push Not at hρs
  obtain ⟨θ, F, h1, h2, h3⟩ := spec B hS
  have hV : 0 < Fintype.card V := by omega
  have : Nonempty V := Fintype.card_pos_iff.1 hV
  obtain ⟨i₀, hi₀⟩ := Finite.exists_max θ
  have hm := mean_le h2 h3 hi₀
  rw [hρ] at hm
  have tr2 := trace_pow_eq h1 h2 h3 2
  set n : ℝ := (Fintype.card V : ℝ) with hn
  have hn0 : 0 < n := Nat.cast_pos.2 hV
  have hr : 0 < √n := Real.sqrt_pos.2 hn0
  have hr2 : √n * √n = n := Real.mul_self_sqrt hn0.le
  have hTn : T * a * √n ≤ e * n := by
    have : (T * a / e) ^ 2 ≤ n := (Nat.le_ceil _).trans (by
      rw [hn]; exact_mod_cast (Nat.le_succ _).trans hN)
    have : T * a / e ≤ √n := Real.le_sqrt_of_sq_le this
    have := (div_le_iff₀ he0).1 this
    nlinarith
  obtain ⟨t, ht⟩ : ∃ t, θ i₀ = t * √n := ⟨θ i₀ / √n, by field_simp⟩
  have htρ : ρ ≤ t := by
    rw [ht] at hm
    have : (n * √n) * ρ ≤ (n * √n) * t := by linarith
    exact le_of_mul_le_mul_left this (by positivity)
  have ht0 : 0 < t := by linarith
  have htM : t ≤ M := by
    have a1 : θ i₀ ^ 2 ≤ C * n := by
      calc θ i₀ ^ 2 ≤ ∑ i, θ i ^ 2 := single_le_sum (fun i _ => sq_nonneg (θ i)) (mem_univ i₀)
        _ = ∑ x, (B ^ 2) x x := tr2.symm
        _ ≤ ∑ _x : V, C := sum_le_sum fun x _ => (le_abs_self _).trans (hsq x x)
        _ = _ := by simp [hn, mul_comm]
    have a2 : θ i₀ ^ 2 = n * t ^ 2 := by rw [ht, mul_pow, sq √n, hr2]; ring
    have a3 : t ^ 2 ≤ C := le_of_mul_le_mul_left (by linarith : n * t ^ 2 ≤ n * C) hn0
    nlinarith
  have hδ2 : δ ≤ 1 / 2 := min_le_right _ _
  have top := top_le h1 h2 h3 h0 hδ0 hsq htri i₀ hi₀ (by
    rw [ht]; exact mul_le_mul_of_nonneg_right (by linarith) hr.le)
  have en := large_energy h1 h2 h3 hC hδ0 (Δ := a * √n) (by positivity) hV hsq hE K (by omega)
  rw [← hT, ← hn] at en
  rw [← hn] at top
  set E := ∑ i with δ * √n ≤ |θ i|, θ i ^ 2
  have hE0 : 0 ≤ E := sum_nonneg fun _ _ => sq_nonneg _
  have hE1 : E ≤ (1 + e) * ((1 + e) * n) := by
    have hk : 1 / (1 + e) ≤ 1 - 1 / (K : ℝ) ^ 2 := by
      have : 1 / (K : ℝ) ^ 2 ≤ e / (1 + e) := by
        have := one_div_le_one_div_of_le (by positivity) hK1; rwa [one_div_div] at this
      have h4 : 1 / (1 + e) = 1 - e / (1 + e) := by field_simp; ring
      linarith
    have : 1 / (1 + e) * E ≤ (1 + e) * n := by
      have := mul_le_mul_of_nonneg_right hk hE0
      have h5 : (T : ℝ) * (a * √n) = T * a * √n := by ring
      linarith
    rw [one_div, inv_mul_le_iff₀ (by positivity)] at this
    exact this
  have hE2 : E ≤ (1 + 3 * e) * n := by
    have : (1 + e) * (1 + e) ≤ 1 + 3 * e := by nlinarith
    have := mul_le_mul_of_nonneg_right this hn0.le
    linarith
  have h6 : 2 * t ^ 3 ≤ t * (1 + 3 * e) + δ * C + τ := by
    have h7 := mul_le_mul_of_nonneg_left hE2 (by positivity : 0 ≤ t * √n)
    rw [ht] at top
    have h8 : 2 * (t * √n) ^ 3 = (n * √n) * (2 * t ^ 3) := by
      calc _ = 2 * t ^ 3 * ((√n * √n) * √n) := by ring
        _ = _ := by rw [hr2]; ring
    have h9 : (n * √n) * (2 * t ^ 3) ≤ (n * √n) * (t * (1 + 3 * e) + δ * C + τ) := by
      rw [← h8]; linarith
    exact le_of_mul_le_mul_left h9 (by positivity)
  have h7 : t * e ≤ M * e := mul_le_mul_of_nonneg_right htM he0.le
  have h8 : 2 * ρ ^ 3 - ρ ≤ 2 * t ^ 3 - t := by
    have a1 : 0 ≤ t - ρ := by linarith
    have a2 : (1 : ℝ) ≤ 2 * (t ^ 2 + t * ρ + ρ ^ 2) := by nlinarith
    have a3 := mul_le_mul_of_nonneg_left a2 a1
    have a4 : (t - ρ) * (2 * (t ^ 2 + t * ρ + ρ ^ 2)) = 2 * t ^ 3 - 2 * ρ ^ 3 := by ring
    linarith
  linarith

variable {V : Type*} [Fintype V] [DecidableEq V]

section average
variable {ι : Type*} [DecidableEq ι] (f : V → ι)

/-- Size of the block of `x`. -/
def bs (x : V) : ℝ := #(univ.filter fun z => f z = f x)

/-- Averaging over blocks. -/
noncomputable def avg : Matrix V V ℝ := Matrix.of fun x y => if f y = f x then (bs f x)⁻¹ else 0

omit [DecidableEq V] in
theorem bs_pos (x : V) : 0 < bs f x := by
  unfold bs; exact_mod_cast card_pos.2 ⟨x, by simp⟩

omit [DecidableEq V] in
theorem bs_congr {x y : V} (h : f y = f x) : bs f y = bs f x := by unfold bs; rw [h]

omit [DecidableEq V] in
theorem avg_symm : (avg f)ᵀ = avg f := by
  ext x y
  simp only [avg, transpose_apply, of_apply]
  by_cases h : f y = f x
  · simp [h, bs_congr f h]
  · simp [h, Ne.symm h]

omit [DecidableEq V] in
theorem avg_sq : avg f * avg f = avg f := by
  ext x y
  rw [Matrix.mul_apply]
  simp only [avg, of_apply]
  by_cases h : f y = f x
  · have : ∀ z, (if f z = f x then (bs f x)⁻¹ else 0) * (if f y = f z then (bs f z)⁻¹ else 0)
        = if f z = f x then (bs f x)⁻¹ * (bs f x)⁻¹ else 0 := fun z => by
      by_cases hz : f z = f x
      · simp [hz, h, bs_congr f hz]
      · simp [hz]
    rw [ite_eq_left h, sum_congr rfl fun z _ => this z, ← sum_filter, sum_const, nsmul_eq_mul]
    have := (bs_pos f x).ne'
    change bs f x * _ = _
    field_simp
  · rw [ite_eq_right h]
    refine sum_eq_zero fun z _ => ?_
    by_cases hz : f z = f x
    · have : ¬ f y = f z := fun h' => h (h'.trans hz)
      simp [this]
    · simp [hz]

theorem avg_contract (w : V → ℝ) : ∑ x, (avg f *ᵥ w) x ^ 2 ≤ ∑ x, w x ^ 2 := by
  have h1 : (avg f *ᵥ w) ⬝ᵥ (avg f *ᵥ w) = w ⬝ᵥ (avg f *ᵥ w) := by
    conv_rhs => rw [← avg_sq f, ← mulVec_mulVec, dotProduct_mulVec, ← mulVec_transpose, avg_symm]
  have h2 : 0 ≤ ∑ x, (w x - (avg f *ᵥ w) x) ^ 2 := sum_nonneg fun _ _ => sq_nonneg _
  have h3 : ∑ x, (w x - (avg f *ᵥ w) x) ^ 2
      = w ⬝ᵥ w - 2 * (w ⬝ᵥ (avg f *ᵥ w)) + (avg f *ᵥ w) ⬝ᵥ (avg f *ᵥ w) := by
    simp only [dotProduct, mul_sum, ← sum_sub_distrib, ← sum_add_distrib]
    exact sum_congr rfl fun _ _ => by ring
  have h4 : ∑ x, (avg f *ᵥ w) x ^ 2 = (avg f *ᵥ w) ⬝ᵥ (avg f *ᵥ w) := by simp [dotProduct, sq]
  have h5 : ∑ x, w x ^ 2 = w ⬝ᵥ w := by simp [dotProduct, sq]
  rw [h4, h5]; linarith

omit [DecidableEq V] in
theorem avg_row (x : V) : ∑ y, avg f x y = 1 := by
  simp only [avg, of_apply]
  rw [← sum_filter, sum_const, nsmul_eq_mul]
  exact mul_inv_cancel₀ (bs_pos f x).ne'

omit [DecidableEq V] in
theorem avg_nonneg (x y : V) : 0 ≤ avg f x y := by
  simp only [avg, of_apply]; split_ifs
  · exact inv_nonneg.2 (bs_pos f x).le
  · exact le_rfl
end average

section graph
variable (G : SimpleGraph V) [DecidableRel G.Adj]

/-- Two-path count for weights between 0 and 1. -/
theorem weight_pairs (hC : ∀ u v, u ≠ v → #(univ.filter fun z => G.Adj z u ∧ G.Adj z v) ≤ 1)
    {Δ : ℝ} (hΔ : ∀ v, (G.degree v : ℝ) ≤ Δ) (h : V → ℝ) (h0 : ∀ x, 0 ≤ h x) (h1 : ∀ x, h x ≤ 1) :
    ∑ z, (G.adjMatrix ℝ *ᵥ h) z ^ 2 ≤ (∑ x, h x) ^ 2 + Δ * ∑ x, h x := by
  have e1 : ∑ z, (G.adjMatrix ℝ *ᵥ h) z ^ 2
      = ∑ u, ∑ v, h u * h v * #(univ.filter fun z => G.Adj z u ∧ G.Adj z v) := by
    have : ∀ u v, h u * h v * (#(univ.filter fun z => G.Adj z u ∧ G.Adj z v) : ℝ)
        = ∑ z, (G.adjMatrix ℝ z u * h u) * (G.adjMatrix ℝ z v * h v) := fun u v => by
      rw [card_filter, Nat.cast_sum, mul_sum]
      refine sum_congr rfl fun z _ => ?_
      by_cases a : G.Adj z u <;> by_cases b : G.Adj z v <;> simp [a, b]
    simp only [this]
    rw [sum_congr rfl fun u _ => sum_comm, sum_comm]
    refine sum_congr rfl fun z _ => ?_
    rw [sq, mulVec, dotProduct, sum_mul_sum]
  have e2 : (∑ x, h x) ^ 2 + Δ * ∑ x, h x
      = ∑ u, ∑ v, (h u * h v + if u = v then Δ * h u else 0) := by
    rw [sq, sum_mul_sum, mul_sum, ← sum_add_distrib]
    exact sum_congr rfl fun u _ => by rw [sum_add_distrib]; simp
  rw [e1, e2]
  refine sum_le_sum fun u _ => sum_le_sum fun v _ => ?_
  have hp := mul_nonneg (h0 u) (h0 v)
  by_cases e : u = v
  · subst e
    have hd : (#(univ.filter fun z => G.Adj z u ∧ G.Adj z u) : ℝ) = G.degree u := by
      rw [← G.card_neighborFinset_eq_degree]; congr 2; ext z; simp [G.adj_comm]
    rw [hd, ite_eq_left rfl]
    have a := mul_le_mul_of_nonneg_left (hΔ u) hp
    have b : h u * h u * Δ ≤ h u * Δ := by
      have : 0 ≤ Δ := (Nat.cast_nonneg _).trans (hΔ u)
      nlinarith [mul_nonneg (mul_nonneg (h0 u) this) (sub_nonneg.2 (h1 u))]
    nlinarith
  · have : (#(univ.filter fun z => G.Adj z u ∧ G.Adj z v) : ℝ) ≤ 1 := by exact_mod_cast hC u v e
    simp only [e, ite_false]
    nlinarith

/-- Averages of the adjacency matrix satisfy the hypotheses of `core_bound`. -/
theorem block_regular
    (hC : ∀ u v, u ≠ v → #(univ.filter fun z => G.Adj z u ∧ G.Adj z v) ≤ 1)
    {Δ s₀ : ℝ} (hΔ : ∀ v, (G.degree v : ℝ) ≤ Δ) (hΔ0 : 0 ≤ Δ) (hs₀ : 0 < s₀)
    {ι : Type*} [DecidableEq ι] (f : V → ι)
    (hb : ∀ x, s₀ ≤ bs f x ∨ ∀ y, f y = f x → ∀ z, ¬ G.Adj z y) :
    ∃ B : Matrix V V ℝ, B = avg f * G.adjMatrix ℝ * avg f ∧ B.IsSymm ∧ (∀ x y, 0 ≤ B x y) ∧
      (∀ x y, |(B ^ 2) x y| ≤ 1 + Δ / s₀)  ∧
      (∀ X : Finset V, ∑ x, (B *ᵥ fun y => if y ∈ X then 1 else 0) x ^ 2 ≤
        (#X : ℝ) ^ 2 + Δ * #X) ∧
      ∑ x, ∑ y, B x y = ∑ v, (G.degree v : ℝ) := by
  set P := avg f
  set A := G.adjMatrix ℝ
  have hA0 : ∀ x y, 0 ≤ A x y := fun x y => by
    simp only [A, SimpleGraph.adjMatrix_apply]; split_ifs <;> norm_num
  have hPc : ∀ y, ∑ x, P x y = 1 := fun y => by
    rw [← avg_row f y]
    exact sum_congr rfl fun x _ => by rw [← transpose_apply (M := avg f), avg_symm]
  have hB : ∀ w, (P * A * P) *ᵥ w = P *ᵥ (A *ᵥ (P *ᵥ w)) := fun w => by
    rw [mulVec_mulVec, mulVec_mulVec, Matrix.mul_assoc]
  have hsym : (P * A * P).IsSymm := by
    rw [IsSymm, transpose_mul, transpose_mul, avg_symm, SimpleGraph.transpose_adjMatrix,
      Matrix.mul_assoc]
  have hPsum : ∀ w : V → ℝ, ∑ x, (P *ᵥ w) x = ∑ x, w x := fun w => by
    simp only [mulVec, dotProduct]
    rw [sum_comm]
    exact sum_congr rfl fun y _ => by rw [← sum_mul, hPc, one_mul]
  have h0 : ∀ x y, 0 ≤ (P * A * P) x y := fun x y => by
    rw [Matrix.mul_apply]
    refine sum_nonneg fun z _ => mul_nonneg ?_ (avg_nonneg f _ _)
    rw [Matrix.mul_apply]
    exact sum_nonneg fun w _ => mul_nonneg (avg_nonneg f _ _) (hA0 _ _)
  have hcol : ∀ x, ∑ z, (P * A * P) z x ^ 2 ≤ 1 + Δ / s₀ := fun x => by
    let q : V → ℝ := fun y => if f y = f x then 1 else 0
    have hp : (fun z => (P * A * P) z x) = P *ᵥ (A *ᵥ ((bs f x)⁻¹ • q)) := by
      have : (bs f x)⁻¹ • q = P *ᵥ Pi.single x 1 := by
        ext y
        simp only [P, avg, q, mulVec_single_one, Matrix.col_apply, of_apply, Pi.smul_apply, smul_eq_mul]
        by_cases h : f y = f x
        · simp [h, bs_congr f h]
        · simp [h, Ne.symm h]
      rw [this, ← hB]; ext z; simp [mulVec_single_one, Matrix.col_apply]
    have hs := bs_pos f x
    have e : ∑ z, (P * A * P) z x ^ 2 ≤ ∑ z, (A *ᵥ ((bs f x)⁻¹ • q)) z ^ 2 := by
      have := avg_contract f (A *ᵥ ((bs f x)⁻¹ • q))
      rw [← hp] at this; exact this
    have e2 : ∑ z, (A *ᵥ ((bs f x)⁻¹ • q)) z ^ 2 = ((bs f x)⁻¹) ^ 2 * ∑ z, (A *ᵥ q) z ^ 2 := by
      rw [mulVec_smul, mul_sum]
      exact sum_congr rfl fun z _ => by rw [Pi.smul_apply, smul_eq_mul, mul_pow]
    rw [e2] at e
    refine e.trans ?_
    rcases hb x with h | h
    · have w := weight_pairs G hC hΔ q (fun y => by simp only [q]; split_ifs <;> norm_num)
        (fun y => by simp only [q]; split_ifs <;> norm_num)
      have hq : ∑ y, q y = bs f x := by simp [q, bs]
      rw [hq] at w
      calc _ ≤ ((bs f x)⁻¹) ^ 2 * (bs f x ^ 2 + Δ * bs f x) :=
            mul_le_mul_of_nonneg_left w (by positivity)
        _ = 1 + Δ / bs f x := by field_simp
        _ ≤ _ := by gcongr
    · have : A *ᵥ q = 0 := by
        ext z
        simp only [mulVec, dotProduct, q, Pi.zero_apply]
        refine sum_eq_zero fun y _ => ?_
        by_cases hy : f y = f x
        · simp [A, h y hy z]
        · simp [hy]
      rw [this]; simp; positivity
  refine ⟨P * A * P, rfl, hsym, h0, ?_, ?_, ?_⟩
  · intro x y
    rw [sq, Matrix.mul_apply]
    have a := hcol x
    have b := hcol y
    calc |∑ z, (P * A * P) x z * (P * A * P) z y|
        ≤ ∑ z, ((P * A * P) z x ^ 2 + (P * A * P) z y ^ 2) / 2 := by
          refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun z _ => ?_)
          rw [← hsym.apply x z, abs_le]
          constructor <;> nlinarith [sq_nonneg ((P * A * P) z x - (P * A * P) z y),
            sq_nonneg ((P * A * P) z x + (P * A * P) z y)]
      _ ≤ _ := by rw [← sum_div, sum_add_distrib]; linarith
  · intro X
    let q : V → ℝ := fun y => if y ∈ X then 1 else 0
    have hq0 : ∀ y, 0 ≤ q y := fun y => by simp only [q]; split_ifs <;> norm_num
    have hq1 : ∀ y, q y ≤ 1 := fun y => by simp only [q]; split_ifs <;> norm_num
    have hX : ∑ y, q y = #X := by simp [q]
    change ∑ x, ((P * A * P) *ᵥ q) x ^ 2 ≤ _
    rw [hB]
    refine (avg_contract f _).trans ?_
    have := weight_pairs G hC hΔ (P *ᵥ q)
      (fun x => sum_nonneg fun y _ => mul_nonneg (avg_nonneg f _ _) (hq0 y))
      (fun x => by
        calc ∑ y, P x y * q y ≤ ∑ y, P x y := sum_le_sum fun y _ =>
              mul_le_of_le_one_right (avg_nonneg f _ _) (hq1 y)
          _ = 1 := avg_row f x)
    rwa [hPsum, hX] at this
  · have e1 : ∑ x, ∑ y, (P * A * P) x y = ∑ x, ((P * A * P) *ᵥ fun _ => 1) x := by
      simp [mulVec, dotProduct]
    have e2 : P *ᵥ (fun _ => (1 : ℝ)) = fun _ => 1 := by
      ext x; simpa [mulVec, dotProduct] using avg_row f x
    rw [e1, hB, hPsum, e2]
    exact sum_congr rfl fun v _ => by
      simp [A, mulVec, dotProduct, SimpleGraph.adjMatrix_apply, ← G.card_neighborFinset_eq_degree,
        SimpleGraph.neighborFinset_eq_filter]

/-- If the pattern of blocks has no closed 3-walk, the trace of the cube is zero. -/
theorem trace_zero {ι : Type*} [DecidableEq ι] (f : V → ι)
    (hT : ∀ u v u' v' u'' v'', G.Adj u v → G.Adj u' v' → G.Adj u'' v'' →
      f v = f u' → f v' = f u'' → f v'' = f u → False) :
    trace ((avg f * G.adjMatrix ℝ * avg f) ^ 3) = 0 := by
  set P := avg f
  set A := G.adjMatrix ℝ
  have hne : ∀ x y, (P * A * P) x y ≠ 0 → ∃ u v, G.Adj u v ∧ f u = f x ∧ f v = f y := by
    intro x y h
    by_contra hcon
    push Not at hcon
    refine h ?_
    rw [Matrix.mul_apply]
    refine sum_eq_zero fun v _ => ?_
    rw [Matrix.mul_apply, sum_mul]
    refine sum_eq_zero fun u _ => ?_
    by_cases h1 : f u = f x
    · by_cases h2 : f y = f v
      · have : ¬ G.Adj u v := fun h3 => hcon u v h3 h1 h2.symm
        simp [A, this]
      · simp [P, avg, h2]
    · simp [P, avg, h1]
  rw [pow_succ, sq, trace]
  refine sum_eq_zero fun x _ => ?_
  rw [diag_apply, Matrix.mul_apply]
  refine sum_eq_zero fun z _ => ?_
  rw [Matrix.mul_apply, sum_mul]
  refine sum_eq_zero fun y _ => ?_
  by_contra h
  have h1 := mul_ne_zero_iff.1 h
  have h2 := mul_ne_zero_iff.1 h1.1
  obtain ⟨u, v, a, a1, a2⟩ := hne _ _ h2.1
  obtain ⟨u', v', b, b1, b2⟩ := hne _ _ h2.2
  obtain ⟨u'', v'', c, c1, c2⟩ := hne _ _ h1.2
  exact hT u v u' v' u'' v'' a b c (a2.trans b1.symm) (b2.trans c1.symm) (c2.trans a1.symm)

end graph
end GirthCap

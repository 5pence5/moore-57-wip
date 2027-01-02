import GirthCap.Spectral

/-! The matrix inequality behind the block theorem. -/

open Finset Matrix

namespace GirthCap

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Perron: if `B ≥ 0` is symmetric and `Θ` bounds every eigenvalue from above, then
`|wᵀBw| ≤ Θ |w|²`. -/
theorem perron {B F : Matrix V V ℝ} {θ : V → ℝ} (h1 : F * Fᵀ = 1) (h2 : Fᵀ * F = 1)
    (h3 : F * B = diagonal θ * F) (h0 : ∀ x y, 0 ≤ B x y) {Θ : ℝ} (hΘ : ∀ i, θ i ≤ Θ) (i : V) :
    |θ i| ≤ Θ := by
  have up : ∀ w : V → ℝ, w ⬝ᵥ (B *ᵥ w) ≤ Θ * ∑ x, w x ^ 2 := fun w => by
    rw [form_eq h2 h3, ← norm_eq h2 w, mul_sum]
    exact sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (hΘ i) (sq_nonneg _)
  have e1 : (F i) ⬝ᵥ (F i) = 1 := by
    have := congrFun (congrFun h1 i) i
    simpa [Matrix.mul_apply, dotProduct] using this
  have e2 : (F i) ⬝ᵥ (B *ᵥ (F i)) = θ i := by
    have hs : B *ᵥ (F i) = F i ᵥ* Bᵀ := (vecMul_transpose _ _).symm
    have : F i ᵥ* B = θ i • F i := by
      ext x; have := congrFun (congrFun h3 i) x
      rw [diagonal_mul, Matrix.mul_apply] at this
      simpa [vecMul, dotProduct] using this
    rw [dotProduct_mulVec, this, smul_dotProduct, e1]; simp
  have := up fun x => |F i x|
  have l : |θ i| ≤ (fun x => |F i x|) ⬝ᵥ (B *ᵥ fun x => |F i x|) := by
    rw [← e2]
    simp only [dotProduct, mulVec]
    refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun x _ => ?_)
    rw [abs_mul]
    refine mul_le_mul_of_nonneg_left ((abs_sum_le_sum_abs _ _).trans (sum_le_sum fun y _ => ?_)) (abs_nonneg _)
    rw [abs_mul, abs_of_nonneg (h0 x y)]
  have e3 : ∑ x, |F i x| ^ 2 = 1 := by simpa [dotProduct, sq] using e1
  rw [e3, mul_one] at this
  exact l.trans this

/-- Mean entry is at most the largest eigenvalue. -/
theorem mean_le {B F : Matrix V V ℝ} {θ : V → ℝ} (h2 : Fᵀ * F = 1)
    (h3 : F * B = diagonal θ * F) {Θ : ℝ} (hΘ : ∀ i, θ i ≤ Θ) :
    ∑ x, ∑ y, B x y ≤ Θ * Fintype.card V := by
  have := form_eq h2 h3 (fun _ => 1)
  have h : ∑ i, θ i * (F *ᵥ fun _ => 1) i ^ 2 ≤ ∑ i, Θ * (F *ᵥ fun _ => (1:ℝ)) i ^ 2 :=
    sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (hΘ i) (sq_nonneg _)
  rw [← this, ← mul_sum, norm_eq h2] at h
  simpa [dotProduct, mulVec] using h

/-- Bound for entries of an eigenvector. -/
theorem entry_le {B F : Matrix V V ℝ} {θ : V → ℝ} (h1 : F * Fᵀ = 1)
    (h3 : F * B = diagonal θ * F) {C : ℝ} (hsq : ∀ x y, |(B ^ 2) x y| ≤ C) (i x : V) :
    θ i ^ 2 * |F i x| ≤ C * √(Fintype.card V) := by
  have h : F * B ^ 2 = diagonal (θ ^ 2) * F := by
    rw [sq, ← Matrix.mul_assoc, h3, Matrix.mul_assoc, h3, ← Matrix.mul_assoc, diagonal_mul_diagonal]
    congr 2; ext i; simp [sq]
  have hx := congrFun (congrFun h i) x
  rw [diagonal_mul, Matrix.mul_apply] at hx
  have e1 : ∑ x, F i x ^ 2 = 1 := by
    have := congrFun (congrFun h1 i) i
    simpa [Matrix.mul_apply, sq] using this
  have hC : 0 ≤ C := (abs_nonneg _).trans (hsq x x)
  have cs : ∑ y, |F i y| ≤ √(Fintype.card V) := by
    refine Real.le_sqrt_of_sq_le ?_
    have := sq_sum_le_card_mul_sum_sq (s := (univ : Finset V)) (f := fun y => |F i y|)
    simpa [e1] using this
  calc θ i ^ 2 * |F i x| = |∑ y, F i y * (B ^ 2) y x| := by
        rw [hx, abs_mul]; simp
    _ ≤ ∑ y, |F i y| * C := (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun y _ => by
        rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hsq y x) (abs_nonneg _))
    _ = C * ∑ y, |F i y| := by rw [← sum_mul, mul_comm]
    _ ≤ _ := mul_le_mul_of_nonneg_left cs hC

/-- The large eigenvalues carry energy at most `n + TΔ` up to a factor near 1, where `T` is a number
of cells that does not depend on `n`. -/
theorem large_energy {B F : Matrix V V ℝ} {θ : V → ℝ} (h1 : F * Fᵀ = 1) (h2 : Fᵀ * F = 1)
    (h3 : F * B = diagonal θ * F) {C Δ δ : ℝ} (_hC : 0 < C) (hδ : 0 < δ) (hΔ : 0 ≤ Δ)
    (hV : 0 < Fintype.card V) (hsq : ∀ x y, |(B ^ 2) x y| ≤ C)
    (hE : ∀ X : Finset V, ∑ x, (B *ᵥ fun y => if y ∈ X then 1 else 0) x ^ 2 ≤ (#X : ℝ) ^ 2 + Δ * #X)
    (K : ℕ) (hK : 2 ≤ K) :
    (1 - 1 / (K : ℝ) ^ 2) * ∑ i with δ * √(Fintype.card V) ≤ |θ i|, θ i ^ 2 ≤
      Fintype.card V + ((2 * (⌈C * K / δ ^ 2⌉₊ + 1) + 1) ^ ⌊C / δ ^ 2⌋₊ : ℕ) * Δ := by
  set n : ℝ := (Fintype.card V : ℝ) with hn
  have hn0 : 0 < n := Nat.cast_pos.2 hV
  have hr : 0 < √n := Real.sqrt_pos.2 hn0
  have hr2 : √n ^ 2 = n := Real.sq_sqrt hn0.le
  have hK0 : (0 : ℝ) < K := by exact_mod_cast (by omega : 0 < K)
  set L : Finset V := univ.filter fun i => δ * √n ≤ |θ i| with hL
  have hθ : ∀ i ∈ L, δ ^ 2 * n ≤ θ i ^ 2 := fun i hi => by
    have : δ * √n ≤ |θ i| := (mem_filter.1 hi).2
    calc δ ^ 2 * n = (δ * √n) ^ 2 := by rw [mul_pow, hr2]
      _ ≤ |θ i| ^ 2 := pow_le_pow_left₀ (by positivity) this 2
      _ = _ := sq_abs _
  -- number of large eigenvalues
  have htr : ∑ i, θ i ^ 2 ≤ C * n := by
    rw [← trace_pow_eq h1 h2 h3 2, trace]
    calc ∑ x, (B ^ 2) x x ≤ ∑ _x : V, C := sum_le_sum fun x _ => (le_abs_self _).trans (hsq x x)
      _ = _ := by simp [hn, mul_comm]
  have hcard : #L ≤ ⌊C / δ ^ 2⌋₊ := by
    refine Nat.le_floor ((le_div_iff₀ (by positivity)).2 ?_)
    have : (#L : ℝ) * (δ ^ 2 * n) ≤ C * n := by
      rw [← nsmul_eq_mul]
      exact (card_nsmul_le_sum _ _ _ hθ).trans
        ((sum_le_univ_sum_of_nonneg fun _ => sq_nonneg _).trans htr)
    nlinarith
  -- cells
  set m : ℕ := ⌈C * K / δ ^ 2⌉₊ + 1 with hm
  let c : V → V → ℤ := fun x i => if i ∈ L then ⌊F i x * √n * K⌋ else 0
  have hF : ∀ i ∈ L, ∀ x, |F i x * √n * K| ≤ C * K / δ ^ 2 := fun i hi x => by
    have a := entry_le h1 h3 hsq i x
    have b := mul_le_mul_of_nonneg_right (hθ i hi) (abs_nonneg (F i x))
    have : δ ^ 2 * (|F i x| * √n) ≤ C := by
      have : √n * (δ ^ 2 * (|F i x| * √n)) ≤ √n * C := by
        calc _ = δ ^ 2 * √n ^ 2 * |F i x| := by ring
          _ ≤ _ := by rw [hr2]; linarith
      exact le_of_mul_le_mul_left this hr
    rw [abs_mul, abs_mul, abs_of_pos hr, abs_of_pos hK0, le_div_iff₀ (by positivity)]
    nlinarith
  have hcm : ∀ x, c x ∈ Fintype.piFinset fun i => if i ∈ L then Icc (-(m : ℤ)) m else {0} := fun x => by
    rw [Fintype.mem_piFinset]; intro i
    by_cases hi : i ∈ L
    · simp only [c, hi, ite_true, mem_Icc]
      have a := abs_le.1 (hF i hi x)
      have b := Nat.le_ceil (C * K / δ ^ 2)
      constructor
      · rw [Int.le_floor]; push_cast [hm]; linarith
      · have : (⌊F i x * √n * K⌋ : ℝ) ≤ (m : ℤ) := (Int.floor_le _).trans (by push_cast [hm]; linarith)
        exact_mod_cast this
    · simp [c, hi]
  set 𝒯 := univ.image c
  have hT : #𝒯 ≤ (2 * m + 1) ^ ⌊C / δ ^ 2⌋₊ := by
    calc #𝒯 ≤ #(Fintype.piFinset fun i => if i ∈ L then Icc (-(m : ℤ)) m else {0}) :=
          card_le_card (image_subset_iff.2 fun x _ => hcm x)
      _ = ∏ i, if i ∈ L then (2 * m + 1) else 1 := by
          rw [Fintype.card_piFinset]
          refine prod_congr rfl fun i _ => ?_
          split_ifs
          · rw [Int.card_Icc]; omega
          · simp
      _ = (2 * m + 1) ^ #L := by rw [prod_ite_mem, univ_inter, prod_const]
      _ ≤ _ := Nat.pow_le_pow_right (by omega) hcard
  let X : (V → ℤ) → Finset V := fun t => univ.filter fun x => c x = t
  have hsum : ∀ g : V → ℝ, ∑ t ∈ 𝒯, ∑ x ∈ X t, g x = ∑ x, g x := fun g =>
    sum_fiberwise_of_maps_to (fun x _ => mem_image_of_mem c (mem_univ x)) g
  have hXn : ∑ t ∈ 𝒯, (#(X t) : ℝ) = n := by have := hsum fun _ => 1; simpa [hn] using this
  have hX0 : ∀ t ∈ 𝒯, (0 : ℝ) < #(X t) := fun t ht => by
    obtain ⟨x, _, hx⟩ := mem_image.1 ht
    exact_mod_cast card_pos.2 ⟨x, mem_filter.2 ⟨mem_univ _, hx⟩⟩
  -- eigenvectors are nearly constant on cells
  have hv : ∀ i ∈ L, 1 - 1 / (K : ℝ) ^ 2 ≤ ∑ t ∈ 𝒯, (∑ x ∈ X t, F i x) ^ 2 / #(X t) := fun i hi => by
    have e1 : ∑ x, F i x ^ 2 = 1 := by
      have := congrFun (congrFun h1 i) i
      simpa [Matrix.mul_apply, sq] using this
    have h : ∀ t ∈ 𝒯, ∑ x ∈ X t, F i x ^ 2 ≤
        (∑ x ∈ X t, F i x) ^ 2 / #(X t) + #(X t) * (1 / (√n * K)) ^ 2 := fun t _ =>
      var_le _ _ fun x hx y hy => by
        have hx' := congrFun (mem_filter.1 hx).2 i
        have hy' := congrFun (mem_filter.1 hy).2 i
        simp only [c, hi, ite_true] at hx' hy'
        have := Int.abs_sub_lt_one_of_floor_eq_floor (hx'.trans hy'.symm)
        rw [← sub_mul, ← sub_mul, abs_mul, abs_mul, abs_of_pos hr, abs_of_pos hK0] at this
        rw [le_div_iff₀ (by positivity)]; linarith
    have := sum_le_sum h
    rw [hsum, e1, sum_add_distrib, ← sum_mul, hXn] at this
    have e : n * (1 / (√n * K)) ^ 2 = 1 / (K : ℝ) ^ 2 := by
      rw [div_pow, mul_pow, hr2]; field_simp
    linarith
  calc (1 - 1 / (K : ℝ) ^ 2) * ∑ i ∈ L, θ i ^ 2
      ≤ ∑ i ∈ L, θ i ^ 2 * ∑ t ∈ 𝒯, (∑ x ∈ X t, F i x) ^ 2 / #(X t) := by
        rw [mul_sum]; exact sum_le_sum fun i hi => by
          rw [mul_comm]; exact mul_le_mul_of_nonneg_left (hv i hi) (sq_nonneg _)
    _ ≤ ∑ i, θ i ^ 2 * ∑ t ∈ 𝒯, (∑ x ∈ X t, F i x) ^ 2 / #(X t) :=
        sum_le_univ_sum_of_nonneg fun _ => by positivity
    _ = ∑ t ∈ 𝒯, (∑ i, θ i ^ 2 * (F *ᵥ fun y => if y ∈ X t then 1 else 0) i ^ 2) / #(X t) := by
        simp only [mul_sum, sum_div]
        rw [sum_comm]
        refine sum_congr rfl fun t _ => sum_congr rfl fun i _ => ?_
        have : (F *ᵥ fun y => if y ∈ X t then (1 : ℝ) else 0) i = ∑ x ∈ X t, F i x := by
          simp [mulVec, dotProduct]
        rw [this]; ring
    _ ≤ ∑ t ∈ 𝒯, ((#(X t) : ℝ) + Δ) := sum_le_sum fun t ht => by
        rw [energy_eq h2 h3, div_le_iff₀ (hX0 t ht)]
        linarith [hE (X t)]
    _ = n + #𝒯 * Δ := by rw [sum_add_distrib, hXn]; simp
    _ ≤ _ := by
        have : (#𝒯 : ℝ) ≤ ((2 * m + 1) ^ ⌊C / δ ^ 2⌋₊ : ℕ) := by exact_mod_cast hT
        have := mul_le_mul_of_nonneg_right this hΔ
        linarith

/-- The largest eigenvalue `Θ` satisfies `2Θ³ ≤ Θ·E + δ C n^{3/2} + τ`, where
`E` is the energy of the large eigenvalues and `τ` bounds the trace of `B³`. -/
theorem top_le {B F : Matrix V V ℝ} {θ : V → ℝ} (h1 : F * Fᵀ = 1) (h2 : Fᵀ * F = 1)
    (h3 : F * B = diagonal θ * F) (h0 : ∀ x y, 0 ≤ B x y) {C δ : ℝ} (hδ : 0 < δ)
    (hsq : ∀ x y, |(B ^ 2) x y| ≤ C) {τ : ℝ} (htri : trace (B ^ 3) ≤ τ) (i₀ : V) (hi₀ : ∀ i, θ i ≤ θ i₀)
    (hbig : δ * √(Fintype.card V) ≤ θ i₀) :
    2 * θ i₀ ^ 3 ≤ θ i₀ * ∑ i with δ * √(Fintype.card V) ≤ |θ i|, θ i ^ 2
      + δ * C * (Fintype.card V * √(Fintype.card V)) + τ := by
  set n : ℝ := (Fintype.card V : ℝ) with hn
  set Θ := θ i₀
  have hP := perron h1 h2 h3 h0 hi₀
  have hΘ0 : 0 ≤ Θ := (abs_nonneg _).trans (hP i₀)
  have htr : ∑ i, θ i ^ 2 ≤ C * n := by
    rw [← trace_pow_eq h1 h2 h3 2, trace]
    calc ∑ x, (B ^ 2) x x ≤ ∑ _x : V, C := sum_le_sum fun x _ => (le_abs_self _).trans (hsq x x)
      _ = _ := by simp [hn, mul_comm]
  rw [trace_pow_eq h1 h2 h3] at htri
  have hrn : 0 ≤ δ * √n := by positivity
  -- termwise lower bound for the cubes
  have key : ∀ i, (if i = i₀ then 2 * Θ ^ 3 else 0) - Θ * (if δ * √n ≤ |θ i| then θ i ^ 2 else 0)
      - δ * √n * θ i ^ 2 ≤ θ i ^ 3 := by
    intro i
    have hi := abs_le.1 (hP i)
    have hs := sq_nonneg (θ i)
    by_cases e : i = i₀
    · subst e
      have : δ * √n ≤ |Θ| := hbig.trans (le_abs_self _)
      simp only [ite_true]
      rw [ite_eq_left this]
      have := mul_nonneg hrn hs
      nlinarith
    · rw [ite_eq_right e]
      split_ifs with h
      · nlinarith [mul_nonneg hrn hs, mul_nonneg hs (by linarith : 0 ≤ θ i + Θ)]
      · have := abs_lt.1 (not_le.1 h)
        nlinarith [mul_nonneg hs (by linarith : 0 ≤ θ i + δ * √n)]
  have := sum_le_sum fun i (_ : i ∈ univ) => key i
  rw [sum_sub_distrib, sum_sub_distrib, ← mul_sum, ← mul_sum, sum_ite_eq' univ i₀, ← sum_filter] at this
  simp only [mem_univ, ite_true] at this
  have a := mul_le_mul_of_nonneg_left htr hrn
  have b : δ * √n * (C * n) = δ * C * (n * √n) := by ring
  linarith

end GirthCap

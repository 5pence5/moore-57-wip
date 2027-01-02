import Mathlib

/-! Sign averaging (Khintchine type) for symmetric real matrices. -/
open Matrix Finset
namespace HamExp
set_option linter.unusedSectionVars false
set_option linter.unusedDecidableInType false
variable {n ι : Type*} [Fintype n] [DecidableEq n] [Fintype ι] [DecidableEq ι]

/-- two-term rearrangement inequality -/
lemma pow_mix (x y : ℝ) (q r : ℕ) (h : Even (q + r)) :
    x ^ q * y ^ r + x ^ r * y ^ q ≤ x ^ (q + r) + y ^ (q + r) := by
  have key : ∀ a b : ℝ, 0 ≤ a → 0 ≤ b → a ^ q * b ^ r + a ^ r * b ^ q ≤ a ^ (q+r) + b ^ (q+r) := by
    intro a b ha hb
    have : 0 ≤ (a ^ q - b ^ q) * (a ^ r - b ^ r) := by
      rcases le_total a b with hab | hab
      · exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.2 (pow_le_pow_left₀ ha hab _))
          (sub_nonpos.2 (pow_le_pow_left₀ ha hab _))
      · exact mul_nonneg (sub_nonneg.2 (pow_le_pow_left₀ hb hab _))
          (sub_nonneg.2 (pow_le_pow_left₀ hb hab _))
    rw [pow_add, pow_add]; nlinarith
  have h1 := key |x| |y| (abs_nonneg _) (abs_nonneg _)
  rw [h.pow_abs, h.pow_abs] at h1
  have h2 : x ^ q * y ^ r ≤ |x| ^ q * |y| ^ r := by
    rw [← abs_pow, ← abs_pow, ← abs_mul]; exact le_abs_self _
  have h3 : x ^ r * y ^ q ≤ |x| ^ r * |y| ^ q := by
    rw [← abs_pow, ← abs_pow, ← abs_mul]; exact le_abs_self _
  linarith

/-- spectral form of a symmetric real matrix -/
lemma exists_diag {X : Matrix n n ℝ} (hX : X.IsSymm) :
    ∃ (U : Matrix n n ℝ) (l : n → ℝ), U * Uᵀ = 1 ∧ Uᵀ * U = 1 ∧ X = U * diagonal l * Uᵀ := by
  have hH : X.IsHermitian := by rw [Matrix.IsHermitian, conjTranspose_eq_transpose_of_trivial]; exact hX
  refine ⟨(hH.eigenvectorUnitary : Matrix n n ℝ), hH.eigenvalues, ?_, ?_, ?_⟩
  · have := Unitary.coe_mul_star_self hH.eigenvectorUnitary
    simpa [star_eq_conjTranspose] using this
  · have := Unitary.coe_star_mul_self hH.eigenvectorUnitary
    simpa [star_eq_conjTranspose] using this
  · have := hH.spectral_theorem
    simpa [Unitary.conjStarAlgAut_apply, star_eq_conjTranspose, Function.comp_def] using this

lemma diag_pow {X U : Matrix n n ℝ} {l : n → ℝ} (h2 : Uᵀ * U = 1)
    (h1 : U * Uᵀ = 1) (hX : X = U * diagonal l * Uᵀ) (q : ℕ) :
    X ^ q = U * diagonal (fun i => l i ^ q) * Uᵀ := by
  induction q with
  | zero => simp [h1]
  | succ q ih =>
    rw [pow_succ, ih, hX]
    calc _ = U * diagonal (fun i => l i ^ q) * (Uᵀ * U) * diagonal l * Uᵀ := by
            simp only [Matrix.mul_assoc]
      _ = _ := by
            rw [h2, Matrix.mul_one, Matrix.mul_assoc U, diagonal_mul_diagonal]; simp [pow_succ]

/-- the trace of `A f(X) A g(Y)` in the two eigenbases -/
lemma trace_two {A U W : Matrix n n ℝ} (hA : A.IsSymm) (f g : n → ℝ) :
    trace (A * (U * diagonal f * Uᵀ) * A * (W * diagonal g * Wᵀ))
      = ∑ u, ∑ v, f u * g v * (Uᵀ * A * W) u v ^ 2 := by
  have e : trace (A * (U * diagonal f * Uᵀ) * A * (W * diagonal g * Wᵀ))
      = trace ((Uᵀ * A * W)ᵀ * diagonal f * (Uᵀ * A * W) * diagonal g) := by
    have : A * (U * diagonal f * Uᵀ) * A * (W * diagonal g * Wᵀ)
        = (A * U * diagonal f * Uᵀ * A * W * diagonal g) * Wᵀ := by simp only [Matrix.mul_assoc]
    rw [this, trace_mul_comm]
    congr 1
    simp only [transpose_mul, transpose_transpose, hA.eq, Matrix.mul_assoc]
  rw [e, sum_comm]
  simp only [trace, diag_apply, mul_diagonal]
  refine sum_congr rfl fun v _ => ?_
  rw [Matrix.mul_apply, sum_mul]
  refine sum_congr rfl fun u _ => ?_
  rw [mul_diagonal, transpose_apply]; ring

lemma trace_mix {A X Y : Matrix n n ℝ} (hA : A.IsSymm) (hX : X.IsSymm) (hY : Y.IsSymm)
    (q r : ℕ) (h : Even (q + r)) :
    trace (A * X ^ q * A * Y ^ r) + trace (A * X ^ r * A * Y ^ q)
      ≤ trace (A * A * X ^ (q + r)) + trace (A * A * Y ^ (q + r)) := by
  obtain ⟨U, l, hU1, hU2, hU⟩ := exists_diag hX
  obtain ⟨W, m, hW1, hW2, hW⟩ := exists_diag hY
  have px := diag_pow hU2 hU1 hU
  have py := diag_pow hW2 hW1 hW
  have t1 : trace (A * A * X ^ (q+r)) = trace (A * X ^ (q+r) * A * Y ^ 0) := by
    rw [pow_zero, Matrix.mul_one, trace_mul_comm (A * X ^ (q+r)) A, Matrix.mul_assoc]
  have t2 : trace (A * A * Y ^ (q+r)) = trace (A * X ^ 0 * A * Y ^ (q+r)) := by
    rw [pow_zero, Matrix.mul_one]
  rw [t1, t2]
  simp only [px, py, trace_two hA]
  rw [← sum_add_distrib, ← sum_add_distrib]
  refine sum_le_sum fun u _ => ?_
  rw [← sum_add_distrib, ← sum_add_distrib]
  refine sum_le_sum fun v _ => ?_
  have := mul_le_mul_of_nonneg_right (pow_mix (l u) (m v) q r h) (sq_nonneg ((Uᵀ * A * W) u v))
  simp only [pow_zero]; linarith

/-- signs -/
def sg (b : Bool) : ℝ := if b then 1 else -1
@[simp] lemma sg_sq (b : Bool) : sg b * sg b = 1 := by cases b <;> simp [sg]
@[simp] lemma sg_not (b : Bool) : sg (!b) = - sg b := by cases b <;> simp [sg]

def flip (i : ι) (e : ι → Bool) : ι → Bool := Function.update e i (!(e i))
lemma flip_flip (i : ι) (e : ι → Bool) : flip i (flip i e) = e := by
  funext j; by_cases h : j = i
  · subst h; simp [flip]
  · simp [flip, h]
def flipE (i : ι) : (ι → Bool) ≃ (ι → Bool) := ⟨flip i, flip i, flip_flip i, flip_flip i⟩

def S (A : ι → Matrix n n ℝ) (e : ι → Bool) : Matrix n n ℝ := ∑ i, sg (e i) • A i

omit [Fintype n] [DecidableEq n] in
lemma S_symm {A : ι → Matrix n n ℝ} (hA : ∀ i, (A i).IsSymm) (e) : (S A e).IsSymm := by
  simp only [S, Matrix.IsSymm, transpose_sum, transpose_smul, (hA _).eq]

omit [Fintype n] [DecidableEq n] in
lemma S_flip (A : ι → Matrix n n ℝ) (i : ι) (e : ι → Bool) :
    S A e - S A (flip i e) = (2 * sg (e i)) • A i := by
  rw [S, S, ← sum_sub_distrib, Finset.sum_eq_single i]
  · simp only [flip, Function.update_self, sg_not]; rw [← sub_smul]; congr 1; ring
  · intro j _ h; simp [flip, h]
  · simp

lemma pow_sub_pow_tele (X Y : Matrix n n ℝ) (k : ℕ) :
    X ^ k - Y ^ k = ∑ q ∈ range k, X ^ q * (X - Y) * Y ^ (k - 1 - q) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [sum_range_succ]
    have : ∀ q ∈ range k, X ^ q * (X - Y) * Y ^ (k + 1 - 1 - q)
        = X ^ q * (X - Y) * Y ^ (k - 1 - q) * Y := by
      intro q hq; rw [mem_range] at hq
      rw [show k + 1 - 1 - q = (k - 1 - q) + 1 by omega, pow_succ]; simp only [Matrix.mul_assoc]
    rw [sum_congr rfl this, ← Finset.sum_mul, ← ih]
    simp [pow_succ]; noncomm_ring

/-- one step: the flip average of `ε_i tr (A_i X^(2p+1))`. -/
lemma flip_step {A : ι → Matrix n n ℝ} (hA : ∀ i, (A i).IsSymm) (i : ι) (e : ι → Bool) (p : ℕ) :
    sg (e i) * trace (A i * S A e ^ (2*p+1)) + sg (flip i e i) * trace (A i * S A (flip i e) ^ (2*p+1))
      ≤ (2*p+1) * (trace (A i * A i * S A e ^ (2*p)) + trace (A i * A i * S A (flip i e) ^ (2*p))) := by
  set X := S A e
  set Y := S A (flip i e)
  have hX : X.IsSymm := S_symm hA e
  have hY : Y.IsSymm := S_symm hA _
  have hs : sg (flip i e i) = - sg (e i) := by simp [flip]
  have h1 : sg (e i) * trace (A i * X ^ (2*p+1)) + sg (flip i e i) * trace (A i * Y ^ (2*p+1))
      = 2 * ∑ q ∈ range (2*p+1), trace (A i * X ^ q * A i * Y ^ (2*p - q)) := by
    rw [hs]
    have : sg (e i) * trace (A i * X ^ (2*p+1)) + -sg (e i) * trace (A i * Y ^ (2*p+1))
        = sg (e i) * trace (A i * (X ^ (2*p+1) - Y ^ (2*p+1))) := by
      rw [Matrix.mul_sub, trace_sub]; ring
    rw [this, pow_sub_pow_tele, S_flip, Matrix.mul_sum, trace_sum, mul_sum, mul_sum]
    refine sum_congr rfl fun q _ => ?_
    rw [show 2*p+1-1-q = 2*p-q by omega]
    simp only [Matrix.mul_smul, Matrix.smul_mul, trace_smul, smul_eq_mul, Matrix.mul_assoc]
    have := sg_sq (e i)
    linear_combination (2 * trace (A i * (X ^ q * (A i * Y ^ (2 * p - q))))) * this
  rw [h1]
  have h2 : ∑ q ∈ range (2*p+1), trace (A i * X ^ q * A i * Y ^ (2*p - q))
      = ∑ q ∈ range (2*p+1), trace (A i * X ^ (2*p-q) * A i * Y ^ q) := by
    rw [← sum_range_reflect]
    refine sum_congr rfl fun q hq => ?_
    rw [mem_range] at hq
    rw [show 2*p+1-1-q = 2*p-q by omega, show 2*p-(2*p-q) = q by omega]
  rw [two_mul]; nth_rewrite 2 [h2]
  rw [← sum_add_distrib]
  refine (sum_le_card_nsmul _ _ (trace (A i * A i * X ^ (2*p)) + trace (A i * A i * Y ^ (2*p))) ?_).trans ?_
  · intro q hq; rw [mem_range] at hq
    have := trace_mix (hA i) hX hY q (2*p-q) (by rw [show q + (2*p-q) = 2*p by omega]; simp)
    rwa [show q + (2*p-q) = 2*p by omega] at this
  · rw [card_range, nsmul_eq_mul]; push_cast; exact le_rfl

/-- **Recursion.** -/
theorem trace_rec {A : ι → Matrix n n ℝ} (hA : ∀ i, (A i).IsSymm) (p : ℕ) :
    ∑ e : ι → Bool, trace (S A e ^ (2*p+2))
      ≤ (2*p+1) * ∑ e : ι → Bool, trace ((∑ i, A i * A i) * S A e ^ (2*p)) := by
  have h1 : ∀ e : ι → Bool, trace (S A e ^ (2*p+2))
      = ∑ i, sg (e i) * trace (A i * S A e ^ (2*p+1)) := by
    intro e
    rw [show 2*p+2 = (2*p+1)+1 by ring, pow_succ']
    nth_rewrite 1 [S]
    rw [Finset.sum_mul, trace_sum]; simp
  have h2 : ∀ e : ι → Bool, trace ((∑ i, A i * A i) * S A e ^ (2*p))
      = ∑ i, trace (A i * A i * S A e ^ (2*p)) := by
    intro e; rw [Finset.sum_mul, trace_sum]
  simp only [h1, h2]
  rw [sum_comm, sum_comm (s := univ (α := ι → Bool)), mul_sum]
  refine sum_le_sum fun i _ => ?_
  have a1 := (flipE i).sum_comp (fun e => sg (e i) * trace (A i * S A e ^ (2*p+1)))
  have a2 := (flipE i).sum_comp (fun e => trace (A i * A i * S A e ^ (2*p)))
  have := sum_le_sum fun e (_ : e ∈ (univ : Finset (ι → Bool))) => flip_step hA i e p
  rw [sum_add_distrib, ← mul_sum, sum_add_distrib] at this
  simp only [flipE, Equiv.coe_fn_mk] at a1 a2
  rw [a1, a2] at this
  linarith

/-- quadratic form -/
def qf (V : Matrix n n ℝ) (x : n → ℝ) : ℝ := x ⬝ᵥ (V *ᵥ x)

lemma trace_mul_gram_le {V B : Matrix n n ℝ} {s : ℝ} (hV : ∀ x, qf V x ≤ s * (x ⬝ᵥ x)) :
    trace (V * (Bᵀ * B)) ≤ s * trace (Bᵀ * B) := by
  have h1 : trace (V * (Bᵀ * B)) = ∑ i, qf V (B i) := by
    rw [← Matrix.mul_assoc, trace_mul_comm, ← Matrix.mul_assoc]
    refine sum_congr rfl fun i _ => ?_
    rw [diag_apply, Matrix.mul_assoc, Matrix.mul_apply]
    simp only [qf, dotProduct, mulVec, Matrix.mul_apply, transpose_apply]
  have h2 : trace (Bᵀ * B) = ∑ i, B i ⬝ᵥ B i := by
    rw [trace_mul_comm]; rfl
  rw [h1, h2, mul_sum]
  exact sum_le_sum fun i _ => hV _

/-- **Moment bound.** -/
theorem trace_moment {A : ι → Matrix n n ℝ} (hA : ∀ i, (A i).IsSymm) {s : ℝ} (hs : 0 ≤ s)
    (hV : ∀ x, qf (∑ i, A i * A i) x ≤ s * (x ⬝ᵥ x)) (P p : ℕ) (hp : p ≤ P) :
    ∑ e : ι → Bool, trace (S A e ^ (2*p))
      ≤ (2 * P * s) ^ p * (Fintype.card n * 2 ^ Fintype.card ι) := by
  induction p with
  | zero => simp [mul_comm]
  | succ p ih =>
    have hg : ∀ e : ι → Bool, S A e ^ (2*p) = (S A e ^ p)ᵀ * (S A e ^ p) := by
      intro e; rw [transpose_pow, (S_symm hA e).eq, two_mul, pow_add]
    have hnn : 0 ≤ ∑ e : ι → Bool, trace (S A e ^ (2*p)) := by
      refine sum_nonneg fun e _ => ?_
      rw [hg, trace_mul_comm]
      exact sum_nonneg fun i _ => by
        rw [diag_apply, Matrix.mul_apply]
        exact sum_nonneg fun j _ => by rw [transpose_apply]; exact mul_self_nonneg _
    have h0 := trace_rec hA p
    have h1 : ∑ e : ι → Bool, trace ((∑ i, A i * A i) * S A e ^ (2*p))
        ≤ s * ∑ e : ι → Bool, trace (S A e ^ (2*p)) := by
      rw [mul_sum]
      refine sum_le_sum fun e _ => ?_
      rw [hg]; exact trace_mul_gram_le hV
    have hP : (2*p+1 : ℝ) ≤ 2 * P := by
      have : (p:ℝ) + 1 ≤ P := by exact_mod_cast hp
      linarith
    calc _ ≤ (2*p+1) * (s * ∑ e : ι → Bool, trace (S A e ^ (2*p))) := by
          refine h0.trans (mul_le_mul_of_nonneg_left h1 (by positivity))
      _ ≤ (2*P) * (s * ∑ e : ι → Bool, trace (S A e ^ (2*p))) :=
          mul_le_mul_of_nonneg_right hP (mul_nonneg hs hnn)
      _ ≤ (2*P) * (s * ((2 * P * s) ^ p * (Fintype.card n * 2 ^ Fintype.card ι))) := by
          gcongr; exact ih (by omega)
      _ = _ := by ring

/-- if some quadratic form value of `X` exceeds `t`, the trace of `X^(2p)` exceeds `t^(2p)` -/
lemma trace_gt {X : Matrix n n ℝ} (hX : X.IsSymm) {t : ℝ} (ht : 0 ≤ t) {p : ℕ} (hp : p ≠ 0)
    (h : ∃ x, t * (x ⬝ᵥ x) < |qf X x|) : t ^ (2*p) < trace (X ^ (2*p)) := by
  obtain ⟨U, l, hU1, hU2, hU⟩ := exists_diag hX
  have htr : trace (X ^ (2*p)) = ∑ i, l i ^ (2*p) := by
    rw [diag_pow hU2 hU1 hU, trace_mul_comm, ← Matrix.mul_assoc, hU2, Matrix.one_mul, trace_diagonal]
  rw [htr]
  by_contra hc
  rw [not_lt] at hc
  have hl : ∀ i, |l i| ≤ t := by
    intro i
    have h1 : l i ^ (2*p) ≤ t ^ (2*p) :=
      (single_le_sum (f := fun i => l i ^ (2*p)) (fun i _ => (even_two_mul p).pow_nonneg _) (mem_univ i)).trans hc
    rw [← (even_two_mul p).pow_abs] at h1
    exact le_of_pow_le_pow_left₀ (by omega) ht h1
  obtain ⟨x, hx⟩ := h
  have e1 : qf X x = ∑ i, l i * (Uᵀ *ᵥ x) i ^ 2 := by
    have : qf X x = (Uᵀ *ᵥ x) ⬝ᵥ (diagonal l *ᵥ (Uᵀ *ᵥ x)) := by
      rw [qf, hU, ← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec, ← mulVec_transpose]
    rw [this, dotProduct]
    exact sum_congr rfl fun i _ => by rw [mulVec_diagonal]; ring
  have e2 : x ⬝ᵥ x = ∑ i, (Uᵀ *ᵥ x) i ^ 2 := by
    have : (Uᵀ *ᵥ x) ⬝ᵥ (Uᵀ *ᵥ x) = x ⬝ᵥ x := by
      rw [dotProduct_mulVec, vecMul_transpose, mulVec_mulVec, hU1, one_mulVec]
    rw [← this, dotProduct]; exact sum_congr rfl fun i _ => by ring
  rw [e1, e2, mul_sum] at hx
  refine absurd hx (not_lt.2 ((abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i _ => ?_)))
  rw [abs_mul, abs_of_nonneg (sq_nonneg ((Uᵀ *ᵥ x) i))]
  exact mul_le_mul_of_nonneg_right (hl i) (sq_nonneg _)

/-- **Good signs exist for many families at once.** With `N` families of symmetric matrices of
size at most `M`, and `M * N < 4 ^ p`, one choice of signs makes every signed sum at most
`√(8 p s_j)`, where `s_j` bounds the sum of squares. -/
theorem exists_signs {J : Type*} [Fintype J] (m : J → Type*) [∀ j, Fintype (m j)]
    [∀ j, DecidableEq (m j)] (A : ∀ j, ι → Matrix (m j) (m j) ℝ) (hA : ∀ j i, (A j i).IsSymm)
    (s : J → ℝ) (hs : ∀ j, 0 < s j) (hV : ∀ j x, qf (∑ i, A j i * A j i) x ≤ s j * (x ⬝ᵥ x))
    (M p : ℕ) (hM : ∀ j, Fintype.card (m j) ≤ M) (hp : M * Fintype.card J < 4 ^ p) (hp0 : p ≠ 0) :
    ∃ e : ι → Bool, ∀ j x, |qf (S (A j) e) x| ≤ √(8 * p * s j) * (x ⬝ᵥ x) := by
  classical
  by_contra hc
  push Not at hc
  have hpp : (0:ℝ) < p := by exact_mod_cast Nat.pos_of_ne_zero hp0
  let w : J → (ι → Bool) → ℝ := fun j e => trace (S (A j) e ^ (2*p)) / (8 * p * s j) ^ p
  have hw0 : ∀ j e, 0 ≤ w j e := by
    intro j e
    have := hs j
    refine div_nonneg ?_ (by positivity)
    have hg : S (A j) e ^ (2*p) = (S (A j) e ^ p)ᵀ * (S (A j) e ^ p) := by
      rw [transpose_pow, (S_symm (hA j) e).eq, two_mul, pow_add]
    rw [hg, trace_mul_comm]
    exact sum_nonneg fun i _ => by
      rw [diag_apply, Matrix.mul_apply]
      exact sum_nonneg fun j _ => by rw [transpose_apply]; exact mul_self_nonneg _
  have h1 : ∀ e : ι → Bool, 1 ≤ ∑ j, w j e := by
    intro e
    obtain ⟨j, x, hx⟩ := hc e
    have hsj := hs j
    have := trace_gt (S_symm (hA j) e) (Real.sqrt_nonneg _) hp0 ⟨x, hx⟩
    rw [pow_mul, Real.sq_sqrt (by positivity)] at this
    refine le_trans ?_ (single_le_sum (f := fun j => w j e) (fun j _ => hw0 j e) (mem_univ j))
    exact (one_le_div (by positivity)).2 this.le
  have h2 : ∀ j, ∑ e, w j e ≤ M * 2 ^ Fintype.card ι / 4 ^ p := by
    intro j
    have hsj := hs j
    have := trace_moment (hA j) hsj.le (hV j) p p le_rfl
    simp only [w]
    rw [← sum_div, div_le_div_iff₀ (by positivity) (by positivity)]
    have hMj : (Fintype.card (m j) : ℝ) ≤ M := by exact_mod_cast hM j
    calc _ ≤ ((2 * p * s j) ^ p * (Fintype.card (m j) * 2 ^ Fintype.card ι)) * 4 ^ p := by gcongr
      _ ≤ ((2 * p * s j) ^ p * (M * 2 ^ Fintype.card ι)) * 4 ^ p := by gcongr
      _ = _ := by rw [show 8 * (p:ℝ) * s j = (2 * p * s j) * 4 by ring, mul_pow _ (4:ℝ)]; ring
  have h3 : (2:ℝ) ^ Fintype.card ι ≤ Fintype.card J * (M * 2 ^ Fintype.card ι / 4 ^ p) := by
    calc (2:ℝ) ^ Fintype.card ι = ∑ _e : ι → Bool, (1:ℝ) := by simp
      _ ≤ ∑ e, ∑ j, w j e := sum_le_sum fun e _ => h1 e
      _ = ∑ j, ∑ e, w j e := sum_comm
      _ ≤ ∑ _j : J, (M * 2 ^ Fintype.card ι / 4 ^ p : ℝ) := sum_le_sum fun j _ => h2 j
      _ = _ := by simp
  have h4 : ((M * Fintype.card J : ℕ) : ℝ) < ((4 ^ p : ℕ) : ℝ) := by exact_mod_cast hp
  push_cast at h4
  have h5 : (Fintype.card J : ℝ) * (M * 2 ^ Fintype.card ι / 4 ^ p)
      = 2 ^ Fintype.card ι * (M * Fintype.card J / 4 ^ p) := by ring
  rw [h5] at h3
  have h6 : (M * Fintype.card J / 4 ^ p : ℝ) < 1 := (div_lt_one (by positivity)).2 h4
  have h7 : (0:ℝ) < 2 ^ Fintype.card ι := by positivity
  nlinarith

end HamExp

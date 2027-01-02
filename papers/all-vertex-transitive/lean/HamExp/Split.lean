import HamExp.Signs

/-! Repeated halving of the rows of a family of matrices. -/
open Matrix Finset
namespace HamExp
set_option linter.unusedSectionVars false
variable {X : Type*} [DecidableEq X]

/-- the rows of `F` in `I` have operator norm at most `v` -/
def NB {Z : Type*} [Fintype Z] (F : X → Z → ℝ) (I : Finset X) (v : ℝ) : Prop :=
  ∀ g : Z → ℝ, ∑ x ∈ I, (∑ z, F x z * g z) ^ 2 ≤ v ^ 2 * ∑ z, g z ^ 2

/-- `ρ = 1/√2` -/
noncomputable def rho : ℝ := √(1/2)
lemma rho_sq : rho ^ 2 = 1/2 := Real.sq_sqrt (by norm_num)
lemma rho_pos : 0 < rho := Real.sqrt_pos.2 (by norm_num)
lemma rho_lt : rho < 3/4 := by
  have := rho_sq; have := rho_pos; nlinarith

lemma dot_self_eq {Z : Type*} [Fintype Z] (g : Z → ℝ) : g ⬝ᵥ g = ∑ z, g z ^ 2 :=
  sum_congr rfl fun _ _ => by ring

lemma qf_sum {Z ι : Type*} [Fintype Z] [Fintype ι] (A : ι → Matrix Z Z ℝ) (g : Z → ℝ) :
    qf (∑ i, A i) g = ∑ i, qf (A i) g := by
  simp only [qf, sum_mulVec, dotProduct_sum]

lemma qf_smul {Z : Type*} [Fintype Z] (r : ℝ) (A : Matrix Z Z ℝ) (g : Z → ℝ) :
    qf (r • A) g = r * qf A g := by
  simp only [qf, smul_mulVec, dotProduct_smul, smul_eq_mul]

lemma qf_sq {Z : Type*} [Fintype Z] {A : Matrix Z Z ℝ} (hA : A.IsSymm) (g : Z → ℝ) :
    qf (A * A) g = ∑ z, (A *ᵥ g) z ^ 2 := by
  rw [qf, ← mulVec_mulVec, dotProduct_mulVec, ← mulVec_transpose, hA.eq, dot_self_eq]

/-- difference of two rank one matrices -/
def dd {Z : Type*} (r s : Z → ℝ) : Matrix Z Z ℝ := vecMulVec r r - vecMulVec s s

lemma dd_symm {Z : Type*} (r s : Z → ℝ) : (dd r s).IsSymm := by
  simp [dd, Matrix.IsSymm, transpose_sub, transpose_vecMulVec]

lemma dd_mulVec {Z : Type*} [Fintype Z] (r s g : Z → ℝ) (z : Z) :
    (dd r s *ᵥ g) z = (∑ z, r z * g z) * r z - (∑ z, s z * g z) * s z := by
  simp only [dd, mulVec, dotProduct, sum_mul]
  rw [← sum_sub_distrib]
  refine sum_congr rfl fun x _ => ?_
  rw [Matrix.sub_apply, vecMulVec_apply, vecMulVec_apply]; ring

lemma dd_qf {Z : Type*} [Fintype Z] (r s g : Z → ℝ) :
    qf (dd r s) g = (∑ z, r z * g z) ^ 2 - (∑ z, s z * g z) ^ 2 := by
  rw [qf, dotProduct]
  simp only [dd_mulVec, mul_sub, sum_sub_distrib]
  have : ∀ r : Z → ℝ, ∑ x, g x * ((∑ z, r z * g z) * r x) = (∑ z, r z * g z) ^ 2 := by
    intro r; rw [sq, mul_sum (s := univ) (a := ∑ z, r z * g z)]
    exact sum_congr rfl fun _ _ => by ring
  rw [this, this]

lemma dd_sq_qf {Z : Type*} [Fintype Z] (r s g : Z → ℝ) {C : ℝ}
    (hr : ∑ z, r z ^ 2 ≤ C) (hs : ∑ z, s z ^ 2 ≤ C) :
    qf (dd r s * dd r s) g ≤ 2 * C * ((∑ z, r z * g z) ^ 2 + (∑ z, s z * g z) ^ 2) := by
  rw [qf_sq (dd_symm r s)]
  simp only [dd_mulVec]
  set a := ∑ z, r z * g z
  set b := ∑ z, s z * g z
  calc _ ≤ ∑ z, (2 * a ^ 2 * r z ^ 2 + 2 * b ^ 2 * s z ^ 2) :=
        sum_le_sum fun z _ => by nlinarith [sq_nonneg (a * r z + b * s z)]
    _ = 2 * a ^ 2 * ∑ z, r z ^ 2 + 2 * b ^ 2 * ∑ z, s z ^ 2 := by
        rw [sum_add_distrib, mul_sum, mul_sum]
    _ ≤ 2 * a ^ 2 * C + 2 * b ^ 2 * C := by gcongr
    _ = _ := by ring

/-- **One halving.** -/
theorem halve {J Λ Z : Type*} [Fintype J] [Fintype Λ] [Fintype Z] [DecidableEq Z] [Nonempty Z]
    (F : J → X → Z → ℝ) (c v : J → ℝ) (hc : ∀ j, 0 < c j) (hv : ∀ j, 0 < v j)
    (w : Λ → X → ℝ) (hw0 : ∀ l x, 0 ≤ w l x) (hw1 : ∀ l x, w l x ≤ 1)
    (p : ℕ) (hp0 : p ≠ 0) (hp : Fintype.card Z * (Fintype.card J + Fintype.card Λ) < 4 ^ p)
    (n : ℕ) (I : Finset X) (hI : I.card = 2 * n)
    (hrow : ∀ j, ∀ x ∈ I, ∑ z, F j x z ^ 2 ≤ c j ^ 2) (hF : ∀ j, NB (F j) I (v j)) :
    ∃ I' : Bool → Finset X, (∀ b, I' b ⊆ I) ∧ Disjoint (I' true) (I' false) ∧
      (∀ b, (I' b).card = n) ∧
      (∀ b j, NB (F j) (I' b) (rho * (v j + 2 * √p * c j))) ∧
      (∀ b l, √(∑ x ∈ I' b, w l x) ≤ rho * (√(∑ x ∈ I, w l x) + √(8*p)) ∧
        rho * (√(∑ x ∈ I, w l x) - √(8*p)) ≤ √(∑ x ∈ I' b, w l x)) := by
  classical
  have hpp : (0:ℝ) < p := by exact_mod_cast Nat.pos_of_ne_zero hp0
  have hcard : Fintype.card (Fin n × Bool) = Fintype.card I := by simp [hI, mul_comm]
  let E : Fin n × Bool ≃ I := Fintype.equivOfCardEq hcard
  let a : Fin n → Bool → X := fun i b => (E (i, b)).1
  have ha : ∀ i b, a i b ∈ I := fun i b => (E (i, b)).2
  have hinj : ∀ i b i' b', a i b = a i' b' → i = i' ∧ b = b' := by
    intro i b i' b' h
    have := E.injective (Subtype.ext h)
    exact Prod.mk.inj this
  have hsum : ∀ f : X → ℝ, ∑ x ∈ I, f x = ∑ i, (f (a i true) + f (a i false)) := by
    intro f
    rw [← Finset.sum_coe_sort I, ← E.sum_comp, Fintype.sum_prod_type]
    exact sum_congr rfl fun i _ => by simp [a]
  let I' : (Fin n → Bool) → Bool → Finset X :=
    fun (e : Fin n → Bool) b => univ.image fun i => a i (e i == b)
  have hinj' : ∀ (e : Fin n → Bool) b, Function.Injective fun i => a i (e i == b) :=
    fun e b i i' h => (hinj _ _ _ _ h).1
  have hsum' : ∀ (e : Fin n → Bool) (b : Bool) (f : X → ℝ), ∑ x ∈ I' e b, f x
      = (1/2) * (∑ x ∈ I, f x + sg b * ∑ i, sg (e i) * (f (a i true) - f (a i false))) := by
    intro e b f
    rw [sum_image fun i _ i' _ h => hinj' e b h, hsum, mul_sum, ← sum_add_distrib, mul_sum]
    refine sum_congr rfl fun i _ => ?_
    cases e i <;> cases b <;> simp [sg] <;> ring
  let A : J ⊕ Λ → Fin n → Matrix Z Z ℝ := Sum.elim
    (fun j i => dd (F j (a i true)) (F j (a i false)))
    (fun l i => (w l (a i true) - w l (a i false)) • (1 : Matrix Z Z ℝ))
  have hA : ∀ j i, (A j i).IsSymm := by
    rintro (j | l) i
    · exact dd_symm _ _
    · simp [A, Matrix.IsSymm]
  let W : Λ → ℝ := fun l => ∑ x ∈ I, w l x
  have hW0 : ∀ l, 0 ≤ W l := fun l => sum_nonneg fun x _ => hw0 l x
  let s : J ⊕ Λ → ℝ := Sum.elim (fun j => 2 * c j ^ 2 * v j ^ 2) (fun l => if W l = 0 then 1 else W l)
  have hs : ∀ j, 0 < s j := by
    rintro (j | l)
    · have := hc j; have := hv j; simp only [s, Sum.elim_inl]; positivity
    · simp only [s, Sum.elim_inr]; split_ifs with h
      · norm_num
      · exact lt_of_le_of_ne (hW0 l) (Ne.symm h)
  have hV : ∀ j g, qf (∑ i, A j i * A j i) g ≤ s j * (g ⬝ᵥ g) := by
    rintro (j | l) g
    · rw [qf_sum]
      calc _ ≤ ∑ i, 2 * c j ^ 2 * ((∑ z, F j (a i true) z * g z) ^ 2 + (∑ z, F j (a i false) z * g z) ^ 2) :=
            sum_le_sum fun i _ => dd_sq_qf _ _ g (hrow j _ (ha i true)) (hrow j _ (ha i false))
        _ = 2 * c j ^ 2 * ∑ x ∈ I, (∑ z, F j x z * g z) ^ 2 := by rw [← mul_sum, hsum]
        _ ≤ 2 * c j ^ 2 * (v j ^ 2 * ∑ z, g z ^ 2) := by gcongr; exact hF j g
        _ = _ := by rw [dot_self_eq]; simp only [s, Sum.elim_inl]; ring
    · have h1 : qf (∑ i, A (Sum.inr l) i * A (Sum.inr l) i) g
          = (∑ i, (w l (a i true) - w l (a i false)) ^ 2) * (g ⬝ᵥ g) := by
        rw [qf_sum, sum_mul]
        refine sum_congr rfl fun i _ => ?_
        simp only [A, Sum.elim_inr, Matrix.smul_mul, Matrix.one_mul, smul_smul]
        rw [qf_smul, qf, one_mulVec]; ring
      rw [h1]
      refine mul_le_mul_of_nonneg_right ?_ (by rw [dot_self_eq]; positivity)
      have h2 : ∑ i, (w l (a i true) - w l (a i false)) ^ 2 ≤ W l := by
        simp only [W]; rw [hsum]
        refine sum_le_sum fun i _ => ?_
        have := hw0 l (a i true); have := hw0 l (a i false)
        have := hw1 l (a i true); have := hw1 l (a i false)
        nlinarith
      simp only [s, Sum.elim_inr]; split_ifs with h
      · linarith
      · exact h2
  obtain ⟨e, he⟩ := exists_signs (fun _ : J ⊕ Λ => Z) A hA s hs hV (Fintype.card Z) p
    (fun _ => le_rfl) (by simpa using hp) hp0
  refine ⟨I' e, ?_, ?_, ?_, ?_, ?_⟩
  · intro b x hx
    obtain ⟨i, _, rfl⟩ := mem_image.1 hx
    exact ha _ _
  · rw [Finset.disjoint_left]
    intro x hx hx'
    obtain ⟨i, _, rfl⟩ := mem_image.1 hx
    obtain ⟨i', _, h⟩ := mem_image.1 hx'
    obtain ⟨rfl, h2⟩ := hinj _ _ _ _ h
    revert h2; cases e i' <;> simp
  · intro b; rw [card_image_of_injective _ (hinj' e b)]; simp
  · intro b j g
    have h1 := he (Sum.inl j) g
    have h2 : qf (S (A (Sum.inl j)) e) g
        = ∑ i, sg (e i) * ((∑ z, F j (a i true) z * g z) ^ 2 - (∑ z, F j (a i false) z * g z) ^ 2) := by
      rw [S, qf_sum]
      exact sum_congr rfl fun i _ => by rw [qf_smul]; simp only [A, Sum.elim_inl]; rw [dd_qf]
    rw [h2] at h1
    rw [hsum' e b (fun x => (∑ z, F j x z * g z) ^ 2)]
    have h3 := hF j g
    set Q := ∑ i, sg (e i) * ((∑ z, F j (a i true) z * g z) ^ 2 - (∑ z, F j (a i false) z * g z) ^ 2)
    have h4 : √(8 * p * s (Sum.inl j)) = 4 * √p * (c j * v j) := by
      have hcj := hc j; have hvj := hv j
      rw [show 8 * (p:ℝ) * s (Sum.inl j) = p * (4 * (c j * v j)) ^ 2 by
        simp only [s, Sum.elim_inl]; ring, Real.sqrt_mul hpp.le, Real.sqrt_sq (by positivity)]; ring
    rw [h4, dot_self_eq] at h1
    have h5 : sg b * Q ≤ |Q| := by
      cases b <;> simp only [sg] <;> norm_num
      · exact neg_le_abs _
      · exact le_abs_self _
    have h6 : 0 ≤ ∑ z, g z ^ 2 := by positivity
    rw [mul_pow, rho_sq]
    have h7 : 0 ≤ (2 * √p * c j) ^ 2 * ∑ z, g z ^ 2 := by positivity
    nlinarith
  · intro b l
    obtain ⟨z0⟩ := ‹Nonempty Z›
    have h1 := he (Sum.inr l) (Pi.single z0 1)
    have h2 : qf (S (A (Sum.inr l)) e) (Pi.single z0 1)
        = ∑ i, sg (e i) * (w l (a i true) - w l (a i false)) := by
      rw [S, qf_sum]
      refine sum_congr rfl fun i _ => ?_
      rw [qf_smul]; simp only [A, Sum.elim_inr]
      rw [qf_smul, qf, one_mulVec]; simp
    rw [h2] at h1
    rw [hsum' e b (w l)]
    set Q := ∑ i, sg (e i) * (w l (a i true) - w l (a i false))
    have hQ : |Q| ≤ √(8*p) * √(W l) := by
      by_cases h : W l = 0
      · have h0 : ∀ i b, w l (a i b) = 0 := fun i b =>
          (sum_eq_zero_iff_of_nonneg fun x _ => hw0 l x).1 h _ (ha i b)
        have : Q = 0 := sum_eq_zero fun i _ => by rw [h0, h0]; ring
        rw [this, abs_zero]; positivity
      · simp only [s, Sum.elim_inr, h, ite_false] at h1
        rw [Real.sqrt_mul (by positivity)] at h1
        simpa using h1
    have h5 : |sg b * Q| = |Q| := by rw [abs_mul]; cases b <;> simp [sg]
    have h6 := abs_le.1 (h5.le.trans hQ)
    change √(1/2 * (W l + sg b * Q)) ≤ rho * (√(W l) + √(8*p)) ∧
      rho * (√(W l) - √(8*p)) ≤ √(1/2 * (W l + sg b * Q))
    have hr := rho_sq; have hr0 := rho_pos
    have hq0 : 0 ≤ √(W l) := Real.sqrt_nonneg _
    have hq1 : √(W l) ^ 2 = W l := Real.sq_sqrt (hW0 l)
    have hq2 : 0 ≤ √(8*(p:ℝ)) := Real.sqrt_nonneg _
    set q := √(W l); set h := √(8*(p:ℝ))
    constructor
    · refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
      rw [mul_pow, hr]; nlinarith
    · by_cases hqh : q ≤ h
      · exact (mul_nonpos_of_nonneg_of_nonpos hr0.le (by linarith)).trans (Real.sqrt_nonneg _)
      · refine Real.le_sqrt_of_sq_le ?_
        rw [mul_pow, hr]; nlinarith

/-- **Repeated halving.** -/
theorem split_aux {J Λ Z : Type*} [Fintype J] [Fintype Λ] [Fintype Z] [DecidableEq Z] [Nonempty Z]
    (F : J → X → Z → ℝ) (c : J → ℝ) (hc : ∀ j, 0 < c j)
    (w : Λ → X → ℝ) (hw0 : ∀ l x, 0 ≤ w l x) (hw1 : ∀ l x, w l x ≤ 1)
    (p : ℕ) (hp0 : p ≠ 0) (hp : Fintype.card Z * (Fintype.card J + Fintype.card Λ) < 4 ^ p)
    (n r : ℕ) : ∀ (v : J → ℝ), (∀ j, 0 < v j) → ∀ (I : Finset X), I.card = 2 ^ r * n →
    (∀ j, ∀ x ∈ I, ∑ z, F j x z ^ 2 ≤ c j ^ 2) → (∀ j, NB (F j) I (v j)) →
    ∃ P : Fin (2 ^ r) → Finset X, (∀ i, P i ⊆ I) ∧ (∀ i i', i ≠ i' → Disjoint (P i) (P i')) ∧
      (∀ i, (P i).card = n) ∧
      (∀ i j, NB (F j) (P i) (rho ^ r * v j + 6 * √p * c j * (1 - rho ^ r))) ∧
      (∀ i l, |√(∑ x ∈ P i, w l x) - rho ^ r * √(∑ x ∈ I, w l x)| ≤ 3 * √(8*p) * (1 - rho ^ r)) := by
  induction r with
  | zero =>
    intro v hv I hI hrow hF
    refine ⟨fun _ => I, fun _ => subset_rfl, ?_, fun _ => by simpa using hI, ?_, ?_⟩
    · intro i i' h; exact absurd (Subsingleton.elim (α := Fin 1) i i') h
    · intro i j g
      simpa using hF j g
    · intro i l; simp
  | succ r ih =>
    intro v hv I hI hrow hF
    obtain ⟨I', h1, h2, h3, h4, h5⟩ := halve F c v hc hv w hw0 hw1 p hp0 hp (2 ^ r * n) I
      (by rw [hI]; ring) hrow hF
    have hr0 := rho_pos; have hr1 := rho_lt
    have hv' : ∀ j, 0 < rho * (v j + 2 * √p * c j) := fun j => by
      have := hv j; have := hc j; positivity
    have key := fun b => ih (fun j => rho * (v j + 2 * √p * c j)) hv' (I' b) (h3 b)
      (fun j x hx => hrow j x (h1 b hx)) (fun j => h4 b j)
    choose P k1 k2 k3 k4 k5 using key
    have hpow : ∀ i : ℕ, 0 < rho ^ i := fun i => pow_pos hr0 i
    have hpow1 : rho ^ r ≤ 1 := pow_le_one₀ hr0.le (by linarith)
    have e : 2 ^ (r+1) = 2 ^ r + 2 ^ r := by ring
    let Q : Fin (2 ^ r) ⊕ Fin (2 ^ r) → Finset X := Sum.elim (P true) (P false)
    have hdis : ∀ i i', Disjoint (P true i) (P false i') := fun i i' =>
      Finset.disjoint_of_subset_left (k1 true i) (Finset.disjoint_of_subset_right (k1 false i') h2)
    let E : Fin (2 ^ (r+1)) ≃ Fin (2 ^ r) ⊕ Fin (2 ^ r) := (finCongr e).trans finSumFinEquiv.symm
    have hnb : ∀ b i j, NB (F j) (P b i) (rho ^ (r+1) * v j + 6 * √p * c j * (1 - rho ^ (r+1))) := by
      intro b i j g
      refine (k4 b i j g).trans ?_
      have := hv j; have := hc j; have := hpow r; have hp' : 0 ≤ √(p:ℝ) := Real.sqrt_nonneg _
      have a1 : 0 ≤ √p * c j := by positivity
      have a2 : 0 ≤ 6 * √p * c j * (1 - rho ^ r) := mul_nonneg (by positivity) (by linarith)
      refine mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) ?_ 2) (by positivity)
      rw [pow_succ]
      have a3 : 0 ≤ rho ^ r * (√p * c j) * (6 - 8 * rho) := mul_nonneg (by positivity) (by linarith)
      nlinarith
    have hw : ∀ b i l, |√(∑ x ∈ P b i, w l x) - rho ^ (r+1) * √(∑ x ∈ I, w l x)|
        ≤ 3 * √(8*p) * (1 - rho ^ (r+1)) := by
      intro b i l
      have t1 := abs_le.1 (k5 b i l)
      obtain ⟨t2, t3⟩ := h5 b l
      have hq : 0 ≤ √(8*(p:ℝ)) := Real.sqrt_nonneg _
      set h := √(8*(p:ℝ)); set q := √(∑ x ∈ I, w l x); set q' := √(∑ x ∈ I' b, w l x)
      have u1 := mul_le_mul_of_nonneg_left t2 (hpow r).le
      have u2 := mul_le_mul_of_nonneg_left t3 (hpow r).le
      have a3 : 0 ≤ rho ^ r * h * (3 - 4 * rho) :=
        mul_nonneg (mul_nonneg (hpow r).le hq) (by linarith)
      rw [pow_succ, abs_le]; constructor <;> nlinarith [t1.1, t1.2]
    refine ⟨fun i => Q (E i), ?_, ?_, ?_, ?_, ?_⟩
    · intro i; dsimp only; rcases E i with i | i
      · exact (k1 true i).trans (h1 true)
      · exact (k1 false i).trans (h1 false)
    · intro i i' h; dsimp only
      have h' : E i ≠ E i' := fun h'' => h (E.injective h'')
      revert h'; rcases E i with i | i <;> rcases E i' with i' | i' <;> intro h'
      · exact k2 true i i' (fun h => h' (by rw [h]))
      · exact hdis i i'
      · exact (hdis i' i).symm
      · exact k2 false i i' (fun h => h' (by rw [h]))
    · intro i; dsimp only; rcases E i with i | i <;> exact k3 _ i
    · intro i j; dsimp only; rcases E i with i | i <;> exact hnb _ i j
    · intro i l; dsimp only; rcases E i with i | i <;> exact hw _ i l

theorem split {J Λ Z : Type*} [Fintype J] [Fintype Λ] [Fintype Z] [DecidableEq Z] [Nonempty Z]
    (F : J → X → Z → ℝ) (c v : J → ℝ) (hc : ∀ j, 0 < c j) (hv : ∀ j, 0 < v j)
    (w : Λ → X → ℝ) (hw0 : ∀ l x, 0 ≤ w l x) (hw1 : ∀ l x, w l x ≤ 1)
    (p : ℕ) (hp0 : p ≠ 0) (hp : Fintype.card Z * (Fintype.card J + Fintype.card Λ) < 4 ^ p)
    (n r : ℕ) (I : Finset X) (hI : I.card = 2 ^ r * n)
    (hrow : ∀ j, ∀ x ∈ I, ∑ z, F j x z ^ 2 ≤ c j ^ 2) (hF : ∀ j, NB (F j) I (v j)) :
    ∃ P : Fin (2 ^ r) → Finset X, (∀ i, P i ⊆ I) ∧ (∀ i i', i ≠ i' → Disjoint (P i) (P i')) ∧
      (∀ i, (P i).card = n) ∧
      (∀ i j, NB (F j) (P i) (rho ^ r * v j + 6 * √p * c j)) ∧
      (∀ i l, |√(∑ x ∈ P i, w l x) - rho ^ r * √(∑ x ∈ I, w l x)| ≤ 3 * √(8*p)) := by
  obtain ⟨P, h1, h2, h3, h4, h5⟩ := split_aux F c hc w hw0 hw1 p hp0 hp n r v hv I hI hrow hF
  have hr0 := rho_pos; have hr1 := rho_lt
  have a1 : 0 < rho ^ r := pow_pos hr0 r
  have a2 : rho ^ r ≤ 1 := pow_le_one₀ hr0.le (by linarith)
  refine ⟨P, h1, h2, h3, ?_, ?_⟩
  · intro i j g
    refine (h4 i j g).trans ?_
    have := hv j; have := hc j
    have b1 : 0 ≤ 6 * √p * c j := by positivity
    have b2 : 0 ≤ 6 * √p * c j * (1 - rho ^ r) := mul_nonneg b1 (by linarith)
    refine mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) ?_ 2) (by positivity)
    nlinarith
  · intro i l
    refine (h5 i l).trans ?_
    have : 0 ≤ 3 * √(8*(p:ℝ)) := by positivity
    nlinarith

end HamExp

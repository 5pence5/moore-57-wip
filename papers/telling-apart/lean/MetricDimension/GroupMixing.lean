import Mathlib

/-! **Products of sets in a group with a sign.** If every space of functions on `G` that is closed under right translations and
orthogonal to the functions of the sign has dimension at least `D`, then three sets in classes with sum zero have about the
expected number of products (after Gowers and Babai, Nikolov, Pyber). -/

open Finset Module

set_option linter.unusedSectionVars false
set_option linter.deprecated false

namespace MetricDimension

variable {G : Type} [Group G] [Fintype G] [DecidableEq G]

abbrev Fn (G : Type) [Fintype G] := EuclideanSpace ℝ G

/-- Right translation. -/
def rt (h : G) : Fn G →ₗ[ℝ] Fn G where
  toFun f := WithLp.toLp 2 fun g => f (g * h)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

@[simp] lemma rt_apply (h : G) (f : Fn G) (g : G) : rt h f g = f (g * h) := rfl

/-- Sums of left translations. -/
def lt (A : Finset G) : Fn G →ₗ[ℝ] Fn G where
  toFun f := WithLp.toLp 2 fun g => ∑ a ∈ A, f (a⁻¹ * g)
  map_add' _ _ := by ext g; simp [sum_add_distrib]
  map_smul' _ _ := by ext g; simp [mul_sum]

@[simp] lemma lt_apply (A : Finset G) (f : Fn G) (g : G) : lt A f g = ∑ a ∈ A, f (a⁻¹ * g) := rfl

lemma ip (f h : Fn G) : inner ℝ f h = ∑ g, f g * h g := by
  rw [PiLp.inner_apply]; exact sum_congr rfl fun g _ => by simp [mul_comm]

lemma nsq (f : Fn G) : ‖f‖ ^ 2 = ∑ g, f g ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, ip]; exact sum_congr rfl fun g _ => (pow_two _).symm

lemma lt_adj (A : Finset G) (f h : Fn G) : inner ℝ (lt A f) h = inner ℝ f (lt (A.image (·⁻¹)) h) := by
  rw [ip, ip]
  simp only [lt_apply, sum_mul, mul_sum]
  rw [sum_comm, sum_comm (s := univ)]
  rw [sum_image fun a _ b _ e => inv_injective e]
  refine sum_congr rfl fun a _ => ?_
  refine Fintype.sum_equiv (Equiv.mulLeft a⁻¹) _ _ fun g => ?_
  simp

lemma lt_rt (A : Finset G) (h : G) (f : Fn G) : lt A (rt h f) = rt h (lt A f) := by
  ext g; simp [mul_assoc]

/-- Functions with sum zero on both classes. -/
def zs (φ : G → Bool) : Submodule ℝ (Fn G) where
  carrier := {f | ∀ q, ∑ g, (if φ g = q then f g else 0) = 0}
  add_mem' {f h} hf hh q := by
    have : ∀ g, (if φ g = q then (f + h) g else 0) = (if φ g = q then f g else 0) + if φ g = q then h g else 0 := fun g => by split_ifs <;> simp
    rw [sum_congr rfl fun g _ => this g, sum_add_distrib, hf q, hh q, add_zero]
  zero_mem' q := by simp
  smul_mem' c f hf q := by
    have : ∀ g, (if φ g = q then (c • f) g else 0) = c * (if φ g = q then f g else 0) := fun g => by split_ifs <;> simp
    rw [sum_congr rfl fun g _ => this g, ← mul_sum, hf q, mul_zero]

lemma lt_zs {φ : G → Bool} (hφ : ∀ x y, φ (x * y) = (φ x ^^ φ y)) (A : Finset G) {f : Fn G} (hf : f ∈ zs φ) : lt A f ∈ zs φ := by
  intro q
  have : ∀ g, (if φ g = q then lt A f g else 0) = ∑ a ∈ A, if φ g = q then f (a⁻¹ * g) else 0 := fun g => by
    split_ifs <;> simp
  rw [sum_congr rfl fun g _ => this g, sum_comm]
  refine sum_eq_zero fun a _ => ?_
  refine Eq.trans ?_ (hf (φ a⁻¹ ^^ q))
  refine Fintype.sum_equiv (Equiv.mulLeft a⁻¹) _ _ fun g => ?_
  have : φ (a⁻¹ * g) = (φ a⁻¹ ^^ q) ↔ φ g = q := by rw [hφ]; exact Bool.xor_right_inj
  simp only [Equiv.coe_mulLeft, this]

/-- Each nonzero space of functions with sum zero on both classes, closed under right translations, has dimension at least `D`. -/
def Rich (φ : G → Bool) (D : ℕ) : Prop :=
  ∀ W : Submodule ℝ (Fn G), W ≠ ⊥ → W ≤ zs φ → (∀ h, ∀ f ∈ W, rt h f ∈ W) → D ≤ finrank ℝ W

/-- The sum of `‖T b‖²` over an orthonormal family. -/
lemma hs_le (A : Finset G) {ι : Type} [Fintype ι] {b : ι → Fn G} (hb : Orthonormal ℝ b) :
    ∑ i, ‖lt A (b i)‖ ^ 2 ≤ Fintype.card G * A.card := by
  let r : G → Fn G := fun g => WithLp.toLp 2 fun x => if g * x⁻¹ ∈ A then 1 else 0
  have e : ∀ i g, lt A (b i) g = inner ℝ (b i) (r g) := fun i g => by
    rw [ip]; simp only [lt_apply, r, mul_ite, mul_one, mul_zero]
    rw [← sum_filter]
    refine sum_bij (fun a _ => a⁻¹ * g) (fun a ha => by simpa using ha) (fun a _ a' _ e => by simpa using e) (fun x hx => ⟨g * x⁻¹, (mem_filter.mp hx).2, by simp⟩) fun _ _ => rfl
  have n : ∀ g, ‖r g‖ ^ 2 = A.card := fun g => by
    rw [nsq]; simp only [r, ite_pow, one_pow, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow]
    rw [sum_boole]; congr 1
    exact card_bij (fun x _ => g * x⁻¹) (fun x hx => (mem_filter.mp hx).2) (fun x _ y _ e => by simpa using e) fun a ha => ⟨a⁻¹ * g, by simpa using ha, by simp⟩
  calc ∑ i, ‖lt A (b i)‖ ^ 2 = ∑ g, ∑ i, ‖(inner ℝ (b i) (r g) : ℝ)‖ ^ 2 := by
        rw [sum_comm]; refine sum_congr rfl fun i _ => ?_
        rw [nsq]; refine sum_congr rfl fun g _ => ?_
        rw [e, Real.norm_eq_abs, sq_abs]
    _ ≤ ∑ g : G, ‖r g‖ ^ 2 := sum_le_sum fun g _ => hb.sum_inner_products_le _
    _ = _ := by simp only [n]; rw [sum_const, card_univ, nsmul_eq_mul]

theorem lt_norm {φ : G → Bool} (hφ : ∀ x y, φ (x * y) = (φ x ^^ φ y)) {D : ℕ} (hD : Rich φ D) (A : Finset G) {f : Fn G} (hf : f ∈ zs φ) :
    D * ‖lt A f‖ ^ 2 ≤ Fintype.card G * A.card * ‖f‖ ^ 2 := by
  let S : Fn G →ₗ[ℝ] Fn G := lt (A.image (·⁻¹)) ∘ₗ lt A
  have Sz : ∀ f ∈ zs φ, S f ∈ zs φ := fun f hf => lt_zs hφ _ (lt_zs hφ _ hf)
  have Si : ∀ f h, inner ℝ (S f) h = inner ℝ (lt A f) (lt A h) := fun f h => by
    rw [real_inner_comm]
    show inner ℝ h (lt (A.image (·⁻¹)) (lt A f)) = _
    rw [← lt_adj, real_inner_comm]
  let S0 : zs φ →ₗ[ℝ] zs φ := S.restrict Sz
  have sy : S0.IsSymmetric := fun f h => by
    show inner ℝ (S f) (h : Fn G) = inner ℝ (f : Fn G) (S h)
    rw [Si, real_inner_comm _ (f : Fn G), Si, real_inner_comm]
  -- each eigenvalue is small
  have ev : ∀ (c : ℝ) (x : zs φ), x ≠ 0 → S0 x = c • x → D * c ≤ Fintype.card G * A.card := fun c x x0 hx => by
    let W : Submodule ℝ (Fn G) := LinearMap.ker (S - c • LinearMap.id) ⊓ zs φ
    have mW : ∀ f, f ∈ W ↔ S f = c • f ∧ f ∈ zs φ := fun f => by
      simp only [W, Submodule.mem_inf, LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.id_apply, sub_eq_zero]
    have W0 : W ≠ ⊥ := fun e => x0 (by
      have : (x : Fn G) ∈ W := (mW _).mpr ⟨congrArg Subtype.val hx, x.2⟩
      rw [e, Submodule.mem_bot] at this
      exact Subtype.ext this)
    have d := hD W W0 inf_le_right fun h f hf => by
      obtain ⟨h1, h2⟩ := (mW f).mp hf
      refine (mW _).mpr ⟨?_, fun q => ?_⟩
      · show lt _ (lt A (rt h f)) = _
        rw [lt_rt, lt_rt]
        show rt h (S f) = _
        rw [h1, map_smul]
      · refine Eq.trans ?_ (h2 (q ^^ φ h))
        refine Fintype.sum_equiv (Equiv.mulRight h) _ _ fun g => ?_
        have : φ (g * h) = (q ^^ φ h) ↔ φ g = q := by rw [hφ]; exact Bool.xor_left_inj
        simp only [Equiv.coe_mulRight, this, rt_apply]
    let b := stdOrthonormalBasis ℝ W
    have ob : Orthonormal ℝ fun i => ((b i : W) : Fn G) := b.orthonormal.comp_linearIsometry W.subtypeₗᵢ
    have a := hs_le A ob
    have e : ∀ i, ‖lt A ((b i : W) : Fn G)‖ ^ 2 = c := fun i => by
      rw [← real_inner_self_eq_norm_sq, ← Si, ((mW _).mp (b i).2).1, real_inner_smul_left, real_inner_self_eq_norm_sq]
      rw [ob.1 i]; ring
    rw [sum_congr rfl fun i _ => e i, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at a
    have c0 : 0 ≤ c := by
      have h1 : 0 < ‖(x : Fn G)‖ ^ 2 := by
        have : (x : Fn G) ≠ 0 := fun e => x0 (Subtype.ext e)
        positivity
      have h2 : c * ‖(x : Fn G)‖ ^ 2 = ‖lt A (x : Fn G)‖ ^ 2 := by
        rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq, ← Si, ← real_inner_smul_left]
        congr 1; exact (congrArg Subtype.val hx).symm
      by_contra q; push Not at q
      nlinarith [sq_nonneg ‖lt A (x : Fn G)‖]
    exact (mul_le_mul_of_nonneg_right (by exact_mod_cast d) c0).trans a
  let b := sy.eigenvectorBasis rfl
  let y : zs φ := ⟨f, hf⟩
  have e1 : ‖lt A f‖ ^ 2 = ∑ i, sy.eigenvalues rfl i * (inner ℝ (b i) y) ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, ← Si]
    show inner ℝ (S0 y) y = _
    rw [← b.sum_inner_mul_inner]
    refine sum_congr rfl fun i _ => ?_
    rw [sy, sy.apply_eigenvectorBasis, real_inner_comm]
    simp only [inner_smul_right, inner_smul_left]
    rw [real_inner_comm y]; simp; ring
  have e2 : ‖f‖ ^ 2 = ∑ i, (inner ℝ (b i) y) ^ 2 := by
    have : ‖y‖ ^ 2 = ∑ i, ‖(inner ℝ (b i) y : ℝ)‖ ^ 2 := (b.sum_sq_norm_inner_right y).symm
    simpa using this
  rw [e1, e2, mul_sum, mul_sum]
  refine sum_le_sum fun i _ => ?_
  rw [← mul_assoc]
  refine mul_le_mul_of_nonneg_right (ev _ (b i) (b.toBasis.ne_zero i |> fun h => by simpa using h) (by
    exact sy.apply_eigenvectorBasis rfl i)) (sq_nonneg _)

/-- **The number of products.** -/
theorem products {φ : G → Bool} (hφ : ∀ x y, φ (x * y) = (φ x ^^ φ y)) (half : ∀ q, 2 * (univ.filter fun g => φ g = q).card = Fintype.card G)
    {D : ℕ} (hD : Rich φ D) (A B C : Finset G) (p q : Bool)
    (hA : ∀ a ∈ A, φ a = p) (hB : ∀ b ∈ B, φ b = q) (hC : ∀ c ∈ C, φ c = (p ^^ q)) :
    D * (((A ×ˢ B).filter fun x => x.1 * x.2 ∈ C).card - 2 * A.card * B.card * C.card / Fintype.card G : ℝ) ^ 2 ≤
      Fintype.card G * A.card * B.card * C.card := by
  set n := Fintype.card G with hn
  have n0 : (0 : ℝ) < n := by exact_mod_cast Fintype.card_pos
  let u : ℝ := 2 * B.card / n
  let f : Fn G := WithLp.toLp 2 fun g => (if g ∈ B then 1 else 0) - if φ g = q then u else 0
  have fa : ∀ g, f g = (if g ∈ B then 1 else 0) - if φ g = q then u else 0 := fun _ => rfl
  have hq : ((univ.filter fun g => φ g = q).card : ℝ) = n / 2 := by
    have : (2 : ℝ) * (univ.filter fun g => φ g = q).card = n := by exact_mod_cast half q
    linarith
  have fz : f ∈ zs φ := fun r => by
    have : ∀ g, (if φ g = r then f g else 0) = if r = q then f g else 0 := fun g => by
      by_cases c : r = q
      · subst c; rw [if_pos rfl]
        split_ifs with d
        · rfl
        · rw [fa, if_neg d, if_neg fun e => d (hB g e)]; ring
      · rw [if_neg c]; split_ifs with d
        · rw [fa, if_neg fun e => c (d.symm.trans (hB g e)), if_neg fun e => c (d.symm.trans e)]; ring
        · rfl
    rw [sum_congr rfl fun g _ => this g]
    split_ifs
    · simp only [fa]
      rw [sum_sub_distrib, sum_boole, ← sum_filter, sum_const, nsmul_eq_mul, hq]
      simp only [filter_univ_mem, u]; field_simp; ring
    · simp
  have nf : ‖f‖ ^ 2 ≤ B.card := by
    have : ‖f‖ ^ 2 = ∑ g, ((if g ∈ B then 1 else 0) * (1 - 2 * u) + if φ g = q then u ^ 2 else 0) := by
      rw [nsq]; refine sum_congr rfl fun g _ => ?_
      rw [fa]; by_cases c : g ∈ B
      · rw [if_pos c, if_pos (hB g c), if_pos (hB g c)]; ring
      · rw [if_neg c]; split_ifs <;> ring
    rw [this, sum_add_distrib, ← sum_mul, sum_boole, ← sum_filter, sum_const, nsmul_eq_mul, hq]
    simp only [filter_univ_mem]
    have : (B.card : ℝ) * (1 - 2 * u) + n / 2 * u ^ 2 = B.card - 2 * B.card ^ 2 / n := by simp only [u]; field_simp; ring
    rw [this]
    have : 0 ≤ 2 * (B.card : ℝ) ^ 2 / n := by positivity
    linarith
  let c : Fn G := WithLp.toLp 2 fun g => if g ∈ C then 1 else 0
  have nc : ‖c‖ ^ 2 = C.card := by
    rw [nsq]; simp only [c, ite_pow, one_pow, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow]
    rw [sum_boole]; simp
  have key : inner ℝ (lt A f) c = (((A ×ˢ B).filter fun x => x.1 * x.2 ∈ C).card - 2 * A.card * B.card * C.card / n : ℝ) := by
    rw [ip]
    have : ∀ g, lt A f g * c g = (if g ∈ C then ∑ a ∈ A, (if a⁻¹ * g ∈ B then (1 : ℝ) else 0) else 0) - if g ∈ C then A.card * u else 0 := fun g => by
      show (∑ a ∈ A, f (a⁻¹ * g)) * (if g ∈ C then 1 else 0) = _
      split_ifs with d
      · rw [mul_one, ← nsmul_eq_mul, ← sum_const, ← sum_sub_distrib]
        refine sum_congr rfl fun a ha => ?_
        have : φ (a⁻¹ * g) = q := by
          have e := hφ a (a⁻¹ * g)
          rw [mul_inv_cancel_left, hC g d, hA a ha] at e
          exact (Bool.xor_right_inj.mp e).symm
        rw [fa, if_pos this]
      · ring
    rw [sum_congr rfl fun g _ => this g, sum_sub_distrib]
    congr 1
    · rw [← sum_filter, filter_univ_mem, sum_comm, card_filter, Nat.cast_sum, sum_product]
      refine sum_congr rfl fun a _ => ?_
      push_cast
      rw [sum_boole, sum_boole]; congr 1
      exact card_bij (fun g _ => a⁻¹ * g) (fun g hg => by simpa [and_comm] using hg) (fun _ _ _ _ e => by simpa using e) fun b hb => ⟨a * b, by simpa [and_comm] using hb, by simp⟩
    · rw [← sum_filter, filter_univ_mem, sum_const, nsmul_eq_mul]; simp only [u]; ring
  rw [← key]
  have cs := abs_real_inner_le_norm (lt A f) c
  have cs2 : (inner ℝ (lt A f) c) ^ 2 ≤ ‖lt A f‖ ^ 2 * ‖c‖ ^ 2 := by
    rw [← mul_pow, ← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) cs 2
  have m := lt_norm hφ hD A fz
  rw [nc] at cs2
  have C0 : (0 : ℝ) ≤ C.card := Nat.cast_nonneg _
  have D0 : (0 : ℝ) ≤ D := Nat.cast_nonneg _
  calc (D : ℝ) * (inner ℝ (lt A f) c) ^ 2 ≤ D * (‖lt A f‖ ^ 2 * C.card) := mul_le_mul_of_nonneg_left cs2 D0
    _ = D * ‖lt A f‖ ^ 2 * C.card := by ring
    _ ≤ n * A.card * ‖f‖ ^ 2 * C.card := mul_le_mul_of_nonneg_right m C0
    _ ≤ n * A.card * B.card * C.card := by gcongr

end MetricDimension

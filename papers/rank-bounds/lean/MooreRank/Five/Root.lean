import MooreRank.Five.Gram
/-! # The pairing over `ZMod 5` at a root `v` -/
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
namespace MooreRank.Five
open Matrix Finset MooreRank
variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj] {k : ℕ}

def b (G : SimpleGraph V) [DecidableRel G.Adj] (i : V) : V → K5 := fun q => B G q i
def a (G : SimpleGraph V) [DecidableRel G.Adj] (i : V) : V → K5 := fun q => A G q i
def u (i : V) : V → K5 := Pi.single i 1

theorem B_u (i : V) : B G *ᵥ u i = b G i := by ext q; simp [u, b]
theorem A_u (i : V) : A G *ᵥ u i = a G i := by ext q; simp [u, a]
theorem u_dot (i : V) (f : V → K5) : u i ⬝ᵥ f = f i := by simp [u]
theorem dot_u (i : V) (f : V → K5) : f ⬝ᵥ u i = f i := by simp [u]
theorem u_apply (i q : V) : (u i : V → K5) q = if q = i then 1 else 0 := by
  simp [u, Pi.single_apply]
theorem b_eq (i : V) : b G i = a G i - 2 • u i := by
  ext q; simp [b, a, u_apply, B_apply]
theorem b_adj {p q : V} (h : G.Adj q p) : b G p q = 1 := by simp [b, B_apply, h, h.ne]
theorem b_far {p q : V} (h : q ≠ p) (h' : ¬ G.Adj q p) : b G p q = 0 := by
  simp [b, B_apply, h, h']
theorem b_self (p : V) : b G p p = -2 := by simp [b, B_apply]
theorem five : (5 : K5) = 0 := by decide

theorem e_eq (f g : V → K5) : e G f g = (A G *ᵥ f) ⬝ᵥ g := by rw [e_symm, e, dotProduct_comm]

theorem A_dot (f g : V → K5) : f ⬝ᵥ (A G *ᵥ g) = (A G *ᵥ f) ⬝ᵥ g := e_eq f g
theorem B_dot (f g : V → K5) : f ⬝ᵥ (B G *ᵥ g) = (B G *ᵥ f) ⬝ᵥ g := by
  rw [dotProduct_mulVec, ← mulVec_transpose, B_T]
theorem A_eq (f : V → K5) : A G *ᵥ f = B G *ᵥ f + 2 • f := by
  have : A G = B G + 2 := by unfold B; abel
  rw [this, add_mulVec]
  congr 1
  rw [show (2 : Matrix V V K5) = 1 + 1 by norm_num, add_mulVec, one_mulVec, two_smul]

/-- `ω` gives a vector vanishing at `v` and all its neighbours -/
structure Van (G : SimpleGraph V) [DecidableRel G.Adj] (v : V) (ω : V → K5) : Prop where
  root : (B G *ᵥ ω) v = 0
  nb : ∀ i, G.Adj v i → (B G *ᵥ ω) i = 0

/-- the part of `B ω` next to `i` -/
def q (G : SimpleGraph V) [DecidableRel G.Adj] (i : V) (ω : V → K5) : V → K5 :=
  a G i * (B G *ᵥ ω)
def S (G : SimpleGraph V) [DecidableRel G.Adj] (x y : V → K5) (i : V) : K5 := (a G i * x) ⬝ᵥ y

theorem S_comm (x y : V → K5) (i : V) : S G x y i = S G y x i :=
  sum_congr rfl fun p _ => by simp only [Pi.mul_apply]; ring
theorem S_right (x y : V → K5) (i : V) : S G x y i = x ⬝ᵥ (a G i * y) :=
  sum_congr rfl fun p _ => by simp only [Pi.mul_apply]; ring

variable {v : V} {ω ω' : V → K5}

theorem Van.add (h : Van G v ω) (h' : Van G v ω') : Van G v (ω + ω') :=
  ⟨by rw [mulVec_add, Pi.add_apply, h.root, h'.root, add_zero],
    fun i hi => by rw [mulVec_add, Pi.add_apply, h.nb i hi, h'.nb i hi, add_zero]⟩
theorem Van.smul (c : K5) (h : Van G v ω) : Van G v (c • ω) :=
  ⟨by rw [mulVec_smul, Pi.smul_apply, h.root, smul_zero],
    fun i hi => by rw [mulVec_smul, Pi.smul_apply, h.nb i hi, smul_zero]⟩

theorem bn_mul (h : Van G v ω) {i : V} (hi : G.Adj v i) :
    b G i * (B G *ᵥ ω) = a G i * (B G *ᵥ ω) := by
  ext q; rw [b_eq]
  by_cases hq : q = i
  · subst hq; simp [h.nb q hi]
  · simp [u_apply, hq]
theorem av_mul (h : Van G v ω) : a G v * (B G *ᵥ ω) = 0 := by
  ext q
  by_cases hq : G.Adj q v
  · simp [h.nb q hq.symm]
  · simp [a, hq]
theorem bv_mul (h : Van G v ω) : b G v * (B G *ᵥ ω) = 0 := by
  rw [b_eq, sub_mul, av_mul h, zero_sub, neg_eq_zero]
  ext q
  by_cases hq : q = v
  · subst hq; simp [h.root]
  · simp [u_apply, hq]

section
variable (hG : Moore G k) [Nonempty V] (hk : (k : K5) = 2)
include hG

theorem b_mul_b {i m : V} (hi : G.Adj v i) (hm : G.Adj v m) (him : i ≠ m) :
    b G i * b G m = u v := by
  ext q
  have him' : ¬ G.Adj i m := fun h => hG.tri hi h hm.symm
  simp only [Pi.mul_apply, u_apply]
  by_cases h1 : q = i
  · subst h1; rw [b_far him him']; simp [hi.ne']
  by_cases h2 : q = m
  · subst h2; rw [b_far him.symm (fun h => him' h.symm)]; simp [hm.ne']
  by_cases h3 : G.Adj q i
  · by_cases h4 : G.Adj q m
    · have : q = v := hG.uniq him h3 h4 hi hm
      subst this; rw [b_adj h3, b_adj h4]; simp
    · have : q ≠ v := by rintro rfl; exact h4 hm
      rw [b_far h2 h4]; simp [this]
  · have : q ≠ v := by rintro rfl; exact h3 hi
    rw [b_far h1 h3]; simp [this]
omit hG in
theorem b_sq (i : V) : b G i * b G i = a G i + (4 : K5) • u i := by
  ext q
  simp only [Pi.mul_apply, Pi.add_apply, Pi.smul_apply, u_apply, smul_eq_mul]
  by_cases h1 : q = i
  · subst h1; rw [b_self]; simp [a]; decide
  by_cases h3 : G.Adj q i
  · rw [b_adj h3]; simp [h1, a, h3]
  · rw [b_far h1 h3]; simp [h1, a, h3]
theorem b_mul_bv {i : V} (hi : G.Adj v i) :
    b G i * b G v = (3 : K5) • u v + (3 : K5) • u i := by
  ext q
  simp only [Pi.mul_apply, Pi.add_apply, Pi.smul_apply, u_apply, smul_eq_mul]
  by_cases h1 : q = i
  · subst h1; rw [b_self, b_adj hi.symm]; simp [hi.ne']; decide
  by_cases h2 : q = v
  · subst h2; rw [b_self, b_adj hi]; simp [hi.ne]; decide
  by_cases h3 : G.Adj q i
  · rw [b_far h2 (fun h => hG.tri h hi h3.symm)]; simp [h1, h2]
  · rw [b_far h1 h3]; simp [h1, h2]

/-- two different branches meet only at the root -/
theorem q_disj (h : Van G v ω) {i m : V} (hi : G.Adj v i) (hm : G.Adj v m) (him : i ≠ m)
    (y : V → K5) : (a G i * (B G *ᵥ ω)) ⬝ᵥ (a G m * y) = 0 := by
  refine sum_eq_zero fun p _ => ?_
  by_cases h3 : G.Adj p i
  · by_cases h4 : G.Adj p m
    · have : p = v := hG.uniq him h3 h4 hi hm
      subst this; simp [h.root]
    · simp [a, h4]
  · simp [a, h3]
omit hG in
theorem q_same (x y : V → K5) (i : V) : (a G i * x) ⬝ᵥ (a G i * y) = S G x y i := by
  refine sum_congr rfl fun p _ => ?_
  by_cases h : G.Adj p i <;> simp [a, h]
theorem e_same (x y : V → K5) (i : V) : e G (a G i * x) (a G i * y) = 0 := by
  rw [e_sum]
  refine sum_eq_zero fun p _ => sum_eq_zero fun q _ => ?_
  by_cases hp : G.Adj p i
  · by_cases hq : G.Adj q i
    · have : ¬ G.Adj p q := fun h => hG.tri h hq hp.symm
      simp [this]
    · simp [a, hq]
  · simp [a, hp]

include hk

theorem B_B (ω : V → K5) : B G *ᵥ (B G *ᵥ ω) = (∑ q, ω q) • (1 : V → K5) := by
  rw [mulVec_mulVec, BB hG hk]; ext p; simp [mulVec, dotProduct]
theorem Van.B_zero (h : Van G v ω) : B G *ᵥ (B G *ᵥ ω) = 0 := by
  have h1 := B_B hG hk ω
  have h2 : (B G *ᵥ (B G *ᵥ ω)) v = 0 := by
    have : (B G *ᵥ (B G *ᵥ ω)) v = b G v ⬝ᵥ (B G *ᵥ ω) :=
      sum_congr rfl fun p _ =>
        congrArg (· * (B G *ᵥ ω) p) (congrFun (congrFun (B_T (G := G)) p) v)
    rw [this, show b G v ⬝ᵥ (B G *ᵥ ω) = ∑ p, (b G v * (B G *ᵥ ω)) p from rfl, bv_mul h]; simp
  rw [h1] at h2 ⊢
  simp only [Pi.smul_apply, Pi.one_apply, smul_eq_mul, mul_one] at h2
  rw [h2, zero_smul]
theorem Van.A_two (h : Van G v ω) : A G *ᵥ (B G *ᵥ ω) = 2 • (B G *ᵥ ω) := by
  rw [A_eq, h.B_zero hG hk, zero_add]
theorem one_dot_B (ω : V → K5) : (1 : V → K5) ⬝ᵥ (B G *ᵥ ω) = 0 := by
  rw [B_dot, B_1 hG hk, zero_dotProduct]
theorem Van.dot (h : Van G v ω) (ω' : V → K5) : (B G *ᵥ ω) ⬝ᵥ (B G *ᵥ ω') = 0 := by
  rw [B_dot, h.B_zero hG hk, zero_dotProduct]
theorem a_dot_q (h : Van G v ω) {i j : V} (hi : G.Adj v i) (hj : G.Adj v j) :
    a G j ⬝ᵥ (a G i * (B G *ᵥ ω)) = 0 := by
  by_cases hij : i = j
  · subst hij
    have h1 : a G i ⬝ᵥ (a G i * (B G *ᵥ ω)) = a G i ⬝ᵥ (B G *ᵥ ω) :=
      sum_congr rfl fun p _ => by by_cases h : G.Adj p i <;> simp [a, h]
    rw [h1, ← A_u, ← A_dot, h.A_two hG hk, u_dot, Pi.smul_apply, h.nb i hi, smul_zero]
  · rw [dotProduct_comm]
    have := q_disj hG h hi hj hij 1
    rwa [mul_one] at this
theorem one_dot_q (h : Van G v ω) {i : V} (hi : G.Adj v i) :
    (1 : V → K5) ⬝ᵥ (a G i * (B G *ᵥ ω)) = 0 := by
  rw [← a_dot_q hG hk h hi hi]
  exact sum_congr rfl fun p _ => by by_cases h : G.Adj p i <;> simp [a, h]
theorem av_dot_q (h : Van G v ω) (i : V) : a G v ⬝ᵥ (a G i * (B G *ᵥ ω)) = 0 := by
  have : a G v ⬝ᵥ (a G i * (B G *ᵥ ω)) = a G i ⬝ᵥ (a G v * (B G *ᵥ ω)) :=
    sum_congr rfl fun p _ => by simp only [Pi.mul_apply]; ring
  rw [this, av_mul h, dotProduct_zero]
theorem A_b (i : V) : A G *ᵥ b G i = 2 • b G i + 1 := by
  rw [A_eq, ← B_u, B_B hG hk, add_comm]; simp [u]
theorem A_a (i : V) : A G *ᵥ a G i = 1 - a G i + u i := by
  rw [← A_u, mulVec_mulVec, A_sq hG hk, add_mulVec, sub_mulVec, one_mulVec]
  congr 2; ext p; simp [mulVec, dotProduct, u]
theorem one_dot_one : (1 : V → K5) ⬝ᵥ 1 = 0 := by
  have := card_V hG hk; simp [this]
theorem one_dot_a (i : V) : (1 : V → K5) ⬝ᵥ a G i = 2 := by
  have := row hG hk i
  simpa [dotProduct, a, A_apply, G.adj_comm] using this

/-! ### `t` and its image, for the products that occur -/

theorem t_b (h : Van G v ω) {m : V} (hm : G.Adj v m) :
    t G (b G m) (B G *ᵥ ω) = B G *ᵥ ω - a G m * (B G *ᵥ ω) := by
  have h1 : t G (b G m) (B G *ᵥ ω) =
      (4 : K5) • (b G m * (B G *ᵥ ω)) + B G *ᵥ ω := by
    rw [t, h.A_two hG hk, A_b hG hk]
    ext p; simp; ring
  rw [h1, bn_mul h hm]
  ext p; simp; linear_combination (a G m p * (B G *ᵥ ω) p) * five
theorem t_bv (h : Van G v ω) : t G (b G v) (B G *ᵥ ω) = B G *ᵥ ω := by
  have h1 : t G (b G v) (B G *ᵥ ω) = (4 : K5) • (b G v * (B G *ᵥ ω)) + B G *ᵥ ω := by
    rw [t, h.A_two hG hk, A_b hG hk]
    ext p; simp; ring
  rw [h1, bv_mul h, smul_zero, zero_add]
theorem t_one (h : Van G v ω) : t G 1 (B G *ᵥ ω) = (4 : K5) • (B G *ᵥ ω) := by
  rw [t, h.A_two hG hk, A_1 hG hk]
  ext p; simp; ring
omit hG hk in
theorem sg_eq {x y : V → K5} (h : (1 : V → K5) ⬝ᵥ t G x y = 0) :
    sg G x y = -(A G *ᵥ t G x y + t G x y) := by
  have h' : ∑ q, t G x y q = 0 := by simpa [dotProduct] using h
  ext p; simp [sg, h']
theorem sg_b (h : Van G v ω) {m : V} (hm : G.Adj v m) :
    sg G (b G m) (B G *ᵥ ω) =
      (2 : K5) • (B G *ᵥ ω) + A G *ᵥ (a G m * (B G *ᵥ ω)) + a G m * (B G *ᵥ ω) := by
  have h1 := t_b hG hk h hm
  rw [sg_eq (by rw [h1, dotProduct_sub, one_dot_B hG hk, one_dot_q hG hk h hm, sub_zero]), h1,
    mulVec_sub, h.A_two hG hk]
  ext p; simp; linear_combination (-(B G *ᵥ ω) p) * five
theorem sg_bv (h : Van G v ω) : sg G (b G v) (B G *ᵥ ω) = (2 : K5) • (B G *ᵥ ω) := by
  have h1 := t_bv hG hk h
  rw [sg_eq (by rw [h1, one_dot_B hG hk]), h1, h.A_two hG hk]
  ext p; simp; linear_combination (-(B G *ᵥ ω) p) * five
theorem sg_one (h : Van G v ω) : sg G 1 (B G *ᵥ ω) = (3 : K5) • (B G *ᵥ ω) := by
  have h1 := t_one hG hk h
  rw [sg_eq (by rw [h1, dotProduct_smul, one_dot_B hG hk, smul_zero]), h1, mulVec_smul,
    h.A_two hG hk]
  ext p; simp; linear_combination (-3 * (B G *ᵥ ω) p) * five

/-! ### The pairing of mixed products -/

/-- the common part of the formulas below -/
theorem mixed (h : Van G v ω) (h' : Van G v ω') (ξ ζ : V → K5) (hξ : ξ ⬝ᵥ (B G *ᵥ ω') = 0) :
    gram G (E G ξ ω) (E G ζ ω') = 2 * ((ξ ⬝ᵥ B G *ᵥ ζ) * (ω ⬝ᵥ B G *ᵥ ω')) +
      (A G *ᵥ ((B G *ᵥ ξ) * (B G *ᵥ ζ))) ⬝ᵥ ((B G *ᵥ ω) * (B G *ᵥ ω')) +
      e G ((B G *ᵥ ξ) * (B G *ᵥ ω')) ((B G *ᵥ ζ) * (B G *ᵥ ω)) +
      t G (B G *ᵥ ξ) (B G *ᵥ ω) ⬝ᵥ sg G (B G *ᵥ ζ) (B G *ᵥ ω') := by
  rw [gram_E hG hk, hξ, e_eq, mul_comm (B G *ᵥ ω) (B G *ᵥ ζ)]; ring

omit hk hG in
theorem a_dot_mul (x y : V → K5) (i : V) : a G i ⬝ᵥ (x * y) = S G x y i :=
  sum_congr rfl fun p _ => by simp only [Pi.mul_apply]; ring
omit hk hG in
theorem root_dot (h : Van G v ω) (y : V → K5) :
    a G v ⬝ᵥ ((B G *ᵥ ω) * y) = 0 ∧ u v ⬝ᵥ ((B G *ᵥ ω) * y) = 0 ∧
      ∀ i, G.Adj v i → u i ⬝ᵥ ((B G *ᵥ ω) * y) = 0 := by
  refine ⟨?_, ?_, fun i hi => ?_⟩
  · rw [a_dot_mul, S, av_mul h, zero_dotProduct]
  · rw [u_dot, Pi.mul_apply, h.root, zero_mul]
  · rw [u_dot, Pi.mul_apply, h.nb i hi, zero_mul]
theorem one_dot_mul (h : Van G v ω) : (1 : V → K5) ⬝ᵥ ((B G *ᵥ ω) * (B G *ᵥ ω')) = 0 := by
  rw [← h.dot hG hk ω']; exact sum_congr rfl fun p _ => by simp

/-- inner product of `t` and its image -/
theorem ts (h : Van G v ω) (h' : Van G v ω') {m : V} (hm : G.Adj v m) :
    (B G *ᵥ ω) ⬝ᵥ sg G (b G m) (B G *ᵥ ω') = 3 * S G (B G *ᵥ ω) (B G *ᵥ ω') m := by
  rw [sg_b hG hk h' hm, dotProduct_add, dotProduct_add, dotProduct_smul, h.dot hG hk, A_dot,
    h.A_two hG hk, smul_dotProduct, ← S_right]
  simp; ring

theorem R1 (h : Van G v ω) (h' : Van G v ω') {i : V} (hi : G.Adj v i) :
    gram G (E G (u i) ω) (E G (u i) ω') =
      ω ⬝ᵥ B G *ᵥ ω' + 3 * S G (B G *ᵥ ω) (B G *ᵥ ω') i := by
  rw [mixed hG hk h h' _ _ (by rw [u_dot, h'.nb i hi])]
  simp only [B_u, u_dot]
  rw [b_self, b_sq, bn_mul h hi, bn_mul h' hi, e_same hG, mulVec_add, mulVec_smul, A_a hG hk, A_u,
    t_b hG hk h hi, sub_dotProduct, ts hG hk h h' hi, sg_b hG hk h' hi]
  simp only [add_dotProduct, sub_dotProduct, smul_dotProduct, dotProduct_add, dotProduct_smul,
    one_dot_mul hG hk h, a_dot_mul, (root_dot h _).2.2 i hi, q_same]
  rw [show (a G i * (B G *ᵥ ω)) ⬝ᵥ (A G *ᵥ (a G i * (B G *ᵥ ω'))) = 0 from e_same hG _ _ _,
    show (a G i * (B G *ᵥ ω)) ⬝ᵥ (B G *ᵥ ω') = S G (B G *ᵥ ω) (B G *ᵥ ω') i from rfl]
  simp only [smul_eq_mul]
  linear_combination (-(ω ⬝ᵥ B G *ᵥ ω')) * five

theorem R2 (h : Van G v ω) (h' : Van G v ω') {i m : V} (hi : G.Adj v i) (hm : G.Adj v m)
    (him : i ≠ m) : gram G (E G (u i) ω) (E G (u m) ω') =
      e G (a G i * (B G *ᵥ ω')) (a G m * (B G *ᵥ ω)) -
      e G (a G i * (B G *ᵥ ω)) (a G m * (B G *ᵥ ω')) +
      3 * S G (B G *ᵥ ω) (B G *ᵥ ω') i + 3 * S G (B G *ᵥ ω) (B G *ᵥ ω') m := by
  have him' : ¬ G.Adj i m := fun h => hG.tri hi h hm.symm
  rw [mixed hG hk h h' _ _ (by rw [u_dot, h'.nb i hi])]
  simp only [B_u, u_dot]
  rw [b_far him him', b_mul_b hG hi hm him, bn_mul h hm, bn_mul h' hi, A_u,
    (root_dot h _).1, t_b hG hk h hi, sub_dotProduct, ts hG hk h h' hm, sg_b hG hk h' hm]
  simp only [dotProduct_add, dotProduct_smul, q_disj hG h hi hm him]
  rw [show (a G i * (B G *ᵥ ω)) ⬝ᵥ (A G *ᵥ (a G m * (B G *ᵥ ω'))) =
      e G (a G i * (B G *ᵥ ω)) (a G m * (B G *ᵥ ω')) from rfl,
    show (a G i * (B G *ᵥ ω)) ⬝ᵥ (B G *ᵥ ω') = S G (B G *ᵥ ω) (B G *ᵥ ω') i from rfl]
  simp only [smul_eq_mul]
  linear_combination (-S G (B G *ᵥ ω) (B G *ᵥ ω') i) * five

theorem R3 (h : Van G v ω) (h' : Van G v ω') {i : V} (hi : G.Adj v i) :
    gram G (E G (u i) ω) (E G (u v) ω') =
      2 * (ω ⬝ᵥ B G *ᵥ ω') + S G (B G *ᵥ ω) (B G *ᵥ ω') i := by
  rw [mixed hG hk h h' _ _ (by rw [u_dot, h'.nb i hi])]
  simp only [B_u, u_dot]
  rw [b_adj hi.symm, b_mul_bv hG hi, bv_mul h, mulVec_add, mulVec_smul, mulVec_smul, A_u, A_u,
    add_dotProduct, smul_dotProduct, smul_dotProduct, (root_dot h _).1, a_dot_mul,
    t_b hG hk h hi, sg_bv hG hk h', sub_dotProduct, dotProduct_smul, dotProduct_smul,
    h.dot hG hk]
  rw [show (a G i * (B G *ᵥ ω)) ⬝ᵥ (B G *ᵥ ω') = S G (B G *ᵥ ω) (B G *ᵥ ω') i from rfl]
  simp [e]; ring
theorem R4 (h : Van G v ω) (h' : Van G v ω') {m : V} (hm : G.Adj v m) :
    gram G (E G (u v) ω) (E G (u m) ω') =
      2 * (ω ⬝ᵥ B G *ᵥ ω') + S G (B G *ᵥ ω) (B G *ᵥ ω') m := by
  rw [gram_symm, R3 hG hk h' h hm, S_comm, B_dot, dotProduct_comm]
theorem R5 (h : Van G v ω) (h' : Van G v ω') :
    gram G (E G (u v) ω) (E G (u v) ω') = ω ⬝ᵥ B G *ᵥ ω' := by
  rw [mixed hG hk h h' _ _ (by rw [u_dot, h'.root])]
  simp only [B_u, u_dot]
  rw [b_self, b_sq, bv_mul h, mulVec_add, mulVec_smul, A_a hG hk, A_u,
    t_bv hG hk h, sg_bv hG hk h', dotProduct_smul, h.dot hG hk]
  simp only [add_dotProduct, sub_dotProduct, smul_dotProduct, one_dot_mul hG hk h,
    (root_dot h _).1, (root_dot h _).2.1]
  simp [e]; linear_combination (-(ω ⬝ᵥ B G *ᵥ ω')) * five

theorem B_bv : B G *ᵥ b G v = 1 := by rw [← B_u, B_B hG hk]; simp [u]
theorem bv_dot (h : Van G v ω) : b G v ⬝ᵥ (B G *ᵥ ω) = 0 := by
  rw [← B_u, ← B_dot, h.B_zero hG hk, dotProduct_zero]

theorem R6 (h : Van G v ω) (h' : Van G v ω') {m : V} (hm : G.Adj v m) :
    gram G (E G (b G v) ω) (E G (u m) ω') =
      2 * (ω ⬝ᵥ B G *ᵥ ω') + S G (B G *ᵥ ω) (B G *ᵥ ω') m := by
  rw [mixed hG hk h h' _ _ (bv_dot hG hk h')]
  simp only [B_u, B_bv hG hk, one_mul]
  have h1 : b G v ⬝ᵥ b G m = 1 := by
    rw [← B_u m, B_dot, B_bv hG hk, dot_u]; rfl
  have h2 : b G m ⬝ᵥ ((B G *ᵥ ω) * (B G *ᵥ ω')) = S G (B G *ᵥ ω) (B G *ᵥ ω') m := by
    rw [b_eq, sub_dotProduct, smul_dotProduct, (root_dot h _).2.2 m hm, a_dot_mul]; simp
  rw [h1, A_b hG hk, add_dotProduct, smul_dotProduct, h2, one_dot_mul hG hk h, bn_mul h hm, e_eq,
    h'.A_two hG hk, smul_dotProduct, ← S_right, t_one hG hk h, smul_dotProduct, ts hG hk h h' hm,
    S_comm (B G *ᵥ ω')]
  simp; linear_combination (3 * S G (B G *ᵥ ω) (B G *ᵥ ω') m) * five
theorem R7 (h : Van G v ω) (h' : Van G v ω') :
    gram G (E G (b G v) ω) (E G (u v) ω') = 2 * (ω ⬝ᵥ B G *ᵥ ω') := by
  rw [mixed hG hk h h' _ _ (bv_dot hG hk h')]
  simp only [B_u, B_bv hG hk, one_mul]
  have h1 : b G v ⬝ᵥ b G v = 1 := by
    nth_rewrite 2 [← B_u v]; rw [B_dot, B_bv hG hk, dot_u]; rfl
  have h2 : b G v ⬝ᵥ ((B G *ᵥ ω) * (B G *ᵥ ω')) = 0 := by
    rw [b_eq, sub_dotProduct, smul_dotProduct, (root_dot h _).2.1, (root_dot h _).1]; simp
  rw [h1, A_b hG hk, add_dotProduct, smul_dotProduct, h2, one_dot_mul hG hk h, bv_mul h,
    t_one hG hk h, sg_bv hG hk h', smul_dotProduct, dotProduct_smul, h.dot hG hk]
  simp [e]

/-! ### The family whose pairing is the completed matrix -/

theorem q_B (h : Van G v ω) {i : V} (hi : G.Adj v i) :
    a G i * (B G *ᵥ q G i ω) = (3 : K5) • (a G i * (B G *ᵥ ω)) := by
  ext p
  simp only [Pi.mul_apply, Pi.smul_apply, smul_eq_mul]
  by_cases hp : G.Adj p i
  · have h1 : (A G *ᵥ q G i ω) p = 0 := sum_eq_zero fun r _ => by
      by_cases hr : G.Adj r i
      · have : ¬ G.Adj p r := fun h => hG.tri h hr hp.symm
        simp [this]
      · simp [q, a, hr]
    have h2 : (B G *ᵥ q G i ω) p = -2 * (B G *ᵥ ω) p := by
      have := congrFun (A_eq (G := G) (q G i ω)) p
      rw [h1, Pi.add_apply, Pi.smul_apply] at this
      have h3 : q G i ω p = (B G *ᵥ ω) p := by simp [q, a, hp]
      rw [h3, two_smul] at this
      linear_combination -this
    rw [h2]; linear_combination (-(a G i p) * (B G *ᵥ ω) p) * five
  · simp [a, hp]

theorem q_van (h : Van G v ω) {i : V} (hi : G.Adj v i) : Van G v (q G i ω) := by
  have hB : ∀ p, (B G *ᵥ q G i ω) p = b G p ⬝ᵥ q G i ω := fun p => by
    rw [← B_u, ← B_dot, u_dot]
  constructor
  · rw [hB, b_eq, sub_dotProduct, q, av_dot_q hG hk h, smul_dotProduct, u_dot, Pi.mul_apply, h.root]
    simp
  · intro j hj
    rw [hB, b_eq, sub_dotProduct, q, a_dot_q hG hk h hi hj, smul_dotProduct, u_dot, Pi.mul_apply,
      h.nb j hj]
    simp

def row' (G : SimpleGraph V) [DecidableRel G.Adj] (v i : V) (ω : V → K5) : Matrix V V K5 :=
  E G (u i) (ω + (3 : K5) • q G i ω) + (E G (u v) ((3 : K5) • q G i ω) +
    E G (b G v) ((3 : K5) • q G i ω))
def col' (G : SimpleGraph V) [DecidableRel G.Adj] (v m : V) (ω : V → K5) : Matrix V V K5 :=
  E G (u m) ω + E G (u v) (q G m ω)

omit hG hk in
theorem S_smul (c : K5) (x y : V → K5) (i : V) : S G (c • x) y i = c * S G x y i := by
  rw [S, mul_smul_comm, smul_dotProduct]; rfl

theorem entry (h : Van G v ω) (h' : Van G v ω') {i m : V} (hi : G.Adj v i) (hm : G.Adj v m) :
    gram G (row' G v i ω) (col' G v m ω') = if i = m then ω ⬝ᵥ B G *ᵥ ω' else
      (a G i * (B G *ᵥ ω')) ⬝ᵥ (A G *ᵥ (a G m * (B G *ᵥ (ω + (3 : K5) • q G i ω))) +
        (2 : K5) • (B G *ᵥ ω)) := by
  have hq := q_van hG hk h hi
  have hq3 := hq.smul 3
  have h1 := h.add hq3
  have hm' := q_van hG hk h' hm
  -- pairings
  have b1 : ∀ ζ : V → K5, ζ ⬝ᵥ B G *ᵥ q G m ω' = S G (B G *ᵥ ζ) (B G *ᵥ ω') m := fun ζ => by
    rw [B_dot, S_right]; rfl
  have b2 : (q G i ω) ⬝ᵥ B G *ᵥ ω' = S G (B G *ᵥ ω) (B G *ᵥ ω') i := rfl
  have s1 : S G (B G *ᵥ (ω + (3 : K5) • q G i ω)) = fun y j =>
      S G (B G *ᵥ ω) y j + 3 * S G (B G *ᵥ q G i ω) y j := by
    ext y j
    rw [mulVec_add, mulVec_smul]
    simp [S, mul_add, add_dotProduct]
  have z1 : a G i * (B G *ᵥ (ω + (3 : K5) • q G i ω)) = 0 := by
    rw [mulVec_add, mulVec_smul, mul_add, mul_smul_comm, q_B hG hk h hi]
    ext p; simp
    linear_combination (2 * (a G i p * (B G *ᵥ ω) p)) * five
  have z2 : ∀ y, S G (B G *ᵥ (ω + (3 : K5) • q G i ω)) y i = 0 := fun y => by
    rw [S, z1, zero_dotProduct]
  have z3 : ∀ y, S G (B G *ᵥ q G i ω) y i = 3 * S G (B G *ᵥ ω) y i := fun y => by
    rw [S, q_B hG hk h hi, smul_dotProduct]; rfl
  simp only [row', col', gram_add_left, gram_add_right]
  rw [R3 hG hk h1 hm' hi, R4 hG hk hq3 h' hm, R5 hG hk hq3 hm', R6 hG hk hq3 h' hm,
    R7 hG hk hq3 hm']
  simp only [b1, z2, mulVec_smul, S_smul, smul_dotProduct, smul_eq_mul, b2]
  by_cases him : i = m
  · subst him
    rw [ite_eq_left rfl, R1 hG hk h1 h' hi, z2, z3, add_dotProduct, smul_dotProduct, b2,
      smul_eq_mul]
    linear_combination (12 * S G (B G *ᵥ ω) (B G *ᵥ ω') i) * five
  · rw [ite_eq_right him, R2 hG hk h1 h' hi hm him, z2, z1, dotProduct_add, dotProduct_smul,
      show (a G i * (B G *ᵥ ω')) ⬝ᵥ (B G *ᵥ ω) = S G (B G *ᵥ ω') (B G *ᵥ ω) i from rfl,
      S_comm (B G *ᵥ ω')]
    simp only [e, zero_dotProduct, smul_eq_mul]
    linear_combination (S G (B G *ᵥ (ω + (3 : K5) • q G i ω)) (B G *ᵥ ω') m +
      2 * S G (B G *ᵥ ω) (B G *ᵥ ω') i + 3 * S G (B G *ᵥ q G i ω) (B G *ᵥ ω') m) * five

/-! ### Products of two neighbours -/

theorem t_bb {j l : V} (hj : G.Adj v j) (hl : G.Adj v l) (hjl : j ≠ l) :
    t G (b G j) (b G l) = b G j + b G l - u v := by
  have h1 : t G (b G j) (b G l) = (4 : K5) • (b G j * b G l) + b G j + b G l := by
    rw [t, A_b hG hk, A_b hG hk]; ext p; simp; ring
  rw [h1, b_mul_b hG hj hl hjl]
  ext p; simp; linear_combination (u v p) * five

/-- functions constant on branches do not see the part next to `l` of a mixed vector -/
theorem flat (h : Van G v ω) {l : V} (hl : G.Adj v l) {j : V} (hj : G.Adj v j) :
    u v ⬝ᵥ (a G l * (B G *ᵥ ω)) = 0 ∧ u j ⬝ᵥ (a G l * (B G *ᵥ ω)) = 0 ∧
      b G j ⬝ᵥ (a G l * (B G *ᵥ ω)) = 0 := by
  have h1 : u j ⬝ᵥ (a G l * (B G *ᵥ ω)) = 0 := by rw [u_dot, Pi.mul_apply, h.nb j hj, mul_zero]
  refine ⟨by rw [u_dot, Pi.mul_apply, h.root, mul_zero], h1, ?_⟩
  rw [b_eq, sub_dotProduct, a_dot_q hG hk h hl hj, smul_dotProduct, h1]; simp

theorem pair_zero (h : Van G v ω) {j l : V} (hj : G.Adj v j) (hl : G.Adj v l) (hjl : j ≠ l)
    (ξ : V → K5)
    (h1 : ∀ j l, G.Adj v j → G.Adj v l → e G (b G j * (B G *ᵥ ξ)) (a G l * (B G *ᵥ ω)) = 0)
    (h2 : (b G j + b G l - u v) ⬝ᵥ sg G (B G *ᵥ ξ) (B G *ᵥ ω) = 0) :
    gram G (E G (u j) (u l)) (E G ξ ω) = 0 := by
  rw [gram_E hG hk]
  simp only [B_u, u_dot]
  rw [h.nb j hj, h.nb l hl, t_bb hG hk hj hl hjl, h2, bn_mul h hl, bn_mul h hj, h1 j l hj hl,
    e_symm, h1 l j hl hj]
  simp

theorem pair_dot (h : Van G v ω) {j : V} (hj : G.Adj v j) : b G j ⬝ᵥ (B G *ᵥ ω) = 0 := by
  rw [← B_u, ← B_dot, h.B_zero hG hk, dotProduct_zero]

theorem pair_u (h : Van G v ω) {j l i : V} (hj : G.Adj v j) (hl : G.Adj v l) (hjl : j ≠ l)
    (hi : G.Adj v i) : gram G (E G (u j) (u l)) (E G (u i) ω) = 0 := by
  apply pair_zero hG hk h hj hl hjl
  · intro j l hj hl
    rw [B_u, e_eq]
    by_cases hji : j = i
    · subst hji
      rw [b_sq, mulVec_add, mulVec_smul, A_a hG hk, A_u]
      simp only [add_dotProduct, sub_dotProduct, smul_dotProduct, one_dot_q hG hk h hl,
        a_dot_q hG hk h hl hj, (flat hG hk h hl hj).2.1]
      simp
    · rw [b_mul_b hG hj hi hji, A_u, av_dot_q hG hk h]
  · rw [B_u, sg_b hG hk h hi]
    have h3 : ∀ j, G.Adj v j → b G j ⬝ᵥ (A G *ᵥ (a G i * (B G *ᵥ ω))) = 0 := fun j hj => by
      rw [A_dot, A_b hG hk, add_dotProduct, smul_dotProduct, (flat hG hk h hi hj).2.2,
        one_dot_q hG hk h hi]; simp
    simp only [sub_dotProduct, add_dotProduct, dotProduct_add, dotProduct_smul, h3 j hj, h3 l hl,
      pair_dot hG hk h hj, pair_dot hG hk h hl, (flat hG hk h hi hj).2.2, (flat hG hk h hi hl).2.2,
      (flat hG hk h hi hj).1]
    rw [A_dot, A_u, av_dot_q hG hk h, u_dot, h.root]; simp
theorem pair_uv (h : Van G v ω) {j l : V} (hj : G.Adj v j) (hl : G.Adj v l) (hjl : j ≠ l) :
    gram G (E G (u j) (u l)) (E G (u v) ω) = 0 := by
  apply pair_zero hG hk h hj hl hjl
  · intro j l hj hl
    rw [B_u, e_eq, b_mul_bv hG hj, mulVec_add, mulVec_smul, mulVec_smul, A_u, A_u, add_dotProduct,
      smul_dotProduct, smul_dotProduct, av_dot_q hG hk h, a_dot_q hG hk h hl hj]; simp
  · rw [B_u, sg_bv hG hk h]
    simp only [sub_dotProduct, add_dotProduct, dotProduct_smul, pair_dot hG hk h hj,
      pair_dot hG hk h hl, u_dot, h.root]; simp
theorem pair_bv (h : Van G v ω) {j l : V} (hj : G.Adj v j) (hl : G.Adj v l) (hjl : j ≠ l) :
    gram G (E G (u j) (u l)) (E G (b G v) ω) = 0 := by
  apply pair_zero hG hk h hj hl hjl
  · intro j l hj hl
    rw [B_bv hG hk, mul_one, e_eq, A_b hG hk, add_dotProduct, smul_dotProduct,
      (flat hG hk h hl hj).2.2, one_dot_q hG hk h hl]; simp
  · rw [B_bv hG hk, sg_one hG hk h]
    simp only [sub_dotProduct, add_dotProduct, dotProduct_smul, pair_dot hG hk h hj,
      pair_dot hG hk h hl, u_dot, h.root]; simp

theorem pair_col (h : Van G v ω) {j l m : V} (hj : G.Adj v j) (hl : G.Adj v l) (hjl : j ≠ l)
    (hm : G.Adj v m) : gram G (E G (u j) (u l)) (col' G v m ω) = 0 := by
  rw [col', gram_add_right, pair_u hG hk h hj hl hjl hm,
    pair_uv hG hk (q_van hG hk h hm) hj hl hjl, add_zero]

/-- The pairing of two products of neighbours. -/
theorem pair_pair {j l j' l' : V} (hj : G.Adj v j) (hl : G.Adj v l) (hjl : j ≠ l)
    (hj' : G.Adj v j') (hl' : G.Adj v l') (hjl' : j' ≠ l') :
    gram G (E G (u j) (u l)) (E G (u j') (u l')) =
      1 - ∑ q, sym (u j') (u l') j q - ∑ q, sym (u j') (u l') l q +
        4 * sym (u j') (u l') j l := by
  have far : ∀ {x y}, G.Adj v x → G.Adj v y → x ≠ y → ¬ G.Adj x y := fun hx hy _ h' =>
    hG.tri hx h' hy.symm
  have bb : ∀ x y : V, b G x ⬝ᵥ b G y = 1 := fun x y => by
    rw [← B_u y, B_dot, ← B_u x, B_B hG hk]; simp [u]
  have bav : ∀ {x}, G.Adj v x → b G x ⬝ᵥ a G v = 3 := fun {x} hx => by
    rw [← A_u, A_dot, A_b hG hk, dot_u, Pi.add_apply, Pi.smul_apply, b_adj hx]; simp; decide
  have one_b : ∀ x, (1 : V → K5) ⬝ᵥ b G x = 0 := fun x => by rw [← B_u, one_dot_B hG hk]
  have h1 : t G (b G j) (b G l) ⬝ᵥ sg G (b G j') (b G l') = 1 := by
    have s1 : ∑ q, t G (b G j') (b G l') q = -1 := by
      have : ∑ q, t G (b G j') (b G l') q = (1 : V → K5) ⬝ᵥ t G (b G j') (b G l') := by
        simp [dotProduct]
      rw [this, t_bb hG hk hj' hl' hjl', dotProduct_sub, dotProduct_add, one_b, one_b, dot_u]; simp
    have s2 : sg G (b G j') (b G l') =
        (2 : K5) • b G j' + (2 : K5) • b G l' + a G v + u v := by
      have s3 : sg G (b G j') (b G l') = -(A G *ᵥ t G (b G j') (b G l') + t G (b G j') (b G l') +
          (2 * (-1 : K5)) • (1 : V → K5)) := by ext p; simp [sg, s1]
      rw [s3, t_bb hG hk hj' hl' hjl', mulVec_sub, mulVec_add, A_b hG hk, A_b hG hk, A_u]
      ext p; simp
      linear_combination (-(b G j' p) - b G l' p) * five
    rw [s2, t_bb hG hk hj hl hjl]
    simp only [sub_dotProduct, add_dotProduct, dotProduct_add, dotProduct_smul, bb, bav hj, bav hl,
      dot_u, u_dot, b_adj hj, b_adj hl, b_adj hj', b_adj hl', u_apply]
    simp [a]; decide
  have g0 : e G (u v) (u v) = 0 := by rw [e, A_u, u_dot]; simp [a]
  have g1 : ∀ {x}, G.Adj v x → e G (b G x * b G x) (u v) = 4 := fun {x} hx => by
    rw [e_eq, dot_u, b_sq, mulVec_add, mulVec_smul, A_a hG hk, A_u]
    simp [a, hx, u_apply, hx.ne]
  have g2 : ∀ {x y}, G.Adj v x → G.Adj v y → x ≠ y → e G (b G x * b G x) (b G y * b G y) = 4 :=
    fun {x y} hx hy hxy => by
      have h2 : a G x ⬝ᵥ a G y = 1 := by
        rw [← A_u y, A_dot, A_a hG hk, dot_u]
        simp [a, far hx hy hxy, far hy hx hxy.symm, u_apply, hxy.symm]
      have h3 : ¬ G.Adj y x := far hy hx hxy.symm
      rw [e_eq, b_sq, b_sq, mulVec_add, mulVec_smul, A_a hG hk, A_u]
      simp only [sub_dotProduct, add_dotProduct, dotProduct_add, dotProduct_smul, smul_dotProduct,
        one_dot_a hG hk, h2, dot_u, u_dot]
      simp [a, h3, far hx hy hxy, u_apply, hxy.symm]; decide
  have g3 : ∀ {x}, G.Adj v x → e G (u v) (b G x * b G x) = 4 := fun hx => by
    rw [e_symm, g1 hx]
  have s : ∀ x, ∑ q, sym (u j') (u l') x q = (if x = j' then 1 else 0) + if x = l' then 1 else 0 :=
    fun x => by simp [sym_apply, sum_add_distrib, u_apply]
  rw [gram_E hG hk]
  simp only [B_u, u_dot, s, sym_apply]
  rw [h1]
  by_cases c1 : j = j'
  · subst c1
    have n1 : ¬ l = j := hjl.symm
    by_cases c2 : l = l'
    · subst c2
      rw [b_self, b_self, b_far hjl (far hj hl hjl), g2 hj hl hjl, mul_comm (b G l) (b G j),
        b_mul_b hG hj hl hjl, g0]
      simp [u_apply, hjl, n1]; decide
    · rw [b_far c2 (far hl hl' c2), b_far n1 (far hl hj n1), b_mul_b hG hl hl' c2, g1 hj,
        b_mul_b hG hj hl' hjl', b_mul_b hG hl hj n1, g0]
      simp [u_apply, hjl, n1, c2, hjl']; decide
  · by_cases c2 : l = l'
    · subst c2
      rw [b_far c1 (far hj hj' c1), b_far hjl (far hj hl hjl), b_mul_b hG hj hj' c1, g3 hl,
        b_mul_b hG hj hl hjl, b_mul_b hG hl hj' hjl'.symm, g0]
      simp [u_apply, hjl, c1, hjl'.symm]; decide
    · by_cases c3 : j = l'
      · subst c3
        by_cases c4 : l = j'
        · subst c4
          rw [b_far c1 (far hj hj' c1), b_self, b_self, b_mul_b hG hj hj' c1,
            b_mul_b hG hl hl' c2, g0, g2 hj hl hjl]
          simp [u_apply, hjl, c1, c2]; decide
        · rw [b_far c1 (far hj hj' c1), b_far c4 (far hl hj' c4), b_mul_b hG hj hj' c1,
            b_mul_b hG hl hl' c2, g0, b_mul_b hG hl hj' c4, g1 hj]
          simp [u_apply, hjl, c1, c2, c4]; decide
      · by_cases c4 : l = j'
        · subst c4
          rw [b_far c1 (far hj hj' c1), b_far c3 (far hj hl' c3), b_mul_b hG hj hj' c1,
            b_mul_b hG hl hl' c2, g0, b_mul_b hG hj hl' c3, g3 hl]
          simp [u_apply, hjl, c1, c2, c3]; decide
        · rw [b_far c1 (far hj hj' c1), b_far c3 (far hj hl' c3), b_mul_b hG hj hj' c1,
            b_mul_b hG hl hl' c2, g0, b_mul_b hG hj hl' c3, b_mul_b hG hl hj' c4, g0]
          simp [u_apply, hjl, c1, c2, c3, c4]

end
end MooreRank.Five

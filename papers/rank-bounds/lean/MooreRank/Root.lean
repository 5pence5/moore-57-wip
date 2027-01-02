import MooreRank.Pairs
/-! # The pairing at a root `v` -/
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
namespace MooreRank
open Matrix Finset
variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj] {k : ℕ}

/-- column `i` of `N` -/
def b (G : SimpleGraph V) [DecidableRel G.Adj] (i : V) : V → K3 := fun q => N G q i
/-- column `i` of `A` -/
def a (G : SimpleGraph V) [DecidableRel G.Adj] (i : V) : V → K3 := fun q => A G q i
/-- the unit vector at `i` -/
def u (i : V) : V → K3 := Pi.single i 1

theorem N_u (i : V) : N G *ᵥ u i = b G i := by ext q; simp [u, b]
theorem A_u (i : V) : A G *ᵥ u i = a G i := by ext q; simp [u, a]
theorem u_dot (i : V) (f : V → K3) : u i ⬝ᵥ f = f i := by simp [u]
theorem dot_u (i : V) (f : V → K3) : f ⬝ᵥ u i = f i := by simp [u]
theorem u_apply (i q : V) : (u i : V → K3) q = if q = i then 1 else 0 := by
  simp [u, Pi.single_apply]
theorem b_eq (i : V) : b G i = 1 + a G i - u i := by
  ext q; simp [b, a, u_apply, N_apply]; ring
theorem b_adj {p q : V} (h : G.Adj q p) : b G p q = -1 := N_adj h
theorem b_far {p q : V} (h : q ≠ p) (h' : ¬ G.Adj q p) : b G p q = 1 := N_far h h'
theorem b_self (p : V) : b G p p = 0 := N_self p

theorem e_add_left (f f' g : V → K3) : e G (f + f') g = e G f g + e G f' g := add_dotProduct _ _ _
theorem e_add_right (f g g' : V → K3) : e G f (g + g') = e G f g + e G f g' := by
  rw [e, mulVec_add, dotProduct_add]; rfl
theorem e_eq (f g : V → K3) : e G f g = (A G *ᵥ f) ⬝ᵥ g := by rw [e_symm, e, dotProduct_comm]

section
variable (hG : Moore G k) [Nonempty V] (hk : (k : K3) = 0)
include hG hk

theorem N_dot_N (ξ η : V → K3) : (N G *ᵥ ξ) ⬝ᵥ (N G *ᵥ η) = 0 := by
  rw [dotProduct_mulVec, ← mulVec_transpose, N_T, mulVec_mulVec, NN hG hk]; simp
theorem b_dot_N (i : V) (ξ : V → K3) : b G i ⬝ᵥ (N G *ᵥ ξ) = 0 := by
  rw [← N_u]; exact N_dot_N hG hk _ _
theorem b_dot_b (i j : V) : b G i ⬝ᵥ b G j = 0 := by
  rw [← N_u j]; exact b_dot_N hG hk _ _
theorem one_dot_one : (1 : V → K3) ⬝ᵥ 1 = 1 := by
  have := card_V hG hk; simp [this]
theorem one_dot_N (ξ : V → K3) : (1 : V → K3) ⬝ᵥ (N G *ᵥ ξ) = 0 := by
  rw [dotProduct_mulVec, ← mulVec_transpose, N_T]
  have : N G *ᵥ (1 : V → K3) = 0 := by
    ext p; have := congrFun (congrFun (NJ hG hk) p) p
    simpa [Matrix.mul_apply, mulVec, dotProduct] using this
  rw [this]; simp
theorem one_dot_b (i : V) : (1 : V → K3) ⬝ᵥ b G i = 0 := by
  rw [← N_u]; exact one_dot_N hG hk _
theorem one_dot_a (i : V) : (1 : V → K3) ⬝ᵥ a G i = 0 := by
  have := congrFun (A_one hG hk) i
  simpa [mulVec, dotProduct, a, A_apply, G.adj_comm] using this
theorem A_b (i : V) : A G *ᵥ b G i = b G i := by rw [← N_u]; exact A_mulVec_N hG hk _
theorem A_1 : A G *ᵥ (1 : V → K3) = 0 := A_one hG hk
theorem a_dot_N (i : V) (ξ : V → K3) : a G i ⬝ᵥ (N G *ᵥ ξ) = (N G *ᵥ ξ) i := by
  rw [← A_u, ← e_eq, e, A_mulVec_N hG hk, u_dot]
theorem a_dot_b (i j : V) : a G i ⬝ᵥ b G j = b G j i := by
  rw [← N_u]; exact a_dot_N hG hk _ _

omit hk in
theorem b_mul_b {v i m : V} (hi : G.Adj v i) (hm : G.Adj v m) (him : i ≠ m) :
    b G i * b G m = b G i + b G m - 1 + u v := by
  ext q
  simp only [Pi.mul_apply, Pi.add_apply, Pi.sub_apply, Pi.one_apply, u_apply]
  have him' : ¬ G.Adj i m := fun h => hG.tri hi h hm.symm
  by_cases h1 : q = i
  · subst h1; rw [b_self, b_far him him']; simp [hi.ne']
  by_cases h2 : q = m
  · subst h2; rw [b_self, b_far him.symm (fun h => him' h.symm)]; simp [hm.ne']
  by_cases h3 : G.Adj q i
  · by_cases h4 : G.Adj q m
    · have : q = v := hG.uniq him h3 h4 hi hm
      subst this; rw [b_adj h3, b_adj h4]; simp; decide
    · have : q ≠ v := by rintro rfl; exact h4 hm
      rw [b_adj h3, b_far h2 h4]; simp [this]
  · have : q ≠ v := by rintro rfl; exact h3 hi
    by_cases h4 : G.Adj q m
    · rw [b_adj h4, b_far h1 h3]; simp [this]
    · rw [b_far h1 h3, b_far h2 h4]; simp [this]

omit hG hk in
theorem b_sq (i : V) : b G i * b G i = 1 - u i := by
  ext q
  simp only [Pi.mul_apply, Pi.sub_apply, Pi.one_apply, u_apply]
  by_cases h1 : q = i
  · subst h1; rw [b_self]; simp
  by_cases h3 : G.Adj q i
  · rw [b_adj h3]; simp [h1]
  · rw [b_far h1 h3]; simp [h1]

/-- `ω` gives a vector vanishing at all neighbours of `v` -/
def Van (G : SimpleGraph V) [DecidableRel G.Adj] (v : V) (ω : V → K3) : Prop :=
  ∀ i, G.Adj v i → (N G *ᵥ ω) i = 0

variable {v : V} {ω ω' : V → K3}

theorem Van.root (h : Van G v ω) : (N G *ᵥ ω) v = 0 := by
  rw [← A_mulVec_N hG hk]
  refine sum_eq_zero fun q _ => ?_
  by_cases hq : G.Adj v q
  · rw [h q hq, mul_zero]
  · simp [hq]

/-- the part of the inner product of two vectors on the neighbours of `i` -/
def S (G : SimpleGraph V) [DecidableRel G.Adj] (x y : V → K3) (i : V) : K3 := a G i ⬝ᵥ (x * y)
omit hG hk in
theorem S_comm (x y : V → K3) (i : V) : S G x y i = S G y x i := by rw [S, S, mul_comm]

omit hG hk in
theorem b_mul (h : Van G v ω) {i : V} (hi : G.Adj v i) :
    b G i * (N G *ᵥ ω) = N G *ᵥ ω + a G i * (N G *ᵥ ω) := by
  ext q; rw [b_eq]
  by_cases hq : q = i
  · subst hq; simp [h q hi]
  · simp [u_apply, hq]; ring

theorem e_bb (h : Van G v ω) (h' : Van G v ω') {i m : V} (hi : G.Adj v i) (hm : G.Adj v m) :
    e G (b G i * (N G *ᵥ ω')) (b G m * (N G *ᵥ ω)) =
      S G (N G *ᵥ ω) (N G *ᵥ ω') i + S G (N G *ᵥ ω) (N G *ᵥ ω') m +
        e G (a G i * (N G *ᵥ ω')) (a G m * (N G *ᵥ ω)) := by
  rw [b_mul h' hi, b_mul h hm]
  simp only [e_add_left, e_add_right]
  have h1 : e G (N G *ᵥ ω') (N G *ᵥ ω) = 0 := by
    rw [e, A_mulVec_N hG hk]; exact N_dot_N hG hk _ _
  have h2 : e G (N G *ᵥ ω') (a G m * (N G *ᵥ ω)) = S G (N G *ᵥ ω) (N G *ᵥ ω') m := by
    rw [e_eq, A_mulVec_N hG hk, S]
    exact sum_congr rfl fun p _ => by simp only [Pi.mul_apply]; ring
  have h3 : e G (a G i * (N G *ᵥ ω')) (N G *ᵥ ω) = S G (N G *ᵥ ω) (N G *ᵥ ω') i := by
    rw [e, A_mulVec_N hG hk, S]
    exact sum_congr rfl fun p _ => by simp only [Pi.mul_apply]; ring
  rw [h1, h2, h3]; ring

theorem b_dot_mul (h : Van G v ω) {i : V} (hi : G.Adj v i) :
    b G i ⬝ᵥ ((N G *ᵥ ω) * (N G *ᵥ ω')) = S G (N G *ᵥ ω) (N G *ᵥ ω') i := by
  have : b G i ⬝ᵥ ((N G *ᵥ ω) * (N G *ᵥ ω')) =
      (b G i * (N G *ᵥ ω)) ⬝ᵥ (N G *ᵥ ω') :=
    sum_congr rfl fun p _ => by simp only [Pi.mul_apply]; ring
  rw [this, b_mul h hi, add_dotProduct, N_dot_N hG hk, zero_add, S]
  exact sum_congr rfl fun p _ => by simp only [Pi.mul_apply]; ring

/-- **Mixed products, different branches.** -/
theorem mixed_ne (h : Van G v ω) (h' : Van G v ω') {i m : V} (hi : G.Adj v i) (hm : G.Adj v m)
    (him : i ≠ m) : gram G (E G (u i) ω) (E G (u m) ω') =
      -(ω ⬝ᵥ N G *ᵥ ω' - e G (a G i * (N G *ᵥ ω')) (a G m * (N G *ᵥ ω))) := by
  have him' : ¬ G.Adj i m := fun h => hG.tri hi h hm.symm
  have h1 : e G (b G i * b G m) ((N G *ᵥ ω) * (N G *ᵥ ω')) =
      S G (N G *ᵥ ω) (N G *ᵥ ω') i + S G (N G *ᵥ ω) (N G *ᵥ ω') m := by
    rw [e_eq, b_mul_b hG hi hm him]
    simp only [mulVec_add, mulVec_sub, A_b hG hk, A_1 hG hk, A_u, add_dotProduct, sub_dotProduct]
    rw [b_dot_mul hG hk h hi, b_dot_mul hG hk h hm]
    have : a G v ⬝ᵥ ((N G *ᵥ ω) * (N G *ᵥ ω')) = 0 := sum_eq_zero fun q _ => by
      by_cases hq : G.Adj q v
      · simp [h q hq.symm]
      · simp [a, hq]
    rw [this]; simp
  rw [gram_E hG hk]
  simp only [N_u, u_dot]
  rw [b_far him him', h' i hi, h1, mul_comm (N G *ᵥ ω) (b G m), e_bb hG hk h h' hi hm]
  ring

/-- **Mixed products, same branch.** -/
theorem mixed_self (h : Van G v ω) (h' : Van G v ω') {i : V} (hi : G.Adj v i) :
    gram G (E G (u i) ω) (E G (u i) ω') = 0 := by
  have h1 : e G (b G i * b G i) ((N G *ᵥ ω) * (N G *ᵥ ω')) = - S G (N G *ᵥ ω) (N G *ᵥ ω') i := by
    rw [e_eq, b_sq, mulVec_sub, A_1 hG hk, A_u, zero_sub, neg_dotProduct, S]
  have h2 : e G (a G i * (N G *ᵥ ω')) (a G i * (N G *ᵥ ω)) = 0 := by
    rw [e_sum]
    refine sum_eq_zero fun p _ => sum_eq_zero fun q _ => ?_
    by_cases hp : G.Adj p i
    · by_cases hq : G.Adj q i
      · have : ¬ G.Adj p q := fun h => hG.tri h hq hp.symm
        simp [this]
      · simp [a, hq]
    · simp [a, hp]
  rw [gram_E hG hk]
  simp only [N_u, u_dot]
  rw [b_self, h' i hi, h1, mul_comm (N G *ᵥ ω) (b G i), e_bb hG hk h h' hi hi, h2]
  generalize S G (N G *ᵥ ω) (N G *ᵥ ω') i = x
  revert x; simp; decide

/-- products of two neighbour axes do not see vectors vanishing at the neighbours -/
theorem e_zero (h : Van G v ω) {i m j : V} (hi : G.Adj v i) (hm : G.Adj v m) (hj : G.Adj v j) :
    e G (b G i * b G m) (b G j * (N G *ᵥ ω)) = 0 := by
  have h1 : ∀ i, G.Adj v i → a G i ⬝ᵥ (a G j * (N G *ᵥ ω)) = 0 := fun i hi => by
    by_cases hij : i = j
    · subst hij
      have : a G i ⬝ᵥ (a G i * (N G *ᵥ ω)) = a G i ⬝ᵥ (N G *ᵥ ω) :=
        sum_congr rfl fun q _ => by by_cases hq : G.Adj q i <;> simp [a, hq]
      rw [this, a_dot_N hG hk, h i hi]
    · refine sum_eq_zero fun q _ => ?_
      by_cases h3 : G.Adj q i
      · by_cases h4 : G.Adj q j
        · have : q = v := hG.uniq hij h3 h4 hi hj
          subst this; simp [h.root hG hk]
        · simp [a, h4]
      · simp [a, h3]
  have h2 : ∀ i, G.Adj v i → b G i ⬝ᵥ (b G j * (N G *ᵥ ω)) = 0 := fun i hi => by
    rw [b_mul h hj, dotProduct_add, b_dot_N hG hk, b_eq, sub_dotProduct, add_dotProduct, h1 i hi,
      u_dot]
    have : (1 : V → K3) ⬝ᵥ (a G j * (N G *ᵥ ω)) = a G j ⬝ᵥ (N G *ᵥ ω) :=
      sum_congr rfl fun q _ => by simp
    rw [this, a_dot_N hG hk, h j hj]; simp [h i hi]
  have h3 : ∀ i, G.Adj v i → a G i ⬝ᵥ (b G j * (N G *ᵥ ω)) = 0 := fun i hi => by
    rw [b_mul h hj, dotProduct_add, a_dot_N hG hk, h i hi, h1 i hi, add_zero]
  rw [e_eq]
  by_cases him : i = m
  · subst him
    rw [b_sq, mulVec_sub, A_1 hG hk, A_u, zero_sub, neg_dotProduct, h3 i hi, neg_zero]
  · rw [b_mul_b hG hi hm him]
    simp only [mulVec_add, mulVec_sub, A_b hG hk, A_1 hG hk, A_u, add_dotProduct, sub_dotProduct]
    rw [h2 i hi, h2 m hm]
    have : a G v ⬝ᵥ (b G j * (N G *ᵥ ω)) = 0 := sum_eq_zero fun q _ => by
      by_cases hq : G.Adj q v
      · simp [h q hq.symm]
      · simp [a, hq]
    rw [this]; simp

/-- Products of two neighbours are orthogonal to the mixed products. -/
theorem pair_mixed (h : Van G v ω) {c j m : V} (hc : G.Adj v c) (hj : G.Adj v j) (hm : G.Adj v m) :
    gram G (E G (u c) (u j)) (E G (u m) ω) = 0 := by
  rw [gram_E hG hk]
  simp only [N_u, u_dot]
  rw [h j hj, h c hc, e_zero hG hk h hc hm hj, e_symm, e_zero hG hk h hj hm hc]; simp

/-- Products of two neighbours, one of them fixed, are orthogonal to each other. -/
theorem pair_pair {c i j : V} (hc : G.Adj v c) (hi : G.Adj v i) (hj : G.Adj v j)
    (hci : c ≠ i) (hcj : c ≠ j) :
    gram G (E G (u c) (u i)) (E G (u c) (u j)) = 0 := by
  have far : ∀ {x y}, G.Adj v x → G.Adj v y → x ≠ y → b G x y = 1 := fun hx hy h =>
    b_far h.symm (fun h' => hG.tri hy h' hx.symm)
  have av : ∀ {x}, G.Adj v x → a G v ⬝ᵥ b G x = -1 := fun hx => by
    rw [a_dot_b hG hk, b_adj hx]
  have h1 : e G (b G c * b G j) (b G i * b G c) = -1 := by
    rw [e_eq, b_mul_b hG hc hj hcj, b_mul_b hG hi hc hci.symm]
    simp only [mulVec_add, mulVec_sub, A_b hG hk, A_1 hG hk, A_u, add_dotProduct, sub_dotProduct,
      dotProduct_add, dotProduct_sub, b_dot_b hG hk, av hi, av hc, dot_u, b_adj hc, b_adj hj]
    rw [dotProduct_comm (b G c) 1, dotProduct_comm (b G j) 1, dotProduct_comm (a G v) 1,
      one_dot_b hG hk, one_dot_b hG hk, one_dot_a hG hk]
    simp [a]; decide
  have h2 : e G (b G c * b G c) (b G i * b G j) = 0 := by
    rw [e, b_sq]
    by_cases hij : i = j
    · subst hij
      rw [b_sq, mulVec_sub, A_1 hG hk, A_u, zero_sub, dotProduct_neg, sub_dotProduct,
        one_dot_a hG hk, u_dot]
      have : a G i c = 0 := by
        have : ¬ G.Adj c i := fun h => hG.tri hc h hi.symm
        simp [a, this]
      simp [this]
    · rw [b_mul_b hG hi hj hij]
      simp only [mulVec_add, mulVec_sub, A_b hG hk, A_1 hG hk, A_u, sub_dotProduct,
        dotProduct_add, dotProduct_sub, one_dot_b hG hk, one_dot_a hG hk, u_dot,
        far hi hc hci.symm, far hj hc hcj.symm]
      simp [a, hc.symm]; decide
  rw [gram_E hG hk]
  simp only [N_u, u_dot]
  rw [b_self, far hj hc hcj.symm, far hc hi hci, h1, h2]; simp

end
end MooreRank

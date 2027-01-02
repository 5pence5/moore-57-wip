import Covers.Exclude
import Covers.HalfD
import Covers.HalfE

/-! # Diameter three beats the square root: graphs -/

open Finset Matrix Lines

namespace Half

variable {V : Type*} [Fintype V] [DecidableEq V]

lemma idem_trace {P : Matrix V V ℝ} (hP : P * P = P) : ∃ m : ℕ, P.trace = m := by
  have e : IsIdempotentElem (P.mulVecLin) := by
    rw [IsIdempotentElem, Module.End.mul_eq_comp, ← mulVecLin_mul, hP]
  have t1 := (LinearMap.IsIdempotentElem.isProj_range _ e).trace
  rw [trace_mulVecLin_eq] at t1
  exact ⟨_, t1⟩

/-- the multiplicity of one of three eigenvalues -/
lemma mult_eq {a j : Matrix V V ℝ} {k v w x y z : ℝ} (hv : v ≠ 0) (h1 : a * j = k • j) (h2 : j * a = k • j)
    (h3 : j * j = v • j) (hx : (x - y) * (x - z) ≠ 0)
    (hw : w * v = (k - x) * ((k - y) * (k - z)))
    (hc : (a - x • 1) * ((a - y • 1) * (a - z • 1)) = w • j)
    (ta : a.trace = 0) (ta2 : (a * a).trace = v * k) (tj : j.trace = v) (t1 : (1 : Matrix V V ℝ).trace = v) :
    ∃ m : ℕ, (m : ℝ) * ((x - y) * (x - z)) = v * k + y * z * v - (k - y) * (k - z) := by
  set g := (k - y) * (k - z) / v with hg
  have hg' : g * v = (k - y) * (k - z) := div_mul_cancel₀ _ hv
  have hc' : (a - x • 1) * ((a - y • 1) * (a - z • 1)) = (g * (k - x)) • j := by
    rw [hc]; congr 1
    apply mul_right_cancel₀ hv; rw [hw]; linear_combination (-(k - x)) * hg'
  have hm := pol_mul h1 h2 h3 hg' hc'
  obtain ⟨m, hm'⟩ := idem_trace (P := ((x - y) * (x - z))⁻¹ • pol a j y z g) (by
    rw [smul_mul_smul_comm, hm, smul_smul]; congr 1; field_simp)
  refine ⟨m, ?_⟩
  rw [trace_smul, smul_eq_mul] at hm'
  rw [← hm']
  have tp : (pol a j y z g).trace = v * k + y * z * v - (k - y) * (k - z) := by
    have : pol a j y z g = a * a - (y + z) • a + (y * z) • 1 - g • j := by
      rw [pol]; simp only [sub_mul, mul_sub, smul_mul_assoc, mul_smul_comm, one_mul, mul_one]
      module
    rw [this, trace_sub, trace_add, trace_sub, trace_smul, trace_smul, trace_smul, ta, ta2, tj, t1, ← hg']
    simp
  rw [tp, mul_comm, mul_inv_cancel_left₀ hx]

lemma counts_three {a j : Matrix V V ℝ} {k v w x y z E₁ E₂ E₃ : ℝ} (hv : v ≠ 0) (h1 : a * j = k • j)
    (h2 : j * a = k • j) (h3 : j * j = v • j) (hxy : x < y) (hyz : y < z)
    (s1 : x + y + z = E₁) (s2 : x * y + x * z + y * z = E₂) (s3 : x * y * z = E₃)
    (hw : w * v = k ^ 3 - E₁ * k ^ 2 + E₂ * k - E₃)
    (hc : a * (a * a) - E₁ • (a * a) + E₂ • a - E₃ • 1 = w • j)
    (ta : a.trace = 0) (ta2 : (a * a).trace = v * k) (tj : j.trace = v) (t1 : (1 : Matrix V V ℝ).trace = v) :
    ∃ m₁ m₂ m₃ : ℕ, (m₁ : ℝ) + m₂ + m₃ = v - 1 ∧ m₁ * x + m₂ * y + m₃ * z = -k ∧
      m₁ * x ^ 2 + m₂ * y ^ 2 + m₃ * z ^ 2 = k * v - k ^ 2 := by
  have ex : ∀ p q r : ℝ, p + q + r = E₁ → p * q + p * r + q * r = E₂ → p * q * r = E₃ →
      (a - p • 1) * ((a - q • 1) * (a - r • 1)) = w • j := by
    intro p q r q1 q2 q3
    rw [← hc, ← q1, ← q2, ← q3]
    simp only [sub_mul, mul_sub, smul_mul_assoc, mul_smul_comm, one_mul, mul_one, smul_sub]
    module
  have n1 : x - y ≠ 0 := sub_ne_zero.mpr hxy.ne
  have n2 : y - z ≠ 0 := sub_ne_zero.mpr hyz.ne
  have n3 : x - z ≠ 0 := sub_ne_zero.mpr (hxy.trans hyz).ne
  obtain ⟨m₁, e1⟩ := mult_eq hv h1 h2 h3 (x := x) (y := y) (z := z) (mul_ne_zero n1 n3)
    (by rw [hw, ← s1, ← s2, ← s3]; ring) (ex _ _ _ s1 s2 s3) ta ta2 tj t1
  obtain ⟨m₂, e2⟩ := mult_eq hv h1 h2 h3 (x := y) (y := x) (z := z)
    (mul_ne_zero (sub_ne_zero.mpr hxy.ne') n2)
    (by rw [hw, ← s1, ← s2, ← s3]; ring) (ex _ _ _ (by linarith) (by linarith) (by linarith)) ta ta2 tj t1
  obtain ⟨m₃, e3⟩ := mult_eq hv h1 h2 h3 (x := z) (y := x) (z := y)
    (mul_ne_zero (sub_ne_zero.mpr (hxy.trans hyz).ne') (sub_ne_zero.mpr hyz.ne'))
    (by rw [hw, ← s1, ← s2, ← s3]; ring) (ex _ _ _ (by linarith) (by linarith) (by linarith)) ta ta2 tj t1
  have hne : (x - y) * (x - z) * (y - z) ≠ 0 := mul_ne_zero (mul_ne_zero n1 n3) n2
  refine ⟨m₁, m₂, m₃, ?_, ?_, ?_⟩ <;> apply mul_left_cancel₀ hne
  · linear_combination (y - z) * e1 - (x - z) * e2 + (x - y) * e3
  · linear_combination (y - z) * x * e1 - (x - z) * y * e2 + (x - y) * z * e3
  · linear_combination (y - z) * x ^ 2 * e1 - (x - z) * y ^ 2 * e2 + (x - y) * z ^ 2 * e3

/-- three distinct real eigenvalues -/
lemma roots_of {k l s c a w v : ℝ} (hk : a - s < k) (hl : 0 ≤ l) (hc : 0 < c) (hs : 0 < s) (hb : 1 ≤ k - 1 - l)
    (hwv : 0 < w * v)
    (hw : w * v = k ^ 3 - (l - c + (a - s)) * k ^ 2 + ((a - s) * (l - c) - (k - c) - s * c) * k
      - (-((a - s) * (k - c)) + s * c)) :
    ∃ x y z : ℝ, x < y ∧ y < z ∧ x + y + z = l - c + (a - s) ∧
      x * y + x * z + y * z = (a - s) * (l - c) - (k - c) - s * c ∧
      x * y * z = -((a - s) * (k - c)) + s * c := by
  set f : ℝ → ℝ := fun x => x ^ 3 - (l - c + (a - s)) * x ^ 2 + ((a - s) * (l - c) - (k - c) - s * c) * x
      - (-((a - s) * (k - c)) + s * c) with hf
  have cf : Continuous f := by rw [hf]; fun_prop
  have hE : ∀ x, f x = x ^ 3 - (l - c + (a - s)) * x ^ 2 + ((a - s) * (l - c) - (k - c) - s * c) * x
      - (-((a - s) * (k - c)) + s * c) := fun x => rfl
  have f3 : 0 < f k := by rw [hE, ← hw]; exact hwv
  have hk1 : -1 < k := by linarith
  have fa : f (-1) = (k - 1 - l) * (a - s + 1) := by rw [hE]; ring
  have fb : f (a - s) = -(s * c) * (a - s + 1) := by rw [hE]; ring
  have hsc : 0 < s * c := by positivity
  rcases lt_trichotomy (a - s) (-1) with h | h | h
  · obtain ⟨p, hp, hp'⟩ := far_neg (l - c + (a - s)) ((a - s) * (l - c) - (k - c) - s * c)
      (-((a - s) * (k - c)) + s * c) (a - s)
    exact three_roots cf hE hp h hk1 (by rw [hE]; exact hp') (by rw [fb]; nlinarith) (by rw [fa]; nlinarith) f3
  · set e : ℝ := 1 / (4 + l + c) with he
    have hd : 0 < 4 + l + c := by linarith
    have e0 : 0 < e := by positivity
    have e1 : e * (4 + l + c) = 1 := by rw [he]; field_simp
    have e2 : e ≤ 1 := by nlinarith
    obtain ⟨p, hp, hp'⟩ := far_neg (l - c + (a - s)) ((a - s) * (l - c) - (k - c) - s * c)
      (-((a - s) * (k - c)) + s * c) (-1 - e)
    have fx : ∀ x, f x = (x + 1) * (x ^ 2 - (l - c) * x - (k - c) - s * c) := by
      intro x; rw [hE, h]; ring
    have le1 : e * (3 + l) < 1 := by nlinarith [mul_pos e0 hc]
    have le2 : e * (1 + c) < 1 := by nlinarith [mul_nonneg e0.le hl]
    have le3 : e * e ≤ e := by nlinarith
    refine three_roots cf hE hp (p₂ := -1 + e) (by linarith) (by linarith) (by rw [hE]; exact hp') ?_ ?_ f3
    · rw [fx]
      have : (-1 - e) ^ 2 - (l - c) * (-1 - e) - (k - c) - s * c < 0 := by nlinarith [mul_pos e0 hc]
      have e3 : (-1 - e + 1) < 0 := by linarith
      exact mul_pos_of_neg_of_neg e3 this
    · rw [fx]
      have : (-1 + e) ^ 2 - (l - c) * (-1 + e) - (k - c) - s * c < 0 := by nlinarith [mul_nonneg e0.le hl]
      exact mul_neg_of_pos_of_neg (by linarith) this
  · obtain ⟨p, hp, hp'⟩ := far_neg (l - c + (a - s)) ((a - s) * (l - c) - (k - c) - s * c)
      (-((a - s) * (k - c)) + s * c) (-1)
    exact three_roots cf hE hp h hk (by rw [hE]; exact hp') (by rw [fa]; nlinarith) (by rw [fb]; nlinarith) f3

section graph

variable {G : SimpleGraph V} [DecidableRel G.Adj] {k b₁ b₂ c₂ c₃ : ℕ}

local notation "J" => (Matrix.of fun _ _ => 1 : Matrix V V ℝ)
local notation "A" => G.adjMatrix ℝ

lemma adj_J (h : HasArray G k b₁ b₂ c₂ c₃) : A * J = (k : ℝ) • J := by
  ext x y
  rw [Matrix.mul_apply]
  simp only [of_apply, mul_one, Matrix.smul_apply, smul_eq_mul, SimpleGraph.adjMatrix_apply]
  rw [← h.deg x, card_filter]; push_cast; simp

lemma J_adj (h : HasArray G k b₁ b₂ c₂ c₃) : J * A = (k : ℝ) • J := by
  have := congrArg transpose (adj_J h)
  rwa [transpose_mul, transpose_smul, SimpleGraph.transpose_adjMatrix] at this

lemma J_J : J * J = (Fintype.card V : ℝ) • J := by
  ext x y; simp [Matrix.mul_apply]

/-- the cubic equation of the adjacency matrix -/
lemma cubic (h : HasArray G k b₁ b₂ c₂ c₃) :
    A * (A * A) - (((k:ℝ) - 1 - b₁) - c₂ + ((k - c₃) - b₂)) • (A * A)
      + (((k - c₃) - b₂) * (((k:ℝ) - 1 - b₁) - c₂) - (k - c₂) - b₂ * c₂) • A
      - (-(((k:ℝ) - c₃) - b₂) * (k - c₂) + b₂ * c₂) • 1 = ((c₂:ℝ) * c₃) • J := by
  have e1 := adj_sq h
  have e2 := adj_D2 h
  have e3 := sum_D h
  have e4 : A * (A * A) = (k:ℝ) • A + ((k:ℝ) - 1 - b₁) • (A * A) + (c₂:ℝ) • (A * D G 2) := by
    conv_lhs => rw [e1]
    simp only [mul_add, mul_smul_comm, mul_one]
  rw [e3, e4, e2, e1]
  module

/-- a step towards `y` from a vertex at distance `i + 1` -/
lemma step_toward (h : HasArray G k b₁ b₂ c₂ c₃) {x y : V} {i : ℕ} (hxy : G.dist x y = i + 1) :
    ∃ z, G.Adj x z ∧ G.dist z y = i := by
  obtain ⟨w, hw⟩ := h.conn.exists_walk_length_eq_dist x y
  rw [hxy] at hw
  cases w with
  | nil => simp at hw
  | @cons _ s _ e w =>
    have h1 : G.dist s y ≤ i := (G.dist_le w).trans (by simp at hw; omega)
    have h2 := h.conn.dist_triangle (u := x) (v := s) (w := y)
    rw [hxy, SimpleGraph.dist_eq_one_iff_adj.mpr e] at h2
    exact ⟨s, e, by omega⟩

lemma D_symm (i : ℕ) : (D G i)ᵀ = D G i := by
  ext x y; simp [D, SimpleGraph.dist_comm]

lemma adj_D3 (h : HasArray G k b₁ b₂ c₂ c₃) : A * D G 3 =
    (b₂ : ℝ) • D G 2 + ((k : ℝ) - c₃) • D G 3 := by
  ext x y
  have e3 : ((b₂ : ℝ) • D G 2 + ((k : ℝ) - c₃) • D G 3) x y =
      b₂ * (D G 2 x y) + (k - c₃) * (D G 3 x y) := rfl
  rw [adj_mul_D, e3]
  simp only [D, of_apply]
  have h1 := split_four h x y
  have h3 := h.diam x y
  rcases (by omega : G.dist x y = 0 ∨ G.dist x y = 1 ∨ G.dist x y = 2 ∨ G.dist x y = 3) with
    d | d | d | d
  · rw [near_self h d]; simp [d]
  · rw [far_zero h (by omega)]; simp [d]
  · rw [h.hb₂ x y d]; simp [d]
  · rw [far_zero h (i := 0) (by omega), far_zero h (i := 1) (by omega), h.hc₃ x y d] at h1
    have : ((univ.filter fun z => G.Adj x z ∧ G.dist z y = 3).card : ℝ) = k - c₃ := by
      rw [← h1]; push_cast; ring
    rw [this]; simp [d]

/-- the elementary relations between the numbers of a graph of diameter three -/
lemma basics (h : HasArray G k b₁ b₂ c₂ c₃) {x₀ y₀ : V} (h3 : G.dist x₀ y₀ = 3) {n₂ n₃ : ℕ}
    (hn2 : n₂ = (univ.filter fun z => G.dist x₀ z = 2).card)
    (hn3 : n₃ = (univ.filter fun z => G.dist x₀ z = 3).card) :
    1 ≤ c₂ ∧ 1 ≤ c₃ ∧ c₃ ≤ k ∧ 1 ≤ n₂ ∧ 1 ≤ n₃ ∧ b₁ + 1 ≤ k ∧ c₂ * n₂ = k * b₁ ∧ c₃ * n₃ = b₂ * n₂ ∧
      Fintype.card V = 1 + k + n₂ + n₃ ∧
      ((k:ℝ) - c₃) ^ 2 + c₃ * b₂ - ((k:ℝ) - 1 - b₁) * (k - c₃) - k ≤ c₂ * (n₃ - 1 - (k - c₃)) := by
  have r2 : ∀ x y, (D G 2 * J) x y = (univ.filter fun z => G.dist x z = 2).card := by
    intro x y
    rw [Matrix.mul_apply, card_filter]; push_cast; simp [D]
  have r3 : ∀ x y, (D G 3 * J) x y = (univ.filter fun z => G.dist x z = 3).card := by
    intro x y
    rw [Matrix.mul_apply, card_filter]; push_cast; simp [D]
  have r0 : ∀ x y, (J) x y = 1 := fun x y => rfl
  have aj := adj_J h
  obtain ⟨z, hz, hz2⟩ := step_toward h h3
  obtain ⟨w, hw, hw1⟩ := step_toward h hz2
  obtain ⟨u, hu, hu2⟩ := step_toward h (x := y₀) (y := x₀) (by rw [SimpleGraph.dist_comm]; exact h3)
  have c2 : 1 ≤ c₂ := by
    rw [← h.hc₂ z y₀ hz2, Nat.one_le_iff_ne_zero, Ne, card_eq_zero]
    exact fun e => by simpa using (e ▸ mem_filter.mpr ⟨mem_univ w, hw, hw1⟩ : w ∈ (∅ : Finset V))
  have c3 : 1 ≤ c₃ := by
    rw [← h.hc₃ x₀ y₀ h3, Nat.one_le_iff_ne_zero, Ne, card_eq_zero]
    exact fun e => by simpa using (e ▸ mem_filter.mpr ⟨mem_univ z, hz, hz2⟩ : z ∈ (∅ : Finset V))
  have p2 : 1 ≤ n₂ := by
    rw [hn2, Nat.one_le_iff_ne_zero, Ne, card_eq_zero]
    exact fun e => by simpa using (e ▸ mem_filter.mpr ⟨mem_univ u, by rw [SimpleGraph.dist_comm]; exact hu2⟩ : u ∈ (∅ : Finset V))
  have p3 : 1 ≤ n₃ := by
    rw [hn3, Nat.one_le_iff_ne_zero, Ne, card_eq_zero]
    exact fun e => by simpa using (e ▸ mem_filter.mpr ⟨mem_univ y₀, h3⟩ : y₀ ∈ (∅ : Finset V))
  have sp3 := split_four h x₀ y₀
  rw [far_zero h (i := 0) (by omega), far_zero h (i := 1) (by omega), h.hc₃ x₀ y₀ h3] at sp3
  have dxz : G.dist x₀ z = 1 := SimpleGraph.dist_eq_one_iff_adj.mpr hz
  have sp1 := split_four h x₀ z
  rw [at_zero h dxz, h.hb₁ x₀ z dxz] at sp1
  have con : ∀ x y, (c₂:ℝ) * (D G 2 * J) x y = k * b₁ := by
    intro x y
    have := congrArg (fun M => (M * J) x y) (adj_sq h)
    simp only [Matrix.add_mul, Matrix.mul_assoc, aj, smul_mul, mul_smul_comm, one_mul, Matrix.add_apply, Matrix.smul_apply,
      smul_eq_mul, r0] at this
    linarith
  have c2' : (c₂:ℝ) ≠ 0 := by positivity
  have d2 : D G 2 * J = (n₂:ℝ) • J := by
    ext x y
    apply mul_left_cancel₀ c2'
    rw [con x y, ← con x₀ y, r2, ← hn2]; simp
  have q1 : (c₂:ℝ) * n₂ = k * b₁ := by rw [← con x₀ x₀, r2, hn2]
  have d3 : D G 3 * J = ((Fintype.card V : ℝ) - 1 - k - n₂) • J := by
    have := congrArg (fun M => M * J) (sum_D h)
    simp only [Matrix.add_mul, aj, one_mul, d2, J_J] at this
    have e : D G 3 * J = (Fintype.card V : ℝ) • J - J - (k:ℝ) • J - (n₂:ℝ) • J := by rw [this]; abel
    rw [e]; module
  have q2 : (n₃:ℝ) = (Fintype.card V : ℝ) - 1 - k - n₂ := by
    have := congrArg (fun M => M x₀ x₀) d3
    beta_reduce at this
    rw [r3, ← hn3] at this; simpa using this
  rw [← q2] at d3
  have q3 : (c₃:ℝ) * n₃ = b₂ * n₂ := by
    have := congrArg (fun M => (M * J) x₀ x₀) (adj_D2 h)
    simp only [Matrix.add_mul, Matrix.mul_assoc, aj, d2, d3, smul_mul, mul_smul_comm, Matrix.add_apply, Matrix.smul_apply,
      smul_eq_mul, r0] at this
    linarith
  refine ⟨c2, c3, by omega, p2, p3, by omega, by exact_mod_cast q1, by exact_mod_cast q3, ?_, ?_⟩
  · have : (Fintype.card V : ℝ) = 1 + k + n₂ + n₃ := by rw [q2]; ring
    exact_mod_cast this
  · -- count the vertices at distance three from both ends
    have jd : J * D G 3 = (n₃:ℝ) • J := by
      have := congrArg transpose d3
      rw [transpose_mul, D_symm, transpose_smul] at this; exact this
    have f1 := congrArg (fun M => (M * D G 3) x₀ y₀) (sum_D h)
    have f2 := congrArg (fun M => (M * D G 3) x₀ y₀) (adj_sq h)
    have f3 := congrArg (fun M => M x₀ y₀) (adj_D2 h)
    have f4 := congrArg (fun M => M x₀ y₀) (adj_D3 h)
    have g1 : D G 1 x₀ y₀ = 0 := by simp only [D, of_apply, h3]; norm_num
    have g2 : D G 2 x₀ y₀ = 0 := by simp [D, h3]
    have g3 : D G 3 x₀ y₀ = 1 := by simp [D, h3]
    have g4 : 0 ≤ (D G 3 * D G 3) x₀ y₀ := by
      rw [Matrix.mul_apply]
      refine sum_nonneg fun z _ => mul_nonneg ?_ ?_ <;> simp only [D, of_apply] <;> split_ifs <;> norm_num
    simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, g2, g3] at f3 f4
    rw [adj_eq_D, g1, ← adj_eq_D] at f3
    simp only [Matrix.add_mul, Matrix.mul_assoc, jd, smul_mul, one_mul, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, r0,
      g3] at f1
    rw [adj_D3 h] at f1
    simp only [Matrix.add_mul, Matrix.mul_assoc, smul_mul, one_mul, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, g3] at f2
    rw [adj_D3 h] at f2
    simp only [mul_add, mul_smul_comm, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, g2, g3] at f1 f2
    rw [f3, f4] at f2
    have f5 : (D G 2 * D G 3) x₀ y₀ ≤ n₃ - 1 - (k - c₃) := by linarith
    have f6 : (c₂:ℝ) * (D G 2 * D G 3) x₀ y₀ ≤ c₂ * (n₃ - 1 - (k - c₃)) := by gcongr
    linarith

/-- the numbers of a distance-regular graph of diameter three satisfy `Dat` -/
lemma dat_of (h : HasArray G k b₁ b₂ c₂ c₃) {x₀ y₀ : V} (h3 : G.dist x₀ y₀ = 3)
    (hp : ¬ (c₃ = k ∧ b₂ = 1)) {X : ℕ} (hX : 2 ≤ X) (hcX : c₂ ≤ X) (hsX : b₂ ≤ X)
    (hv : k ^ 2 ≤ X * Fintype.card V) :
    Dat X k ((k:ℤ) - 1 - b₁) b₂ c₂ ((k:ℤ) - c₃) ((univ.filter fun z => G.dist x₀ z = 2).card : ℕ)
      ((univ.filter fun z => G.dist x₀ z = 3).card : ℕ) (Fintype.card V) := by
  obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10⟩ := basics h h3 rfl rfl
  generalize (univ.filter fun z => G.dist x₀ z = 2).card = n₂ at *
  generalize (univ.filter fun z => G.dist x₀ z = 3).card = n₃ at *
  have b1 : 1 ≤ b₁ := by
    by_contra hh
    obtain rfl : b₁ = 0 := by omega
    rw [mul_zero] at a7
    have := Nat.mul_pos a1 a4; omega
  have b2 : 1 ≤ b₂ := by
    by_contra hh
    obtain rfl : b₂ = 0 := by omega
    rw [zero_mul] at a8
    have := Nat.mul_pos a2 a5; omega
  constructor
  · exact_mod_cast hX
  · exact_mod_cast a1
  · exact_mod_cast hcX
  · exact_mod_cast b2
  · exact_mod_cast hsX
  · omega
  · omega
  · omega
  · omega
  · have : (c₂:ℤ) * n₂ = k * b₁ := by exact_mod_cast a7
    rw [this]; ring
  · have : (c₃:ℤ) * n₃ = b₂ * n₂ := by exact_mod_cast a8
    rw [← this]; ring
  · exact_mod_cast a9
  · exact_mod_cast hv
  · exact_mod_cast a4
  · exact_mod_cast a5
  · have : ((k:ℝ) - c₃) ^ 2 + (k - (k - c₃)) * b₂ - ((k:ℝ) - 1 - b₁) * (k - c₃) - k ≤ c₂ * (n₃ - 1 - (k - c₃)) := by
      linarith
    exact_mod_cast this
  · rintro ⟨e1, e2⟩
    exact hp ⟨by omega, by omega⟩

end graph

end Half

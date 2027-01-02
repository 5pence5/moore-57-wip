import Gibbs.Factor

/-! Distance-regular graphs with classical parameters and the matrices `x ^ dist`. -/
namespace Gibbs
open Finset

variable {V : Type*} [Fintype V] [DecidableEq V]

open Classical in
/-- `G` is a distance-regular graph of diameter `d` with classical parameters `(d, b, α, β)`:
for vertices `u`, `v` at distance `i`, the vertex `v` has `([d]-[i])(β-α[i])` neighbours at
distance `i+1` from `u` and `[i](1+α[i-1])` neighbours at distance `i-1` from `u`. -/
structure IsClassical (G : SimpleGraph V) (d : ℕ) (b α β : ℝ) : Prop where
  conn : G.Connected
  le_diam : ∀ u v, G.dist u v ≤ d
  attained : ∃ u v, G.dist u v = d
  up : ∀ u v, ((univ.filter fun w => G.Adj v w ∧ G.dist u w = G.dist u v + 1).card : ℝ)
    = (qn b d - qn b (G.dist u v)) * (β - α * qn b (G.dist u v))
  down : ∀ u v, ((univ.filter fun w => G.Adj v w ∧ G.dist u w + 1 = G.dist u v).card : ℝ)
    = qn b (G.dist u v) * (1 + α * qn b (G.dist u v - 1))

/-- the matrix with entries `x ^ dist u v` -/
noncomputable def gibbs (G : SimpleGraph V) (x : ℝ) : Matrix V V ℝ :=
  Matrix.of fun u v => x ^ G.dist u v

/-- `∑_v y ^ dist u v`, the polynomial counting vertices by distance from `u` -/
noncomputable def count (G : SimpleGraph V) (u : V) (y : ℝ) : ℝ := ∑ v, y ^ G.dist u v

variable {G : SimpleGraph V} {d : ℕ} {b α β : ℝ}

open Classical in
/-- summing a function of the distance over neighbours -/
lemma nbr_sum (h : IsClassical G d b α β) (φ : ℕ → ℝ) (u v : V) :
    ∑ w, (if G.Adj v w then φ (G.dist u w) else 0)
      = bb b α β d (G.dist u v) * φ (G.dist u v + 1)
        + cc b α (G.dist u v) * φ (G.dist u v - 1)
        + (bb b α β d 0 - bb b α β d (G.dist u v) - cc b α (G.dist u v)) * φ (G.dist u v) := by
  have deg : ∑ w, (if G.Adj v w then (1 : ℝ) else 0) = bb b α β d 0 := by
    have := h.up v v
    rw [SimpleGraph.dist_self] at this
    rw [bb, ← this, sum_boole]
    congr 2
    ext w
    simp only [mem_filter, mem_univ, true_and]
    constructor
    · intro hw; exact ⟨hw, by rw [SimpleGraph.dist_eq_one_iff_adj.mpr hw]⟩
    · exact fun hw => hw.1
  set i := G.dist u v with hi
  have pt : ∀ w, (if G.Adj v w then φ (G.dist u w) else 0)
      = φ i * (if G.Adj v w then (1 : ℝ) else 0)
        + (φ (i + 1) - φ i) * (if G.Adj v w ∧ G.dist u w = i + 1 then (1 : ℝ) else 0)
        + (φ (i - 1) - φ i) * (if G.Adj v w ∧ G.dist u w + 1 = i then (1 : ℝ) else 0) := by
    intro w
    by_cases hw : G.Adj v w
    · have h1 : G.dist v w = 1 := SimpleGraph.dist_eq_one_iff_adj.mpr hw
      have t1 := h.conn.dist_triangle (u := u) (v := v) (w := w)
      have t2 := h.conn.dist_triangle (u := u) (v := w) (w := v)
      rw [G.dist_comm (u := w), h1] at t2
      rw [h1] at t1
      simp only [hw, true_and, if_true]
      have : G.dist u w = i + 1 ∨ G.dist u w + 1 = i ∨ G.dist u w = i := by omega
      rcases this with h | h | h
      · have e : ¬ (i + 1 + 1 = i) := by omega
        rw [h]; simp [e]
      · have h' : G.dist u w = i - 1 := by omega
        rw [ite_eq_right (show ¬ G.dist u w = i + 1 by omega), ite_eq_left h, h']; ring
      · rw [h]; simp
    · simp [hw]
  rw [sum_congr rfl fun w _ => pt w, sum_add_distrib, sum_add_distrib, ← mul_sum, ← mul_sum,
    ← mul_sum, deg, sum_boole, sum_boole, h.up u v, h.down u v, ← hi, bb, cc]
  simp only [bb]
  ring

open Classical in
/-- adjacency matrix acting on a vector -/
noncomputable def adj (G : SimpleGraph V) (w : V → ℝ) (v : V) : ℝ :=
  ∑ z, if G.Adj v z then w z else 0

/-- distance-`i` sum -/
noncomputable def sph (G : SimpleGraph V) (i : ℕ) (w : V → ℝ) (u : V) : ℝ :=
  ∑ v, (if G.dist u v = i then 1 else 0) * w v

lemma sph_rec (h : IsClassical G d b α β) (hb : 0 < b) (w : V → ℝ) (θ : ℝ)
    (hw : ∀ v, adj G w v = θ * w v) (i : ℕ) (u : V) :
    θ * sph G i w u = (if i = 0 then 0 else bb b α β d (i - 1) * sph G (i - 1) w u)
      + cc b α (i + 1) * sph G (i + 1) w u
      + (bb b α β d 0 - bb b α β d i - cc b α i) * sph G i w u := by
  classical
  have e1 : θ * sph G i w u = ∑ z, (∑ v, if G.Adj z v then (if G.dist u v = i then (1:ℝ) else 0) else 0) * w z := by
    calc θ * sph G i w u = ∑ v, (if G.dist u v = i then 1 else 0) * adj G w v := by
          rw [sph, mul_sum]; apply sum_congr rfl; intro v _; rw [hw]; ring
      _ = ∑ v, ∑ z, (if G.dist u v = i then (1:ℝ) else 0) * (if G.Adj v z then w z else 0) := by
          simp only [adj, mul_sum]
      _ = _ := by
          rw [sum_comm]
          apply sum_congr rfl; intro z _
          rw [sum_mul]; apply sum_congr rfl; intro v _
          by_cases hz : G.Adj v z
          · simp [hz, hz.symm]
          · have : ¬ G.Adj z v := fun h => hz h.symm
            simp [hz, this]
  rw [e1]
  have c0 : cc b α 0 = 0 := by simp [cc]
  have pt : ∀ z, (∑ v, if G.Adj z v then (if G.dist u v = i then (1:ℝ) else 0) else 0) * w z
      = (if i = 0 then 0 else bb b α β d (i - 1) * ((if G.dist u z = i - 1 then 1 else 0) * w z))
      + cc b α (i + 1) * ((if G.dist u z = i + 1 then 1 else 0) * w z)
      + (bb b α β d 0 - bb b α β d i - cc b α i) * ((if G.dist u z = i then 1 else 0) * w z) := by
    intro z
    rw [nbr_sum h (fun n => if n = i then (1:ℝ) else 0) u z]
    set n := G.dist u z
    rcases lt_trichotomy (n + 1) i with hn | hn | hn
    · rw [ite_eq_right (show ¬ n + 1 = i by omega), ite_eq_right (show ¬ n - 1 = i by omega),
        ite_eq_right (show ¬ n = i by omega), ite_eq_right (show ¬ i = 0 by omega),
        ite_eq_right (show ¬ n = i - 1 by omega), ite_eq_right (show ¬ n = i + 1 by omega)]; ring
    · subst hn
      have e : ¬ (n = n + 1 + 1) := by omega
      simp [e]
    · rcases Nat.lt_or_eq_of_le (show i ≤ n by omega) with hn | hn
      · rcases Nat.lt_or_eq_of_le (show i + 1 ≤ n by omega) with hn' | hn'
        · rw [ite_eq_right (show ¬ n + 1 = i by omega), ite_eq_right (show ¬ n - 1 = i by omega),
            ite_eq_right (show ¬ n = i by omega),
            ite_eq_right (show ¬ n = i - 1 by omega), ite_eq_right (show ¬ n = i + 1 by omega)]; simp
        · have e : ¬ (i + 1 + 1 = i) := by omega
          have e' : ¬ (i + 1 = i - 1) := by omega
          rw [← hn']; simp [e, e']
      · rw [← hn]
        rcases i with _ | i
        · simp [c0]
        · simp
  rw [sum_congr rfl fun z _ => pt z, sum_add_distrib, sum_add_distrib, ← mul_sum, ← mul_sum]
  by_cases hi : i = 0
  · simp [hi, sph]
  · simp only [ite_eq_right hi, ← mul_sum, sph]

lemma cc_pos (hb : 0 < b) (ha : 0 ≤ α) (i : ℕ) : 0 < cc b α (i + 1) := by
  have := qn_nonneg hb i
  have := qn_succ_pos hb i
  rw [cc, Nat.add_sub_cancel]; positivity

lemma sph_zero (h : IsClassical G d b α β) (w : V → ℝ) (u : V) : sph G 0 w u = w u := by
  rw [sph, sum_eq_single u]
  · simp
  · intro v _ hv
    rw [ite_eq_right, zero_mul]
    intro h0; exact hv (h.conn.dist_eq_zero_iff.mp h0).symm
  · simp

/-- an eigenvector of the graph is an eigenvector of each distance matrix -/
lemma sph_eig (h : IsClassical G d b α β) (hb : 0 < b) (ha : 0 ≤ α) {w : V → ℝ} {θ : ℝ}
    (hw : ∀ v, adj G w v = θ * w v) {f : ℕ → ℝ} (hf : Rec b α β θ d f) (u : V) :
    ∀ i, sph G i w u = f i * w u ∧ sph G (i + 1) w u = f (i + 1) * w u := by
  have z0 : sph G 0 w u = f 0 * w u := by rw [sph_zero h, hf.zero, one_mul]
  intro i; induction i with
  | zero =>
    refine ⟨z0, ?_⟩
    have := sph_rec h hb w θ hw 0 u
    apply mul_left_cancel₀ (cc_pos hb ha 0).ne'
    rw [z0] at this
    simp only [ite_true] at this
    have h1 := hf.one
    simp only [zero_add] at *
    linear_combination (-1) * this - w u * h1
  | succ i ih =>
    refine ⟨ih.2, ?_⟩
    have := sph_rec h hb w θ hw (i + 1) u
    apply mul_left_cancel₀ (cc_pos hb ha (i + 1)).ne'
    rw [ih.2, ite_eq_right (by omega), Nat.add_sub_cancel, ih.1] at this
    have h1 := hf.step i
    linear_combination (-1) * this - w u * h1

lemma gibbs_eig (h : IsClassical G d b α β) (hb : 0 < b) (ha : 0 ≤ α) {w : V → ℝ} {θ : ℝ}
    (hw : ∀ v, adj G w v = θ * w v) {f : ℕ → ℝ} (hf : Rec b α β θ d f) (x : ℝ) :
    Matrix.mulVec (gibbs G x) w = ev f d x • w := by
  funext u
  simp only [Matrix.mulVec, dotProduct, gibbs, Matrix.of_apply, Pi.smul_apply, smul_eq_mul, ev]
  rw [sum_mul]
  have : ∀ i, f i * x ^ i * w u = ∑ v, (if G.dist u v = i then x ^ i * w v else 0) := by
    intro i
    rw [mul_assoc, mul_comm (x ^ i), ← mul_assoc, ← (sph_eig h hb ha hw hf u i).1, sph, sum_mul]
    apply sum_congr rfl; intros; split_ifs <;> ring
  rw [sum_congr rfl fun i _ => this i, sum_comm]
  apply sum_congr rfl; intro v _
  rw [sum_ite_eq, ite_eq_left]
  exact mem_range.mpr (Nat.lt_succ_of_le (h.le_diam u v))

/-- each `θ` is an eigenvalue -/
lemma eig_exists (h : IsClassical G d b α β) (hb : 0 < b) (ha : 0 ≤ α)
    (hβ : ∀ i < d, α * qn b i < β) {θ : ℝ} {f : ℕ → ℝ} (hf : Rec b α β θ d f) :
    ∃ w : V → ℝ, w ≠ 0 ∧ ∀ v, adj G w v = θ * w v := by
  obtain ⟨u, -, -⟩ := h.attained
  let κ := g b α 1 β d
  have κ0 : ∀ i ≤ d, 0 < κ i := fun i hi => g_pos hb ha (by simpa using hβ) i hi
  have κs : ∀ i, κ (i + 1) * cc b α (i + 1) = κ i * bb b α β d i := by
    intro i; have := g_step (t := 1) (B := β) (D := d) hb ha i
    rw [cc, bb, Nat.add_sub_cancel]; simpa using this
  refine ⟨fun v => f (G.dist u v) / κ (G.dist u v), ?_, ?_⟩
  · intro h0
    have := congrFun h0 u
    simp [hf.zero, κ, g_zero] at this
  · intro v
    have e : adj G (fun v => f (G.dist u v) / κ (G.dist u v)) v = _ :=
      nbr_sum h (fun n => f n / κ n) u v
    rw [e]
    have hv := h.le_diam u v
    beta_reduce
    generalize G.dist u v = i at hv ⊢
    have k0 := (κ0 i hv).ne'
    have up : bb b α β d i * (f (i + 1) / κ (i + 1)) = cc b α (i + 1) * f (i + 1) / κ i := by
      rcases Nat.lt_or_eq_of_le hv with h1 | h1
      · have k1 := (κ0 (i + 1) h1).ne'
        field_simp
        linear_combination (-f (i + 1)) * κs i
      · subst h1; rw [hf.top (i + 1) (by omega)]; simp
    rw [up]
    rcases i with _ | i
    · have := hf.one
      have c0 : cc b α 0 = 0 := by simp [cc]
      rw [zero_add, this, c0]; ring
    · have k1 := (κ0 i (by omega)).ne'
      have dn : cc b α (i + 1) * (f i / κ i) = bb b α β d i * f i / κ (i + 1) := by
        field_simp
        linear_combination f i * κs i
      rw [Nat.add_sub_cancel, dn, show i + 1 + 1 = i + 2 from rfl, hf.step i]
      ring

/-- the three term recurrence as polynomials in the eigenvalue -/
noncomputable def pp (b α β : ℝ) (d : ℕ) : ℕ → Polynomial ℝ
  | 0 => 1
  | 1 => Polynomial.C (1 / cc b α 1) * ((Polynomial.X - Polynomial.C (bb b α β d 0 - bb b α β d 0 - cc b α 0)))
  | i + 2 => Polynomial.C (1 / cc b α (i + 2)) *
      ((Polynomial.X - Polynomial.C (bb b α β d 0 - bb b α β d (i + 1) - cc b α (i + 1))) * pp b α β d (i + 1)
        - Polynomial.C (bb b α β d i) * pp b α β d i)

lemma pp_deg (hb : 0 < b) (ha : 0 ≤ α) (i : ℕ) :
    (0 < (pp b α β d i).coeff i ∧ ∀ m > i, (pp b α β d i).coeff m = 0) ∧
    (0 < (pp b α β d (i + 1)).coeff (i + 1) ∧ ∀ m > i + 1, (pp b α β d (i + 1)).coeff m = 0) := by
  induction i with
  | zero =>
    refine ⟨⟨by simp [pp], fun m hm => ?_⟩, ?_, fun m hm => ?_⟩
    · rw [pp, Polynomial.coeff_one, ite_eq_right (by omega)]
    · have := cc_pos hb ha 0
      simp only [pp, zero_add, Polynomial.coeff_C_mul, Polynomial.coeff_sub, Polynomial.coeff_X_one,
        Polynomial.coeff_C]
      simp at *; exact this
    · simp only [pp, zero_add, Polynomial.coeff_C_mul, Polynomial.coeff_sub, Polynomial.coeff_X,
        Polynomial.coeff_C]
      rw [ite_eq_right (by omega), ite_eq_right (by omega)]; simp
  | succ i ih =>
    refine ⟨ih.2, ?_, fun m hm => ?_⟩
    · rw [show i + 1 + 1 = i + 2 from rfl, pp, Polynomial.coeff_C_mul, Polynomial.coeff_sub, sub_mul,
        Polynomial.coeff_sub, Polynomial.coeff_C_mul, Polynomial.coeff_C_mul,
        show i + 2 = (i + 1) + 1 from rfl, Polynomial.coeff_X_mul, ih.2.2 (i + 1 + 1) (by omega), ih.1.2 _ (by omega)]
      have := cc_pos hb ha (i + 1)
      have := ih.2.1
      simp only [mul_zero, sub_zero]; positivity
    · obtain ⟨m, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
      rw [show i + 1 + 1 = i + 2 from rfl, pp, Polynomial.coeff_C_mul, Polynomial.coeff_sub, sub_mul,
        Polynomial.coeff_sub, Polynomial.coeff_C_mul, Polynomial.coeff_C_mul,
        Polynomial.coeff_X_mul, ih.2.2 _ (by omega), ih.2.2 _ (by omega), ih.1.2 _ (by omega)]
      simp

lemma pp_rec (hb : 0 < b) (ha : 0 ≤ α) {θ : ℝ} {f : ℕ → ℝ} (hf : Rec b α β θ d f) (i : ℕ) :
    (pp b α β d i).eval θ = f i ∧ (pp b α β d (i + 1)).eval θ = f (i + 1) := by
  induction i with
  | zero =>
    refine ⟨by simp [pp, hf.zero], ?_⟩
    have := (cc_pos hb ha 0).ne'
    rw [zero_add] at *
    apply mul_left_cancel₀ this
    rw [hf.one, hf.zero]; simp [pp]; field_simp
  | succ i ih =>
    refine ⟨ih.2, ?_⟩
    have := (cc_pos hb ha (i + 1)).ne'
    rw [show i + 1 + 1 = i + 2 from rfl] at *
    apply mul_left_cancel₀ this
    rw [hf.step, pp]
    simp only [Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_C, Polynomial.eval_X, ih.1, ih.2]
    field_simp; ring

lemma sph_pp (h : IsClassical G d b α β) (hb : 0 < b) (ha : 0 ≤ α) {w : V → ℝ} {θ : ℝ}
    (hw : ∀ v, adj G w v = θ * w v) (u : V) (i : ℕ) :
    sph G i w u = (pp b α β d i).eval θ * w u ∧
      sph G (i + 1) w u = (pp b α β d (i + 1)).eval θ * w u := by
  induction i with
  | zero =>
    have z0 : sph G 0 w u = w u := sph_zero h w u
    refine ⟨by simp [pp, z0], ?_⟩
    have := sph_rec h hb w θ hw 0 u
    have c := (cc_pos hb ha 0).ne'
    apply mul_left_cancel₀ c
    rw [z0] at this
    simp only [ite_true] at this
    simp only [zero_add] at *
    rw [pp]
    simp only [Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_C, Polynomial.eval_X]
    field_simp
    linear_combination (-1) * this
  | succ i ih =>
    refine ⟨ih.2, ?_⟩
    have := sph_rec h hb w θ hw (i + 1) u
    have c := (cc_pos hb ha (i + 1)).ne'
    apply mul_left_cancel₀ c
    rw [ih.2, ite_eq_right (by omega), Nat.add_sub_cancel, ih.1] at this
    rw [show i + 1 + 1 = i + 2 from rfl] at *
    rw [pp]
    simp only [Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_C, Polynomial.eval_X]
    field_simp
    linear_combination (-1) * this

lemma th_anti (hb : 0 < b) (ha : 0 ≤ α) (hβ : ∀ i < d, α * qn b i < β) :
    ∀ j < d, th b α β (j + 1) (d - (j + 1)) < th b α β j (d - j) := by
  intro j hj
  obtain ⟨D, hD⟩ : ∃ D, d - j = D + 1 := ⟨d - j - 1, by omega⟩
  have hD' : d - (j + 1) = D := by omega
  rw [hD, hD', th, th]
  have h1 := qn_strictMono hb (Nat.lt_succ_self j)
  have h2 := qn_strictMono hb (Nat.lt_succ_self D)
  have h3 := hβ j hj
  have h4 := qn_nonneg hb D
  have h5 : qn b D * (β - α * qn b (j + 1)) ≤ qn b D * (β - α * qn b j) := by
    apply mul_le_mul_of_nonneg_left _ h4; nlinarith
  have h6 : qn b D * (β - α * qn b j) < qn b (D + 1) * (β - α * qn b j) :=
    mul_lt_mul_of_pos_right h2 (by linarith)
  simp only [Nat.succ_eq_add_one] at h1
  linarith

/-- there are no other eigenvalues -/
lemma eig_mem (h : IsClassical G d b α β) (hb : 0 < b) (ha : 0 ≤ α)
    (hβ : ∀ i < d, α * qn b i < β) {w : V → ℝ} {μ : ℝ} (w0 : w ≠ 0)
    (hw : ∀ v, adj G w v = μ * w v) : ∃ j ≤ d, μ = th b α β j (d - j) := by
  by_contra hcon
  push Not at hcon
  have anti : ∀ j, ∀ i < j, j ≤ d → th b α β j (d - j) < th b α β i (d - i) := by
    intro j; induction j with
    | zero => simp
    | succ j ih =>
      intro i hi hj
      have := th_anti hb ha hβ j (by omega)
      rcases Nat.lt_succ_iff_lt_or_eq.mp hi with h | h
      · linarith [ih i h (by omega)]
      · subst h; exact this
  set P := pp b α β d (d + 1) with hP
  have pd := (pp_deg (β := β) (d := d) hb ha d).2
  have P0 : P ≠ 0 := by intro h0; rw [← hP, h0] at pd; simp at pd
  have Pd : P.natDegree ≤ d + 1 := Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun m hm => pd.2 m hm
  have r1 : P.eval μ = 0 := by
    obtain ⟨u, hu⟩ := Function.ne_iff.mp w0
    have := (sph_pp h hb ha hw u d).2
    have z : sph G (d + 1) w u = 0 := by
      rw [sph]; apply sum_eq_zero; intro v _
      have := h.le_diam u v
      rw [ite_eq_right (by omega), zero_mul]
    rw [z] at this
    exact (mul_eq_zero.mp this.symm).resolve_right hu
  have r2 : ∀ j ≤ d, P.eval (th b α β j (d - j)) = 0 := by
    intro j hj
    have hf := rec_Fc (b := b) (α := α) hb ha j (d - j) β
    rw [show j + (d - j) = d by omega] at hf
    rw [hP, (pp_rec hb ha hf d).2, hf.top _ (by omega)]
  let S : Finset ℝ := insert μ ((range (d + 1)).image fun j => th b α β j (d - j))
  have cS : S.card = d + 2 := by
    rw [card_insert_of_notMem, card_image_of_injOn, card_range]
    · intro i hi j hj hij
      simp only [coe_range, Set.mem_Iio] at hi hj
      beta_reduce at hij
      rcases lt_trichotomy i j with h | h | h
      · linarith [anti j i h (by omega)]
      · exact h
      · linarith [anti i j h (by omega)]
    · intro hm
      obtain ⟨j, hj, e⟩ := mem_image.mp hm
      exact hcon j (by have := mem_range.mp hj; omega) e.symm
  have : S.card ≤ P.natDegree := by
    apply Polynomial.card_le_degree_of_subset_roots
    intro z hz
    rw [Polynomial.mem_roots P0, Polynomial.IsRoot.def]
    rcases mem_insert.mp (mem_val.mp hz) with h | h
    · rw [h]; exact r1
    · obtain ⟨j, hj, e⟩ := mem_image.mp h
      rw [← e]; exact r2 j (by have := mem_range.mp hj; omega)
  omega

/-- positive semidefinite iff every eigenvalue polynomial is nonnegative at `x` -/
theorem psd_iff (h : IsClassical G d b α β) (hb : 0 < b) (ha : 0 ≤ α)
    (hβ : ∀ i < d, α * qn b i < β) (x : ℝ) :
    (gibbs G x).PosSemidef ↔ ∀ j ≤ d, 0 ≤ ev (Fc b α j (d - j) β) d x := by
  classical
  have rc : ∀ j ≤ d, Rec b α β (th b α β j (d - j)) d (Fc b α j (d - j) β) := by
    intro j hj
    have hf := rec_Fc (b := b) (α := α) hb ha j (d - j) β
    rwa [show j + (d - j) = d by omega] at hf
  constructor
  · intro hQ j hj
    obtain ⟨w, w0, hw⟩ := eig_exists h hb ha hβ (rc j hj)
    have e := gibbs_eig h hb ha hw (rc j hj) x
    have p := hQ.dotProduct_mulVec_nonneg w
    rw [e, star_trivial, dotProduct_smul, smul_eq_mul] at p
    have q : 0 < w ⬝ᵥ w := by
      have h1 : 0 ≤ w ⬝ᵥ w := sum_nonneg fun i _ => mul_self_nonneg _
      refine lt_of_le_of_ne h1 fun h2 => w0 (dotProduct_self_eq_zero.mp h2.symm)
    exact nonneg_of_mul_nonneg_left p q
  · intro hF
    let A : Matrix V V ℝ := G.adjMatrix ℝ
    have hA : A.IsHermitian := by
      rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
      exact G.transpose_adjMatrix
    let U : Matrix V V ℝ := (hA.eigenvectorUnitary : Matrix V V ℝ)
    have hU : U * U.conjTranspose = 1 := by
      have := Matrix.mem_unitaryGroup_iff.mp hA.eigenvectorUnitary.2
      simpa [Matrix.star_eq_conjTranspose] using this
    have ex : ∀ k, ∃ c : ℝ, 0 ≤ c ∧
        Matrix.mulVec (gibbs G x) (fun i => U i k) = c • (fun i => U i k) := by
      intro k
      have ev1 : Matrix.mulVec A (fun i => U i k) = hA.eigenvalues k • (fun i => U i k) :=
        hA.mulVec_eigenvectorBasis k
      have w0 : (fun i => U i k) ≠ 0 := by
        intro h0
        have h1 : U.conjTranspose * U = 1 := mul_eq_one_comm.mp hU
        have h2 := congrFun (congrFun h1 k) k
        rw [Matrix.mul_apply, Matrix.one_apply_eq] at h2
        rw [sum_eq_zero] at h2
        · norm_num at h2
        · intro i _; rw [show U i k = 0 from congrFun h0 i, mul_zero]
      have hw : ∀ v, adj G (fun i => U i k) v = hA.eigenvalues k * U v k := by
        intro v
        have := congrFun ev1 v
        simp only [Pi.smul_apply, smul_eq_mul] at this
        rw [← this]
        simp [adj, A, Matrix.mulVec, dotProduct, SimpleGraph.adjMatrix_apply]
      obtain ⟨j, hj, e⟩ := eig_mem h hb ha hβ w0 hw
      rw [e] at hw
      exact ⟨_, hF j hj, gibbs_eig h hb ha hw (rc j hj) x⟩
    choose c c0 hc using ex
    have QU : gibbs G x * U = U * Matrix.diagonal c := by
      ext i k
      have := congrFun (hc k) i
      rw [Matrix.mul_diagonal, Matrix.mul_apply]
      simp only [Pi.smul_apply, smul_eq_mul] at this
      rw [mul_comm, ← this]; rfl
    have : gibbs G x = U * Matrix.diagonal c * U.conjTranspose := by
      rw [← QU, Matrix.mul_assoc, hU, Matrix.mul_one]
    rw [this]
    exact (Matrix.PosSemidef.diagonal c0).mul_mul_conjTranspose_same U

end Gibbs

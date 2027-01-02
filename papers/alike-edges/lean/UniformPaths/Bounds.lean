import UniformPaths.Spread

/-!
# Expansion, distance from bipartite, and the two eigenvalue bounds

`G` is connected and `k`-regular with `n` vertices, all distances are at most `D`, and every class
of edges holds at least a `1/r` share.

* `expansion`: at least `k |S| |Sᶜ| / (r D n)` edges leave a set `S`.
* `far_from_bipartite`: if `G` is not bipartite, then for every set `S` at least a share
  `1/(r (2D+1))` of the edges has both ends in `S` or both ends outside.
* `quad_le`, `neg_quad_le`: every eigenvalue `θ` on vectors with sum zero satisfies
  `θ ≤ (1 - 1/(r D²)) k`, and `-θ ≤ (1 - 2/(r (2D+1)²)) k` if `G` is not bipartite.
-/

open Finset Classical

namespace UniformPaths

variable {V ι : Type*} [Fintype V] {G : SimpleGraph V} {c : V → V → ι}

/-- The quadratic form of the adjacency matrix. -/
noncomputable def quad (G : SimpleGraph V) (f : V → ℝ) : ℝ :=
  ∑ x, ∑ y, if G.Adj x y then f x * f y else 0

/-- The sum of `φ` over the ordered edges. -/
noncomputable def edgeSum (G : SimpleGraph V) (φ : V → V → ℝ) : ℝ :=
  ∑ x, ∑ y, if G.Adj x y then φ x y else 0

lemma sum_darts (φ : V → V → ℝ) : ∑ p ∈ darts G, φ p.1 p.2 = edgeSum G φ := by
  rw [darts, sum_filter, Fintype.sum_prod_type]; rfl

section regular

variable [DecidableRel G.Adj] {k : ℕ}

lemma sum_row (hk : G.IsRegularOfDegree k) (a : ℝ) (x : V) :
    (∑ y, if G.Adj x y then a else 0) = k * a := by
  rw [← sum_filter, sum_const, nsmul_eq_mul]
  congr 2
  rw [← hk x, ← SimpleGraph.card_neighborFinset_eq_degree]
  congr 1; ext y; simp

lemma edgeSum_fst (hk : G.IsRegularOfDegree k) (f : V → ℝ) :
    edgeSum G (fun x _ => f x) = k * ∑ x, f x := by
  unfold edgeSum; rw [mul_sum]; exact sum_congr rfl fun x _ => by convert sum_row hk (f x) x

lemma edgeSum_comm (φ : V → V → ℝ) : edgeSum G (fun x y => φ y x) = edgeSum G φ := by
  unfold edgeSum; rw [sum_comm]
  exact sum_congr rfl fun x _ => sum_congr rfl fun y _ => by simp [G.adj_comm]

lemma edgeSum_add (φ ψ : V → V → ℝ) :
    edgeSum G (fun x y => φ x y + ψ x y) = edgeSum G φ + edgeSum G ψ := by
  simp only [edgeSum, ← sum_add_distrib]
  exact sum_congr rfl fun x _ => sum_congr rfl fun y _ => by split_ifs <;> simp

lemma edgeSum_mul (a : ℝ) (φ : V → V → ℝ) :
    edgeSum G (fun x y => a * φ x y) = a * edgeSum G φ := by
  simp only [edgeSum, mul_sum]
  exact sum_congr rfl fun x _ => sum_congr rfl fun y _ => by split_ifs <;> simp

lemma edgeSum_sq (hk : G.IsRegularOfDegree k) (s : ℝ) (hs : s * s = 1) (f : V → ℝ) :
    edgeSum G (fun x y => (f x + s * f y) ^ 2) = 2 * (k * ∑ x, f x ^ 2) + 2 * s * quad G f := by
  have : (fun x y => (f x + s * f y) ^ 2) =
      fun x y => (f x ^ 2 + f y ^ 2) + (2 * s) * (f x * f y) := by
    funext x y; linear_combination (f y) ^ 2 * hs
  rw [this, edgeSum_add, edgeSum_add, edgeSum_mul, edgeSum_comm (fun x _ => f x ^ 2),
    edgeSum_fst hk]
  unfold quad edgeSum; ring

lemma card_darts (hk : G.IsRegularOfDegree k) : (#(darts G) : ℝ) = Fintype.card V * k := by
  have h := sum_darts (G := G) (fun _ _ => 1)
  rw [edgeSum_fst hk (fun _ => 1)] at h
  simp at h; rw [h]; ring

lemma edgeAv_eq (hk : G.IsRegularOfDegree k) (φ : V → V → ℝ) :
    edgeAv G φ = edgeSum G φ / (Fintype.card V * k) := by
  unfold edgeAv av; rw [sum_darts, card_darts hk]

variable (hc : Coherent G c) {r : ℝ} (hr : Share G c r) (hr0 : 0 ≤ r) (hG : G.Connected)
  (hk : G.IsRegularOfDegree k) (hk0 : 0 < k) {D : ℕ} (hD : ∀ x y, G.dist x y ≤ D)
include hc hr hr0 hG hk hk0 hD

/-- **Expansion** of a set `S`. -/
theorem expansion (S : Finset V) :
    (k : ℝ) * #S * #Sᶜ ≤ r * D * Fintype.card V *
      edgeSum G (fun x y => if x ∈ S ∧ y ∉ S then 1 else 0) := by
  have := hG.nonempty
  have hn : (0 : ℝ) < Fintype.card V := by exact_mod_cast Fintype.card_pos
  have hkR : (0 : ℝ) < k := by exact_mod_cast hk0
  let e : V → ℝ := fun x => if x ∈ S then 1 else 0
  have hst : Steps G (fun _ x y => |e x - e y|) (fun _ => 1) (fun _ => 1) (fun i => i) :=
    { nonneg := fun x y => abs_nonneg _
      symm := fun x y => abs_sub_comm _ _
      α0 := fun _ => zero_le_one
      β0 := fun _ => zero_le_one
      g1 := by simp
      grow := fun i _ => by push_cast; linarith
      step := fun i _ x z y _ => by simpa using abs_sub_le (e x) (e z) (e y) }
  have h := pairs_bound hc hr hr0 hG hst (by simp) hD (Nat.cast_nonneg D)
    (fun i _ hi => by exact_mod_cast hi)
  have hφ : ∀ x y, |e x - e y| =
      (if x ∈ S ∧ y ∉ S then 1 else 0) + (if y ∈ S ∧ x ∉ S then 1 else 0) := by
    intro x y; by_cases hx : x ∈ S <;> by_cases hy : y ∈ S <;> simp [e, hx, hy]
  have hone : ∑ x, ∑ y, (if x ∈ S ∧ y ∉ S then (1 : ℝ) else 0) = #S * #Sᶜ := by
    have : ∀ x y, (if x ∈ S ∧ y ∉ S then (1 : ℝ) else 0)
        = (if x ∈ S then 1 else 0) * (if y ∈ Sᶜ then 1 else 0) := by
      intro x y; by_cases hx : x ∈ S <;> by_cases hy : y ∈ S <;> simp [hx, hy]
    simp_rw [this, ← mul_sum, ← sum_mul]
    rw [sum_ite_mem, sum_ite_mem, univ_inter, univ_inter]; simp
  have hsum : ∑ x, ∑ y, |e x - e y| = 2 * (#S * #Sᶜ : ℝ) := by
    simp_rw [hφ, sum_add_distrib]
    rw [hone, sum_comm (f := fun x y => if y ∈ S ∧ x ∉ S then (1 : ℝ) else 0), hone]; ring
  have hes : edgeSum G (fun x y => |e x - e y|)
      = 2 * edgeSum G (fun x y => if x ∈ S ∧ y ∉ S then 1 else 0) := by
    have : (fun x y => |e x - e y|) = fun x y =>
        (if x ∈ S ∧ y ∉ S then (1 : ℝ) else 0) + (if y ∈ S ∧ x ∉ S then 1 else 0) := by
      funext x y; exact hφ x y
    rw [this, edgeSum_add, edgeSum_comm (fun x y => if x ∈ S ∧ y ∉ S then (1 : ℝ) else 0)]; ring
  rw [hsum, edgeAv_eq hk, hes] at h
  set X := edgeSum G (fun x y => if x ∈ S ∧ y ∉ S then (1 : ℝ) else 0)
  have h2 : (Fintype.card V : ℝ) ^ 2 * (D * (r * (2 * X / (Fintype.card V * k))))
      = 2 * (r * D * Fintype.card V * X) / k := by field_simp
  rw [h2, le_div_iff₀ hkR] at h
  nlinarith

/-- The largest eigenvalue on vectors with sum zero. -/
theorem quad_le {f : V → ℝ} (hf : ∑ x, f x = 0) :
    k * ∑ x, f x ^ 2 ≤ r * D ^ 2 * (k * ∑ x, f x ^ 2 - quad G f) := by
  have := hG.nonempty
  have hn : (0 : ℝ) < Fintype.card V := by exact_mod_cast Fintype.card_pos
  have hkR : (0 : ℝ) < k := by exact_mod_cast hk0
  have hst : Steps G (fun _ x y => (f x + (-1) * f y) ^ 2) (fun i => ((i : ℝ) + 1) / i)
      (fun i => i + 1) (fun i => (i : ℝ) ^ 2) :=
    { nonneg := fun x y => sq_nonneg _
      symm := fun x y => by ring
      α0 := fun _ => by positivity
      β0 := fun _ => by positivity
      g1 := by simp
      grow := fun i hi => by
        have : (0 : ℝ) < i := by exact_mod_cast hi
        push_cast; rw [div_mul_eq_mul_div, sq, ← mul_assoc, mul_div_assoc, div_self this.ne']
        nlinarith
      step := fun i hi x z y _ => by
        have : (0 : ℝ) < i := by exact_mod_cast hi
        have key : ((i : ℝ) + 1) / i * (f x + (-1) * f z) ^ 2 + (i + 1) * (f z + (-1) * f y) ^ 2
            - (f x + (-1) * f y) ^ 2 = ((f x - f z) - i * (f z - f y)) ^ 2 / i := by
          field_simp; ring
        have : 0 ≤ ((f x - f z) - i * (f z - f y)) ^ 2 / i := by positivity
        linarith }
  have h := pairs_bound hc hr hr0 hG hst (by intro x; ring) hD (M := (D : ℝ) ^ 2) (by positivity)
    (fun i _ hi => by
      have : (i : ℝ) ≤ D := by exact_mod_cast hi
      gcongr)
  have hsum : ∑ x, ∑ y, (f x + (-1) * f y) ^ 2 = 2 * Fintype.card V * ∑ x, f x ^ 2 := by
    have h1 : ∀ x y, (f x + (-1) * f y) ^ 2 = f x ^ 2 + f y ^ 2 - 2 * f x * f y := by
      intro x y; ring
    simp_rw [h1, sum_sub_distrib, sum_add_distrib, ← mul_sum, hf]
    simp [← mul_sum]; ring
  rw [hsum, edgeAv_eq hk, edgeSum_sq hk (-1) (by norm_num)] at h
  set F := ∑ x, f x ^ 2
  have h2 : (Fintype.card V : ℝ) ^ 2 * ((D : ℝ) ^ 2 * (r * ((2 * (k * F) + 2 * (-1) * quad G f)
      / (Fintype.card V * k)))) = (2 * Fintype.card V) * (r * D ^ 2 * (k * F - quad G f)) / k := by
    field_simp; ring
  rw [h2, le_div_iff₀ hkR] at h
  have h3 : (2 * (Fintype.card V : ℝ)) * (k * F) ≤
      (2 * Fintype.card V) * (r * D ^ 2 * (k * F - quad G f)) := by nlinarith
  exact le_of_mul_le_mul_left h3 (by positivity)

/-- The smallest eigenvalue, for graphs that are not bipartite. -/
theorem neg_quad_le (hb : ¬ G.IsBipartite) (f : V → ℝ) :
    2 * (k * ∑ x, f x ^ 2) ≤ r * (2 * D + 1) ^ 2 * (k * ∑ x, f x ^ 2 + quad G f) := by
  have := hG.nonempty
  have hn : (0 : ℝ) < Fintype.card V := by exact_mod_cast Fintype.card_pos
  have hkR : (0 : ℝ) < k := by exact_mod_cast hk0
  have h11 : ∀ i : ℕ, ((-1 : ℝ) ^ i) * (-1) ^ i = 1 := fun i => by rw [← mul_pow]; simp
  have hst : Steps G (fun i x y => (f x - (-1) ^ i * f y) ^ 2) (fun i => ((i : ℝ) + 1) / i)
      (fun i => i + 1) (fun i => (i : ℝ) ^ 2) :=
    { nonneg := fun x y => sq_nonneg _
      symm := fun x y => by ring
      α0 := fun _ => by positivity
      β0 := fun _ => by positivity
      g1 := by simp
      grow := fun i hi => by
        have : (0 : ℝ) < i := by exact_mod_cast hi
        push_cast; rw [div_mul_eq_mul_div, sq, ← mul_assoc, mul_div_assoc, div_self this.ne']
        nlinarith
      step := fun i hi x z y _ => by
        have h0 : (0 : ℝ) < i := by exact_mod_cast hi
        set s : ℝ := (-1) ^ i
        have hs : s * s = 1 := h11 i
        have e1 : f x - (-1) ^ (i + 1) * f y = (f x - s * f z) + s * (f z + f y) := by
          rw [pow_succ]; ring
        have e2 : (f z - (-1) ^ 1 * f y) ^ 2 = (s * (f z + f y)) ^ 2 := by
          rw [mul_pow, sq s, hs]; ring
        rw [e1, e2]
        set a := f x - s * f z
        set b := s * (f z + f y)
        have key : ((i : ℝ) + 1) / i * a ^ 2 + (i + 1) * b ^ 2 - (a + b) ^ 2
            = (a - i * b) ^ 2 / i := by field_simp; ring
        have : 0 ≤ (a - i * b) ^ 2 / i := by positivity
        linarith }
  have h := odd_bound hc hr hr0 hG hst (ψ := fun x => 4 * f x ^ 2)
    (A := fun i => (2 * (i : ℝ) + 1) / i) (B := fun i => 2 * i + 1) (M := (2 * (D : ℝ) + 1) ^ 2)
    (exists_level_edge hG hb) hD (fun _ => by positivity) (fun _ => by positivity)
    (fun i hi x u v _ => by
      have h0 : (0 : ℝ) < i := by exact_mod_cast hi
      set s : ℝ := (-1) ^ i
      have hs : s * s = 1 := h11 i
      have e2 : (f u - (-1) ^ 1 * f v) ^ 2 = (s * (f u + f v)) ^ 2 := by
        rw [mul_pow, sq s, hs]; ring
      rw [e2]
      set a := f x - s * f u
      set b := f x - s * f v
      set d := s * (f u + f v)
      have e3 : 2 * f x = a + b + d := by simp only [a, b, d]; ring
      have e4 : 4 * f x ^ 2 = (a + b + d) ^ 2 := by rw [← e3]; ring
      rw [e4]
      have key : (2 * (i : ℝ) + 1) / i * a ^ 2 + (2 * (i : ℝ) + 1) / i * b ^ 2
          + (2 * i + 1) * d ^ 2 - (a + b + d) ^ 2
          = ((i : ℝ) * (a - b) ^ 2 + (a - i * d) ^ 2 + (b - i * d) ^ 2) / i := by
        field_simp; ring
      have : 0 ≤ ((i : ℝ) * (a - b) ^ 2 + (a - i * d) ^ 2 + (b - i * d) ^ 2) / i := by positivity
      linarith)
    (fun i hi hiD => by
      have h0 : (0 : ℝ) < i := by exact_mod_cast hi
      have h1 : (i : ℝ) ≤ D := by exact_mod_cast hiD
      have : 2 * ((2 * (i : ℝ) + 1) / i) * (i : ℝ) ^ 2 + (2 * i + 1) = (2 * i + 1) ^ 2 := by
        field_simp
      rw [this]; gcongr)
  rw [← mul_sum, edgeAv_eq hk] at h
  have e : (fun x y => (f x - (-1) ^ 1 * f y) ^ 2) = fun x y => (f x + 1 * f y) ^ 2 := by
    funext x y; ring
  rw [e, edgeSum_sq hk 1 (by norm_num)] at h
  set F := ∑ x, f x ^ 2
  have h2 : (Fintype.card V : ℝ) * ((2 * (D : ℝ) + 1) ^ 2 * (r * ((2 * (k * F) + 2 * 1 * quad G f)
      / (Fintype.card V * k)))) = 2 * (r * (2 * D + 1) ^ 2 * (k * F + quad G f)) / k := by
    field_simp
  rw [h2, le_div_iff₀ hkR] at h
  linarith

/-- **Far from bipartite**: the ordered edges with both ends on the same side of `S`. -/
theorem far_from_bipartite (hb : ¬ G.IsBipartite) (S : Finset V) :
    (Fintype.card V : ℝ) * k ≤ r * (2 * D + 1) *
      edgeSum G (fun x y => if (x ∈ S ↔ y ∈ S) then 1 else 0) := by
  have := hG.nonempty
  have hn : (0 : ℝ) < Fintype.card V := by exact_mod_cast Fintype.card_pos
  have hkR : (0 : ℝ) < k := by exact_mod_cast hk0
  let e : V → ℝ := fun x => if x ∈ S then 1 else -1
  have he : ∀ x, |e x| = 1 := by intro x; by_cases hx : x ∈ S <;> simp [e, hx]
  have hp : ∀ i : ℕ, |((-1 : ℝ)) ^ i| = 1 := fun i => by rw [abs_pow]; simp
  have hst : Steps G (fun i x y => |e x - (-1) ^ i * e y|) (fun _ => 1) (fun _ => 1) (fun i => i) :=
    { nonneg := fun x y => abs_nonneg _
      symm := fun x y => by congr 1; ring
      α0 := fun _ => zero_le_one
      β0 := fun _ => zero_le_one
      g1 := by simp
      grow := fun i _ => by push_cast; linarith
      step := fun i _ x z y _ => by
        have e1 : e x - (-1) ^ (i + 1) * e y
            = (e x - (-1) ^ i * e z) + (-1) ^ i * (e z - (-1) ^ 1 * e y) := by
          rw [pow_succ]; ring
        rw [e1, one_mul, one_mul]
        refine (abs_add_le _ _).trans ?_
        rw [abs_mul, hp, one_mul] }
  have h := odd_bound hc hr hr0 hG hst (ψ := fun _ => 2) (A := fun _ => 1) (B := fun _ => 1)
    (M := 2 * (D : ℝ) + 1) (exists_level_edge hG hb) hD (fun _ => zero_le_one)
    (fun _ => zero_le_one)
    (fun i _ x u v _ => by
      have e1 : 2 * e x = (e x - (-1) ^ i * e u) + (e x - (-1) ^ i * e v)
          + (-1) ^ i * (e u - (-1) ^ 1 * e v) := by ring
      have : (2 : ℝ) = |2 * e x| := by rw [abs_mul, he]; norm_num
      calc (2 : ℝ) = |2 * e x| := this
        _ ≤ _ := by
          rw [e1]
          refine (abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans ?_) ?_)
          · simp
          · rw [abs_mul, hp])
    (fun i _ hi => by
      have h1 : (i : ℝ) ≤ D := by exact_mod_cast hi
      linarith)
  have hφ : (fun x y => |e x - (-1) ^ 1 * e y|)
      = fun x y => 2 * (if (x ∈ S ↔ y ∈ S) then (1 : ℝ) else 0) := by
    funext x y
    by_cases hx : x ∈ S <;> by_cases hy : y ∈ S <;> simp [e, hx, hy] <;> norm_num
  rw [edgeAv_eq hk, hφ, edgeSum_mul] at h
  set X := edgeSum G (fun x y => if (x ∈ S ↔ y ∈ S) then (1 : ℝ) else 0)
  simp only [sum_const, card_univ, nsmul_eq_mul] at h
  have h2 : (Fintype.card V : ℝ) * ((2 * (D : ℝ) + 1) * (r * (2 * X / (Fintype.card V * k))))
      = 2 * (r * (2 * D + 1) * X) / k := by field_simp
  rw [h2, le_div_iff₀ hkR] at h
  nlinarith

end regular

end UniformPaths

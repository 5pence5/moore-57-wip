import UniformPaths.Bounds
import UniformPaths.Examples

/-!
# Hamilton cycles

Two statements about expanders are used as hypotheses, `SpectralHam a b` and `SpectralHamBip a b`.
They are theorems in the literature (see the README) and are not proved here. Everything else is.
-/

open Finset Classical

namespace UniformPaths

/-- **Assumption** (Müyesser, arXiv 2609.35766, Theorem 1.3, with `a = 6`, `b = 3`). A `d`-regular
graph on `n` vertices whose other eigenvalues are at most `(1 - δ) d` in absolute value has a
Hamilton cycle when `d ≥ C δ^(-a) (log n)^b`. -/
def SpectralHam (a b : ℕ) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ (V : Type) [Fintype V] [DecidableEq V] [Nonempty V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (d : ℕ) (δ : ℝ), G.IsRegularOfDegree d → 0 < δ → δ < 1 →
    (∀ f : V → ℝ, ∑ x, f x = 0 →
      |∑ x, ∑ y, if G.Adj x y then f x * f y else 0| ≤ (1 - δ) * d * ∑ x, f x ^ 2) →
    C * (1 / δ) ^ a * (Real.log (Fintype.card V)) ^ b ≤ d → G.IsHamiltonian

/-- **Assumption** (from Bradač and Janzer, arXiv 2605.15043, Theorem 1.3). The same for a graph
with a two-colouring `c`, for functions with sum zero on each colour class. -/
def SpectralHamBip (a b : ℕ) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ (V : Type) [Fintype V] [DecidableEq V] [Nonempty V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (c : V → Bool) (d : ℕ) (δ : ℝ), G.IsRegularOfDegree d →
    (∀ x y, G.Adj x y → c x ≠ c y) → 0 < δ → δ < 1 →
    (∀ f : V → ℝ, (∀ i, ∑ x with c x = i, f x = 0) →
      |∑ x, ∑ y, if G.Adj x y then f x * f y else 0| ≤ (1 - δ) * d * ∑ x, f x ^ 2) →
    C * (1 / δ) ^ a * (Real.log (Fintype.card V)) ^ b ≤ d → G.IsHamiltonian

section count

variable {V : Type*} [Fintype V] {G : SimpleGraph V}

lemma ball_le [DecidableRel G.Adj] {k : ℕ} (hG : G.Connected) (hk : G.IsRegularOfDegree k) (x : V)
    (i : ℕ) : #{y | G.dist x y ≤ i} ≤ (k + 1) ^ i := by
  induction i with
  | zero =>
    have : ({y | G.dist x y ≤ 0} : Finset V) ⊆ {x} := by
      intro y hy
      simp only [mem_filter, mem_univ, true_and, Nat.le_zero, hG.dist_eq_zero_iff] at hy
      simp [hy]
    simpa using card_le_card this
  | succ i ih =>
    have : ({y | G.dist x y ≤ i + 1} : Finset V) ⊆
        ({y | G.dist x y ≤ i} : Finset V).biUnion fun z => insert z (G.neighborFinset z) := by
      intro y hy
      simp only [mem_filter, mem_univ, true_and, mem_biUnion, mem_insert,
        SimpleGraph.mem_neighborFinset] at hy ⊢
      by_cases h : G.dist x y ≤ i
      · exact ⟨y, h, Or.inl rfl⟩
      · have h1 : G.dist x y = i + 1 := by omega
        obtain ⟨p, hp⟩ := hG.exists_walk_length_eq_dist x y
        have hnil : ¬ p.Nil := by
          intro hn
          have := SimpleGraph.Walk.length_eq_zero_iff.2 hn
          omega
        refine ⟨p.penultimate, ?_, Or.inr (p.adj_penultimate hnil)⟩
        have := SimpleGraph.dist_le p.dropLast
        rw [SimpleGraph.Walk.length_dropLast] at this
        omega
    calc _ ≤ _ := card_le_card this
      _ ≤ #{y | G.dist x y ≤ i} * (k + 1) := by
        refine card_biUnion_le_card_mul _ _ _ fun z _ => (card_insert_le _ _).trans ?_
        rw [SimpleGraph.card_neighborFinset_eq_degree, hk z]
      _ ≤ (k + 1) ^ i * (k + 1) := Nat.mul_le_mul_right _ ih
      _ = _ := (pow_succ _ _).symm

/-- A `k`-regular connected graph with all distances at most `D` has at most `(k+1)^D` vertices. -/
lemma card_le [DecidableRel G.Adj] {k D : ℕ} (hG : G.Connected) (hk : G.IsRegularOfDegree k)
    (hD : ∀ x y, G.dist x y ≤ D) : Fintype.card V ≤ (k + 1) ^ D := by
  obtain ⟨x⟩ := hG.nonempty
  have := ball_le hG hk x D
  rwa [filter_true_of_mem fun y _ => hD x y, card_univ] at this

end count

/-- On a graph with a two-colouring, a bound above for the form is a bound for its absolute value. -/
lemma abs_quad_le {V : Type*} [Fintype V] {G : SimpleGraph V} (c : V → Bool)
    (hc : ∀ x y, G.Adj x y → c x ≠ c y) {A : ℝ}
    (up : ∀ f : V → ℝ, ∑ x, f x = 0 → quad G f ≤ A * ∑ x, f x ^ 2) (f : V → ℝ)
    (hf : ∀ i, ∑ x with c x = i, f x = 0) : |quad G f| ≤ A * ∑ x, f x ^ 2 := by
  let s : V → ℝ := fun x => if c x then 1 else -1
  have s1 : ∀ x, c x = true → s x = 1 := fun x h => by simp [s, h]
  have s2 : ∀ x, c x = false → s x = -1 := fun x h => by simp [s, h]
  have hs : ∀ x, s x * s x = 1 := by
    intro x; cases h : c x
    · rw [s2 x h]; norm_num
    · rw [s1 x h]; norm_num
  have split : ∀ g : V → ℝ, ∑ x, g x = ∑ x with c x = true, g x + ∑ x with c x = false, g x := by
    intro g
    rw [← sum_filter_add_sum_filter_not univ (fun x => c x = true)]
    congr 1
  have sum0 : ∑ x, f x = 0 := by rw [split, hf, hf, add_zero]
  have sum1 : ∑ x, s x * f x = 0 := by
    rw [split]
    have e1 : ∑ x with c x = true, s x * f x = ∑ x with c x = true, f x :=
      sum_congr rfl fun x hx => by rw [s1 x (mem_filter.1 hx).2, one_mul]
    have e2 : ∑ x with c x = false, s x * f x = -∑ x with c x = false, f x := by
      rw [← sum_neg_distrib]
      exact sum_congr rfl fun x hx => by rw [s2 x (mem_filter.1 hx).2]; ring
    rw [e1, e2, hf, hf]; simp
  have hq : quad G (fun x => s x * f x) = -quad G f := by
    unfold quad
    rw [← sum_neg_distrib]
    refine sum_congr rfl fun x _ => ?_
    rw [← sum_neg_distrib]
    refine sum_congr rfl fun y _ => ?_
    split_ifs with hxy
    · have : s x * s y = -1 := by
        have h0 := hc x y hxy
        cases h : c x <;> cases h' : c y
        · exact absurd (h.trans h'.symm) h0
        · rw [s2 x h, s1 y h']; norm_num
        · rw [s1 x h, s2 y h']; norm_num
        · exact absurd (h.trans h'.symm) h0
      linear_combination (f x * f y) * this
    · simp
  have hsq : ∑ x, (s x * f x) ^ 2 = ∑ x, f x ^ 2 :=
    sum_congr rfl fun x _ => by linear_combination (f x) ^ 2 * hs x
  have u1 := up f sum0
  have u2 := up _ sum1
  rw [hq, hsq] at u2
  exact abs_le.2 ⟨by linarith, u1⟩

/-- **Main theorem.** One constant `C` works for all graphs with a coherent colouring in which every
class of edges holds a share at least `1/r`. -/
theorem hamiltonian_of_share {a b : ℕ} (h1 : SpectralHam a b) (h2 : SpectralHamBip a b) :
    ∃ C : ℝ, 0 < C ∧ ∀ (V ι : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V)
      [DecidableRel G.Adj] (c : V → V → ι) (k D : ℕ) (r : ℝ), Coherent G c → Share G c r → 1 ≤ r →
      G.Connected → G.IsRegularOfDegree k → 0 < k → (∀ x y, G.dist x y ≤ D) →
      C * (r * D ^ 2) ^ a * (Real.log (Fintype.card V)) ^ b ≤ k → G.IsHamiltonian := by
  obtain ⟨C₁, hC₁, H₁⟩ := h1
  obtain ⟨C₂, hC₂, H₂⟩ := h2
  refine ⟨max C₁ C₂ * (9 / 2) ^ a, by positivity, ?_⟩
  intro V ι _ _ G _ c k D r hc hr hr1 hG hk hk0 hD hle
  have hne := hG.nonempty
  have hr0 : 0 ≤ r := zero_le_one.trans hr1
  have hkR : (0 : ℝ) < k := by exact_mod_cast hk0
  have hD1 : 1 ≤ D := by
    obtain ⟨x⟩ := hne
    have : 0 < G.degree x := by rw [hk x]; exact hk0
    obtain ⟨y, hy⟩ := (G.degree_pos_iff_exists_adj x).1 this
    simpa [SimpleGraph.dist_eq_one_iff_adj.2 hy] using hD x y
  have hDR : (1 : ℝ) ≤ D := by exact_mod_cast hD1
  have hD2 : (1 : ℝ) ≤ (D : ℝ) ^ 2 := one_le_pow₀ hDR
  set t : ℝ := r * D ^ 2 with ht
  have ht1 : 1 ≤ t := by nlinarith
  have ht0 : 0 < t := by linarith
  set δ : ℝ := 2 / (9 * t) with hδ
  have hδ0 : 0 < δ := by positivity
  have hδ1 : δ < 1 := by rw [hδ, div_lt_one (by positivity)]; linarith
  have hinv : 1 / δ = 9 / 2 * t := by rw [hδ]; field_simp
  have hlog : 0 ≤ Real.log (Fintype.card V) := Real.log_natCast_nonneg _
  have hcond : ∀ C', C' ≤ max C₁ C₂ →
      C' * (1 / δ) ^ a * (Real.log (Fintype.card V)) ^ b ≤ k := by
    intro C' hC'
    refine le_trans ?_ hle
    rw [hinv, mul_pow, ← mul_assoc]
    gcongr
  -- the upper bound on the form
  have up : ∀ f : V → ℝ, ∑ x, f x = 0 → quad G f ≤ (1 - δ) * k * ∑ x, f x ^ 2 := by
    intro f hf
    have h := quad_le hc hr hr0 hG hk hk0 hD hf
    have hF : 0 ≤ (k : ℝ) * ∑ x, f x ^ 2 := by positivity
    set X := (k : ℝ) * ∑ x, f x ^ 2
    have h3 : X / t ≤ X - quad G f := by rw [div_le_iff₀ ht0]; linarith
    have h4 : δ * X ≤ X / t := by
      have : δ * X = (2 / 9) * (X / t) := by rw [hδ]; field_simp
      have h5 : 0 ≤ X / t := by positivity
      rw [this]; linarith
    have : (1 - δ) * k * ∑ x, f x ^ 2 = X - δ * X := by simp only [X]; ring
    rw [this]; linarith
  by_cases hb : G.IsBipartite
  · -- bipartite
    obtain ⟨col⟩ := hb
    let c' : V → Bool := fun x => decide (col x = 0)
    have hc' : ∀ x y, G.Adj x y → c' x ≠ c' y := by
      intro x y hxy e
      refine col.valid hxy ?_
      have e' : (col x = 0) ↔ (col y = 0) := by simpa [c'] using e
      generalize col x = p at e' ⊢
      generalize col y = q at e' ⊢
      revert p q; decide
    refine H₂ V G c' k δ hk hc' hδ0 hδ1 ?_ (hcond C₂ (le_max_right _ _))
    intro f hf
    have := abs_quad_le c' hc' up f hf
    convert this using 1
    unfold quad
    congr 1
    exact sum_congr rfl fun x _ => sum_congr rfl fun y _ => by congr
  · refine H₁ V G k δ hk hδ0 hδ1 ?_ (hcond C₁ (le_max_left _ _))
    intro f hf
    have u1 := up f hf
    have h := neg_quad_le hc hr hr0 hG hk hk0 hD hb f
    have hF : 0 ≤ (k : ℝ) * ∑ x, f x ^ 2 := by positivity
    have e0 : (1 - δ) * k * ∑ x, f x ^ 2 = k * ∑ x, f x ^ 2 - δ * (k * ∑ x, f x ^ 2) := by ring
    have u2 : -quad G f ≤ (1 - δ) * k * ∑ x, f x ^ 2 := by
      rw [e0]
      set X := (k : ℝ) * ∑ x, f x ^ 2
      have hY : 0 ≤ X + quad G f := by
        have hp : 0 < r * (2 * (D : ℝ) + 1) ^ 2 := by positivity
        by_contra hneg
        push Not at hneg
        nlinarith [mul_neg_of_pos_of_neg hp hneg]
      have h9 : r * (2 * (D : ℝ) + 1) ^ 2 ≤ 9 * t := by
        have : (2 * (D : ℝ) + 1) ^ 2 ≤ 9 * D ^ 2 := by nlinarith
        calc _ ≤ r * (9 * D ^ 2) := by gcongr
          _ = _ := by rw [ht]; ring
      have h10 : 2 * X ≤ 9 * t * (X + quad G f) :=
        h.trans (mul_le_mul_of_nonneg_right h9 hY)
      have : δ * X ≤ X + quad G f := by
        rw [hδ, div_mul_eq_mul_div, div_le_iff₀ (by positivity)]; linarith
      linarith
    have : |quad G f| ≤ (1 - δ) * k * ∑ x, f x ^ 2 := abs_le.2 ⟨by linarith, u1⟩
    convert this using 1
    unfold quad
    congr 1
    exact sum_congr rfl fun x _ => sum_congr rfl fun y _ => by congr

/-- **Edge-transitive** regular graphs: a Hamilton cycle once `k ≥ C D^(2a) (log n)^b`. -/
theorem edgeTransitive_hamiltonian {a b : ℕ} (h1 : SpectralHam a b) (h2 : SpectralHamBip a b) :
    ∃ C : ℝ, 0 < C ∧ ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V)
      [DecidableRel G.Adj] (k D : ℕ), EdgeTransitive G → G.Connected → G.IsRegularOfDegree k →
      0 < k → (∀ x y, G.dist x y ≤ D) →
      C * ((D : ℝ) ^ 2) ^ a * (Real.log (Fintype.card V)) ^ b ≤ k → G.IsHamiltonian := by
  obtain ⟨C, hC, H⟩ := hamiltonian_of_share h1 h2
  refine ⟨C, hC, fun V _ _ G _ k D he hG hk hk0 hD hle => ?_⟩
  exact H V _ G (orb G) k D 1 (orb_coherent G) he.share le_rfl hG hk hk0 hD (by simpa using hle)

/-- **Vertex-transitive** graphs in which every edge at a vertex is alike with at least `k/r` of the
`k` edges there: a Hamilton cycle once `k ≥ C (r D²)^a (log n)^b`. -/
theorem vertexTransitive_hamiltonian {a b : ℕ} (h1 : SpectralHam a b) (h2 : SpectralHamBip a b) :
    ∃ C : ℝ, 0 < C ∧ ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V)
      [DecidableRel G.Adj] (k D : ℕ) (r : ℝ), (∀ x y : V, ∃ g : G ≃g G, g x = y) → 1 ≤ r →
      (∀ u v, G.Adj u v → (k : ℝ) ≤ r * #{w | ∃ g : G ≃g G, g u = u ∧ g v = w}) →
      G.Connected → G.IsRegularOfDegree k → 0 < k → (∀ x y, G.dist x y ≤ D) →
      C * (r * D ^ 2) ^ a * (Real.log (Fintype.card V)) ^ b ≤ k → G.IsHamiltonian := by
  obtain ⟨C, hC, H⟩ := hamiltonian_of_share h1 h2
  refine ⟨C, hC, fun V _ _ G _ k D r hv hr h hG hk hk0 hD hle => ?_⟩
  exact H V _ G (orb G) k D r (orb_coherent G)
    (vertexTransitive_share (zero_le_one.trans hr) hv hk h) hr hG hk hk0 hD hle

lemma log_bound (C : ℝ) (b : ℕ) :
    ∃ k₀ : ℕ, 1 ≤ k₀ ∧ ∀ k : ℕ, k₀ ≤ k → (C * Real.log (k + 1) ^ b) ^ 2 ≤ k := by
  have h := (Real.isLittleO_pow_log_id_atTop (n := b * 2)).bound
    (show (0 : ℝ) < 1 / (2 * (C ^ 2 + 1)) by positivity)
  obtain ⟨x₀, hx₀⟩ := Filter.eventually_atTop.1 h
  refine ⟨max 1 ⌈x₀⌉₊, le_max_left _ _, fun k hk => ?_⟩
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast (le_max_left _ _).trans hk
  have hkx : x₀ ≤ (k : ℝ) + 1 := by
    have : (⌈x₀⌉₊ : ℝ) ≤ k := by exact_mod_cast (le_max_right _ _).trans hk
    linarith [Nat.le_ceil x₀]
  have h3 := hx₀ _ hkx
  rw [Real.norm_eq_abs, id, Real.norm_eq_abs, abs_of_nonneg (by linarith : (0 : ℝ) ≤ k + 1)] at h3
  have h4 := (le_abs_self _).trans h3
  rw [mul_pow, ← pow_mul]
  have h5 : C ^ 2 * Real.log (k + 1) ^ (b * 2) ≤ C ^ 2 * (1 / (2 * (C ^ 2 + 1)) * (k + 1)) := by
    gcongr
  refine h5.trans ?_
  have h6 : C ^ 2 * (1 / (2 * (C ^ 2 + 1)) * ((k : ℝ) + 1))
      = (C ^ 2 / (C ^ 2 + 1)) * (((k : ℝ) + 1) / 2) := by field_simp
  rw [h6]
  have h7 : C ^ 2 / (C ^ 2 + 1) ≤ 1 := by rw [div_le_one (by positivity)]; linarith
  have : (C ^ 2 / (C ^ 2 + 1)) * (((k : ℝ) + 1) / 2) ≤ 1 * (((k : ℝ) + 1) / 2) := by gcongr
  linarith

/-- **Distance-regular graphs of small diameter.** There are `m` and `N` such that every
distance-regular graph with at least `N` vertices, degree `k` and diameter at most `k^(1/m)` has a
Hamilton cycle. -/
theorem distanceRegular_hamiltonian {a b : ℕ} (h1 : SpectralHam a b) (h2 : SpectralHamBip a b) :
    ∃ m N : ℕ, 0 < m ∧ ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V)
      [DecidableRel G.Adj] (k D : ℕ), DistanceRegular G → G.IsRegularOfDegree k →
      (∀ x y, G.dist x y ≤ D) → D ^ m ≤ k → N ≤ Fintype.card V → G.IsHamiltonian := by
  obtain ⟨C, hC, H⟩ := hamiltonian_of_share h1 h2
  obtain ⟨k₀, hk₀, hlog⟩ := log_bound C b
  refine ⟨4 * a + 2 * b + 1, (k₀ + 1) ^ k₀ + 1, by omega, ?_⟩
  intro V _ _ G _ k D hdr hk hD hDk hN
  have hG := hdr.1
  have hcard := card_le hG hk hD
  have hDk' : D ≤ k := (Nat.le_self_pow (by omega) D).trans hDk
  have hkk : k₀ ≤ k := by
    by_contra hlt
    push Not at hlt
    have : (k + 1) ^ D ≤ (k₀ + 1) ^ k₀ :=
      (Nat.pow_le_pow_left (by omega) D).trans (Nat.pow_le_pow_right (by omega) (by omega))
    omega
  have hne := hG.nonempty
  have hn : (0 : ℝ) < Fintype.card V := by exact_mod_cast Fintype.card_pos
  refine H V ℕ G G.dist k D 1 hdr.coherent (DistanceRegular.share G) le_rfl hG hk (by omega) hD ?_
  rw [one_mul]
  have hL : Real.log (Fintype.card V) ≤ D * Real.log (k + 1) := by
    rw [← Real.log_pow]
    exact Real.log_le_log hn (by exact_mod_cast hcard)
  have hl0 : 0 ≤ Real.log (Fintype.card V) := Real.log_natCast_nonneg _
  have hl1 : 0 ≤ Real.log ((k : ℝ) + 1) := Real.log_nonneg (by linarith [(Nat.cast_nonneg k : (0:ℝ) ≤ k)])
  calc C * ((D : ℝ) ^ 2) ^ a * Real.log (Fintype.card V) ^ b
      ≤ C * ((D : ℝ) ^ 2) ^ a * (D * Real.log (k + 1)) ^ b := by gcongr
    _ = (D : ℝ) ^ (2 * a + b) * (C * Real.log (k + 1) ^ b) := by rw [mul_pow, pow_add, pow_mul]; ring
    _ ≤ k := by
      refine abs_le_of_sq_le_sq' ?_ (Nat.cast_nonneg k) |>.2
      rw [mul_pow, sq (k : ℝ)]
      refine mul_le_mul ?_ (hlog k hkk) (by positivity) (Nat.cast_nonneg k)
      rw [← pow_mul]
      have : D ^ ((2 * a + b) * 2) ≤ k := by
        rcases Nat.eq_zero_or_pos D with rfl | hpos
        · exact (Nat.pow_le_pow_left (Nat.zero_le 1) _).trans (by rw [one_pow]; omega)
        · exact (Nat.pow_le_pow_right hpos (by omega)).trans hDk
      exact_mod_cast this

/-- **Fixed diameter.** For each `D`, all distance-regular graphs of diameter at most `D` with
enough vertices have a Hamilton cycle. So all but finitely many do. -/
theorem distanceRegular_hamiltonian_fixed_diameter {a b : ℕ} (h1 : SpectralHam a b)
    (h2 : SpectralHamBip a b) (D : ℕ) :
    ∃ N : ℕ, ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V), DistanceRegular G →
      (∀ x y, G.dist x y ≤ D) → N ≤ Fintype.card V → G.IsHamiltonian := by
  obtain ⟨m, N, -, H⟩ := distanceRegular_hamiltonian h1 h2
  refine ⟨max N ((D ^ m + 1) ^ D + 1), fun V _ _ G hdr hD hN => ?_⟩
  obtain ⟨k, hk⟩ := hdr.regular
  refine H V G k D hdr hk hD ?_ ((le_max_left _ _).trans hN)
  by_contra hlt
  push Not at hlt
  have := card_le hdr.1 hk hD
  have h3 : (k + 1) ^ D ≤ (D ^ m + 1) ^ D := Nat.pow_le_pow_left (by omega) D
  have := (le_max_right _ _).trans hN
  omega

end UniformPaths

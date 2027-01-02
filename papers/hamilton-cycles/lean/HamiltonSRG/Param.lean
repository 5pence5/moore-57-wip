import HamiltonSRG.Srg

/-! # The parameters of a strongly regular graph whose longest cycle misses a vertex -/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace HamSRG
open SimpleGraph Finset

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {v k l μ : ℕ}

/-! ### Integrality -/

/-- The trace of an idempotent is a natural number. -/
theorem trace_nat (E : Matrix V V ℝ) (h : E * E = E) : ∃ f : ℕ, E.trace = f := by
  have h3 : IsIdempotentElem (Matrix.toLin' E) := by
    unfold IsIdempotentElem
    rw [Module.End.mul_eq_comp, ← Matrix.toLin'_mul, h]
  have h4 := (LinearMap.isProj_range_iff_isIdempotentElem (Matrix.toLin' E)).2 h3
  exact ⟨_, by rw [← Matrix.trace_toLin'_eq, h4.trace]⟩

/-- the all-ones matrix -/
def J (V : Type*) : Matrix V V ℝ := Matrix.of fun _ _ => 1

theorem srg_sq (hs : G.IsSRGWith v k l μ) : G.adjMatrix ℝ * G.adjMatrix ℝ =
    ((k : ℝ) - μ) • (1 : Matrix V V ℝ) + (μ : ℝ) • J V + ((l : ℝ) - μ) • G.adjMatrix ℝ := by
  ext x z
  have := common_card hs x z
  rw [Matrix.mul_apply]
  have e : ∑ y, G.adjMatrix ℝ x y * G.adjMatrix ℝ y z =
      ((∑ y, if G.Adj x y ∧ G.Adj z y then 1 else 0 : ℕ) : ℝ) := by
    push_cast
    refine sum_congr rfl fun y _ => ?_
    by_cases a : G.Adj x y <;> by_cases b : G.Adj z y <;> simp [a, b, G.adj_comm y z]
  rw [e, this]
  simp [J, Matrix.one_apply]

theorem srg_AJ (hs : G.IsSRGWith v k l μ) : G.adjMatrix ℝ * J V = (k : ℝ) • J V := by
  ext x z
  have : #{y | G.Adj x y} = k := by
    rw [← hs.regular.degree_eq x, ← G.card_neighborFinset_eq_degree]
    congr 1; ext y; simp
  simp [Matrix.mul_apply, J, this]

theorem srg_JA (hs : G.IsSRGWith v k l μ) : J V * G.adjMatrix ℝ = (k : ℝ) • J V := by
  ext x z
  have : #{y | G.Adj y z} = k := by
    rw [← hs.regular.degree_eq z, ← G.card_neighborFinset_eq_degree]
    congr 1; ext y; simp [G.adj_comm]
  simp [Matrix.mul_apply, J, this]

theorem srg_JJ (hs : G.IsSRGWith v k l μ) : J V * J V = (v : ℝ) • J V := by
  ext x z
  simp [Matrix.mul_apply, J, hs.card]

/-- The other two eigenvalues `r`, `-m` are integers unless `v ≤ 2k+1`. -/
theorem eigen (hs : G.IsSRGWith v k l μ) (hv : 2 * k + 2 ≤ v) (hk : μ < k) :
    ∃ r m f : ℕ, 1 ≤ r ∧ 1 ≤ m ∧ k = μ + r * m ∧ l + m = μ + r ∧
      (r + m) * f + k = m * (v - 1) := by
  set D : ℝ := (l : ℝ) - μ with hD
  have hk' : (μ : ℝ) + 1 ≤ k := by exact_mod_cast hk
  have hv' : 2 * (k : ℝ) + 2 ≤ v := by exact_mod_cast hv
  have v0 : (v : ℝ) ≠ 0 := by have : (0 : ℝ) ≤ k := by positivity
                              linarith
  have pos : 0 < D ^ 2 + 4 * (k - μ) := by nlinarith [sq_nonneg D]
  set δ := Real.sqrt (D ^ 2 + 4 * (k - μ)) with hδ
  have δ2 : δ ^ 2 = D ^ 2 + 4 * (k - μ) := Real.sq_sqrt pos.le
  have δ0 : 0 < δ := Real.sqrt_pos.2 pos
  have p := param hs (by omega)
  set τ := (D - δ) / 2 with hτ
  set c := (k - τ) / v with hc
  have cv : c * v = k - τ := by rw [hc]; field_simp
  have τ2 : τ ^ 2 = D * τ + (k - μ) := by rw [hτ]; nlinarith [δ2]
  let F : Matrix V V ℝ := G.adjMatrix ℝ - τ • (1 : Matrix V V ℝ) - c • J V
  have FF : F * F = δ • F := by
    have h1 := srg_sq hs; have h2 := srg_AJ hs; have h3 := srg_JA hs; have h4 := srg_JJ hs
    have : F * F = G.adjMatrix ℝ * G.adjMatrix ℝ - c • (G.adjMatrix ℝ * J V)
        - c • (J V * G.adjMatrix ℝ) + (c * c) • (J V * J V) - (2 * τ) • G.adjMatrix ℝ
        + (τ ^ 2) • (1 : Matrix V V ℝ) + (2 * τ * c) • J V := by
      simp only [F, sub_mul, mul_sub, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul,
        Matrix.mul_one, smul_sub, smul_smul]
      ext x z
      simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
      ring
    rw [this, h1, h2, h3, h4]
    have d1 : D - 2 * τ = δ := by rw [hτ]; ring
    have d2 : (k - μ) + τ ^ 2 = - δ * τ := by rw [← d1]; linarith [τ2]
    have d3 : μ - 2 * c * k + c * c * v + 2 * τ * c = - δ * c := by
      have e1 : (v : ℝ) * (μ - 2 * c * k + c * c * v + 2 * τ * c) = v * (- δ * c) := by
        have : (v : ℝ) * (μ - 2 * c * k + c * c * v + 2 * τ * c) =
            v * μ - 2 * (c * v) * k + (c * v) ^ 2 + 2 * τ * (c * v) := by ring
        rw [this, show (v : ℝ) * (- δ * c) = - δ * (c * v) by ring, cv, ← d1]
        rw [hD] at τ2 ⊢
        linear_combination (-1 : ℝ) * p + τ2
      exact mul_left_cancel₀ v0 e1
    ext x z
    simp only [F, Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    rw [← hD]
    linear_combination G.adjMatrix ℝ x z * d1 + (1 : Matrix V V ℝ) x z * d2 + J V x z * d3
  obtain ⟨f, hf⟩ := trace_nat (δ⁻¹ • F) (by
    rw [Matrix.smul_mul, Matrix.mul_smul, FF, smul_smul, smul_smul]
    congr 1; field_simp)
  have tF : F.trace = - τ * v - c * v := by
    simp [F, hs.card, J, Matrix.trace]; ring
  rw [Matrix.trace_smul, tF, smul_eq_mul, cv] at hf
  have hf : - τ * v - (k - τ) = f * δ := by field_simp at hf; linarith
  -- `δ` is rational, so it is an integer
  have rel : δ * ((v : ℝ) - 1 - 2 * f) = 2 * k + D * (v - 1) := by rw [hτ] at hf; linarith
  let Di : ℤ := (l : ℤ) - μ
  have Dc : (Di : ℝ) = D := by simp [Di, hD]
  have ne : (2 * (k : ℤ) + Di * (v - 1)) ≠ 0 := by
    intro e
    rcases lt_trichotomy Di 0 with q | q | q
    · nlinarith [show (2 * k + 2 : ℤ) ≤ v by exact_mod_cast hv]
    · rw [q] at e; simp at e; omega
    · have : 0 < Di * ((v : ℤ) - 1) := mul_pos q (by omega)
      omega
  have ne2 : ((v : ℤ) - 1 - 2 * f) ≠ 0 := by
    intro e
    apply ne
    have e' : ((v : ℝ) - 1 - 2 * f) = 0 := by exact_mod_cast e
    rw [e', mul_zero, ← Dc] at rel
    exact_mod_cast rel.symm
  have dv : ((v : ℤ) - 1 - 2 * f) ^ 2 ∣ (2 * (k : ℤ) + Di * (v - 1)) ^ 2 := by
    refine ⟨Di ^ 2 + 4 * (k - μ), ?_⟩
    have : ((2 * (k : ℤ) + Di * (v - 1) : ℤ) : ℝ) ^ 2 =
        ((v : ℤ) - 1 - 2 * f : ℤ) ^ 2 * (Di ^ 2 + 4 * (k - μ) : ℤ) := by
      push_cast; rw [Dc, ← rel, ← δ2]; ring
    exact_mod_cast this
  obtain ⟨q, hq⟩ := (Int.pow_dvd_pow_iff two_ne_zero).1 dv
  have qδ : (q : ℝ) = δ := by
    have e : δ * ((v : ℝ) - 1 - 2 * f) = ((v : ℝ) - 1 - 2 * f) * q := by
      rw [rel, ← Dc]; exact_mod_cast hq
    have n' : ((v : ℝ) - 1 - 2 * f) ≠ 0 := by exact_mod_cast ne2
    have : ((v : ℝ) - 1 - 2 * f) * q = ((v : ℝ) - 1 - 2 * f) * δ := by rw [← e]; ring
    exact mul_left_cancel₀ n' this
  have q0 : 0 < q := by exact_mod_cast (qδ ▸ δ0 : (0 : ℝ) < q)
  have q2 : q ^ 2 = Di ^ 2 + 4 * ((k : ℤ) - μ) := by
    have : (q : ℝ) ^ 2 = Di ^ 2 + 4 * ((k : ℝ) - μ) := by rw [qδ, Dc]; exact δ2
    exact_mod_cast this
  have par : (2 : ℤ) ∣ q - Di := by
    have : Even (q ^ 2 - Di ^ 2) := ⟨2 * ((k : ℤ) - μ), by rw [q2]; ring⟩
    rw [Int.even_sub, Int.even_pow' two_ne_zero, Int.even_pow' two_ne_zero, ← Int.even_sub] at this
    exact this.two_dvd
  obtain ⟨m, hm⟩ := par
  have hr : q + Di = 2 * (m + Di) := by linarith
  have prod : (m + Di) * m = (k : ℤ) - μ := by nlinarith
  have hkμ : (0 : ℤ) < (k : ℤ) - μ := by omega
  have m0 : 0 < m := by
    by_contra h
    have : m + Di > 0 := by nlinarith
    nlinarith
  have r0 : 0 < m + Di := by nlinarith
  have tr : (q : ℤ) * f + k = m * (v - 1) := by
    have : (q : ℝ) * f + k = m * (v - 1) := by
      have hm' : (q : ℝ) - Di = 2 * m := by exact_mod_cast hm
      rw [qδ]
      have hmR : (m : ℝ) = - τ := by rw [hτ, ← qδ, ← Dc]; linarith
      rw [hmR]; linarith
    exact_mod_cast this
  lift m to ℕ using m0.le
  obtain ⟨r, hr'⟩ := Int.eq_ofNat_of_zero_le r0.le
  refine ⟨r, m, f, by omega, by omega, ?_, by omega, ?_⟩
  · rw [hr'] at prod; zify; linarith
  · have : (q : ℤ) = r + m := by omega
    rw [this] at tr
    zify [show 1 ≤ v by omega]; linarith

/-- Two large sides and a small cut are impossible. -/
theorem dense_absurd {r n η ρ κ : ℕ} (h2 : 2 ≤ μ) (hr : 1 ≤ r) (hn : 1 ≤ n)
    (ek : k = μ + r * n) (el : l + n = μ + r) (hv : 2 * k + 2 ≤ v)
    (p : (k : ℝ) * (k - l - 1) = (v - k - 1) * μ) (hκ : κ + 1 ≤ k)
    (s1 : 2 * k ≤ η + κ + l) (s2 : 2 * k ≤ ρ + κ + l) (tot : ρ + η + κ = v)
    (sep : 4 * (μ : ℝ) * (η * ρ) ≤ κ * (((l : ℝ) - μ) ^ 2 + 4 * (k - μ))) : False := by
  have ekR : (k : ℝ) = μ + r * n := by exact_mod_cast ek
  have elR : (l : ℝ) = μ + r - n := by have : (l : ℝ) + n = μ + r := by exact_mod_cast el
                                       linarith
  have μ0 : (2 : ℝ) ≤ μ := by exact_mod_cast h2
  have hvR : 2 * (k : ℝ) + 2 ≤ v := by exact_mod_cast hv
  have k0 : (0 : ℝ) < k := by exact_mod_cast (by omega : 0 < k)
  obtain ⟨N, hN⟩ : ∃ N : ℝ, N = k - l - 1 := ⟨_, rfl⟩
  have N1 : N = (r + 1) * (n - 1) := by rw [hN, ekR, elR]; ring
  have Nμ : (μ : ℝ) ≤ N := by
    rw [← hN] at p
    refine le_of_mul_le_mul_left (a := (k : ℝ)) ?_ k0
    rw [p]; nlinarith
  have n2 : 2 ≤ n := by
    by_contra h
    have : n = 1 := by omega
    rw [this] at N1; norm_num at N1; linarith
  have hκR : (κ : ℝ) + 1 ≤ k := by exact_mod_cast hκ
  have s1R : 2 * (k : ℝ) ≤ η + κ + l := by exact_mod_cast s1
  have s2R : 2 * (k : ℝ) ≤ ρ + κ + l := by exact_mod_cast s2
  have totR : (ρ : ℝ) + η + κ = v := by exact_mod_cast tot
  have a1 : N + 2 ≤ η := by linarith
  have a2 : N + 2 ≤ ρ := by linarith
  have a3 : (N + 2) * (v - k - 1 - N) ≤ η * ρ := by nlinarith
  have a4 : (N + 2) * (N * (k - μ)) ≤ μ * (η * ρ) := by
    have := mul_le_mul_of_nonneg_left a3 (by linarith : (0 : ℝ) ≤ μ)
    have e : (μ : ℝ) * ((N + 2) * (v - k - 1 - N)) = (N + 2) * (N * (k - μ)) := by
      rw [← hN] at p; linear_combination -(N + 2) * p
    linarith
  have e5 : ((l : ℝ) - μ) ^ 2 + 4 * (k - μ) = (r + n) ^ 2 := by rw [ekR, elR]; ring
  rw [e5] at sep
  have a6 : (κ : ℝ) * (r + n) ^ 2 ≤ (N + r * n - 1) * (r + n) ^ 2 :=
    mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _)
  have a7 : 4 * ((N + 2) * (N * (r * n))) ≤ (N + r * n - 1) * (r + n) ^ 2 := by
    have : (k : ℝ) - μ = r * n := by rw [ekR]; ring
    rw [this] at a4; linarith
  obtain ⟨a, rfl⟩ : ∃ a, r = 1 + a := ⟨r - 1, by omega⟩
  obtain ⟨c, rfl⟩ : ∃ c, n = 2 + c := ⟨n - 2, by omega⟩
  rw [N1] at a7
  push_cast at a7
  have pos : (0 : ℝ) < 37 + 83 * c + 67 * a + 172 * a * c + 59 * c ^ 2 + 131 * a * c ^ 2 +
      35 * a ^ 2 + 103 * a ^ 2 * c + 84 * a ^ 2 * c ^ 2 + 13 * c ^ 3 + 30 * a * c ^ 3 +
      20 * a ^ 2 * c ^ 3 + 5 * a ^ 3 + 18 * a ^ 3 * c + 16 * a ^ 3 * c ^ 2 + 4 * a ^ 3 * c ^ 3 := by
    positivity
  linarith

/-! ### What a missed vertex forces -/

section miss
variable {b : ℕ} (m : Miss G b) (hs : G.IsSRGWith v k l μ)
include m hs

theorem deg_card (x : V) : #(G.neighborFinset x) = k := by
  rw [G.card_neighborFinset_eq_degree, hs.regular.degree_eq]

theorem common_card_nat {x z : V} (h : x ≠ z) (a : ¬ G.Adj x z) :
    #(G.neighborFinset x ∩ G.neighborFinset z) = μ := by
  have := hs.of_not_adj h a
  rw [← Set.toFinset_card] at this
  rw [← this]; congr 1; ext y; simp [mem_commonNeighbors]

theorem union_card {x z : V} (a : G.Adj x z) :
    #(G.neighborFinset x ∪ G.neighborFinset z) + l = 2 * k := by
  have := hs.of_adj x z a
  rw [← Set.toFinset_card] at this
  have e : #(G.neighborFinset x ∩ G.neighborFinset z) = l := by
    rw [← this]; congr 1; ext y; simp [mem_commonNeighbors]
  have := card_union_add_card_inter (G.neighborFinset x) (G.neighborFinset z)
  rw [deg_card m hs, deg_card m hs, e] at this
  omega

theorem mu_le : μ ≤ b := by
  classical
  -- a vertex that is neither in `H` nor a neighbour of `H`
  obtain ⟨z, hz, hz'⟩ : ∃ z, ¬ m.H z ∧ ∀ i, z ≠ m.a i := by
    rcases Nat.eq_zero_or_pos b with rfl | hb
    · exact ⟨m.y 0, fun h => m.off _ h 0 m.Lpos rfl, fun i => i.elim0⟩
    · obtain ⟨t, ht, e⟩ := m.s_on ⟨0, hb⟩
      exact ⟨m.s ⟨0, hb⟩, fun h => m.off _ h t ht e, fun i => m.sa _ i⟩
  have ne : m.h ≠ z := fun e => hz (e ▸ m.hH)
  have na : ¬ G.Adj m.h z := fun a => by
    rcases m.nbr _ _ m.hH a with h | ⟨i, h⟩
    · exact hz h
    · exact hz' i h
  rw [← common_card_nat m hs ne na]
  calc _ ≤ #(univ.image m.a) := card_le_card fun x hx => by
        simp only [mem_inter, mem_neighborFinset] at hx
        rcases m.nbr _ _ m.hH hx.1 with h | ⟨i, h⟩
        · rcases m.nbr _ _ h hx.2.symm with h | ⟨i, h⟩
          · exact absurd h hz
          · exact absurd h (hz' i)
        · exact mem_image.2 ⟨i, mem_univ _, h.symm⟩
    _ ≤ _ := card_image_le.trans (by simp)

/-- There are at least `2k+2` vertices, and `μ < k`. -/
theorem sizes (h2 : 2 ≤ μ) : 2 * k + 2 ≤ v ∧ μ < k := by
  classical
  have hb := mu_le m hs
  let H : Finset V := univ.filter m.H
  let S : Finset V := univ.image m.s
  have cS : #S = b := by simp [S, card_image_of_injective _ m.s_inj]
  let s0 := m.s ⟨0, by omega⟩
  let s1 := m.s ⟨1, by omega⟩
  have ne : s0 ≠ s1 := fun e => by have := m.s_inj e; simp at this
  have HK : k + 1 ≤ #H + b := by
    have : insert m.h (G.neighborFinset m.h) ⊆ H ∪ univ.image m.a := by
      intro x hx
      rcases mem_insert.1 hx with rfl | hx
      · simp [H, m.hH]
      · rcases m.nbr _ _ m.hH ((G.mem_neighborFinset _ _).1 hx) with h | ⟨i, h⟩
        · simp [H, h]
        · simp [h]
    have := (card_le_card this).trans (card_union_le _ _)
    rw [card_insert_of_notMem (by simp), deg_card m hs] at this
    have : #(univ.image m.a) ≤ b := card_image_le.trans (by simp)
    omega
  have SH : Disjoint S H := disjoint_left.2 fun x hx hx' => by
    obtain ⟨i, _, rfl⟩ := mem_image.1 hx
    obtain ⟨t, ht, e⟩ := m.s_on i
    exact m.off _ (mem_filter.1 hx').2 t ht e
  have NS : ∀ i, G.neighborFinset (m.s i) ⊆ (S ∪ H)ᶜ := fun i x hx => by
    rw [mem_neighborFinset] at hx
    simp only [mem_compl, mem_union, not_or]
    refine ⟨fun h => ?_, fun h => m.sH i x (mem_filter.1 h).2 hx⟩
    obtain ⟨j, _, rfl⟩ := mem_image.1 h
    exact m.indep _ _ hx
  have cc : #((S ∪ H)ᶜ) + (b + #H) = v := by
    rw [card_compl, hs.card, card_union_of_disjoint SH, cS]
    have := card_le_univ (S ∪ H)
    rw [card_union_of_disjoint SH, cS, hs.card] at this
    omega
  have le := card_le_card (NS ⟨0, by omega⟩)
  rw [deg_card m hs] at le
  have mk : μ ≤ k := by
    have := common_card_nat m hs ne (m.indep _ _)
    rw [← this, ← deg_card m hs s0]; exact card_le_card inter_subset_left
  have v1 : 2 * k + 1 ≤ v := by omega
  have mk' : μ < k := by
    refine lt_of_le_of_ne mk fun e => ?_
    have p := param hs (by omega)
    rw [e] at p
    have k0 : (0 : ℝ) < k := by exact_mod_cast (by omega : 0 < k)
    have : ((k : ℝ) - l - 1) = (v - k - 1) := mul_left_cancel₀ k0.ne' (by linarith)
    have : (2 * k : ℝ) + 1 ≤ v := by exact_mod_cast v1
    have : (0 : ℝ) ≤ l := by positivity
    linarith
  refine ⟨?_, mk'⟩
  by_contra h
  have e0 := eq_of_subset_of_card_le (NS ⟨0, by omega⟩) (by rw [deg_card m hs]; omega)
  have e1 := eq_of_subset_of_card_le (NS ⟨1, by omega⟩) (by rw [deg_card m hs]; omega)
  have := common_card_nat m hs ne (m.indep _ _)
  rw [show G.neighborFinset s0 = G.neighborFinset s1 from e0.trans e1.symm, inter_self,
    deg_card m hs] at this
  omega

/-- At least `k` vertices of the cycle have a neighbour in `H` (Brouwer and Mesner: a strongly
regular graph is `k`-connected). -/
theorem k_le (h2 : 2 ≤ μ) : k ≤ b := by
  classical
  by_contra lt
  push Not at lt
  have hb := mu_le m hs
  obtain ⟨hv, hk⟩ := sizes m hs h2
  obtain ⟨r, n, f, hr, hn, ek, el, _⟩ := eigen hs hv hk
  have p := param hs (by omega)
  let H : Finset V := univ.filter m.H
  let K : Finset V := univ.image m.a
  let R : Finset V := (H ∪ K)ᶜ
  have cK : #K ≤ b := card_image_le.trans (by simp)
  -- an endpoint with few neighbours in `K` has a neighbour on its own side
  have side : ∀ (T : Finset V) (x : V), (∀ y ∈ T, G.neighborFinset y ⊆ T ∪ K) → x ∈ T →
      2 * k ≤ #T + #K + l := by
    intro T x hT hx
    obtain ⟨z, hz, hz'⟩ : ∃ z ∈ G.neighborFinset x, z ∉ K := by
      by_contra h
      push Not at h
      have := card_le_card (show G.neighborFinset x ⊆ K from h)
      rw [deg_card m hs] at this; omega
    have zT : z ∈ T := (mem_union.1 (hT x hx hz)).resolve_right hz'
    have := card_le_card (union_subset (hT x hx) (hT z zT))
    have := this.trans (card_union_le _ _)
    have := union_card m hs ((G.mem_neighborFinset _ _).1 hz)
    omega
  have HN : ∀ y ∈ H, G.neighborFinset y ⊆ H ∪ K := fun y hy z hz => by
    rcases m.nbr _ _ (mem_filter.1 hy).2 ((G.mem_neighborFinset _ _).1 hz) with h | ⟨i, h⟩
    · simp [H, h]
    · simp [K, h]
  have RN : ∀ y ∈ R, G.neighborFinset y ⊆ R ∪ K := fun y hy z hz => by
    rw [mem_union]
    by_cases zK : z ∈ K
    · exact Or.inr zK
    · left
      rw [mem_compl, mem_union, not_or]
      refine ⟨fun zH => ?_, zK⟩
      exact (mem_compl.1 hy) (HN z zH (by rw [mem_neighborFinset] at hz ⊢; exact hz.symm))
  have hH : m.h ∈ H := by simp [H, m.hH]
  have hR : m.s ⟨0, by omega⟩ ∈ R := by
    simp only [R, mem_compl, mem_union, not_or]
    constructor
    · intro h
      obtain ⟨t, ht, e⟩ := m.s_on ⟨0, by omega⟩
      exact m.off _ (mem_filter.1 h).2 t ht e
    · intro h
      obtain ⟨i, _, e⟩ := mem_image.1 h
      exact m.sa _ i e.symm
  have s1 := side H _ HN hH
  have s2 := side R _ RN hR
  have HK : Disjoint H K := disjoint_left.2 fun x hx hx' => by
    obtain ⟨i, _, rfl⟩ := mem_image.1 hx'
    obtain ⟨t, ht, e⟩ := m.a_on i
    exact m.off _ (mem_filter.1 hx).2 t ht e
  have tot : #R + (#H + #K) = v := by
    have := card_le_univ (H ∪ K)
    rw [card_union_of_disjoint HK, hs.card] at this
    rw [card_compl, hs.card, card_union_of_disjoint HK]; omega
  have sep := separate hs H R (card_pos.2 ⟨_, hH⟩) (card_pos.2 ⟨_, hR⟩)
    (disjoint_left.2 fun x hx hx' => (mem_compl.1 hx') (mem_union_left _ hx))
    (fun x hx y hy a => (mem_compl.1 hy) (HN x hx ((G.mem_neighborFinset _ _).2 a)))
  exact dense_absurd (η := #H) (ρ := #R) (κ := #K) h2 hr hn ek el hv p (by omega) s1 s2
    (by omega) (by
      have : ((v : ℝ) - #H - #R) = #K := by rw [← tot]; push_cast; ring
      rwa [this] at sep)

/-- The smallest eigenvalue is `-n` with `n ≥ μ + 1`, and `b + 1` is at most the Hoffman bound. -/
theorem alpha (h2 : 2 ≤ μ) {r n : ℕ} (ek : k = μ + r * n) (el : l + n = μ + r) (hr : 1 ≤ r)
    (hn : 1 ≤ n) : μ + 1 ≤ n ∧ (k + n) * (b + 1) ≤ n * v := by
  classical
  have hb := k_le m hs h2
  obtain ⟨hv, hk⟩ := sizes m hs h2
  have p := param hs (by omega)
  let S : Finset V := insert m.h (univ.image m.s)
  have nh : m.h ∉ univ.image m.s := fun h => by
    obtain ⟨i, _, e⟩ := mem_image.1 h
    obtain ⟨t, ht, e'⟩ := m.s_on i
    exact m.off _ m.hH t ht (e'.trans e)
  have cS : #S = b + 1 := by
    rw [card_insert_of_notMem nh, card_image_of_injective _ m.s_inj, card_univ, Fintype.card_fin]
  have B := indep_bound hs S (by omega) (by
    intro x hx y hy a
    rcases mem_insert.1 hx with rfl | hx <;> rcases mem_insert.1 hy with rfl | hy
    · exact G.loopless.irrefl _ a
    · obtain ⟨i, _, rfl⟩ := mem_image.1 hy; exact m.sH i _ m.hH a.symm
    · obtain ⟨i, _, rfl⟩ := mem_image.1 hx; exact m.sH i _ m.hH a
    · obtain ⟨i, _, rfl⟩ := mem_image.1 hx; obtain ⟨j, _, rfl⟩ := mem_image.1 hy
      exact m.indep _ _ a)
  rw [cS] at B
  have ekR : (k : ℝ) = μ + r * n := by exact_mod_cast ek
  have elR : (l : ℝ) = μ + r - n := by have : (l : ℝ) + n = μ + r := by exact_mod_cast el
                                       linarith
  have n0 : (0 : ℝ) < n := by exact_mod_cast hn
  have r0 : (0 : ℝ) < r := by exact_mod_cast hr
  have μ0 : (0 : ℝ) < μ := by exact_mod_cast (by omega : 0 < μ)
  have vμ : (v : ℝ) * μ = (k - r) * (k + n) := by rw [elR] at p; rw [ekR] at p ⊢; linear_combination -p
  set T : ℝ := ((b + 1 : ℕ) : ℝ) with hT
  have T0 : 0 < T := by rw [hT]; positivity
  have fac : ((k : ℝ) + n) * ((v - T) * ((k - μ) + μ * T) - k ^ 2 * T) =
      (n * v - (k + n) * T) * ((k + n) * r + μ * T) := by
    have e : (k : ℝ) - μ = r * n := by rw [ekR]; ring
    rw [e]
    linear_combination (T * k) * vμ
  have H : ((k : ℝ) + n) * T ≤ n * v := by
    by_contra h
    push Not at h
    have h1 : 0 ≤ ((k : ℝ) + n) * ((v - T) * ((k - μ) + μ * T) - k ^ 2 * T) :=
      mul_nonneg (by positivity) (by linarith)
    rw [fac] at h1
    have h2 : 0 < ((k : ℝ) + n) * r + μ * T := by positivity
    nlinarith
  refine ⟨?_, by rw [hT] at H; exact_mod_cast H⟩
  by_contra h
  have nμ : (n : ℝ) ≤ μ := by exact_mod_cast (by omega : n ≤ μ)
  have Tk : (k : ℝ) + 1 ≤ T := by rw [hT]; exact_mod_cast (by omega : k + 1 ≤ b + 1)
  have kn : (0 : ℝ) < k + n := by positivity
  have h1 : ((k : ℝ) + n) * (k + 1) * μ ≤ n * (v * μ) := by
    have := mul_le_mul_of_nonneg_right ((mul_le_mul_of_nonneg_left Tk kn.le).trans H) μ0.le
    linarith
  rw [vμ] at h1
  have h3 : ((k : ℝ) + 1) * μ ≤ n * (k - r) := by
    refine le_of_mul_le_mul_left (a := (k : ℝ) + n) ?_ kn
    linarith
  have kr : (0 : ℝ) ≤ k - r := by rw [ekR]; nlinarith [show (1 : ℝ) ≤ n by exact_mod_cast hn]
  nlinarith

end miss
end HamSRG

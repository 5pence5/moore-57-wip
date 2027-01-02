import HamiltonSRG.CommonNbrs

/-! # The case list, and the theorem -/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace HamSRG
open SimpleGraph Finset

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {v k l μ b : ℕ}

/-- A count in graphs without triangles. It replaces the Krein condition here. -/
theorem triangle_free (hs : G.IsSRGWith v k 0 μ) {h x : V} (ne : h ≠ x) (na : ¬ G.Adj h x) :
    ((μ : ℝ) * (k - 2)) ^ 2 ≤ (v - 2 * k + μ - 2) * (μ * (k - μ) + μ ^ 3 - 2 * μ ^ 2) := by
  have tri : ∀ a b c, G.Adj a b → G.Adj a c → ¬ G.Adj b c := fun a b c h1 h2 h3 => by
    have := hs.of_adj a b h1
    rw [Fintype.card_eq_zero_iff] at this
    exact this.elim ⟨c, h2, h3⟩
  let T := G.neighborFinset h ∩ G.neighborFinset x
  have cT : #T = μ := by
    have := hs.of_not_adj ne na
    rw [← Set.toFinset_card] at this
    rw [← this]; congr 1; ext y; simp [T, mem_commonNeighbors]
  have deg : ∀ y, #(G.neighborFinset y) = k := fun y => by
    rw [G.card_neighborFinset_eq_degree, hs.regular.degree_eq]
  let q := nb G (ind T)
  have q0 : ∀ y ∈ G.neighborFinset h ∪ G.neighborFinset x, q y = 0 := fun y hy => by
    simp only [q]
    rw [nb_ind, Nat.cast_eq_zero, card_eq_zero, filter_eq_empty_iff]
    intro z hz a
    simp only [T, mem_inter, mem_union, mem_neighborFinset] at hz hy
    rcases hy with hy | hy
    · exact tri _ _ _ hz.1 hy a
    · exact tri _ _ _ hz.2 hy a
  have qh : q h = μ := by
    simp only [q]; rw [nb_ind, ← cT]; congr 2
    exact filter_true_of_mem fun z hz => by
      simp only [T, mem_inter, mem_neighborFinset] at hz; exact hz.1.symm
  have qx : q x = μ := by
    simp only [q]; rw [nb_ind, ← cT]; congr 2
    exact filter_true_of_mem fun z hz => by
      simp only [T, mem_inter, mem_neighborFinset] at hz; exact hz.2.symm
  let N := G.neighborFinset h ∪ G.neighborFinset x
  have hN : h ∉ N := by simp [N, G.adj_comm x h, na]
  have xN : x ∉ insert h N := by simp [N, na, ne.symm]
  let U := (insert x (insert h N))ᶜ
  have split : ∀ g : V → ℝ, (∀ y ∈ N, g y = 0) → ∑ y, g y = g x + g h + ∑ y ∈ U, g y := by
    intro g hg
    rw [← sum_add_sum_compl (insert x (insert h N)) g, sum_insert xN, sum_insert hN,
      sum_eq_zero hg]; ring
  have s1 := sum_nb hs (ind T)
  have s2 := quad hs (ind T) (ind T)
  rw [sum_ind, cT] at s1
  have i2 : ∀ x, ind T x * ind T x = ind T x := fun x => by simp [ind]
  have e0 : ∑ y, nb G (ind T) y * ind T y = 0 := sum_eq_zero fun y _ => by
    by_cases hy : y ∈ T
    · have := q0 y (mem_union_left _ (mem_inter.1 hy).1)
      simp only [q] at this; rw [this]; ring
    · simp [ind, hy]
  rw [e0] at s2
  simp only [i2, sum_ind, cT] at s2
  have a1 := split q q0
  have a2 := split (fun y => q y * q y) (fun y hy => by rw [q0 y hy]; ring)
  rw [qh, qx] at a1 a2
  have b1 : ∑ y ∈ U, q y = μ * (k - 2) := by
    have : ∑ y, q y = k * μ := s1
    rw [this] at a1; linarith
  have b2 : ∑ y ∈ U, q y ^ 2 = μ * (k - μ) + μ ^ 3 - 2 * μ ^ 2 := by
    have : ∑ y, q y * q y = _ := s2
    rw [this] at a2
    simp only [pow_two (q _)]; linarith
  have cs := sq_sum_le_card_mul_sum_sq (s := U) (f := q)
  have cU : (#U : ℝ) = v - 2 * k + μ - 2 := by
    have c1 := card_union_add_card_inter (G.neighborFinset h) (G.neighborFinset x)
    rw [deg, deg, show #(G.neighborFinset h ∩ G.neighborFinset x) = μ from cT] at c1
    have c2 : #(insert x (insert h N)) = #N + 2 := by
      rw [card_insert_of_notMem xN, card_insert_of_notMem hN]
    have c3 := card_add_card_compl (insert x (insert h N))
    rw [c2, hs.card] at c3
    have c1' : (#N : ℝ) + μ = k + k := by exact_mod_cast c1
    have c3' : (#N : ℝ) + 2 + #U = v := by exact_mod_cast c3
    linarith
  rw [b1, b2, cU] at cs
  exact cs

/-! ### Arithmetic -/

theorem large_r {a j e : ℤ} (ha : 0 ≤ a) (hj : 0 ≤ j) (he : 0 ≤ e) (h2 : 2 ≤ j + e) :
    3 * (4 + a) * (2 + a - e) + 1 ≤ (1 + a) * (4 + a + (1 + j + e) * (4 + a + 1 + j)) := by
  have h3 : 3 * (5 + a) ≤ (1 + j + e) * (4 + a + 1 + j) :=
    mul_le_mul (by linarith) (by linarith) (by linarith) (by linarith)
  have h4 := mul_le_mul_of_nonneg_left h3 (by linarith : (0 : ℤ) ≤ 1 + a)
  have h5 := mul_nonneg (by linarith : (0 : ℤ) ≤ 4 + a) he
  rcases eq_or_lt_of_le ha with rfl | ha'
  · rcases eq_or_lt_of_le he with rfl | he'
    · nlinarith
    · nlinarith
  · have h6 : a ≤ a * a := by nlinarith
    nlinarith

/-- The parameters that `Miss.few` does not settle. -/
theorem cases {r n f : ℕ} (μ3 : 3 ≤ μ) (hr : 1 ≤ r) (hn : μ + 1 ≤ n) (ek : k = μ + r * n)
    (el : l + n = μ + r) (ht : (r + n) * f + k = n * (v - 1)) (v0 : 1 ≤ v)
    (p : (k : ℤ) * (k - l - 1) = (v - k - 1) * μ) :
    (3 * (((k : ℤ) * k + μ * (k * (k - 1))) * (v - 1) - k ^ 2 * k ^ 2) < μ * (k ^ 2 - 1) * (v - 1)) ∨
      (k = 9 ∧ l = 0 ∧ μ = 4 ∧ v = 28) ∨ (k = 21 ∧ l = 0 ∧ μ = 10 ∧ v = 64) ∨
      (k = 16 ∧ l = 0 ∧ μ = 4 ∧ v = 77) ∨ (k = 21 ∧ l = 0 ∧ μ = 3 ∧ v = 162) := by
  obtain ⟨c, hc⟩ : ∃ c : ℤ, c = n - r - 1 := ⟨_, rfl⟩
  have ekZ : (k : ℤ) = μ + r * n := by exact_mod_cast ek
  have elZ : (l : ℤ) = μ + r - n := by omega
  have μ3Z : (3 : ℤ) ≤ μ := by exact_mod_cast μ3
  have hrZ : (1 : ℤ) ≤ r := by exact_mod_cast hr
  have hnZ : (μ : ℤ) + 1 ≤ n := by exact_mod_cast hn
  have hnr : (n : ℤ) ≤ μ + r := by omega
  have w : ((v : ℤ) - 1) * μ = k * (k + c) := by rw [hc]; rw [elZ] at p; linarith
  have rn : (r : ℤ) + n - 1 ≤ r * n := by nlinarith
  have kc : 0 < (k : ℤ) + c := by rw [hc, ekZ]; linarith
  have kμ : (μ : ℤ) < k := by rw [ekZ]; nlinarith
  have four : 0 < ((k : ℤ) + c) * ((μ - 3) * k ^ 2 - 3 * μ * k * (c - 1) - μ + 3 * μ * c ^ 2)
      - 3 * μ * c ^ 3 → (3 * (((k : ℤ) * k + μ * (k * (k - 1))) * (v - 1) - k ^ 2 * k ^ 2) <
        μ * (k ^ 2 - 1) * (v - 1)) := by
    intro h
    have e : (μ : ℤ) * (μ * (k ^ 2 - 1) * (v - 1) -
        3 * (((k : ℤ) * k + μ * (k * (k - 1))) * (v - 1) - k ^ 2 * k ^ 2)) =
        k * (((k : ℤ) + c) * ((μ - 3) * k ^ 2 - 3 * μ * k * (c - 1) - μ + 3 * μ * c ^ 2)
          - 3 * μ * c ^ 3) := by
      linear_combination (μ * ((k : ℤ) ^ 2 - 1) - 3 * (k * k + μ * (k * (k - 1)))) * w
    have : 0 < (μ : ℤ) * (μ * (k ^ 2 - 1) * (v - 1) -
        3 * (((k : ℤ) * k + μ * (k * (k - 1))) * (v - 1) - k ^ 2 * k ^ 2)) := by
      rw [e]; exact mul_pos (by linarith) h
    have := (mul_pos_iff_of_pos_left (show (0 : ℤ) < μ by linarith)).1 this
    linarith
  have five : 3 * (μ : ℤ) * (c - 1) + 1 ≤ (μ - 3) * k → 0 < ((k : ℤ) + c) * ((μ - 3) * k ^ 2 -
      3 * μ * k * (c - 1) - μ + 3 * μ * c ^ 2) - 3 * μ * c ^ 3 := by
    intro h
    have e : ((k : ℤ) + c) * ((μ - 3) * k ^ 2 - 3 * μ * k * (c - 1) - μ + 3 * μ * c ^ 2)
        - 3 * μ * c ^ 3 = (k + c) * (k * ((μ - 3) * k - (3 * μ * (c - 1) + 1))) +
          (k + c) * (k - μ) + 3 * μ * c ^ 2 * k := by ring
    rw [e]
    have h1 : 0 ≤ ((k : ℤ) + c) * (k * ((μ - 3) * k - (3 * μ * (c - 1) + 1))) :=
      mul_nonneg kc.le (mul_nonneg (by linarith) (by linarith))
    have h2 : 0 < ((k : ℤ) + c) * (k - μ) := mul_pos kc (by linarith)
    have h3 : 0 ≤ 3 * (μ : ℤ) * c ^ 2 * k := by positivity
    linarith
  have htZ : ((r : ℤ) + n) * f + k = n * (v - 1) := by
    have := ht; zify [v0] at this; exact this
  rcases Nat.lt_or_ge μ 4 with μ4 | μ4
  · -- `μ = 3`
    obtain rfl : μ = 3 := by omega
    rcases Nat.lt_or_ge l 2 with l2 | l2
    · interval_cases l
      · right; right; right; right
        have nr : n = r + 3 := by omega
        subst nr
        have d : (2 * (r : ℤ) + 3) ∣ 27 := by
          push_cast at htZ p ekZ
          refine ⟨96 * f - (375 * (r:ℤ)^0 + 582 * (r:ℤ)^1 + 380 * (r:ℤ)^2 + 120 * (r:ℤ)^3 + 16 * (r:ℤ)^4), ?_⟩
          rw [ekZ] at htZ p
          linear_combination (-96 : ℤ) * htZ + 32 * ((r : ℤ) + 3) * p
        have d' : 2 * r + 3 ∣ 27 := by exact_mod_cast d
        have r12 : r ≤ 12 := by have := Nat.le_of_dvd (by norm_num) d'; omega
        push_cast at p
        interval_cases r <;> norm_num at d' <;> norm_num at ek <;> subst ek <;> omega
      · left; apply four
        have c1 : c = 1 := by omega
        rw [c1]; push_cast; nlinarith
    · left; apply four; apply five; push_cast
      have : c - 1 ≤ -1 := by omega
      linarith
  rcases Nat.lt_or_ge r 3 with r3 | r3
  · interval_cases r
    · -- `r = 1`
      right
      have nμ : n = μ + 1 := by omega
      subst nμ
      have l0 : l = 0 := by omega
      subst l0
      have k1 : k = 2 * μ + 1 := by rw [ek]; ring
      have v1 : v = 6 * μ + 4 := by
        have : ((v : ℤ) - (6 * μ + 4)) * μ = 0 := by
          rw [k1] at p; push_cast at p; linear_combination -p
        rcases mul_eq_zero.1 this with h | h
        · omega
        · omega
      have d : ((μ : ℤ) + 2) ∣ 12 := by
        refine ⟨f - 6 * μ + 5, ?_⟩
        rw [k1, v1] at htZ; push_cast at htZ; linear_combination -htZ
      have d' : μ + 2 ∣ 12 := by exact_mod_cast d
      have r12 : μ ≤ 10 := by have := Nat.le_of_dvd (by norm_num) d'; omega
      interval_cases μ <;> norm_num at d' <;> omega
    · obtain nμ | nμ : n = μ + 1 ∨ n = μ + 2 := by omega
      · left; apply four; apply five
        rw [hc, ekZ, nμ]; push_cast; nlinarith
      · subst nμ
        rcases Nat.lt_or_ge μ 13 with h | h
        · have l0 : l = 0 := by omega
          subst l0
          have k1 : k = 3 * μ + 4 := by rw [ek]; ring
          have h' : μ = 6 ∨ μ ≠ 6 := by omega
          rcases h' with rfl | h'
          · left
            have : v = 100 := by subst k1; push_cast at p; omega
            subst this; subst k1; norm_num
          · right; right; right; left
            interval_cases μ <;> norm_num at k1 <;> subst k1 <;> push_cast at p htZ <;> omega
        · left; apply four; apply five
          have : (13 : ℤ) ≤ μ := by exact_mod_cast h
          rw [hc, ekZ]; push_cast; nlinarith
  · left; apply four; apply five
    obtain ⟨j, rfl⟩ : ∃ j, n = μ + 1 + j := ⟨n - μ - 1, by omega⟩
    obtain ⟨e, rfl⟩ : ∃ e, r = 1 + j + e := ⟨r - 1 - j, by omega⟩
    obtain ⟨a, rfl⟩ : ∃ a, μ = 4 + a := ⟨μ - 4, by omega⟩
    rw [hc, ekZ]; push_cast
    have := large_r (a := a) (j := j) (e := e) (by positivity) (by positivity) (by positivity)
      (by exact_mod_cast (by omega : 2 ≤ j + e))
    linarith

/-! ### The theorem -/

theorem f21_le : ∀ d < 21, 0 < d → f21 d ≤ -11389 := by decide
theorem f21_sym : ∀ d < 21, 0 < d → f21 (21 - d) = f21 d := by decide
theorem f22_le : ∀ d < 22, 0 < d → f22 d ≤ -9600 := by decide
theorem f22_sym : ∀ d < 22, 0 < d → f22 (22 - d) = f22 d := by decide

theorem sum21 : (∑ i : Fin 21, ∑ j : Fin 21, if i = j then 0 else f21 (dst i j)) =
    -7723506 := by decide +kernel
theorem sum22 : (∑ i : Fin 22, ∑ j : Fin 22, if i = j then 0 else f22 (dst i j)) =
    -6559740 := by decide +kernel

/-- In a strongly regular graph with `μ ≥ 3` a longest cycle misses nothing. -/
theorem Miss.false (m : Miss G b) (hs : G.IsSRGWith v k l μ) (μ3 : 3 ≤ μ) : False := by
  have h2 : 2 ≤ μ := by omega
  obtain ⟨hv, hk⟩ := sizes m hs h2
  have kb := k_le m hs h2
  obtain ⟨r, n, f, hr, hn, ek, el, ht⟩ := eigen hs hv hk
  obtain ⟨hμn, hof⟩ := alpha m hs h2 ek el hr hn
  have pR := param hs (by omega)
  have p : (k : ℤ) * (k - l - 1) = (v - k - 1) * μ := by exact_mod_cast pR
  rcases cases μ3 hr hμn ek el ht (by omega) p with h | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ |
    ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩
  · -- inequality `Miss.few`
    have M := m.main hs (by omega)
    have h : (3 * (((k : ℝ) * k + μ * (k * (k - 1))) * (v - 1) - k ^ 2 * k ^ 2)) <
        μ * (k ^ 2 - 1) * (v - 1) := by exact_mod_cast h
    have w0 : (0 : ℝ) < v - 1 := by
      have : (2 : ℝ) ≤ v := by exact_mod_cast (by omega : 2 ≤ v)
      linarith
    have k0 : (0 : ℝ) < k := by exact_mod_cast (by omega : 0 < k)
    have bk : (k : ℝ) ≤ b := by exact_mod_cast kb
    have μk : (μ : ℝ) ≤ k := by exact_mod_cast hk.le
    have μ0 : (0 : ℝ) < μ := by exact_mod_cast (by omega : 0 < μ)
    -- both are `b * X - 3 (k-μ) b - μ`, up to sign, with `X = 3k² - 2μ(v-1)`
    set X : ℝ := 3 * k ^ 2 - 2 * μ * (v - 1) with hX
    have a1 : (3 * (k - μ) * k + μ) * (v - 1) < k ^ 2 * X := by rw [hX]; linarith
    have a2 : (b : ℝ) ^ 2 * X ≤ (3 * (k - μ) * b + μ) * (v - 1) := by rw [hX]; linarith
    have X0 : 0 < X := by
      have : 0 < (k : ℝ) ^ 2 * X := lt_of_le_of_lt (by
        have : 0 ≤ (k : ℝ) - μ := by linarith
        positivity) a1
      exact (mul_pos_iff_of_pos_left (by positivity)).1 this
    have b0 : (0 : ℝ) < b := by linarith
    -- multiply `a1` by `b²` and `a2` by `k²`
    have c1 := mul_lt_mul_of_pos_left a1 (by positivity : (0 : ℝ) < b ^ 2)
    have c2 := mul_le_mul_of_nonneg_left a2 (by positivity : (0 : ℝ) ≤ k ^ 2)
    have c3 : (k : ℝ) ^ 2 * ((3 * (k - μ) * b + μ) * (v - 1)) ≤
        b ^ 2 * ((3 * (k - μ) * k + μ) * (v - 1)) := by
      have d1 : (k : ℝ) ^ 2 * (3 * (k - μ) * b + μ) ≤ b ^ 2 * (3 * (k - μ) * k + μ) := by
        have d2 : (k : ℝ) ^ 2 ≤ b ^ 2 := by nlinarith
        have d3 : (k : ℝ) ^ 2 * b ≤ b ^ 2 * k := by nlinarith [mul_pos k0 b0]
        have d4 := mul_le_mul_of_nonneg_left d3 (by linarith : (0 : ℝ) ≤ 3 * (k - μ))
        have d5 := mul_le_mul_of_nonneg_right d2 μ0.le
        linarith
      have := mul_le_mul_of_nonneg_right d1 w0.le
      linarith
    linarith
  · have i01 : (⟨0, by omega⟩ : Fin b) ≠ ⟨1, by omega⟩ := by simp
    have := triangle_free hs (m.s_inj.ne i01) (m.indep _ _)
    norm_num at this
  · have i01 : (⟨0, by omega⟩ : Fin b) ≠ ⟨1, by omega⟩ := by simp
    have := triangle_free hs (m.s_inj.ne i01) (m.indep _ _)
    norm_num at this
  · have n6 : n = 6 := by
      have : n = r + 4 := by omega
      subst this
      have : r ≤ 2 := by nlinarith
      interval_cases r <;> omega
    subst n6
    have b20 : b ≤ 20 := by omega
    have c : ∀ b', b' = b → False := by
      intro b' hb'
      interval_cases b <;>
        (have := m.cutZ hs 18 3 4 18 36 (by norm_num) (by norm_num) (by decide) (by decide)
         norm_num at this)
    exact c b rfl
  · have n6 : n = 6 := by
      have : n = r + 3 := by omega
      subst this
      have : r ≤ 3 := by nlinarith
      interval_cases r <;> omega
    subst n6
    have b35 : b ≤ 35 := by omega
    rcases Nat.lt_or_ge b 23 with h | h
    · interval_cases b
      · have := m.gap hs (by norm_num) (by norm_num) ok21 f21_le (by norm_num) (by norm_num)
          f21_sym (by norm_num)
        rw [sum21] at this; norm_num at this
      · have := m.gap hs (by norm_num) (by norm_num) ok22 f22_le (by norm_num) (by norm_num)
          f22_sym (by norm_num)
        rw [sum22] at this; norm_num at this
    · rcases Nat.lt_or_ge b 35 with h' | h'
      · interval_cases b <;>
          (have := m.cutZ hs 26 5 7 24 48 (by norm_num) (by norm_num) (by decide) (by decide)
           norm_num at this)
      · obtain rfl : b = 35 := by omega
        have := m.cutZ hs 18 3 4 18 36 (by norm_num) (by norm_num) (by decide) (by decide)
        norm_num at this

/-- A graph with at least three vertices, in which vertices that are not adjacent have two common
neighbours, has a longest cycle. -/
theorem exists_cycle (hs : G.IsSRGWith v k l μ) (h2 : 2 ≤ μ) (hv : 3 ≤ v) : ∃ c L, Long G c L := by
  classical
  by_cases h : ∃ x z, x ≠ z ∧ ¬ G.Adj x z
  · obtain ⟨x, z, ne, na⟩ := h
    have := hs.of_not_adj ne na
    obtain ⟨⟨p, hp⟩, ⟨q, hq⟩, pq⟩ := Fintype.one_lt_card_iff.1 (by omega :
      1 < Fintype.card (G.commonNeighbors x z))
    rw [mem_commonNeighbors] at hp hq
    have pq : p ≠ q := fun e => pq (Subtype.ext e)
    refine exists_long (l := [x, p, z, q]) (a := x) (b := q) ?_ (by simp) ⟨?_, rfl, rfl⟩ hq.1.symm
    · simp [hp.1.ne, hq.1.ne, hp.2.ne.symm, hq.2.ne, ne, pq]
    · simp [hp.1, hp.2.symm, hq.2]
  · push Not at h
    obtain ⟨x, y, z, xy, xz, yz⟩ := Fintype.two_lt_card_iff.1 (by rw [hs.card]; omega :
      2 < Fintype.card V)
    refine exists_long (l := [x, y, z]) (a := x) (b := z) ?_ (by simp) ⟨?_, rfl, rfl⟩ (h _ _ xz).symm
    · simp [xy, xz, yz]
    · simp [h _ _ xy, h _ _ yz]

/-- **Theorem.** A strongly regular graph with `μ ≥ 3` and at least three vertices has a
Hamilton cycle. -/
theorem isHamiltonian_of_three_le (hs : G.IsSRGWith v k l μ) (μ3 : 3 ≤ μ) (hv : 3 ≤ v) :
    G.IsHamiltonian := by
  obtain ⟨c, L, h⟩ := exists_cycle hs (by omega) hv
  refine h.isHamiltonian fun x => ?_
  by_contra hx
  push Not at hx
  obtain ⟨b, ⟨m⟩⟩ := h.exists_miss hx
  exact m.false hs μ3

end HamSRG

#print axioms HamSRG.isHamiltonian_of_three_le

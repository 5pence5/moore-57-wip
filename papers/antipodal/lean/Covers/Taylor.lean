import Covers.Two

/-!
# The cutting theorem for covers with fibres of two vertices
-/

open Finset

set_option linter.unusedSectionVars false

namespace Covers

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {rel : V → V → Prop} [DecidableRel rel] {k a μ : ℕ} {σ : V → V}

/-- Common neighbours of `u` and `w`, sorted by a common neighbour `c`. -/
lemma Anti.count (s : Anti G rel σ) {u c w : V} (e1 : G.Adj c u) (e2 : G.Adj c w) :
    (nb G u ∩ nb G w).card = (nb G c ∩ (nb G u ∩ nb G w)).card + 1 +
      (nb G c \ ({u, w} ∪ (nb G u ∪ nb G w))).card := by
  have hcσ : ∀ {z}, G.Adj c z → ¬ G.Adj z (σ c) := by
    intro z hz
    have h1 : c ≠ σ z := fun q => s.na z (q ▸ hz.symm)
    rw [s.flip z c hz.ne h1, not_not]; exact hz.symm
  have e : nb G u ∩ nb G w = (nb G c ∩ (nb G u ∩ nb G w)) ∪ ({c} ∪
      (nb G c \ ({u, w} ∪ (nb G u ∪ nb G w))).image σ) := by
    ext z
    simp only [mem_inter, mem_nb, mem_union, mem_singleton, mem_image, mem_sdiff, mem_insert, not_or]
    constructor
    · rintro ⟨h1, h2⟩
      by_cases h3 : z = c
      · exact Or.inr (Or.inl h3)
      by_cases h4 : G.Adj c z
      · exact Or.inl ⟨h4, h1, h2⟩
      have h5 : z ≠ σ c := by rintro rfl; exact hcσ e1 h1
      refine Or.inr (Or.inr ⟨σ z, ⟨(s.flip c z h3 h5).mpr h4, ⟨?_, ?_⟩, ?_, ?_⟩, s.invol z⟩)
      · rintro rfl; exact s.na z h1.symm
      · rintro rfl; exact s.na z h2.symm
      · rw [s.flip u z h1.ne' (fun q => s.na u (q ▸ h1)), not_not]; exact h1
      · rw [s.flip w z h2.ne' (fun q => s.na w (q ▸ h2)), not_not]; exact h2
    · rintro (h | rfl | ⟨y, ⟨h1, ⟨h2, h3⟩, h4, h5⟩, rfl⟩)
      · exact h.2
      · exact ⟨e1.symm, e2.symm⟩
      · refine ⟨(s.flip u y h2 ?_).mpr h4, (s.flip w y h3 ?_).mpr h5⟩
        · rintro rfl
          exact (s.flip c u e1.ne' (fun q => s.na c (q ▸ e1))).mp h1 e1
        · rintro rfl
          exact (s.flip c w e2.ne' (fun q => s.na c (q ▸ e2))).mp h1 e2
  have d2 : Disjoint ({c} : Finset V) ((nb G c \ ({u, w} ∪ (nb G u ∪ nb G w))).image σ) := by
    rw [disjoint_singleton_left]
    simp only [mem_image, mem_sdiff, mem_nb, not_exists, not_and]
    rintro y ⟨h1, -⟩ rfl; exact s.na y h1.symm
  have d1 : Disjoint (nb G c ∩ (nb G u ∩ nb G w)) ({c} ∪
      (nb G c \ ({u, w} ∪ (nb G u ∪ nb G w))).image σ) := by
    rw [disjoint_left]
    intro z hz hz'
    simp only [mem_inter, mem_nb] at hz
    simp only [mem_union, mem_singleton, mem_image, mem_sdiff, mem_nb] at hz'
    rcases hz' with rfl | ⟨y, ⟨h1, -⟩, rfl⟩
    · exact G.loopless.irrefl _ hz.1
    · exact (s.flip c y h1.ne' (fun q => s.na c (q ▸ h1))).mp hz.1 h1
  have c1 := congrArg card e
  rw [card_union_of_disjoint d1, card_union_of_disjoint d2, card_singleton,
    card_image_of_injective _ s.inj] at c1
  omega

variable (h : Cover G rel k a μ) (s : Anti G rel σ) (hkμ : k = 1 + a + μ)
include h s hkμ

/-- The ends of an induced path have `a / 2` common neighbours next to the middle. -/
lemma path_count {u c w : V} (e1 : G.Adj c u) (e2 : G.Adj c w) (hne : u ≠ w) (hn : ¬ G.Adj u w) :
    2 * (nb G c ∩ (nb G u ∩ nb G w)).card = a := by
  have h1 := s.count e1 e2
  have nr : ¬ rel u w := fun q => hne (h.uniq e1 e2 q)
  rw [h.two u w nr hn] at h1
  have e : nb G c \ ({u, w} ∪ (nb G u ∪ nb G w)) =
      nb G c \ ({u, w} ∪ ((nb G c ∩ nb G u) ∪ (nb G c ∩ nb G w))) := by
    ext z; simp only [mem_sdiff, mem_union, mem_inter, mem_nb]; tauto
  have hsub : {u, w} ∪ ((nb G c ∩ nb G u) ∪ (nb G c ∩ nb G w)) ⊆ nb G c := by
    intro z hz
    simp only [mem_union, mem_insert, mem_singleton, mem_inter, mem_nb] at hz ⊢
    rcases hz with (rfl | rfl) | hz | hz
    exacts [e1, e2, hz.1, hz.1]
  have hd : Disjoint ({u, w} : Finset V) ((nb G c ∩ nb G u) ∪ (nb G c ∩ nb G w)) := by
    rw [disjoint_left]; intro z hz hz'
    simp only [mem_insert, mem_singleton, mem_union, mem_inter, mem_nb] at hz hz'
    rcases hz with rfl | rfl
    · rcases hz' with q | q
      · exact G.loopless.irrefl _ q.2
      · exact hn q.2.symm
    · rcases hz' with q | q
      · exact hn q.2
      · exact G.loopless.irrefl _ q.2
  rw [e, card_sdiff_of_subset hsub, card_union_of_disjoint hd, card_pair hne, h.reg] at h1
  have h2 := card_le_card hsub
  rw [card_union_of_disjoint hd, card_pair hne, h.reg] at h2
  have h3 := card_union_add_card_inter (nb G c ∩ nb G u) (nb G c ∩ nb G w)
  rw [h.adj c u e1, h.adj c w e2, ← inter_inter_distrib_left] at h3
  omega

/-- The corners of a triangle have `(3 a - k - 1) / 2` common neighbours. -/
lemma triangle_count {u c w : V} (e1 : G.Adj c u) (e2 : G.Adj c w) (e3 : G.Adj u w) :
    2 * (nb G c ∩ (nb G u ∩ nb G w)).card + 1 + k = 3 * a := by
  have h1 := s.count e1 e2
  rw [h.adj u w e3] at h1
  have e : nb G c \ ({u, w} ∪ (nb G u ∪ nb G w)) = nb G c \ ((nb G c ∩ nb G u) ∪ (nb G c ∩ nb G w)) := by
    ext z; simp only [mem_sdiff, mem_union, mem_inter, mem_nb, mem_insert, mem_singleton]
    constructor
    · tauto
    · rintro ⟨q1, q2⟩
      refine ⟨q1, ?_⟩
      rintro ((rfl | rfl) | q)
      · exact q2 (Or.inr ⟨q1, e3.symm⟩)
      · exact q2 (Or.inl ⟨q1, e3⟩)
      · tauto
  have hsub : (nb G c ∩ nb G u) ∪ (nb G c ∩ nb G w) ⊆ nb G c :=
    union_subset inter_subset_left inter_subset_left
  rw [e, card_sdiff_of_subset hsub, h.reg] at h1
  have h2 := card_le_card hsub
  rw [h.reg] at h2
  have h3 := card_union_add_card_inter (nb G c ∩ nb G u) (nb G c ∩ nb G w)
  rw [h.adj c u e1, h.adj c w e2, ← inter_inter_distrib_left] at h3
  omega

omit h hkμ in
/-- Cliques have at most `θ + 1` vertices. -/
lemma clique_card {θ : ℝ} (hθ : SecondLE G θ) {K : Finset V} (hK : ∀ x ∈ K, ∀ y ∈ K, x ≠ y → G.Adj x y)
    (hne : K.Nonempty) : (K.card : ℝ) ≤ θ + 1 := by
  have h1 := s.two_sets (X := K) (M := ∅) (disjoint_empty_right _) hK (by simp) 1 0
  have h2 := s.upper hθ (fun x => (if x ∈ K then (1 : ℝ) else 0) + (if x ∈ (∅ : Finset V) then 0 else 0)) (by
    intro x
    by_cases q1 : x ∈ K <;> by_cases q2 : σ x ∈ K <;> simp [q1, q2]
    exact s.na x (hK x q1 _ q2 (s.ne x).symm))
  rw [h1.1, h1.2] at h2
  have h3 : (0 : ℝ) < K.card := by exact_mod_cast hne.card_pos
  simp at h2
  nlinarith

omit h s hkμ in
lemma supp (s : Anti G rel σ) {X M : Finset V} (hX : ∀ x ∈ X, ∀ y ∈ X, x ≠ y → G.Adj x y)
    (hXM : ∀ x ∈ X, ∀ y ∈ M, G.Adj x y) (hne : X.Nonempty) (α β : ℝ) (x : V) :
    ((if x ∈ X then α else 0) + (if x ∈ M then β else 0)) *
      ((if σ x ∈ X then α else 0) + (if σ x ∈ M then β else 0)) = 0 := by
  have h1 : ∀ z, z ∈ X ∪ M → σ z ∉ X ∪ M := by
    intro z hz hz'
    rw [mem_union] at hz hz'
    rcases hz with hz | hz <;> rcases hz' with hz' | hz'
    · exact s.na z (hX z hz _ hz' (s.ne z).symm)
    · exact s.na z (hXM z hz _ hz')
    · exact s.na z (hXM _ hz' z hz).symm
    · obtain ⟨c, hc⟩ := hne
      have e1 := hXM c hc z hz
      exact (s.flip c z e1.ne' (fun q => s.na c (q ▸ e1))).mp (hXM c hc _ hz') e1
  by_cases q : x ∈ X ∪ M
  · have := h1 x q
    simp only [mem_union, not_or] at this; simp [this]
  · simp only [mem_union, not_or] at q; simp [q]

omit h hkμ in
/-- First inequality for a clique `X` completely joined to `M`. -/
lemma ineq_upper {θ : ℝ} (hS : SecondLE G θ) {X M : Finset V} (hd : Disjoint X M)
    (hX : ∀ x ∈ X, ∀ y ∈ X, x ≠ y → G.Adj x y) (hXM : ∀ x ∈ X, ∀ y ∈ M, G.Adj x y)
    (hne : X.Nonempty) (hθ : 0 < θ) (hm : 0 < M.card) :
    (X.card : ℝ) * M.card ≤ (θ + M.card - 1) * (θ + 1 - X.card) := by
  have hc : (0 : ℝ) < X.card := by exact_mod_cast hne.card_pos
  have hm' : (1 : ℝ) ≤ M.card := by exact_mod_cast hm
  set p : ℝ := θ + M.card - 1 with hp
  have hp0 : 0 < p := by linarith
  have h1 := s.two_sets hd hX hXM p X.card
  have h2 := s.upper hS _ (supp s hX hXM hne p X.card)
  rw [h1.1, h1.2] at h2
  have h3 : -((M.card : ℝ) * (M.card - 1)) ≤ ∑ x ∈ M, ∑ y ∈ M, Anti.sg G σ x y := by
    have : ∀ x ∈ M, -((M.card : ℝ) - 1) ≤ ∑ y ∈ M, Anti.sg G σ x y := by
      intro x hx
      rw [← add_sum_erase M _ hx, s.sg_self, zero_add]
      have := card_nsmul_le_sum (M.erase x) (fun y => Anti.sg G σ x y) (-1) (fun y _ => s.sg_ge x y)
      rw [card_erase_of_mem hx, nsmul_eq_mul, Nat.cast_sub (by omega)] at this
      push_cast at this; linarith
    have := sum_le_sum this
    rw [sum_const, nsmul_eq_mul] at this; linarith
  have h4 := mul_le_mul_of_nonneg_left h3 (sq_nonneg (X.card : ℝ))
  have h5 : 0 ≤ (X.card : ℝ) * p * (p * (θ + 1 - X.card) - X.card * M.card) := by
    have : (M.card : ℝ) = p + 1 - θ := by rw [hp]; ring
    rw [this] at h2 h4 ⊢
    nlinarith
  have := nonneg_of_mul_nonneg_right h5 (by positivity)
  linarith

omit hkμ in
/-- Second inequality, from both ends of the spectrum. -/
lemma ineq_both {θ τ : ℝ} (hS : SecondLE G θ) (hθ : 0 < θ) (hτ : 0 < τ) (h1 : θ * τ = k)
    (h2 : θ - τ = a - μ) {X M : Finset V} (hd : Disjoint X M)
    (hX : ∀ x ∈ X, ∀ y ∈ X, x ≠ y → G.Adj x y) (hXM : ∀ x ∈ X, ∀ y ∈ M, G.Adj x y)
    (hne : X.Nonempty) : 4 * (X.card : ℝ) * M.card ≤ (θ + τ) * (X.card + M.card) := by
  have a1 := s.two_sets hd hX hXM 1 1
  have a2 := s.upper hS _ (supp s hX hXM hne 1 1)
  have b1 := s.two_sets hd hX hXM 1 (-1)
  have b2 := s.lower h hθ hτ h1 h2 _ (supp s hX hXM hne 1 (-1))
  rw [a1.1, a1.2] at a2
  rw [b1.1, b1.2] at b2
  nlinarith

/-- A clique `X` with at least three vertices and a set `Y`, each of whose vertices is equal or
adjacent to each vertex of `X`. -/
lemma clique_case (hr : ∀ x, (fib rel x).card = 2) {X Y : Finset V} (hX : ∀ x ∈ X, ∀ y ∈ X, x ≠ y → G.Adj x y) (h3 : 3 ≤ X.card)
    (hXY : ∀ x ∈ X, ∀ y ∈ Y, x = y ∨ G.Adj x y) : X.card + Y.card ≤ a + 4 := by
  obtain ⟨c, hc, u, hu, w, hw, n1, n2, n3⟩ := two_lt_card.mp (by omega : 2 < X.card)
  have e1 := hX c hc u hu n1
  have e2 := hX c hc w hw n2
  have e3 := hX u hu w hw n3
  have tri := triangle_count h s hkμ e1 e2 e3
  have hk : 0 < k := by omega
  have hμ := h.pos
  have ha0 : 0 < a := by omega
  obtain ⟨θ, τ, hθ, hτ, k1, k2, hS, hint⟩ := h.eigenvalues c hk (by rw [hr])
  rw [hr] at hint
  have hkR : (k : ℝ) = 1 + a + μ := by exact_mod_cast hkμ
  have hμR : (0 : ℝ) < μ := by exact_mod_cast hμ
  -- whole-number form of the eigenvalue equations
  have ints : a = μ ∨ ∃ H T : ℕ, θ = H ∧ τ = T ∧ H + T ∣ T * (k + 1) ∧ k = H * T ∧ a + T = μ + H ∧ 2 ≤ T ∧ 0 < H := by
    rcases hint with q | ⟨H, T, rfl, rfl, hd⟩
    · exact Or.inl q
    · right
      have q1 : k = H * T := by exact_mod_cast k1.symm
      have q2 : a + T = μ + H := by
        have : (a : ℝ) + T = μ + H := by linarith
        exact_mod_cast this
      have hH0 : 0 < H := by exact_mod_cast hθ
      have hT0 : 0 < T := by exact_mod_cast hτ
      refine ⟨H, T, rfl, rfl, by simpa using hd, q1, q2, ?_, hH0⟩
      by_contra q
      obtain rfl : T = 1 := by omega
      omega
  by_cases hY : ∀ x ∈ Y, ∀ y ∈ Y, x ≠ y → G.Adj x y
  · -- the union is a clique
    have hU : ∀ x ∈ X ∪ Y, ∀ y ∈ X ∪ Y, x ≠ y → G.Adj x y := by
      intro x hx y hy hxy
      rw [mem_union] at hx hy
      rcases hx with hx | hx <;> rcases hy with hy | hy
      · exact hX x hx y hy hxy
      · exact (hXY x hx y hy).resolve_left hxy
      · exact ((hXY y hy x hx).resolve_left hxy.symm).symm
      · exact hY x hx y hy hxy
    have hcl := clique_card s hS hU ⟨c, mem_union_left _ hc⟩
    have i1 := card_le_card (subset_union_left (s₁ := X) (s₂ := Y))
    have i2 := card_le_card (subset_union_right (s₁ := X) (s₂ := Y))
    suffices 2 * (X ∪ Y).card ≤ a + 4 by omega
    rcases ints with q | ⟨H, T, rfl, rfl, hd, q1, q2, q3, q4⟩
    · have e : θ = τ := by rw [q] at k2; linarith
      subst e
      by_cases hk9 : 9 ≤ k
      · have hk9' : (9 : ℝ) ≤ k := by exact_mod_cast hk9
        have : 3 ≤ θ := by nlinarith
        have hkk : (k : ℝ) = 2 * a + 1 := by rw [hkR, ← q]; ring
        have : 2 * ((X ∪ Y).card : ℝ) ≤ a + 4 := by nlinarith
        exact_mod_cast this
      · have : a = 2 := by omega
        have hk5 : k = 5 := by omega
        have : θ < 3 := by rw [hk5] at k1; push_cast at k1; nlinarith
        have : ((X ∪ Y).card : ℝ) < 4 := by linarith
        have : (X ∪ Y).card < 4 := by exact_mod_cast this
        omega
    · have hcl' : (X ∪ Y).card ≤ H + 1 := by exact_mod_cast hcl
      rcases Nat.lt_or_ge T 3 with h5 | h5
      · obtain rfl : T = 2 := by omega
        have hd2 : H + 2 ∣ 6 := by
          have j1 : H + 2 ∣ 4 * (H + 2) := Dvd.intro_left _ rfl
          have j2 : 2 * (k + 1) + 6 = 4 * (H + 2) := by rw [q1]; ring
          exact (Nat.dvd_add_right hd).mp (j2 ▸ j1)
        have hb : H ≤ 4 := by have := Nat.le_of_dvd (by omega) hd2; omega
        interval_cases H <;> omega
      · obtain ⟨H', rfl⟩ : ∃ H', H = H' + 1 := ⟨H - 1, by omega⟩
        obtain ⟨T', rfl⟩ : ∃ T', T = T' + 3 := ⟨T - 3, by omega⟩
        have : 0 ≤ H' * T' := Nat.zero_le _
        have j : k = H' * T' + 3 * H' + T' + 3 := by rw [q1]; ring
        omega
  · push Not at hY
    obtain ⟨y₁, hy1, y₂, hy2, hne, hna⟩ := hY
    -- an induced path, so `a` is even
    obtain ⟨x, hx, hx1, hx2⟩ : ∃ x ∈ X, x ≠ y₁ ∧ x ≠ y₂ := by
      have : ¬ X ⊆ {y₁, y₂} := fun q => by have := card_le_card q; rw [card_pair hne] at this; omega
      obtain ⟨x, h1, h2⟩ := not_subset.mp this
      simp only [mem_insert, mem_singleton, not_or] at h2
      exact ⟨x, h1, h2⟩
    have pc := path_count h s hkμ ((hXY x hx y₁ hy1).resolve_left hx1) ((hXY x hx y₂ hy2).resolve_left hx2) hne hna
    -- a vertex of `Y` outside `X`
    obtain ⟨y, hyY, hyX⟩ : ∃ y ∈ Y, y ∉ X := by
      by_cases q : y₁ ∈ X
      · exact ⟨y₂, hy2, fun q' => hna (hX _ q _ q' hne)⟩
      · exact ⟨y₁, hy1, q⟩
    have hU : ∀ x ∈ insert y X, ∀ z ∈ insert y X, x ≠ z → G.Adj x z := by
      intro x hx z hz hxz
      rw [mem_insert] at hx hz
      rcases hx with rfl | hx <;> rcases hz with rfl | hz
      · exact absurd rfl hxz
      · exact ((hXY z hz _ hyY).resolve_left hxz.symm).symm
      · exact (hXY x hx _ hyY).resolve_left hxz
      · exact hX x hx z hz hxz
    have hcl := clique_card s hS hU ⟨y, mem_insert_self _ _⟩
    rw [card_insert_of_notMem hyX] at hcl
    push_cast at hcl
    have hcθ : (X.card : ℝ) ≤ θ := by linarith
    have hYc : Y.card ≤ (nb G c ∩ (nb G u ∩ nb G w)).card + 3 := by
      have : Y ⊆ {c, u, w} ∪ (nb G c ∩ (nb G u ∩ nb G w)) := by
        intro z hz
        simp only [mem_union, mem_insert, mem_singleton, mem_inter, mem_nb]
        rcases hXY c hc z hz with r1 | r1
        · exact Or.inl (Or.inl r1.symm)
        rcases hXY u hu z hz with r2 | r2
        · exact Or.inl (Or.inr (Or.inl r2.symm))
        rcases hXY w hw z hz with r3 | r3
        · exact Or.inl (Or.inr (Or.inr r3.symm))
        exact Or.inr ⟨r1, r2, r3⟩
      refine (card_le_card this).trans ((card_union_le _ _).trans ?_)
      rw [card_eq_three.mpr ⟨c, u, w, n1, n2, n3, rfl⟩]; omega
    by_contra hbad
    by_cases easy : 2 * X.card ≤ μ + 4
    · omega
    apply easy
    rcases ints with q | ⟨H, T, rfl, rfl, hd, q1, q2, q3, q4⟩
    · have e : θ = τ := by rw [q] at k2; linarith
      subst e
      have hkk : (k : ℝ) = 2 * μ + 1 := by rw [hkR, q]; ring
      have : 2 * (X.card : ℝ) ≤ μ + 4 := by nlinarith [sq_nonneg (θ - 2)]
      exact_mod_cast this
    have hcH : X.card ≤ H := by exact_mod_cast hcθ
    have hodd : (H * T) % 2 = 1 := by rw [← q1]; omega
    have hT2 : T % 2 = 1 := by
      rcases Nat.mod_two_eq_zero_or_one T with q | q
      · rw [Nat.mul_mod, q] at hodd; simp at hodd
      · exact q
    have hH2 : H % 2 = 1 := by
      rcases Nat.mod_two_eq_zero_or_one H with q | q
      · rw [Nat.mul_mod, q] at hodd; simp at hodd
      · exact q
    rcases Nat.lt_or_ge T 5 with h5 | h5
    swap
    · obtain ⟨T', rfl⟩ : ∃ T', T = T' + 5 := ⟨T - 5, by omega⟩
      have j : k = H * T' + 5 * H := by rw [q1]; ring
      have : 0 ≤ H * T' := Nat.zero_le _
      omega
    obtain rfl : T = 3 := by omega
    have hd2 : H + 3 ∣ 24 := by
      have j1 : H + 3 ∣ 9 * (H + 3) := Dvd.intro_left _ rfl
      have j2 : 3 * (k + 1) + 24 = 9 * (H + 3) := by rw [q1]; ring
      exact (Nat.dvd_add_right hd).mp (j2 ▸ j1)
    have hb : H ≤ 21 := by have := Nat.le_of_dvd (by omega) hd2; omega
    have hH : H = 1 ∨ H = 3 ∨ H = 5 ∨ H = 9 ∨ H = 21 := by
      clear hcθ hcl hS k1 k2 hθ hodd hd
      interval_cases H <;> omega
    -- the two sizes that are left
    set M := Y \ X with hM
    have hdM : Disjoint X M := disjoint_sdiff
    have hXM : ∀ x ∈ X, ∀ z ∈ M, G.Adj x z := by
      intro x hx z hz
      rw [hM, mem_sdiff] at hz
      exact (hXY x hx z hz.1).resolve_left (fun q => hz.2 (q ▸ hx))
    have hYM : Y.card ≤ X.card + M.card := by
      have := card_le_card (show Y ⊆ X ∪ M from fun z hz => by
        by_cases q : z ∈ X <;> simp [hM, hz, q])
      exact this.trans (card_union_le _ _)
    have i1 := ineq_upper s hS hdM hX hXM ⟨c, hc⟩ hθ
      (card_pos.mpr ⟨y, by rw [hM, mem_sdiff]; exact ⟨hyY, hyX⟩⟩)
    have i2 := ineq_both h s hS hθ hτ k1 k2 hdM hX hXM ⟨c, hc⟩
    have hMc : 0 < M.card := card_pos.mpr ⟨y, by rw [hM, mem_sdiff]; exact ⟨hyY, hyX⟩⟩
    generalize M.card = m at i1 i2 hYM hMc
    generalize X.card = n at i1 i2 hYM h3 hbad easy hcH
    generalize Y.card = l at hYM hbad hYc
    generalize (nb G c ∩ (nb G u ∩ nb G w)).card = p at tri hYc
    clear hcθ hcl hS k1 k2 hθ hodd hd hd2
    rcases hH with rfl | rfl | rfl | rfl | rfl
    · omega
    · omega
    · omega
    · have n1 : 21 ≤ 2 * n + m := by omega
      have n2 : 8 ≤ n := by omega
      have n3 : (21 : ℝ) ≤ 2 * n + m := by exact_mod_cast n1
      interval_cases n <;> norm_num at i1 n3 <;> linarith
    · have n1 : 45 ≤ 2 * n + m := by omega
      have n2 : 14 ≤ n := by omega
      have n3 : (45 : ℝ) ≤ 2 * n + m := by exact_mod_cast n1
      interval_cases n <;> norm_num at i1 i2 n3 <;> linarith

omit s in
/-- **Cuts, fibres of two vertices.** -/
theorem Cover.cut_two (hr : ∀ x, (fib rel x).card = 2) {S : Finset V} (hS : IsEdgeCut G S) :
    2 * k - 2 - a ≤ S.card := by
  obtain ⟨σ, s⟩ := h.exists_anti hr
  obtain ⟨⟨A, hA, hB, hAS, hAB⟩, hiso⟩ := hS
  -- reduction to two sets, each vertex of one equal or adjacent to each vertex of the other
  have cross : ∀ C D : Finset V, (∀ x ∈ C, ∀ y ∈ D, ¬ G.Adj x y) → Disjoint C D →
      ∀ x ∈ C, ∀ y ∈ D.image σ, x = y ∨ G.Adj x y := by
    intro C D hCD hd x hx y hy
    obtain ⟨z, hz, rfl⟩ := mem_image.mp hy
    by_cases q : x = σ z
    · exact Or.inl q
    right
    have q1 : z ≠ x := fun q' => disjoint_left.mp hd hx (q' ▸ hz)
    have q2 : z ≠ σ x := fun q' => q (by rw [q', s.invol])
    exact (s.flip x z q1 q2).mpr (hCD x hx z hz)
  have size : ∀ C : Finset V, C ⊆ Sᶜ → C.card + (Sᶜ \ C).card ≤ a + 4 → 2 * k - 2 - a ≤ S.card := by
    intro C hC hle
    obtain ⟨x₀, -⟩ := hA
    have v1 := h.card_eq x₀
    rw [hr] at v1
    have v2 := card_sdiff_add_card_eq_card hC
    have v3 := card_add_card_compl S
    omega
  have imc : ∀ C : Finset V, (C.image σ).card = C.card := fun C => card_image_of_injective _ s.inj
  -- a part that is a clique
  have clique : ∀ C : Finset V, C.Nonempty → C ⊆ Sᶜ → (∀ x ∈ C, ∀ y ∈ Sᶜ \ C, ¬ G.Adj x y) →
      (∀ x ∈ C, ∀ y ∈ C, x ≠ y → G.Adj x y) → 2 * k - 2 - a ≤ S.card := by
    intro C hC hCS hCD hcl
    apply size C hCS
    have hX := cross C _ hCD disjoint_sdiff
    rw [← imc (Sᶜ \ C)]
    obtain ⟨x, hx⟩ := hC
    obtain ⟨y, hyS, exy⟩ := hiso x (hCS hx)
    have hy : y ∈ C := by by_contra q; exact hCD x hx y (by simp only [mem_sdiff]; exact ⟨hyS, q⟩) exy
    by_cases h3 : 3 ≤ C.card
    · exact clique_case h s hkμ hr hcl h3 hX
    · have : (Sᶜ \ C).image σ ⊆ {x, y} ∪ (nb G x ∩ nb G y) := by
        intro z hz
        simp only [mem_union, mem_insert, mem_singleton, mem_inter, mem_nb]
        rcases hX x hx z hz with r1 | r1
        · exact Or.inl (Or.inl r1.symm)
        rcases hX y hy z hz with r2 | r2
        · exact Or.inl (Or.inr r2.symm)
        exact Or.inr ⟨r1, r2⟩
      have := (card_le_card this).trans (card_union_le _ _)
      rw [card_pair exy.ne, h.adj x y exy] at this
      omega
  -- a part without an induced path contains a part that is a clique
  have nopath : ∀ C : Finset V, C.Nonempty → C ⊆ Sᶜ → (∀ x ∈ C, ∀ y ∈ Sᶜ \ C, ¬ G.Adj x y) →
      (∀ c ∈ C, ∀ u ∈ C, ∀ w ∈ C, G.Adj c u → G.Adj c w → u ≠ w → G.Adj u w) → 2 * k - 2 - a ≤ S.card := by
    intro C hC hCS hCD hp
    obtain ⟨x, hx⟩ := hC
    have mem : ∀ z, z ∈ insert x (nb G x ∩ C) ↔ z = x ∨ (G.Adj x z ∧ z ∈ C) := by intro z; simp
    have sub : ∀ z ∈ insert x (nb G x ∩ C), z ∈ C := by
      intro z hz; rcases (mem z).mp hz with rfl | q
      exacts [hx, q.2]
    refine clique (insert x (nb G x ∩ C)) ⟨x, mem_insert_self _ _⟩ (fun z hz => hCS (sub z hz)) ?_ ?_
    · intro u hu z hz e
      rw [mem_sdiff] at hz
      have hzC : z ∈ C := by
        by_contra q; exact hCD u (sub u hu) z (by simp only [mem_sdiff]; exact ⟨hz.1, q⟩) e
      apply hz.2
      rw [mem]
      by_cases q : z = x
      · exact Or.inl q
      right
      rcases (mem u).mp hu with rfl | q'
      · exact ⟨e, hzC⟩
      · exact ⟨(hp u q'.2 z hzC x hx e q'.1.symm q).symm, hzC⟩
    · intro u hu w hw hne
      rcases (mem u).mp hu with rfl | q <;> rcases (mem w).mp hw with rfl | q'
      · exact absurd rfl hne
      · exact q'.1
      · exact q.1.symm
      · exact hp x hx u q.2 w q'.2 q.1 q'.1 hne
  -- a path in one part bounds the other
  have path : ∀ C D : Finset V, (∀ x ∈ C, ∀ y ∈ D, ¬ G.Adj x y) → Disjoint C D →
      (∃ c ∈ C, ∃ u ∈ C, ∃ w ∈ C, G.Adj c u ∧ G.Adj c w ∧ u ≠ w ∧ ¬ G.Adj u w) → 2 * D.card ≤ a + 2 := by
    rintro C D hCD hd ⟨c, hc, u, hu, w, hw, e1, e2, hne, hn⟩
    have hX := cross C D hCD hd
    have pc := path_count h s hkμ e1 e2 hne hn
    have : D.image σ ⊆ insert c (nb G c ∩ (nb G u ∩ nb G w)) := by
      intro z hz
      simp only [mem_insert, mem_inter, mem_nb]
      rcases hX c hc z hz with r1 | r1
      · exact Or.inl r1.symm
      right
      rcases hX u hu z hz with rfl | r2
      · rcases hX w hw u hz with r3 | r3
        · exact absurd r3.symm hne
        · exact absurd r3.symm hn
      rcases hX w hw z hz with rfl | r3
      · exact absurd r2 hn
      exact ⟨r1, r2, r3⟩
    have := (card_le_card this).trans (card_insert_le _ _)
    rw [imc] at this
    omega
  have hBA : Sᶜ \ (Sᶜ \ A) = A := by rw [sdiff_sdiff_right_self]; exact inf_eq_right.mpr hAS
  have hBAn : ∀ x ∈ Sᶜ \ A, ∀ y ∈ A, ¬ G.Adj x y := fun x hx y hy e => hAB y hy x hx e.symm
  by_cases p1 : ∃ c ∈ A, ∃ u ∈ A, ∃ w ∈ A, G.Adj c u ∧ G.Adj c w ∧ u ≠ w ∧ ¬ G.Adj u w
  · by_cases p2 : ∃ c ∈ Sᶜ \ A, ∃ u ∈ Sᶜ \ A, ∃ w ∈ Sᶜ \ A, G.Adj c u ∧ G.Adj c w ∧ u ≠ w ∧ ¬ G.Adj u w
    · have b1 := path A _ hAB disjoint_sdiff p1
      have b2 := path _ A hBAn sdiff_disjoint p2
      exact size A hAS (by omega)
    · push Not at p2
      exact nopath _ hB sdiff_subset (by rw [hBA]; exact hBAn) p2
  · push Not at p1
    exact nopath A hA hAS hAB p1

end Covers

import NearPolygons.Graph
import NearPolygons.Exact

/-!
# Regular bipartite graphs close to the bipartite Moore bound
-/

open Finset Polynomial Matrix

namespace NearPolygons

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

/-- The pairs whose distance has the parity of `k - 1`, read off from the colouring. -/
def Jc (k : ℕ) (c : V → Bool) : Matrix V V ℤ :=
  of fun u v => if c u = (c v ^^ decide ((k - 1) % 2 = 1)) then 1 else 0

/-- Both colours are used equally often. -/
lemma sides {q : ℕ} (hreg : ∀ v, G.degree v = q + 1) {c : V → Bool}
    (hcol : ∀ u v, G.Adj u v → c u ≠ c v) :
    (univ.filter fun v => c v = true).card = (univ.filter fun v => c v = false).card := by
  have h : ∀ b : Bool, (univ.filter fun v => c v = b).card * (q + 1)
      = ((univ : Finset (V × V)).filter fun p => G.Adj p.1 p.2 ∧ c p.1 = b).card := by
    intro b
    rw [card_filter, card_filter, ← univ_product_univ, sum_product, sum_mul]
    refine sum_congr rfl fun v _ => ?_
    by_cases hv : c v = b
    · simp only [hv, if_true, one_mul, and_true]
      rw [← hreg v, ← G.card_neighborFinset_eq_degree, ← card_filter]
      congr 1; ext w; simp
    · simp [hv]
  have h2 : ((univ : Finset (V × V)).filter fun p => G.Adj p.1 p.2 ∧ c p.1 = true).card
      = ((univ : Finset (V × V)).filter fun p => G.Adj p.1 p.2 ∧ c p.1 = false).card := by
    refine card_bij (fun p _ => (p.2, p.1)) ?_ ?_ ?_
    · intro p hp
      simp only [mem_filter, mem_univ, true_and] at hp ⊢
      refine ⟨hp.1.symm, ?_⟩
      have := hcol _ _ hp.1
      rw [hp.2] at this
      cases hh : c p.2 <;> simp_all
    · rintro ⟨a, b⟩ _ ⟨a', b'⟩ _ h; simp at h; simp [h]
    · intro p hp
      simp only [mem_filter, mem_univ, true_and] at hp
      refine ⟨(p.2, p.1), ?_, rfl⟩
      simp only [mem_filter, mem_univ, true_and]
      refine ⟨hp.1.symm, ?_⟩
      have := hcol _ _ hp.1
      rw [hp.2] at this
      cases hh : c p.2 <;> simp_all
  rw [← h, ← h] at h2
  exact Nat.eq_of_mul_eq_mul_right (by omega) h2

lemma side {q : ℕ} (hreg : ∀ v, G.degree v = q + 1) {c : V → Bool}
    (hcol : ∀ u v, G.Adj u v → c u ≠ c v) (b : Bool) :
    2 * (univ.filter fun v => c v = b).card = Fintype.card V := by
  have h1 := sides hreg hcol
  have h2 := card_filter_add_card_filter_not (s := (univ : Finset V)) (fun v => c v = true)
  simp only [Bool.not_eq_true, card_univ] at h2
  cases b <;> omega

lemma Jc_row {q : ℕ} (hreg : ∀ v, G.degree v = q + 1) {c : V → Bool}
    (hcol : ∀ u v, G.Adj u v → c u ≠ c v) (k : ℕ) (u : V) :
    2 * ∑ v, Jc k c u v = Fintype.card V := by
  simp only [Jc, of_apply, sum_boole]
  have : (univ.filter fun v => c u = (c v ^^ decide ((k - 1) % 2 = 1)))
      = univ.filter fun v => c v = (c u ^^ decide ((k - 1) % 2 = 1)) := by
    ext v; simp only [mem_filter, mem_univ, true_and]
    cases c u <;> cases c v <;> cases decide ((k - 1) % 2 = 1) <;> simp
  rw [this]
  exact_mod_cast side hreg hcol _

lemma Jc_symm (k : ℕ) (c : V → Bool) : (Jc k c).IsSymm := by
  ext u v
  simp only [Jc, transpose_apply, of_apply]
  cases c u <;> cases c v <;> cases decide ((k - 1) % 2 = 1) <;> simp

lemma Jc_sq {q : ℕ} (hreg : ∀ v, G.degree v = q + 1) {c : V → Bool}
    (hcol : ∀ u v, G.Adj u v → c u ≠ c v) (k : ℕ) (u v : V) :
    2 * (Jc k c * Jc k c) u v = if c u = c v then (Fintype.card V : ℤ) else 0 := by
  rw [Matrix.mul_apply]
  have : ∀ w, Jc k c u w * Jc k c w v = if c u = c v then Jc k c u w else 0 := by
    intro w
    simp only [Jc, of_apply]
    cases c u <;> cases c v <;> cases c w <;> cases decide ((k - 1) % 2 = 1) <;> simp
  simp_rw [this]
  by_cases h : c u = c v
  · simp only [h, if_true]; exact Jc_row hreg hcol k v ▸ by
      simp only [Jc, of_apply, h]
  · simp [h]

lemma Jc_cube {q : ℕ} (hreg : ∀ v, G.degree v = q + 1) {c : V → Bool}
    (hcol : ∀ u v, G.Adj u v → c u ≠ c v) (k : ℕ) :
    (4 : ℤ) • (Jc k c * Jc k c * Jc k c) = ((Fintype.card V : ℤ) ^ 2) • Jc k c := by
  ext u v
  rw [Matrix.smul_apply, Matrix.smul_apply, Matrix.mul_apply, smul_eq_mul, smul_eq_mul]
  have h1 : ∀ w, 2 * ((Jc k c * Jc k c) u w * Jc k c w v) = (Fintype.card V : ℤ) * (Jc k c u v * (if c w = c u then 1 else 0)) := by
    intro w
    rw [← mul_assoc, Jc_sq hreg hcol]
    simp only [Jc, of_apply]
    cases c u <;> cases c v <;> cases c w <;> cases decide ((k - 1) % 2 = 1) <;> simp
  have h2 : 2 * ∑ w, (Jc k c * Jc k c) u w * Jc k c w v
      = (Fintype.card V : ℤ) * (Jc k c u v * ((univ.filter fun w => c w = c u).card : ℤ)) := by
    rw [mul_sum, sum_congr rfl fun w _ => h1 w, ← mul_sum, ← mul_sum, sum_boole]
  have h3 : 2 * ((univ.filter fun w => c w = c u).card : ℤ) = Fintype.card V := by
    exact_mod_cast side hreg hcol (c u)
  calc 4 * ∑ w, (Jc k c * Jc k c) u w * Jc k c w v
      = 2 * (2 * ∑ w, (Jc k c * Jc k c) u w * Jc k c w v) := by ring
    _ = (Fintype.card V : ℤ) * (Jc k c u v * (2 * ((univ.filter fun w => c w = c u).card : ℤ))) := by rw [h2]; ring
    _ = _ := by rw [h3]; ring

lemma Jc_comm (k : ℕ) {q : ℕ} (hreg : ∀ v, G.degree v = q + 1) {c : V → Bool}
    (hcol : ∀ u v, G.Adj u v → c u ≠ c v) :
    G.adjMatrix ℤ * Jc k c = Jc k c * G.adjMatrix ℤ := by
  ext u v
  rw [SimpleGraph.adjMatrix_mul_apply, SimpleGraph.mul_adjMatrix_apply]
  have h1 : ∀ w ∈ G.neighborFinset u, Jc k c w v = 1 - Jc k c u v := by
    intro w hw
    have := hcol _ _ (by simpa using hw : G.Adj u w)
    revert this
    simp only [Jc, of_apply]
    cases c u <;> cases c v <;> cases c w <;> cases decide ((k - 1) % 2 = 1) <;> simp
  have h2 : ∀ w ∈ G.neighborFinset v, Jc k c u w = 1 - Jc k c u v := by
    intro w hw
    have := hcol _ _ (by simpa using hw : G.Adj v w)
    revert this
    simp only [Jc, of_apply]
    cases c u <;> cases c v <;> cases c w <;> cases decide ((k - 1) % 2 = 1) <;> simp
  rw [sum_congr rfl h1, sum_congr rfl h2, sum_const, sum_const,
    G.card_neighborFinset_eq_degree, G.card_neighborFinset_eq_degree, hreg, hreg]

lemma F_sym {q : ℕ} (hreg : ∀ v, G.degree v = q + 1) (i : ℕ) (u v : V) : F G i u v = F G i v u := by
  have h := aeval_W hreg i
  have h2 : (aeval (G.adjMatrix ℤ) (W (C (q : ℤ)) X (i + 1))).IsSymm := by
    exact aeval_symm G.isSymm_adjMatrix _
  rw [h] at h2
  have := h2.apply v u
  simp only [of_apply] at this; exact_mod_cast this

/-- A bound for walks of length up to `k - 1` gives one for shorter lengths. -/
lemma F_down {q : ℕ} (hq : 1 ≤ q) (hreg : ∀ v, G.degree v = q + 1) (M m : ℕ)
    (h : ∀ u v, F G m u v ≤ M) : ∀ j i, i + j = m → ∀ u v, F G i u v ≤ 2 ^ j * M := by
  intro j
  induction j with
  | zero => intro i hi u v; have : i = m := by omega
            subst this; simpa using h u v
  | succ j ih =>
    intro i hi u v
    have h1 := F_rec hreg i u v
    have h2 : ∑ w ∈ G.neighborFinset u, F G (i + 1) w v ≤ (q + 1) * (2 ^ j * M) := by
      calc _ ≤ ∑ w ∈ G.neighborFinset u, 2 ^ j * M := sum_le_sum fun w _ => ih (i + 1) (by omega) w v
        _ = _ := by rw [sum_const, G.card_neighborFinset_eq_degree, hreg, smul_eq_mul]
    have h3 : q * F G i u v ≤ q * (2 ^ (j + 1) * M) := by
      calc _ ≤ (q + 1) * (2 ^ j * M) := by omega
        _ ≤ (2 * q) * (2 ^ j * M) := Nat.mul_le_mul_right _ (by omega)
        _ = _ := by ring
    exact Nat.le_of_mul_le_mul_left h3 (by omega)

/-- The error matrix of a regular bipartite graph close to the bound. -/
lemma nearData {k : ℕ} (hk : 4 ≤ k) {f f' z : ℕ} (hf : f' ≤ f) (hz : 2 ≤ z) {c : V → Bool} {s : ℤ}
    (hs : |s| = 1) (hreg : ∀ v, G.degree v = z + 1) (hcol : ∀ u v, G.Adj u v → c u ≠ c v)
    (hcard : z ^ (k - 1) ≤ Fintype.card V) {E : Matrix V V ℤ}
    (hE' : ∀ u v, E u v = s * (Jc k c u v - F G (k - 1) u v)) (hEpos : ∀ u v, 0 ≤ E u v)
    (hsum : s * ((Fintype.card V : ℤ) - 2 * geo z (k - 1)) = 2 * f') :
    NearData k f (2 ^ k * (f + 1)) z (G.adjMatrix ℤ) (Jc k c) E s ∧ ∀ u, ∑ v, E u v = f' := by
  have hE : E = s • (Jc k c - aeval (G.adjMatrix ℤ) (W (C (z : ℤ)) X k)) := by
    ext u v
    have := aeval_W hreg (k - 1)
    rw [show k - 1 + 1 = k by omega] at this
    rw [hE', this]; simp
  have hrow : ∀ u, ∑ v, E u v = f' := by
    intro u
    have h1 := Jc_row hreg hcol k u
    have h2 : ∑ v, (F G (k - 1) u v : ℤ) = geo z (k - 1) := by exact_mod_cast sum_F_eq hreg u (k - 1)
    have h3 : 2 * ∑ v, E u v = 2 * f' := by
      simp_rw [hE']
      rw [← mul_sum, sum_sub_distrib, h2, ← hsum, ← h1]; ring
    omega
  have hEle : ∀ u v, E u v ≤ f := fun u v =>
    (single_le_sum (f := fun v => E u v) (fun v _ => hEpos u v) (mem_univ v)).trans
      ((hrow u).trans_le (by exact_mod_cast hf))
  have hJ01 : ∀ u v, 0 ≤ Jc k c u v ∧ Jc k c u v ≤ 1 := by
    intro u v; simp only [Jc, of_apply]; split_ifs <;> simp
  have hFle : ∀ u v, F G (k - 1) u v ≤ f + 1 := by
    intro u v
    have h1 := hEle u v
    have h2 := hEpos u v
    rw [hE'] at h1 h2
    have h3 := hJ01 u v
    have h4 : (0 : ℤ) ≤ F G (k - 1) u v := by positivity
    have : (F G (k - 1) u v : ℤ) ≤ f + 1 := by
      rcases (abs_eq (zero_le_one' ℤ)).1 hs with h | h <;> rw [h] at h1 h2 <;> omega
    exact_mod_cast this
  refine ⟨?_, hrow⟩
  exact
    { hs := hs
      symA := G.isSymm_adjMatrix
      symJ := Jc_symm k c
      comm := Jc_comm k hreg hcol
      cube := Jc_cube hreg hcol k
      tr := by
        rw [trace, mul_sum]
        simp only [diag_apply]
        rw [sum_congr rfl fun v _ => Jc_sq hreg hcol k v v]
        simp; ring
      hE := hE
      rowE := fun u => by
        rw [sum_congr rfl fun v _ => abs_of_nonneg (hEpos u v), hrow]; exact_mod_cast hf
      rowA := fun u => by
        have : ∀ v, |G.adjMatrix ℤ u v| = if G.Adj u v then 1 else 0 := by
          intro v; rw [SimpleGraph.adjMatrix_apply]; split_ifs <;> simp
        simp_rw [this]
        rw [sum_boole]
        have h1 := hreg u
        rw [← G.card_neighborFinset_eq_degree] at h1
        have : univ.filter (fun v => G.Adj u v) = G.neighborFinset u := by ext; simp
        rw [this, h1]; push_cast; rfl
      entries := by
        intro i hi u v
        rw [aeval_W hreg i, of_apply, abs_of_nonneg (by positivity)]
        have h1 := F_down (by omega) hreg (f + 1) (k - 1) hFle (k - 1 - i) i (by omega) u v
        have h2 : 2 ^ (k - 1 - i) * (f + 1) ≤ 2 ^ k * (f + 1) :=
          Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by omega) (by omega))
        exact_mod_cast h1.trans h2
      card_ge := hcard }

/-- **The common step.** -/
theorem common {k : ℕ} (hk : 4 ≤ k) (f : ℕ) (hf : 1 ≤ f) :
    ∃ Z ≥ 2, ∀ {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
      {z : ℕ} {c : V → Bool} {s : ℤ}, Z ≤ z → |s| = 1 → (∀ v, G.degree v = z + 1) →
      (∀ u v, G.Adj u v → c u ≠ c v) → z ^ (k - 1) ≤ Fintype.card V →
      (∀ u v, 0 ≤ s * (Jc k c u v - F G (k - 1) u v)) →
      s * ((Fintype.card V : ℤ) - 2 * geo z (k - 1)) = 2 * f →
      ∃ u, ∀ v, s * (Jc k c u v - F G (k - 1) u v) = if u = v then (f : ℤ) else 0 := by
  obtain ⟨Z, hZ2, hZ⟩ := matrix_main hk f (2 ^ k * (f + 1)) hf
  refine ⟨Z, hZ2, ?_⟩
  intro V _ _ G _ z c s hz hs hreg hcol hcard hpos hsum
  obtain ⟨D, hrow⟩ := nearData (E := of fun u v => s * (Jc k c u v - F G (k - 1) u v)) hk le_rfl
    (hZ2.trans hz) hs hreg hcol hcard (fun _ _ => rfl) hpos hsum
  obtain ⟨m, u, hu⟩ := hZ hz D
  have hm : m = f := by
    rw [← hrow u, sum_congr rfl fun v _ => hu v]; simp
  exact ⟨u, fun v => by rw [← hm]; exact hu v⟩

/-- **The common step when there is no gap.** -/
theorem common_exact {k : ℕ} (hk : 4 ≤ k) :
    ∃ Z ≥ 2, ∀ {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
      {z : ℕ} {c : V → Bool} {s : ℤ}, Z ≤ z → |s| = 1 → (∀ v, G.degree v = z + 1) →
      (∀ u v, G.Adj u v → c u ≠ c v) → z ^ (k - 1) ≤ Fintype.card V →
      (∀ u v, 0 ≤ s * (Jc k c u v - F G (k - 1) u v)) →
      Fintype.card V = 2 * geo z (k - 1) → k = 4 ∨ k = 6 := by
  obtain ⟨Z, hZ2, hZ⟩ := exact_main hk (2 ^ k * (1 + 1))
  refine ⟨Z, hZ2, ?_⟩
  intro V _ _ G _ z c s hz hs hreg hcol hcard hpos hn
  obtain ⟨D, hrow⟩ := nearData (f := 1) (f' := 0) (E := of fun u v => s * (Jc k c u v - F G (k - 1) u v)) hk
    (by omega) (hZ2.trans hz) hs hreg hcol hcard (fun _ _ => rfl) hpos (by rw [hn]; push_cast; ring)
  have hE : (of fun u v => s * (Jc k c u v - F G (k - 1) u v) : Matrix V V ℤ) = 0 := by
    ext u v
    exact (sum_eq_zero_iff_of_nonneg fun v _ => hpos u v).1 (by simpa using hrow u) v (mem_univ v)
  rw [hE] at D
  exact hZ hz D

end NearPolygons

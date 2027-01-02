import NearPolygons.MatrixMain

/-!
# Walks that never turn back

The definitions and first lemmas are those of the Lean proof of paper 16.
-/

open Finset Polynomial Matrix

namespace NearPolygons

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- Walks of length `i` from `u` to `v` that never turn back and do not start towards `x`. -/
def nb : ℕ → V → V → V → ℕ
  | 0, _, u, v => if u = v then 1 else 0
  | i + 1, x, u, v => ∑ w ∈ (G.neighborFinset u).erase x, nb i u w v

/-- Walks of length `i` from `u` to `v` that never turn back. -/
def nw : ℕ → V → V → ℕ
  | 0, u, v => if u = v then 1 else 0
  | i + 1, u, v => ∑ w ∈ G.neighborFinset u, nb G i u w v

/-- The same, of length at most `n`. -/
def upTo (n : ℕ) (u v : V) : ℕ := ∑ i ∈ range (n + 1), nw G i u v

variable {G}

lemma sum_nb {q : ℕ} (hdeg : ∀ v, G.degree v ≤ q + 1) :
    ∀ i x u, G.Adj x u → ∑ v, nb G i x u v ≤ q ^ i := by
  intro i
  induction i with
  | zero => intro x u _; simp [nb]
  | succ i ih =>
    intro x u h
    simp only [nb]
    rw [sum_comm]
    calc _ ≤ ∑ w ∈ (G.neighborFinset u).erase x, q ^ i :=
          sum_le_sum fun w hw => ih u w (by simpa using (mem_erase.1 hw).2)
      _ = ((G.neighborFinset u).erase x).card * q ^ i := by simp
      _ ≤ q * q ^ i := by
          gcongr
          rw [card_erase_of_mem (by simpa using h.symm), G.card_neighborFinset_eq_degree]
          have := hdeg u; omega
      _ = _ := by ring

lemma sum_upTo {q : ℕ} (hdeg : ∀ v, G.degree v ≤ q + 1) (n : ℕ) (u : V) :
    ∑ v, upTo G n u v ≤ 1 + G.degree u * ∑ i ∈ range n, q ^ i := by
  simp only [upTo]
  rw [sum_comm, sum_range_succ', mul_sum, add_comm]
  gcongr with i hi
  · simp [nw]
  · simp only [nw]
    rw [sum_comm]
    calc _ ≤ ∑ w ∈ G.neighborFinset u, q ^ i :=
          sum_le_sum fun w hw => sum_nb hdeg i u w (by simpa using hw)
      _ = _ := by simp

lemma nb_pos (hc : G.Connected) : ∀ i x u v, G.dist u v = i → G.dist x v = i + 1 →
    1 ≤ nb G i x u v := by
  intro i
  induction i with
  | zero => intro x u v h _; simp [nb, (hc.dist_eq_zero_iff).1 h]
  | succ i ih =>
    intro x u v h hx
    obtain ⟨w, hw, hwv⟩ : ∃ w, G.Adj u w ∧ G.dist w v = i := by
      obtain ⟨p, hp⟩ := hc.exists_walk_length_eq_dist u v
      rw [h] at hp
      cases p with
      | nil => simp at hp
      | @cons _ w _ hw p =>
        refine ⟨w, hw, le_antisymm ?_ ?_⟩
        · have := SimpleGraph.dist_le p
          simp at hp; omega
        · have := hc.dist_triangle (u := u) (v := w) (w := v)
          rw [SimpleGraph.dist_eq_one_iff_adj.2 hw] at this; omega
    have hmem : w ∈ (G.neighborFinset u).erase x := by
      refine mem_erase.2 ⟨?_, by simpa using hw⟩
      rintro rfl; omega
    exact (ih u w v hwv h).trans (single_le_sum (f := fun w => nb G i u w v) (fun _ _ => Nat.zero_le _) hmem)

lemma upTo_pos (hc : G.Connected) {n : ℕ} {u v : V} (h : G.dist u v ≤ n) : 1 ≤ upTo G n u v := by
  have : 1 ≤ nw G (G.dist u v) u v := by
    rcases hd : G.dist u v with _ | i
    · simp [nw, (hc.dist_eq_zero_iff).1 hd]
    · obtain ⟨p, hp⟩ := hc.exists_walk_length_eq_dist u v
      rw [hd] at hp
      cases p with
      | nil => simp at hp
      | @cons _ w _ hw p =>
        have hwv : G.dist w v = i := by
          refine le_antisymm ?_ ?_
          · have := SimpleGraph.dist_le p
            simp at hp; omega
          · have := hc.dist_triangle (u := u) (v := w) (w := v)
            rw [SimpleGraph.dist_eq_one_iff_adj.2 hw] at this; omega
        exact (nb_pos hc i u w v hwv hd).trans
          (single_le_sum (f := fun w => nb G i u w v) (fun _ _ => Nat.zero_le _) (by simpa using hw))
  exact this.trans (single_le_sum (f := fun i => nw G i u v) (fun _ _ => Nat.zero_le _)
    (mem_range.2 (by omega)))

/-- The recurrence for walks that never turn back, in a regular graph. -/
lemma nw_split {u w : V} (h : G.Adj u w) (i : ℕ) (v : V) :
    nw G (i + 1) w v = nb G (i + 1) u w v + nb G i w u v := by
  simp only [nw, nb]
  rw [sum_erase_add _ _ (by simpa using h.symm)]

lemma nw_one {q : ℕ} (hreg : ∀ v, G.degree v = q + 1) (u v : V) :
    ∑ w ∈ G.neighborFinset u, nw G 1 w v = nw G 2 u v + (q + 1) * nw G 0 u v := by
  rw [sum_congr rfl fun w hw => nw_split (by simpa using hw) 0 v, sum_add_distrib]
  congr 1
  simp [nb, nw, hreg]

lemma nw_more {q : ℕ} (hreg : ∀ v, G.degree v = q + 1) (i : ℕ) (u v : V) :
    ∑ w ∈ G.neighborFinset u, nw G (i + 2) w v = nw G (i + 3) u v + q * nw G (i + 1) u v := by
  rw [sum_congr rfl fun w hw => nw_split (by simpa using hw) (i + 1) v, sum_add_distrib]
  congr 1
  simp only [nw]
  rw [show (∑ w ∈ G.neighborFinset u, nb G (i + 1) w u v)
      = ∑ w ∈ G.neighborFinset u, ∑ y ∈ (G.neighborFinset u).erase w, nb G i u y v from rfl]
  have : ∀ w ∈ G.neighborFinset u, ∑ y ∈ (G.neighborFinset u).erase w, nb G i u y v
      + nb G i u w v = ∑ y ∈ G.neighborFinset u, nb G i u y v := fun w hw => sum_erase_add _ _ hw
  have h2 := sum_congr rfl this
  rw [sum_add_distrib, sum_const, smul_eq_mul, G.card_neighborFinset_eq_degree, hreg] at h2
  linarith

lemma upTo_rec {q : ℕ} (hreg : ∀ v, G.degree v = q + 1) (n : ℕ) (u v : V) :
    ∑ w ∈ G.neighborFinset u, upTo G (n + 1) w v = upTo G (n + 2) u v + q * upTo G n u v := by
  induction n with
  | zero =>
    have h1 := nw_one hreg u v
    have h0 : ∑ w ∈ G.neighborFinset u, nw G 0 w v = nw G 1 u v := by simp [nw, nb]
    simp only [upTo, sum_range_succ, sum_range_zero, zero_add, sum_add_distrib] at *
    rw [h0, h1]; ring
  | succ n ih =>
    have h1 := nw_more hreg n u v
    have e : ∀ m a, upTo G (m + 1) a v = upTo G m a v + nw G (m + 1) a v := by
      intro m a; simp [upTo, sum_range_succ]
    rw [sum_congr rfl fun w _ => e (n + 1) w, sum_add_distrib, ih, h1, e (n + 2) u, e n u]; ring

lemma nb_walk : ∀ i x u v, nb G i x u v ≠ 0 → ∃ p : G.Walk u v, p.length = i := by
  intro i
  induction i with
  | zero =>
    intro x u v h
    have : u = v := by by_contra hc; exact h (by simp [nb, hc])
    subst this; exact ⟨.nil, rfl⟩
  | succ i ih =>
    intro x u v h
    obtain ⟨w, hw, hwv⟩ := exists_ne_zero_of_sum_ne_zero h
    obtain ⟨p, hp⟩ := ih u w v hwv
    exact ⟨.cons (by simpa using (mem_erase.1 hw).2) p, by simp [hp]⟩

lemma sum_nb_eq {q : ℕ} (hdeg : ∀ v, G.degree v = q + 1) :
    ∀ i x u, G.Adj x u → ∑ v, nb G i x u v = q ^ i := by
  intro i
  induction i with
  | zero => intro x u _; simp [nb]
  | succ i ih =>
    intro x u hx
    simp only [nb]
    rw [sum_comm, sum_congr rfl fun w hw => ih u w (by simpa using (mem_erase.1 hw).2), sum_const,
      card_erase_of_mem (by simpa using hx.symm), G.card_neighborFinset_eq_degree, hdeg]
    simp [pow_succ']

/-- Walks that never turn back, of length `i`, `i - 2`, `i - 4`, … -/
def F (G : SimpleGraph V) [DecidableRel G.Adj] : ℕ → V → V → ℕ
  | 0, u, v => nw G 0 u v
  | 1, u, v => nw G 1 u v
  | i + 2, u, v => F G i u v + nw G (i + 2) u v

lemma nw_pos (hc : G.Connected) (u v : V) : 1 ≤ nw G (G.dist u v) u v := by
  rcases hd : G.dist u v with _ | i
  · simp [nw, (hc.dist_eq_zero_iff).1 hd]
  · obtain ⟨p, hp⟩ := hc.exists_walk_length_eq_dist u v
    rw [hd] at hp
    cases p with
    | nil => simp at hp
    | @cons _ w _ hw p =>
      have hwv : G.dist w v = i := by
        refine le_antisymm ?_ ?_
        · have := SimpleGraph.dist_le p
          simp at hp; omega
        · have := hc.dist_triangle (u := u) (v := w) (w := v)
          rw [SimpleGraph.dist_eq_one_iff_adj.2 hw] at this; omega
      exact (nb_pos hc i u w v hwv hd).trans
        (single_le_sum (f := fun w => nb G i u w v) (fun _ _ => Nat.zero_le _) (by simpa using hw))

lemma nw_le_F (u v : V) : ∀ i j, nw G i u v ≤ F G (i + 2 * j) u v := by
  intro i j
  induction j with
  | zero => rcases i with _ | _ | i <;> simp [F]
  | succ j ih =>
    rw [show i + 2 * (j + 1) = (i + 2 * j) + 2 by ring, F]; omega

lemma F_le_upTo (u v : V) : ∀ i, F G i u v ≤ upTo G i u v := by
  intro i
  induction i using Nat.twoStepInduction with
  | zero => simp [F, upTo]
  | one => simp [F, upTo, sum_range_succ]
  | more i h1 _ =>
    have : upTo G (i + 2) u v = upTo G i u v + nw G (i + 1) u v + nw G (i + 2) u v := by
      simp [upTo, sum_range_succ]
    rw [this, F]; omega

lemma F_exists (u v : V) : ∀ i, F G i u v ≠ 0 → ∃ l j, l + 2 * j = i ∧ nw G l u v ≠ 0 := by
  intro i
  induction i using Nat.twoStepInduction with
  | zero => intro h; exact ⟨0, 0, rfl, h⟩
  | one => intro h; exact ⟨1, 0, rfl, h⟩
  | more i h1 _ =>
    intro h
    by_cases h0 : F G i u v = 0
    · exact ⟨i + 2, 0, rfl, by rw [F, h0, zero_add] at h; exact h⟩
    · obtain ⟨l, j, e, hl⟩ := h1 h0
      exact ⟨l, j + 1, by omega, hl⟩

lemma F_rec {q : ℕ} (hreg : ∀ v, G.degree v = q + 1) (n : ℕ) (u v : V) :
    ∑ w ∈ G.neighborFinset u, F G (n + 1) w v = F G (n + 2) u v + q * F G n u v := by
  have h0 : ∑ w ∈ G.neighborFinset u, nw G 0 w v = nw G 1 u v := by simp [nw, nb]
  induction n using Nat.twoStepInduction with
  | zero => simp only [F]; rw [zero_add, nw_one hreg u v]; ring
  | one =>
    simp only [F]; rw [sum_add_distrib, h0, nw_more hreg 0 u v]; ring
  | more n ih _ =>
    have h1 := nw_more hreg (n + 1) u v
    have e : ∀ m a, F G (m + 2) a v = F G m a v + nw G (m + 2) a v := fun _ _ => rfl
    rw [show n + 2 + 1 = (n + 1) + 2 by ring, sum_congr rfl fun w _ => e (n + 1) w, sum_add_distrib, ih, h1,
      e (n + 2) u, e n u]; ring

/-- The polynomials `W` of the adjacency matrix count walks that never turn back. -/
lemma aeval_W {q : ℕ} (hreg : ∀ v, G.degree v = q + 1) (n : ℕ) :
    aeval (G.adjMatrix ℤ) (W (C (q : ℤ)) X (n + 1)) = of fun u v => (F G n u v : ℤ) := by
  induction n using Nat.twoStepInduction with
  | zero => ext u v; simp [W, F, nw, Matrix.one_apply]
  | one => ext u v; simp [W, F, nw, nb, SimpleGraph.adjMatrix_apply]
  | more n h1 h2 =>
    rw [W, map_sub, map_mul, map_mul, aeval_X, aeval_C, h1, h2, ← Algebra.smul_def]
    ext u v
    have := F_rec hreg n u v
    have h' : (∑ w ∈ G.neighborFinset u, (F G (n + 1) w v : ℤ))
        = F G (n + 2) u v + q * F G n u v := by exact_mod_cast this
    rw [Matrix.sub_apply, SimpleGraph.adjMatrix_mul_apply]
    simp only [of_apply, h', Matrix.smul_apply, smul_eq_mul]; ring

/-- `1 + q + ⋯ + q^i`. -/
def geo (q i : ℕ) : ℕ := ∑ j ∈ range (i + 1), q ^ j

lemma geo_succ (q i : ℕ) : geo q (i + 1) = geo q i + q ^ (i + 1) := by simp [geo, sum_range_succ]

lemma sum_nw_le {q : ℕ} (hdeg : ∀ v, G.degree v ≤ q + 1) (i : ℕ) (u : V) :
    ∑ v, nw G (i + 1) u v ≤ G.degree u * q ^ i := by
  simp only [nw]
  rw [sum_comm]
  calc _ ≤ ∑ w ∈ G.neighborFinset u, q ^ i :=
        sum_le_sum fun w hw => sum_nb hdeg i u w (by simpa using hw)
    _ = _ := by simp

lemma sum_nw_eq {q : ℕ} (hdeg : ∀ v, G.degree v = q + 1) (i : ℕ) (u : V) :
    ∑ v, nw G (i + 1) u v = (q + 1) * q ^ i := by
  simp only [nw]
  rw [sum_comm, sum_congr rfl fun w hw => sum_nb_eq hdeg i u w (by simpa using hw)]
  simp [hdeg]

lemma sum_F_le {q : ℕ} (hdeg : ∀ v, G.degree v ≤ q + 1) (u : V) : ∀ i, ∑ v, F G i u v ≤ geo q i := by
  intro i
  induction i using Nat.twoStepInduction with
  | zero => simp [F, nw, geo]
  | one =>
    have := sum_nw_le hdeg 0 u
    have h := hdeg u
    simp only [F, geo, sum_range_succ, sum_range_zero] at *; simp at *; omega
  | more i h1 _ =>
    have : ∑ v, nw G (i + 2) u v ≤ G.degree u * q ^ (i + 1) := sum_nw_le hdeg (i + 1) u
    have h := Nat.mul_le_mul_right (q ^ (i + 1)) (hdeg u)
    simp only [F]; rw [sum_add_distrib, geo_succ, geo_succ]
    have e : (q + 1) * q ^ (i + 1) = q ^ (i + 1) + q ^ (i + 1 + 1) := by ring
    omega

lemma sum_F_small {q : ℕ} (hdeg : ∀ v, G.degree v ≤ q + 1) (u : V) (hu : G.degree u ≤ q) :
    ∀ i, ∑ v, F G (i + 1) u v + q ^ i ≤ geo q (i + 1) := by
  intro i
  induction i using Nat.twoStepInduction with
  | zero =>
    have := sum_nw_le hdeg 0 u
    simp only [F, geo, sum_range_succ, sum_range_zero] at *; simp at *; omega
  | one =>
    have : ∑ v, nw G 2 u v ≤ G.degree u * q ^ 1 := sum_nw_le hdeg 1 u
    have h := Nat.mul_le_mul_right (q ^ 1) hu
    have e : q * q ^ 1 = q ^ (1 + 1) := by ring
    have h0 : ∑ v, nw G 0 u v = 1 := by simp [nw]
    simp only [F]; rw [sum_add_distrib, h0, geo_succ, geo_succ]
    simp only [geo, sum_range_succ, sum_range_zero] at *; simp only [pow_zero, pow_one, zero_add] at *; omega
  | more i h1 _ =>
    have := sum_nw_le hdeg (i + 2) u
    have h := Nat.mul_le_mul_right (q ^ (i + 2)) hu
    have e : q * q ^ (i + 2) = q ^ (i + 2 + 1) := by ring
    have hF : ∀ v, F G (i + 2 + 1) u v = F G (i + 1) u v + nw G (i + 2 + 1) u v := fun _ => rfl
    simp only [hF]; rw [sum_add_distrib, geo_succ, geo_succ]
    have e2 : q ^ (i + 1 + 1) = q ^ (i + 2) := rfl
    omega

lemma sum_F_eq {q : ℕ} (hdeg : ∀ v, G.degree v = q + 1) (u : V) : ∀ i, ∑ v, F G i u v = geo q i := by
  intro i
  induction i using Nat.twoStepInduction with
  | zero => simp [F, nw, geo]
  | one =>
    have := sum_nw_eq hdeg 0 u
    simp only [F, geo, sum_range_succ, sum_range_zero] at *; simp at *; omega
  | more i h1 _ =>
    have := sum_nw_eq hdeg (i + 1) u
    simp only [F]; rw [sum_add_distrib, h1, this, geo_succ, geo_succ]; ring

/-- In a graph with a proper colouring by two colours, walks change colour at every step. -/
lemma nw_colour {c : V → Bool} (hcol : ∀ u v, G.Adj u v → c u ≠ c v) (l : ℕ) (u v : V)
    (h : nw G l u v ≠ 0) : c u = (c v ^^ decide (l % 2 = 1)) := by
  have hw : ∀ {u v} (p : G.Walk u v), c u = (c v ^^ decide (p.length % 2 = 1)) := by
    intro u v p
    induction p with
    | nil => simp
    | @cons a b d hab p ih =>
      have h1 := hcol _ _ hab
      rw [SimpleGraph.Walk.length_cons]
      have h2 : decide ((p.length + 1) % 2 = 1) = !decide (p.length % 2 = 1) := by
        rcases Nat.mod_two_eq_zero_or_one p.length with h | h <;> simp [Nat.add_mod, h]
      rw [h2]
      rw [ih] at h1
      revert h1
      cases c a <;> cases c d <;> cases decide (p.length % 2 = 1) <;> simp
  rcases l with _ | l
  · have : u = v := by by_contra hc; exact h (by simp [nw, hc])
    subst this; simp
  · obtain ⟨w, hwu, hwv⟩ := exists_ne_zero_of_sum_ne_zero h
    obtain ⟨p, hp⟩ := nb_walk l u w v hwv
    have := hw (SimpleGraph.Walk.cons (by simpa using hwu : G.Adj u w) p)
    rw [SimpleGraph.Walk.length_cons, hp] at this; exact this

end NearPolygons

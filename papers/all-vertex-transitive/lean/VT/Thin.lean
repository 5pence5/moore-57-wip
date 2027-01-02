import VT.Round

/-!
# A random choice of edges, made with signs

Given numbers `w u v ∈ [0,1]`, choose a set of pairs with `w u v > 0` that is close to `w` in norm and in all row and
column sums, on several rectangles `P a × Q a` at the same time.
-/

open Finset Matrix Classical

namespace VT

open HamExp

variable {V : Type*} [Fintype V]

def Bl (M : V → V → ℝ) (P Q : Finset V) (ν : ℝ) : Prop :=
  ∀ f g : V → ℝ, |∑ x ∈ P, ∑ y ∈ Q, f x * M x y * g y| ≤ ν * (√(∑ x ∈ P, f x ^ 2) * √(∑ y ∈ Q, g y ^ 2))

lemma Bl.add {M N L : V → V → ℝ} {P Q : Finset V} {ν ν' : ℝ} (h : Bl M P Q ν) (h' : Bl N P Q ν')
    (e : ∀ x y, L x y = M x y + N x y) : Bl L P Q (ν + ν') := by
  intro f g
  have : ∑ x ∈ P, ∑ y ∈ Q, f x * L x y * g y =
      ∑ x ∈ P, ∑ y ∈ Q, f x * M x y * g y + ∑ x ∈ P, ∑ y ∈ Q, f x * N x y * g y := by
    simp only [← sum_add_distrib]
    exact sum_congr rfl fun x _ => sum_congr rfl fun y _ => by rw [e]; ring
  rw [this, add_mul]
  exact (abs_add_le _ _).trans (add_le_add (h f g) (h' f g))

lemma Bl.smul {M N : V → V → ℝ} {P Q : Finset V} {ν : ℝ} (h : Bl M P Q ν) {c : ℝ} (hc : 0 ≤ c)
    (e : ∀ x y, N x y = c * M x y) : Bl N P Q (c * ν) := by
  intro f g
  have : ∑ x ∈ P, ∑ y ∈ Q, f x * N x y * g y = c * ∑ x ∈ P, ∑ y ∈ Q, f x * M x y * g y := by
    simp only [mul_sum]
    exact sum_congr rfl fun x _ => sum_congr rfl fun y _ => by rw [e]; ring
  rw [this, abs_mul, abs_of_nonneg hc, mul_assoc]
  exact mul_le_mul_of_nonneg_left (h f g) hc

/-- Pairs, kept as a separate type. -/
def Pr (V : Type*) := V × V

noncomputable instance : Fintype (Pr V) := inferInstanceAs (Fintype (V × V))

lemma sum_pr (h : V × V → ℝ) : ∑ i : Pr V, h i = ∑ u, ∑ v, h (u, v) := Fintype.sum_prod_type h

lemma sum_pr' (h : V × V → ℝ) : ∑ i : Pr V, h i = ∑ v, ∑ u, h (u, v) := Fintype.sum_prod_type_right h

/-- Scaling. -/
lemma scale {A F G s : ℝ} (hF : 0 ≤ F) (hG : 0 ≤ G) (h0 : F = 0 ∨ G = 0 → A = 0)
    (h : ∀ t : ℝ, 0 < t → 2 * |A| ≤ s * (t * F + G / t)) : |A| ≤ s * (√F * √G) := by
  rcases hF.eq_or_lt with h1 | h1
  · rw [h0 (Or.inl h1.symm), ← h1]; simp
  rcases hG.eq_or_lt with h2 | h2
  · rw [h0 (Or.inr h2.symm), ← h2]; simp
  have a := Real.sqrt_pos.2 h1
  have b := Real.sqrt_pos.2 h2
  have h3 := h (√G / √F) (by positivity)
  have e1 : √G / √F * F = √F * √G := by
    nth_rewrite 2 [← Real.mul_self_sqrt hF]; field_simp
  have e2 : G / (√G / √F) = √F * √G := by
    nth_rewrite 1 [← Real.mul_self_sqrt hG]; field_simp
  rw [e1, e2] at h3
  linarith

/-- The matrix of one pair. -/
noncomputable def pr (u v : V) : Matrix V V ℝ := Matrix.single u v 1 + Matrix.single v u 1

lemma pr_sq {u v : V} (h : u ≠ v) : pr u v * pr u v = Matrix.single u u 1 + Matrix.single v v 1 := by
  simp [pr, Matrix.add_mul, Matrix.mul_add, h, h.symm]; rw [add_comm]

lemma qf_single (u v : V) (c : ℝ) (x : V → ℝ) : qf (Matrix.single u v c) x = c * x u * x v := by
  simp only [qf, dotProduct, mulVec]
  rw [sum_eq_single u, sum_eq_single v]
  · simp; ring
  · intro b _ hb; simp [Matrix.single_apply, hb.symm]
  · simp
  · intro b _ hb; rw [sum_eq_zero, mul_zero]; intro i _; simp [Matrix.single_apply, hb.symm]
  · simp

lemma qf_add (A B : Matrix V V ℝ) (x : V → ℝ) : qf (A + B) x = qf A x + qf B x := by
  simp only [qf, add_mulVec, dotProduct_add]

lemma qf_pr (u v : V) (x : V → ℝ) : qf (pr u v) x = 2 * (x u * x v) := by
  rw [pr, qf_add, qf_single, qf_single]; ring

/-- The matrix of a pair, inside `P × Q`. -/
noncomputable def AA (P Q : Finset V) (o : V → V → ℝ) (i : Pr V) : Matrix V V ℝ :=
  (if i.1 ∈ P ∧ i.2 ∈ Q then o i.1 i.2 else 0) • pr i.1 i.2

lemma sum_rect (P Q : Finset V) (h : V → V → ℝ) :
    ∑ i : Pr V, (if i.1 ∈ P ∧ i.2 ∈ Q then h i.1 i.2 else 0) = ∑ u ∈ P, ∑ v ∈ Q, h u v := by
  refine (sum_pr fun i => if i.1 ∈ P ∧ i.2 ∈ Q then h i.1 i.2 else 0).trans ?_
  simp only [ite_and]
  rw [← sum_subset (subset_univ P) fun u _ hu => by simp [hu]]
  exact sum_congr rfl fun u hu => by simp [hu]

noncomputable def EE (P Q : Finset V) (o : V → V → ℝ) (s : ℝ) : Finset (Pr V → Bool) :=
  {e | ∃ x, s * (x ⬝ᵥ x) < |qf (S (AA P Q o) e) x|}

lemma thin_norm {P Q : Finset V} (hPQ : Disjoint P Q) {D : ℝ} (hD : 0 < D) {p : ℕ} (hp : p ≠ 0) {o : V → V → ℝ}
    (o1 : ∀ u v, o u v ^ 2 = o u v) (row : ∀ u ∈ P, ∑ v ∈ Q, o u v ≤ D) (col : ∀ v ∈ Q, ∑ u ∈ P, o u v ≤ D) :
    (#(EE P Q o √(8 * p * D)) : ℝ) ≤
      Fintype.card V / 4 ^ p * 2 ^ Fintype.card (Pr V) := by
  refine bad_signs (ι := Pr V) (n := V) (fun _ => AA P Q o) (fun _ => True) (fun _ _ _ => rfl)
    (fun _ _ h => absurd trivial h) (fun _ i => ?_) hD (fun _ x => ?_) hp
  · unfold AA Matrix.IsSymm pr
    rw [transpose_smul, transpose_add, transpose_single, transpose_single, add_comm (single i.1 i.2 (1:ℝ))]
  have e1 : ∀ i, AA P Q o i * AA P Q o i = (if i.1 ∈ P ∧ i.2 ∈ Q then o i.1 i.2 else 0) •
      (Matrix.single i.1 i.1 1 + Matrix.single i.2 i.2 1) := by
    intro i; unfold AA; split_ifs with h
    · rw [Matrix.smul_mul, Matrix.mul_smul, pr_sq, smul_smul, ← sq, o1]
      rintro h1; exact Finset.disjoint_left.1 hPQ h.1 (h1 ▸ h.2)
    · simp
  have e2 : qf (∑ i, AA P Q o i * AA P Q o i) x =
      ∑ u ∈ P, (∑ v ∈ Q, o u v) * (x u * x u) + ∑ v ∈ Q, (∑ u ∈ P, o u v) * (x v * x v) := by
    rw [qf_sum]
    have : ∀ i, qf (AA P Q o i * AA P Q o i) x =
        if i.1 ∈ P ∧ i.2 ∈ Q then o i.1 i.2 * (x i.1 * x i.1 + x i.2 * x i.2) else 0 := by
      intro i; rw [e1, qf_smul, qf_add, qf_single, qf_single]; split_ifs <;> ring
    rw [sum_congr rfl fun i _ => this i, sum_rect P Q fun u v => o u v * (x u * x u + x v * x v)]
    simp only [mul_add, sum_add_distrib]
    rw [sum_comm (s := P) (t := Q) (f := fun u v => o u v * (x v * x v))]
    simp only [← sum_mul]
  rw [e2]
  have h1 : ∑ u ∈ P, (∑ v ∈ Q, o u v) * (x u * x u) ≤ ∑ u ∈ P, D * (x u * x u) :=
    sum_le_sum fun u hu => mul_le_mul_of_nonneg_right (row u hu) (mul_self_nonneg _)
  have h2 : ∑ v ∈ Q, (∑ u ∈ P, o u v) * (x v * x v) ≤ ∑ v ∈ Q, D * (x v * x v) :=
    sum_le_sum fun u hu => mul_le_mul_of_nonneg_right (col u hu) (mul_self_nonneg _)
  refine (add_le_add h1 h2).trans ?_
  rw [← sum_union hPQ, ← mul_sum]
  exact mul_le_mul_of_nonneg_left (sum_le_univ_sum_of_nonneg fun v => mul_self_nonneg _) hD.le

lemma bl_of_qf {P Q : Finset V} (hPQ : Disjoint P Q) {s : ℝ} {o : V → V → ℝ} {e : Pr V → Bool}
    (hq : ∀ x, |qf (S (AA P Q o) e) x| ≤ s * (x ⬝ᵥ x)) : Bl (fun u v => sg (e (u, v)) * o u v) P Q s := by
  have hq2 : ∀ x, qf (S (AA P Q o) e) x = 2 * ∑ u ∈ P, ∑ v ∈ Q, x u * (sg (e (u, v)) * o u v) * x v := by
    intro x
    have : ∀ i, qf (sg (e i) • AA P Q o i) x =
        if i.1 ∈ P ∧ i.2 ∈ Q then sg (e i) * o i.1 i.2 * (2 * (x i.1 * x i.2)) else 0 := by
      intro i; rw [qf_smul]; unfold AA; rw [qf_smul, qf_pr]; split_ifs <;> ring
    rw [S, qf_sum, sum_congr rfl fun i _ => this i]
    refine (sum_rect P Q fun u v => sg (e (u, v)) * o u v * (2 * (x u * x v))).trans ?_
    rw [mul_sum]
    refine sum_congr rfl fun u _ => ?_
    rw [mul_sum]; exact sum_congr rfl fun v _ => by ring
  intro f g
  refine scale (sum_nonneg fun _ _ => sq_nonneg _) (sum_nonneg fun _ _ => sq_nonneg _) ?_ fun t ht => ?_
  · rintro (h | h)
    · refine sum_eq_zero fun u hu => sum_eq_zero fun v _ => ?_
      have := (sum_eq_zero_iff_of_nonneg fun _ _ => sq_nonneg _).1 h u hu
      rw [pow_eq_zero_iff two_ne_zero |>.1 this]; ring
    · refine sum_eq_zero fun u _ => sum_eq_zero fun v hv => ?_
      have := (sum_eq_zero_iff_of_nonneg fun _ _ => sq_nonneg _).1 h v hv
      rw [pow_eq_zero_iff two_ne_zero |>.1 this]; ring
  · let x : V → ℝ := fun v => if v ∈ P then √t * f v else if v ∈ Q then g v / √t else 0
    have st := Real.sqrt_pos.2 ht
    have xP : ∀ v ∈ P, x v = √t * f v := fun v hv => by simp [x, hv]
    have xQ : ∀ v ∈ Q, x v = g v / √t := fun v hv => by
      have : v ∉ P := fun h => Finset.disjoint_left.1 hPQ h hv
      simp [x, hv, this]
    have h1 := hq x
    rw [hq2, abs_mul, abs_of_pos two_pos] at h1
    have h2 : ∑ u ∈ P, ∑ v ∈ Q, x u * (sg (e (u, v)) * o u v) * x v =
        ∑ u ∈ P, ∑ v ∈ Q, f u * (sg (e (u, v)) * o u v) * g v :=
      sum_congr rfl fun u hu => sum_congr rfl fun v hv => by rw [xP u hu, xQ v hv]; field_simp
    have h3 : x ⬝ᵥ x = t * ∑ u ∈ P, f u ^ 2 + (∑ v ∈ Q, g v ^ 2) / t := by
      have : x ⬝ᵥ x = ∑ v ∈ P ∪ Q, x v * x v := by
        refine (sum_subset (subset_univ _) fun v _ hv => ?_).symm
        simp only [mem_union, not_or] at hv
        simp [x, hv.1, hv.2]
      rw [this, sum_union hPQ, mul_sum, sum_div]
      congr 1
      · refine sum_congr rfl fun v hv => ?_
        rw [xP v hv, show √t * f v * (√t * f v) = √t * √t * f v ^ 2 by ring, Real.mul_self_sqrt ht.le]
      · refine sum_congr rfl fun v hv => ?_
        rw [xQ v hv, div_mul_div_comm, Real.mul_self_sqrt ht.le, sq]
    rw [h2, h3] at h1
    exact h1

/-- One step. -/
theorem thin_step {J : Type*} [Fintype J] (P Q : J → Finset V) (hPQ : ∀ a, Disjoint (P a) (Q a)) {D : J → ℝ}
    (hD : ∀ a, 0 < D a) {p : ℕ} (hp : p ≠ 0) (num : 2 * Fintype.card J * ((Fintype.card V : ℝ) / 4 ^ p) +
      2 * Fintype.card J * Fintype.card V * (2 * Real.exp (-(4 * p))) < 1)
    (o : V → V → ℝ) (o1 : ∀ u v, o u v ^ 2 = o u v) (row : ∀ a, ∀ u ∈ P a, ∑ v ∈ Q a, o u v ≤ D a)
    (col : ∀ a, ∀ v ∈ Q a, ∑ u ∈ P a, o u v ≤ D a) :
    ∃ e : Pr V → Bool, ∀ a, Bl (fun u v => sg (e (u, v)) * o u v) (P a) (Q a) √(8 * p * D a) ∧
      (∀ u ∈ P a, |∑ v ∈ Q a, sg (e (u, v)) * o u v| ≤ √(8 * p * D a)) ∧
      ∀ v ∈ Q a, |∑ u ∈ P a, sg (e (u, v)) * o u v| ≤ √(8 * p * D a) := by
  have o0 : ∀ u v, 0 ≤ o u v := fun u v => by rw [← o1]; positivity
  let r1 : J → V → Pr V → ℝ := fun a u i => if i.1 = u then if i.2 ∈ Q a then o i.1 i.2 else 0 else 0
  let r2 : J → V → Pr V → ℝ := fun a v i => if i.2 = v then if i.1 ∈ P a then o i.1 i.2 else 0 else 0
  let E1 : J → V → Finset (Pr V → Bool) := fun a u =>
    if u ∈ P a then ({e | √(8 * p * D a) < |∑ i, sg (e i) * r1 a u i|} : Finset (Pr V → Bool)) else ∅
  let E2 : J → V → Finset (Pr V → Bool) := fun a u =>
    if u ∈ Q a then ({e | √(8 * p * D a) < |∑ i, sg (e i) * r2 a u i|} : Finset (Pr V → Bool)) else ∅
  let E3 : J → Finset (Pr V → Bool) := fun a => EE (P a) (Q a) o √(8 * p * D a)
  have s1 : ∀ a u (h : V → V → ℝ), ∑ i : Pr V, (if i.1 = u then if i.2 ∈ Q a then h i.1 i.2 else 0 else 0) =
      ∑ v ∈ Q a, h u v := by
    intro a u h
    refine (sum_pr fun i => if i.1 = u then if i.2 ∈ Q a then h i.1 i.2 else 0 else 0).trans ?_
    rw [sum_eq_single u]
    · simp
    · intro b _ hb; simp [hb]
    · simp
  have s2 : ∀ a u (h : V → V → ℝ), ∑ i : Pr V, (if i.2 = u then if i.1 ∈ P a then h i.1 i.2 else 0 else 0) =
      ∑ v ∈ P a, h v u := by
    intro a u h
    refine (sum_pr' fun i => if i.2 = u then if i.1 ∈ P a then h i.1 i.2 else 0 else 0).trans ?_
    rw [sum_eq_single u]
    · simp
    · intro b _ hb; simp [hb]
    · simp
  set N := (2:ℝ) ^ Fintype.card (Pr V) with hN
  have N0 : 0 < N := by positivity
  have b1 : ∀ a u, (#(E1 a u) : ℝ) ≤ 2 * Real.exp (-(4 * p)) * N := by
    intro a u
    by_cases hu : u ∈ P a
    · simp only [E1, hu, if_true]
      refine bad_numbers' (r1 a u) ?_ p
      have : ∀ i, r1 a u i ^ 2 = r1 a u i := fun i => by simp only [r1]; split_ifs <;> simp [o1]
      simp only [this, r1, s1]; exact row a u hu
    · simp only [E1, hu, if_false, card_empty, Nat.cast_zero]; positivity
  have b2 : ∀ a u, (#(E2 a u) : ℝ) ≤ 2 * Real.exp (-(4 * p)) * N := by
    intro a u
    by_cases hu : u ∈ Q a
    · simp only [E2, hu, if_true]
      refine bad_numbers' (r2 a u) ?_ p
      have : ∀ i, r2 a u i ^ 2 = r2 a u i := fun i => by simp only [r2]; split_ifs <;> simp [o1]
      simp only [this, r2, s2]; exact col a u hu
    · simp only [E2, hu, if_false, card_empty, Nat.cast_zero]; positivity
  have b3 : ∀ a, (#(E3 a) : ℝ) ≤ Fintype.card V / 4 ^ p * N := by
    intro a
    exact thin_norm (hPQ a) (hD a) hp o1 (row a) (col a)
  obtain ⟨e, he1, he2, -, -, he5, -⟩ := avoid (K := Empty) (T := Empty) E1 E2 (fun _ => ∅) (fun _ => ∅) E3
    (fun _ => ∅) (f := fun _ => 0) (x := 2 * Real.exp (-(4 * p))) (z := Fintype.card V / 4 ^ p) (N := N)
    (by simp [hN]) b1 b2 (fun k => k.elim) (fun k => k.elim) b3 (fun a => by simp; positivity) (by
      simpa using num)
  refine ⟨e, fun a => ⟨?_, fun u hu => ?_, fun u hu => ?_⟩⟩
  · refine bl_of_qf (hPQ a) fun x => ?_
    by_contra h; push Not at h
    exact he5 a (mem_filter.2 ⟨mem_univ _, x, h⟩)
  · by_contra h; push Not at h
    refine he1 a u ?_
    simp only [E1, hu, if_true]
    refine mem_filter.2 ⟨mem_univ _, ?_⟩
    convert h using 2
    simp only [r1, mul_ite, mul_zero]
    exact s1 a u fun u v => sg (e (u, v)) * o u v
  · by_contra h; push Not at h
    refine he2 a u ?_
    simp only [E2, hu, if_true]
    refine mem_filter.2 ⟨mem_univ _, ?_⟩
    convert h using 2
    simp only [r2, mul_ite, mul_zero]
    exact s2 a u fun u v => sg (e (u, v)) * o u v

/-- All steps. -/
theorem thin_nat {J : Type*} [Fintype J] (P Q : J → Finset V) (hPQ : ∀ a, Disjoint (P a) (Q a)) {D : J → ℝ}
    (hD : ∀ a, 0 < D a) {p : ℕ} (hp : p ≠ 0) (num : 2 * Fintype.card J * ((Fintype.card V : ℝ) / 4 ^ p) +
      2 * Fintype.card J * Fintype.card V * (2 * Real.exp (-(4 * p))) < 1) (R : ℕ) :
    ∀ (m : V → V → ℕ), (∀ u v, m u v ≤ 2 ^ R) → (∀ a, ∀ u ∈ P a, (#{v ∈ Q a | m u v ≠ 0} : ℝ) ≤ D a) →
    (∀ a, ∀ v ∈ Q a, (#{u ∈ P a | m u v ≠ 0} : ℝ) ≤ D a) →
    ∃ b : V → V → ℕ, (∀ u v, b u v ≤ 1) ∧ (∀ u v, m u v = 0 → b u v = 0) ∧
      ∀ a, Bl (fun u v => b u v - m u v / 2 ^ R) (P a) (Q a) ((1 - 1 / 2 ^ R) * √(8 * p * D a)) ∧
        (∀ u ∈ P a, |∑ v ∈ Q a, ((b u v : ℝ) - m u v / 2 ^ R)| ≤ (1 - 1 / 2 ^ R) * √(8 * p * D a)) ∧
        ∀ v ∈ Q a, |∑ u ∈ P a, ((b u v : ℝ) - m u v / 2 ^ R)| ≤ (1 - 1 / 2 ^ R) * √(8 * p * D a) := by
  induction R with
  | zero =>
    intro m hm _ _
    refine ⟨m, fun u v => by simpa using hm u v, fun _ _ h => h, fun a => ⟨fun f g => ?_, fun u _ => ?_, fun v _ => ?_⟩⟩
      <;> simp
  | succ R ih =>
    intro m hm row col
    let o : V → V → ℝ := fun u v => if m u v % 2 = 1 then 1 else 0
    have oc : ∀ (A : Finset V) (f : V → ℕ), ∑ v ∈ A, (if f v % 2 = 1 then (1:ℝ) else 0) ≤ #{v ∈ A | f v ≠ 0} := by
      intro A f
      rw [sum_boole]; gcongr with v _
      intro h h0; rw [h0] at h; simp at h
    obtain ⟨e, he⟩ := thin_step P Q hPQ hD hp num o (fun u v => by simp only [o]; split_ifs <;> norm_num)
      (fun a u hu => (oc (Q a) (m u)).trans (row a u hu))
      (fun a v hv => (oc (P a) fun u => m u v).trans (col a v hv))
    let m' : V → V → ℕ := fun u v => if m u v % 2 = 1 then (if e (u, v) then m u v / 2 + 1 else m u v / 2) else m u v / 2
    have m0 : ∀ u v, m u v = 0 → m' u v = 0 := fun u v h => by simp [m', h]
    have mm : ∀ u v, (m' u v : ℝ) = (m u v + sg (e (u, v)) * o u v) / 2 := by
      intro u v
      have h1 := Nat.div_add_mod (m u v) 2
      have h1' : (2:ℝ) * (m u v / 2 : ℕ) + (m u v % 2 : ℕ) = m u v := by exact_mod_cast h1
      rcases Nat.mod_two_eq_zero_or_one (m u v) with h2 | h2
      · simp only [m', o, h2]; rw [h2] at h1'; push_cast at h1' ⊢; simp; linarith
      · rw [h2] at h1'; push_cast at h1'
        cases h3 : e (u, v) <;> simp only [m', o, h2, h3, sg, if_true, Bool.false_eq_true, if_false] <;>
          push_cast <;> linarith
    have sub : ∀ A : Finset V, ∀ f g : V → ℕ, (∀ v, f v = 0 → g v = 0) → #{v ∈ A | g v ≠ 0} ≤ #{v ∈ A | f v ≠ 0} := by
      intro A f g h; exact card_le_card fun v hv => mem_filter.2 ⟨(mem_filter.1 hv).1, fun h2 => (mem_filter.1 hv).2 (h v h2)⟩
    obtain ⟨b, b1, b2, b3⟩ := ih m' (fun u v => by
        have h1 := hm u v
        rw [pow_succ] at h1
        simp only [m']; split_ifs <;> omega)
      (fun a u hu => (Nat.cast_le.2 (sub _ _ _ (m0 u))).trans (row a u hu))
      (fun a v hv => (Nat.cast_le.2 (sub _ _ _ fun u => m0 u v)).trans (col a v hv))
    have key : ∀ u v, (b u v : ℝ) - m u v / 2 ^ (R + 1) =
        ((b u v : ℝ) - m' u v / 2 ^ R) + 1 / 2 ^ (R + 1) * (sg (e (u, v)) * o u v) := by
      intro u v; rw [mm, pow_succ]; field_simp; ring
    have num2 : ∀ s : ℝ, (1 - 1 / 2 ^ (R + 1)) * s = (1 - 1 / 2 ^ R) * s + 1 / 2 ^ (R + 1) * s := by
      intro s; rw [pow_succ]; field_simp; ring
    have c0 : (0:ℝ) ≤ 1 / 2 ^ (R + 1) := by positivity
    refine ⟨b, b1, fun u v h => b2 u v (m0 u v h), fun a => ?_⟩
    obtain ⟨h1, h2, h3⟩ := b3 a
    obtain ⟨g1, g2, g3⟩ := he a
    rw [num2]
    refine ⟨h1.add (g1.smul c0 fun _ _ => rfl) key, fun u hu => ?_, fun v hv => ?_⟩
    · simp only [key, sum_add_distrib, ← mul_sum]
      refine (abs_add_le _ _).trans (add_le_add (h2 u hu) ?_)
      rw [abs_mul, abs_of_nonneg c0]; exact mul_le_mul_of_nonneg_left (g2 u hu) c0
    · simp only [key, sum_add_distrib, ← mul_sum]
      refine (abs_add_le _ _).trans (add_le_add (h3 v hv) ?_)
      rw [abs_mul, abs_of_nonneg c0]; exact mul_le_mul_of_nonneg_left (g3 v hv) c0

lemma bl_small {M : V → V → ℝ} {P Q : Finset V} {ε : ℝ} (h : ∀ u v, |M u v| ≤ ε) (hε : ε * Fintype.card V ≤ 1) :
    Bl M P Q 1 := by
  intro f g
  rcases isEmpty_or_nonempty V with hV | ⟨⟨v0⟩⟩
  · simp [Finset.eq_empty_of_isEmpty]
  have ε0 : 0 ≤ ε := (abs_nonneg _).trans (h v0 v0)
  have cs : ∀ (A : Finset V) (f : V → ℝ), ∑ x ∈ A, |f x| ≤ √(Fintype.card V) * √(∑ x ∈ A, f x ^ 2) := by
    intro A f
    rw [← Real.sqrt_mul (Nat.cast_nonneg _)]
    refine Real.le_sqrt_of_sq_le ?_
    have := sq_sum_le_card_mul_sum_sq (s := A) (f := fun x => |f x|)
    simp only [sq_abs] at this
    refine this.trans (mul_le_mul_of_nonneg_right ?_ (sum_nonneg fun _ _ => sq_nonneg _))
    exact_mod_cast card_le_univ A
  calc _ ≤ ∑ x ∈ P, ∑ y ∈ Q, |f x| * ε * |g y| := by
        refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun x _ => (abs_sum_le_sum_abs _ _).trans
          (sum_le_sum fun y _ => ?_))
        rw [abs_mul, abs_mul]
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (h x y) (abs_nonneg _)) (abs_nonneg _)
    _ = ε * ((∑ x ∈ P, |f x|) * ∑ y ∈ Q, |g y|) := by
        rw [sum_mul_sum, mul_sum]
        refine sum_congr rfl fun x _ => ?_
        rw [mul_sum]; exact sum_congr rfl fun y _ => by ring
    _ ≤ ε * ((√(Fintype.card V) * √(∑ x ∈ P, f x ^ 2)) * (√(Fintype.card V) * √(∑ y ∈ Q, g y ^ 2))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul (cs _ _) (cs _ _) (sum_nonneg fun _ _ => abs_nonneg _)
          (by positivity)) ε0
    _ = ε * (√(Fintype.card V) * √(Fintype.card V)) * (√(∑ x ∈ P, f x ^ 2) * √(∑ y ∈ Q, g y ^ 2)) := by ring
    _ ≤ _ := by
        rw [Real.mul_self_sqrt (Nat.cast_nonneg _)]
        exact mul_le_mul_of_nonneg_right hε (by positivity)

/-- **Choice of the edges.** -/
theorem thin {J : Type*} [Fintype J] (P Q : J → Finset V) (hPQ : ∀ a, Disjoint (P a) (Q a)) {D : J → ℝ}
    (hD : ∀ a, 0 < D a) {p : ℕ} (hp : p ≠ 0) (num : 2 * Fintype.card J * ((Fintype.card V : ℝ) / 4 ^ p) +
      2 * Fintype.card J * Fintype.card V * (2 * Real.exp (-(4 * p))) < 1)
    (w : V → V → ℝ) (w0 : ∀ u v, 0 ≤ w u v) (w1 : ∀ u v, w u v ≤ 1)
    (row : ∀ a, ∀ u ∈ P a, (#{v ∈ Q a | w u v ≠ 0} : ℝ) ≤ D a)
    (col : ∀ a, ∀ v ∈ Q a, (#{u ∈ P a | w u v ≠ 0} : ℝ) ≤ D a) :
    ∃ b : V → V → Prop, (∀ u v, b u v → w u v ≠ 0) ∧
      ∀ a, Bl (fun u v => (if b u v then 1 else 0) - w u v) (P a) (Q a) (√(8 * p * D a) + 1) ∧
        (∀ u ∈ P a, |(#{v ∈ Q a | b u v} : ℝ) - ∑ v ∈ Q a, w u v| ≤ √(8 * p * D a) + 1) ∧
        ∀ v ∈ Q a, |(#{u ∈ P a | b u v} : ℝ) - ∑ u ∈ P a, w u v| ≤ √(8 * p * D a) + 1 := by
  set n := Fintype.card V with hn
  let R := n
  have hR : (n:ℝ) ≤ 2 ^ R := by exact_mod_cast (Nat.lt_two_pow_self (n := n)).le
  have R0 : (0:ℝ) < 2 ^ R := by positivity
  let m : V → V → ℕ := fun u v => ⌊2 ^ R * w u v⌋₊
  have m0 : ∀ u v, w u v = 0 → m u v = 0 := fun u v h => by simp [m, h]
  have mle : ∀ u v, m u v ≤ 2 ^ R := by
    intro u v
    refine Nat.floor_le_of_le ?_
    push_cast; nlinarith [w1 u v]
  have sub : ∀ A : Finset V, ∀ (f : V → ℝ) (g : V → ℕ), (∀ v, f v = 0 → g v = 0) →
      #{v ∈ A | g v ≠ 0} ≤ #{v ∈ A | f v ≠ 0} := by
    intro A f g h; exact card_le_card fun v hv => mem_filter.2 ⟨(mem_filter.1 hv).1, fun h2 => (mem_filter.1 hv).2 (h v h2)⟩
  obtain ⟨b, b1, b2, b3⟩ := thin_nat P Q hPQ hD hp num R m mle
    (fun a u hu => (Nat.cast_le.2 (sub _ _ _ (m0 u))).trans (row a u hu))
    (fun a v hv => (Nat.cast_le.2 (sub _ _ _ fun u => m0 u v)).trans (col a v hv))
  have er : ∀ u v, |(m u v : ℝ) / 2 ^ R - w u v| ≤ 1 / 2 ^ R := by
    intro u v
    have h1 := Nat.floor_le (mul_nonneg R0.le (w0 u v))
    have h2 := Nat.lt_floor_add_one (2 ^ R * w u v)
    have e : (m u v : ℝ) / 2 ^ R - w u v = (m u v - 2 ^ R * w u v) / 2 ^ R := by field_simp
    rw [e, abs_div, abs_of_pos R0]
    gcongr
    rw [abs_le]; constructor <;> simp only [m] <;> linarith
  have ern : 1 / 2 ^ R * (n:ℝ) ≤ 1 := by rw [one_div_mul_eq_div, div_le_one R0]; exact hR
  have sm : ∀ (A : Finset V) (f : V → ℝ), (∀ v, |f v| ≤ 1 / 2 ^ R) → |∑ v ∈ A, f v| ≤ 1 := by
    intro A f h
    refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum fun v _ => h v).trans ?_)
    rw [sum_const, nsmul_eq_mul, mul_comm]
    refine le_trans (mul_le_mul_of_nonneg_left ?_ (by positivity)) ern
    exact_mod_cast card_le_univ A
  obtain ⟨q, hq⟩ : ∃ q : V → V → Prop, ∀ u v, q u v ↔ b u v ≠ 0 := ⟨_, fun _ _ => Iff.rfl⟩
  have bb : ∀ u v, (if q u v then (1:ℝ) else 0) = b u v := by
    intro u v; have := b1 u v
    by_cases h : q u v
    · rw [if_pos h]; have := (hq u v).1 h; have : b u v = 1 := by omega
      rw [this]; simp
    · rw [if_neg h]; have : b u v = 0 := by by_contra h2; exact h ((hq u v).2 h2)
      rw [this]; simp
  have le1 : ∀ s : ℝ, 0 ≤ s → (1 - 1 / 2 ^ R) * s ≤ s := by
    intro s hs; have : (0:ℝ) ≤ 1 / 2 ^ R * s := by positivity
    linarith
  refine ⟨q, fun u v h h0 => (hq u v).1 h (b2 u v (m0 u v h0)), fun a => ?_⟩
  obtain ⟨h1, h2, h3⟩ := b3 a
  have s0 := Real.sqrt_nonneg (8 * p * D a)
  refine ⟨?_, fun u hu => ?_, fun v hv => ?_⟩
  · have h4 : Bl (fun u v => (b u v : ℝ) - m u v / 2 ^ R) (P a) (Q a) √(8 * p * D a) := fun f g =>
      (h1 f g).trans (mul_le_mul_of_nonneg_right (le1 _ s0) (by positivity))
    exact h4.add (bl_small er ern) fun u v => by rw [bb]; ring
  · have e : (#{v ∈ Q a | q u v} : ℝ) - ∑ v ∈ Q a, w u v =
        ∑ v ∈ Q a, ((b u v : ℝ) - m u v / 2 ^ R) + ∑ v ∈ Q a, ((m u v : ℝ) / 2 ^ R - w u v) := by
      rw [← sum_boole, ← sum_add_distrib, ← sum_sub_distrib]
      exact sum_congr rfl fun v _ => by rw [bb]; ring
    rw [e]
    exact (abs_add_le _ _).trans (add_le_add ((h2 u hu).trans (le1 _ s0)) (sm _ _ fun v => er u v))
  · have e : (#{u ∈ P a | q u v} : ℝ) - ∑ u ∈ P a, w u v =
        ∑ u ∈ P a, ((b u v : ℝ) - m u v / 2 ^ R) + ∑ u ∈ P a, ((m u v : ℝ) / 2 ^ R - w u v) := by
      rw [← sum_boole, ← sum_add_distrib, ← sum_sub_distrib]
      exact sum_congr rfl fun u _ => by rw [bb]; ring
    rw [e]
    exact (abs_add_le _ _).trans (add_le_add ((h3 v hv).trans (le1 _ s0)) (sm _ _ fun u => er u v))

end VT

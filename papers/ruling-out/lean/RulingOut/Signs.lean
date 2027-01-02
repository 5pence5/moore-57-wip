import Mathlib

/-!
# Theorem 7.1, for every odd degree
-/

open Matrix

namespace RulingOut
variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

/-- The unit matrix on an edge, symmetrised. -/
def edgeMat (u v : V) : Matrix V V (ZMod 2) := Matrix.single u v 1 + Matrix.single v u 1

omit [Fintype V] in
theorem edgeMat_symm (u v : V) : (edgeMat u v)ᵀ = edgeMat u v := by
  rw [edgeMat, transpose_add, transpose_single, transpose_single, add_comm]

omit [Fintype V] in
theorem edgeMat_supp {u v : V} (h : G.Adj u v) {p q : V} (hpq : ¬ G.Adj p q) : edgeMat u v p q = 0 := by
  rw [edgeMat, Matrix.add_apply, Matrix.single_apply, Matrix.single_apply]
  rw [ite_eq_right (by rintro ⟨rfl, rfl⟩; exact hpq h), ite_eq_right (by rintro ⟨rfl, rfl⟩; exact hpq h.symm),
    add_zero]

theorem edgeMat_row (u v p : V) : ∑ q, edgeMat u v p q = (if u = p then 1 else 0) + if v = p then 1 else 0 := by
  simp only [edgeMat, Matrix.add_apply, Matrix.single_apply, Finset.sum_add_distrib, ite_and]
  congr 1 <;> split_ifs <;> simp

/-- Every vector of even weight is the row-sum vector of a symmetric matrix supported on edges. -/
theorem exists_symm {n k : ℕ} (h : G.IsSRGWith n k 0 1) (ρ : V → ZMod 2) (hρ : ∑ p, ρ p = 0) :
    ∃ S : Matrix V V (ZMod 2), Sᵀ = S ∧ (∀ p q, ¬ G.Adj p q → S p q = 0) ∧ ∀ p, ∑ q, S p q = ρ p := by
  rcases isEmpty_or_nonempty V with hV | ⟨⟨r⟩⟩
  · exact ⟨0, rfl, fun p => hV.elim p, fun p => hV.elim p⟩
  have two : ∀ a : ZMod 2, a + a = 0 := by decide
  have path : ∀ p, ∃ S : Matrix V V (ZMod 2), Sᵀ = S ∧ (∀ a b, ¬ G.Adj a b → S a b = 0) ∧
      ∀ a, ∑ b, S a b = (if p = a then 1 else 0) + if r = a then 1 else 0 := by
    intro p
    by_cases hp : p = r
    · subst hp
      exact ⟨0, rfl, fun _ _ _ => rfl, fun a => by rw [two]; simp⟩
    by_cases ha : G.Adj p r
    · exact ⟨_, edgeMat_symm p r, fun _ _ => edgeMat_supp ha, edgeMat_row p r⟩
    have hc := h.of_not_adj hp ha
    obtain ⟨⟨w, hw⟩⟩ := Fintype.card_pos_iff.1 (by rw [hc]; exact one_pos)
    rw [SimpleGraph.mem_commonNeighbors] at hw
    refine ⟨edgeMat p w + edgeMat w r, by rw [transpose_add, edgeMat_symm, edgeMat_symm], fun a b hab => ?_,
      fun a => ?_⟩
    · rw [Matrix.add_apply, edgeMat_supp hw.1 hab, edgeMat_supp hw.2.symm hab, add_zero]
    · simp only [Matrix.add_apply, Finset.sum_add_distrib, edgeMat_row]
      linear_combination two (if w = a then 1 else 0)
  choose S h1 h2 h3 using path
  refine ⟨∑ p, ρ p • S p, ?_, fun a b hab => ?_, fun a => ?_⟩
  · rw [transpose_sum]; exact Finset.sum_congr rfl fun p _ => by rw [transpose_smul, h1]
  · rw [Matrix.sum_apply]
    exact Finset.sum_eq_zero fun p _ => by rw [Matrix.smul_apply, h2 p a b hab, smul_zero]
  · simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
    rw [Finset.sum_comm]
    simp only [← Finset.mul_sum, h3, mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, hρ]
    simp

/-- **Theorem 7.1.** Let `G` be a Moore graph of odd degree, and let `x` have odd weight. There is an
assignment of signs `X` that satisfies the two sign identities. With `C = A X + X A` on edges:
* `C u v = 1 + x u + x v` on every edge, so the sum of `C` around any pentagon is 1 (`pentagon`);
* `(A X + X A + X) p q = C w p + C w q` if `w` is the common neighbour of `p` and `q`;
* `X p q + X q s + X s p = 0` for any three neighbours of a vertex. -/
theorem signs {k : ℕ} (h : G.IsSRGWith (k ^ 2 + 1) k 0 1) (hk : Odd k) (x : V → ZMod 2)
    (hx : ∑ v, x v = 1) :
    ∃ X : Matrix V V (ZMod 2), Xᵀ = X ∧ (∀ p, X p p = 0) ∧ (∀ p q, G.Adj p q → X p q = 0) ∧
      (∀ u v, G.Adj u v → (G.adjMatrix (ZMod 2) * X + X * G.adjMatrix (ZMod 2)) u v = 1 + x u + x v) ∧
      (∀ p q w, p ≠ q → G.Adj w p → G.Adj w q →
        (G.adjMatrix (ZMod 2) * X + X * G.adjMatrix (ZMod 2) + X) p q =
          (G.adjMatrix (ZMod 2) * X + X * G.adjMatrix (ZMod 2)) w p +
          (G.adjMatrix (ZMod 2) * X + X * G.adjMatrix (ZMod 2)) w q) ∧
      ∀ w p q s, p ≠ q → q ≠ s → s ≠ p → G.Adj w p → G.Adj w q → G.Adj w s →
        X p q + X q s + X s p = 0 := by
  have two : ∀ a : ZMod 2, a + a = 0 := by decide
  have twoM : ∀ M : Matrix V V (ZMod 2), M + M = 0 := fun M => by ext i j; exact two _
  have hk1 : (k : ZMod 2) = 1 := (ZMod.natCast_eq_one_iff_odd).2 hk
  let A := G.adjMatrix (ZMod 2)
  let J : Matrix V V (ZMod 2) := of fun _ _ => 1
  let D := diagonal x
  have As : Aᵀ = A := G.transpose_adjMatrix
  have Js : Jᵀ = J := rfl
  have Ds : Dᵀ = D := diagonal_transpose x
  -- an orientation of the graph, with an odd number of edges
  let e := Fintype.equivFin V
  let O : Matrix V V (ZMod 2) := of fun u v => if G.Adj u v ∧ e u < e v then 1 else 0
  have hO : O + Oᵀ = A := by
    ext u v
    simp only [O, Matrix.add_apply, transpose_apply, of_apply, A, SimpleGraph.adjMatrix_apply, G.adj_comm v u]
    by_cases ha : G.Adj u v
    · rcases lt_or_gt_of_ne (e.injective.ne ha.ne) with h' | h' <;> simp [ha, h', h'.not_gt]
    · simp [ha]
  have hOt : ∑ p, ∑ q, O p q = 1 := by
    let o : V → V → ℕ := fun u v => if G.Adj u v ∧ e u < e v then 1 else 0
    have h1 : ∑ p, ∑ q, (o p q + o q p) = (k ^ 2 + 1) * k := by
      rw [← h.card, ← smul_eq_mul, ← Finset.card_univ, ← Finset.sum_const]
      refine Finset.sum_congr rfl fun p _ => ?_
      rw [← h.regular p, ← G.card_neighborFinset_eq_degree, G.neighborFinset_eq_filter, Finset.card_filter]
      refine Finset.sum_congr rfl fun q _ => ?_
      simp only [o, G.adj_comm q p]
      by_cases ha : G.Adj p q
      · rcases lt_or_gt_of_ne (e.injective.ne ha.ne) with h' | h' <;> simp [ha, h', h'.not_gt]
      · simp [ha]
    have h2 : 2 * ∑ p, ∑ q, o p q = (k ^ 2 + 1) * k := by
      rw [← h1]; simp only [Finset.sum_add_distrib]
      rw [Finset.sum_comm (f := fun p q => o q p)]; ring
    have h3 : Odd (∑ p, ∑ q, o p q) := by
      obtain ⟨a, rfl⟩ := hk
      refine ⟨2 * a ^ 3 + 3 * a ^ 2 + 2 * a, ?_⟩
      have : 2 * ∑ p, ∑ q, o p q = 2 * (2 * (2 * a ^ 3 + 3 * a ^ 2 + 2 * a) + 1) := by rw [h2]; ring
      omega
    have h4 := (ZMod.natCast_eq_one_iff_odd).2 h3
    rw [← h4]; push_cast
    exact Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => by simp [O, o]
  have Ak : ∀ p, ∑ q, A p q = 1 := fun p => by
    simp only [A, SimpleGraph.adjMatrix_apply, Finset.sum_boole, ← G.neighborFinset_eq_filter,
      G.card_neighborFinset_eq_degree, h.regular p, hk1]
  let Γ₀ := O + D * A
  have hΓ₀ : ∀ p q, Γ₀ p q = O p q + x p * A p q := fun p q => by
    rw [show Γ₀ p q = O p q + (D * A) p q from rfl, diagonal_mul]
  obtain ⟨S, S1, S2, S3⟩ := exists_symm h (fun p => ∑ q, Γ₀ p q) (by
    simp only [hΓ₀, Finset.sum_add_distrib, hOt, ← Finset.mul_sum, Ak, mul_one, hx]; exact two 1)
  let Γ := Γ₀ + S
  have gJ : Γ * J = 0 := by
    ext p q
    rw [Matrix.mul_apply]
    simp only [J, of_apply, mul_one, Γ, Matrix.add_apply Γ₀ S, Finset.sum_add_distrib, S3]
    exact two _
  have gs : ∀ p q, ¬ G.Adj p q → Γ p q = 0 := fun p q hpq => by
    rw [show Γ p q = Γ₀ p q + S p q from rfl, S2 p q hpq, hΓ₀, show A p q = 0 from by simp [A, hpq], show O p q = 0 from by simp [O, hpq]]
    ring
  have gC : Γ + Γᵀ = A + D * A + A * D := by
    have t := twoM S
    simp only [Γ, Γ₀, transpose_add, transpose_mul, S1, As, Ds]
    linear_combination (norm := abel) hO + t
  have AA : A * A = A + J := by
    have h1 := h.matrix_eq (α := ZMod 2)
    have h2 : Gᶜ.adjMatrix (ZMod 2) = J + 1 + A := by
      ext i j
      simp only [J, A, Matrix.add_apply, of_apply, Matrix.one_apply, SimpleGraph.adjMatrix_apply,
        SimpleGraph.compl_adj]
      by_cases hij : i = j
      · subst hij; simp; decide
      · by_cases ha : G.Adj i j <;> simp [hij, ha]; decide
    rw [pow_two, h2, zero_smul, one_smul, ← Nat.cast_smul_eq_nsmul (ZMod 2), hk1, one_smul] at h1
    linear_combination (norm := abel) h1 + twoM 1
  have AJ : A * J = J := by
    ext p q; rw [Matrix.mul_apply]; simp only [J, of_apply, mul_one, Ak]
  have JA : J * A = J := by
    have := congrArg transpose AJ
    rwa [transpose_mul, As, Js] at this
  let X := A * Γ + Γᵀ * A
  have Xs : Xᵀ = X := by
    simp only [X, transpose_add, transpose_mul, transpose_transpose, As]; exact add_comm _ _
  -- the identity
  have main : A * X + X * A + X = A + J * D + D * J := by
    have gJ' : J * Γᵀ = 0 := by rw [← Js, ← transpose_mul, gJ, transpose_zero]
    have e1 : J * Γ = J + J * D * A + J * D := by
      have := congrArg (J * ·) gC
      simp only [mul_add, gJ', add_zero, ← mul_assoc, JA] at this; exact this
    have e2 : Γᵀ * J = J + D * J + A * D * J := by
      have := congrArg (· * J) gC
      simp only [add_mul, gJ, zero_add, mul_assoc, AJ] at this; rw [this, mul_assoc]
    have e3 : A * Γ * A + A * Γᵀ * A = A + A * D * J + J * D * A := by
      have h1 : A * Γ * A + A * Γᵀ * A = A * (Γ + Γᵀ) * A := by rw [mul_add A Γ Γᵀ, add_mul]
      have h2 : A * A * A = A := by
        rw [AA, add_mul, AA, JA]; linear_combination (norm := abel) twoM J
      have h3 : A * (D * A) * A = A * D * A + A * D * J := by
        rw [mul_assoc, mul_assoc D, AA, mul_add, mul_add, mul_assoc, mul_assoc]
      have h4 : A * (A * D) * A = A * D * A + J * D * A := by
        rw [← mul_assoc A A, AA, add_mul, add_mul]
      rw [h1, gC, mul_add, mul_add, add_mul, add_mul, h2, h3, h4]
      linear_combination (norm := abel) twoM (A * D * A)
    have e4 : A * X = A * Γ + J * Γ + A * Γᵀ * A := by
      simp only [X, mul_add, ← mul_assoc, AA, add_mul]
    have e5 : X * A = A * Γ * A + Γᵀ * A + Γᵀ * J := by
      simp only [X, add_mul, mul_assoc, AA, mul_add]; abel
    rw [e4, e5, e1, e2, show X = A * Γ + Γᵀ * A from rfl]
    linear_combination (norm := abel) e3 + twoM (A * Γ) + twoM (Γᵀ * A) + twoM J + twoM (J * D * A) +
      twoM (A * D * J)
  have mainE : ∀ p q, (A * X + X * A) p q + X p q = A p q + x q + x p := fun p q => by
    have := congrFun (congrFun main p) q
    rw [Matrix.add_apply, Matrix.add_apply _ (D * J), Matrix.add_apply A, mul_diagonal, diagonal_mul] at this
    rw [this]; simp [J]
  -- entries of `X`
  have Xe : ∀ p q, X p q = ∑ w, A p w * Γ w q + ∑ w, A q w * Γ w p := fun p q => by
    rw [show X p q = (A * Γ) p q + (Γᵀ * A) p q from rfl, Matrix.mul_apply, Matrix.mul_apply]; congr 1
    refine Finset.sum_congr rfl fun w _ => ?_
    rw [transpose_apply, mul_comm, show A w q = A q w from congrFun (congrFun As q) w]
  have uniq : ∀ p q w w', p ≠ q → G.Adj w p → G.Adj w q → G.Adj p w' → G.Adj w' q → w' = w := by
    intro p q w w' hpq h1 h2 h3 h4
    have hc : Fintype.card (G.commonNeighbors p q) ≤ 1 := by
      by_cases ha : G.Adj p q
      · rw [h.of_adj p q ha]; exact zero_le_one
      · rw [h.of_not_adj hpq ha]
    exact congrArg Subtype.val (Fintype.card_le_one_iff.1 hc
      ⟨w', (SimpleGraph.mem_commonNeighbors _).2 ⟨h3, h4.symm⟩⟩
      ⟨w, (SimpleGraph.mem_commonNeighbors _).2 ⟨h1.symm, h2.symm⟩⟩)
  have half : ∀ p q w, p ≠ q → G.Adj w p → G.Adj w q → ∑ w', A p w' * Γ w' q = Γ w q := by
    intro p q w hpq h1 h2
    rw [Finset.sum_eq_single w]
    · rw [show A p w = 1 by simp [A, h1.symm], one_mul]
    · intro w' _ hne
      by_cases h3 : G.Adj p w'
      · by_cases h4 : G.Adj w' q
        · exact absurd (uniq p q w w' hpq h1 h2 h3 h4) hne
        · rw [gs _ _ h4, mul_zero]
      · rw [show A p w' = 0 by simp [A, h3], zero_mul]
    · exact fun hh => absurd (Finset.mem_univ w) hh
  have Xw : ∀ p q w, p ≠ q → G.Adj w p → G.Adj w q → X p q = Γ w q + Γ w p := fun p q w hpq h1 h2 => by
    rw [Xe, half p q w hpq h1 h2, half q p w hpq.symm h2 h1]
  have Xa : ∀ p q, G.Adj p q → X p q = 0 := by
    have z : ∀ p q, G.Adj p q → ∑ w, A p w * Γ w q = 0 := fun p q ha => by
      refine Finset.sum_eq_zero fun w _ => ?_
      by_cases h3 : G.Adj p w
      · by_cases h4 : G.Adj w q
        · have hc := h.of_adj p q ha
          exact absurd hc (Fintype.card_pos_iff.2
            ⟨⟨w, (SimpleGraph.mem_commonNeighbors _).2 ⟨h3, h4.symm⟩⟩⟩).ne'
        · rw [gs _ _ h4, mul_zero]
      · rw [show A p w = 0 by simp [A, h3], zero_mul]
    exact fun p q ha => by rw [Xe, z p q ha, z q p ha.symm, add_zero]
  have edge : ∀ u v, G.Adj u v → (A * X + X * A) u v = 1 + x u + x v := fun u v ha => by
    have := mainE u v
    rw [Xa u v ha, add_zero, show A u v = 1 by simp [A, ha]] at this
    rw [this]; ring
  refine ⟨X, Xs, fun p => by rw [Xe]; exact two _, Xa, edge, fun p q w hpq h1 h2 => ?_,
    fun w p q s h1 h2 h3 hp hq hs => ?_⟩
  · have na : ¬ G.Adj p q := fun ha => by
      have hc := h.of_adj p q ha
      exact absurd hc (Fintype.card_pos_iff.2
        ⟨⟨w, (SimpleGraph.mem_commonNeighbors _).2 ⟨h1.symm, h2.symm⟩⟩⟩).ne'
    rw [Matrix.add_apply]
    refine (mainE p q).trans ?_
    rw [show A p q = 0 by simp [A, na]]
    refine Eq.trans ?_ (congrArg₂ (· + ·) (edge w p h1) (edge w q h2)).symm
    linear_combination -two 1 - two (x w)
  · rw [Xw p q w h1 hp hq, Xw q s w h2 hq hs, Xw s p w h3 hs hp]
    linear_combination two (Γ w q) + two (Γ w p) + two (Γ w s)

/-- If `C u v = 1 + x u + x v` on edges, then `C` has sum 1 around every pentagon. -/
theorem pentagon {V : Type*} {G : SimpleGraph V} {C : Matrix V V (ZMod 2)} {x : V → ZMod 2}
    (hC : ∀ u v, G.Adj u v → C u v = 1 + x u + x v) {a b c d e : V} (h1 : G.Adj a b) (h2 : G.Adj b c)
    (h3 : G.Adj c d) (h4 : G.Adj d e) (h5 : G.Adj e a) : C a b + C b c + C c d + C d e + C e a = 1 := by
  rw [hC _ _ h1, hC _ _ h2, hC _ _ h3, hC _ _ h4, hC _ _ h5]
  generalize x a = a, x b = b, x c = c, x d = d, x e = e
  revert a b c d e; decide

end RulingOut

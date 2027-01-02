import Finished.Cover

/-!
# Repair with an integer left inverse in place of private neighbours

The private neighbours of `repair` are used only through one consequence: for each `h ∈ Q` there
is an integer combination `ℓ h` of vertices outside `Q` whose neighbourhood, restricted to `Q`, is
exactly `h`. That is, the adjacency matrix from `Q` to the outside is onto `ℤ^Q`.
-/

namespace Finished

open Finset SimpleGraph Classical Matrix

set_option linter.unusedSectionVars false

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} {k : ℕ}

/-- **Theorem (repair, general form).** Let `Q` meet every pair at which the Moore rule fails, and
suppose that for every `h ∈ Q` some integer combination `ℓ h` of vertices outside `Q` has exactly
`h` as its neighbourhood in `Q`. Then there is a Moore graph of degree `k` on the same vertices
with the same edges, except for edges inside `Q`. -/
theorem repair_int (hr : G.IsRegularOfDegree k) (hn : Fintype.card V = k ^ 2 + 1) (Q : Finset V)
    (hQ : ∀ x, x ∉ Q → ∀ y, y ∉ Q → M G k x y = 0) (ℓ : V → V → ℤ)
    (hℓ0 : ∀ h ∈ Q, ∀ w ∈ Q, ℓ h w = 0)
    (hℓ : ∀ h ∈ Q, ∀ z ∈ Q, ∑ w, a G z w * ℓ h w = if z = h then 1 else 0) :
    ∃ H : SimpleGraph V, H.IsRegularOfDegree k ∧ (∀ x, Fin H x) ∧
      ∀ x y, x ∉ Q ∨ y ∉ Q → (H.Adj x y ↔ G.Adj x y) := by
  -- `Mℓ h` vanishes outside `Q`
  have Ml0 : ∀ h ∈ Q, ∀ z, z ∉ Q → ∑ w, M G k z w * ℓ h w = 0 := by
    intro h hh z hz
    refine sum_eq_zero fun w _ => ?_
    by_cases hw : w ∈ Q
    · rw [hℓ0 h hh w hw, mul_zero]
    · rw [hQ z hz w hw, zero_mul]
  let E : V → V → ℤ := fun h z => if h ∈ Q ∧ z ∈ Q then ∑ w, M G k z w * ℓ h w else 0
  have E0 : ∀ x y, x ∉ Q ∨ y ∉ Q → E x y = 0 := by
    intro x y h; simp only [E]; rw [ite_eq_right (by tauto)]
  have EM : ∀ h ∈ Q, ∀ z, E h z = ∑ w, M G k z w * ℓ h w := by
    intro h hh z
    by_cases hz : z ∈ Q
    · simp only [E]; rw [ite_eq_left ⟨hh, hz⟩]
    · rw [E0 h z (Or.inr hz), Ml0 h hh z hz]
  have key' : ∀ x, x ∉ Q → ∀ h ∈ Q, M G k x h = ∑ z, a G x z * E h z := by
    intro x hx h hh
    have lhs : ∑ w, (∑ y, M G k x y * a G y w) * ℓ h w = M G k x h := by
      simp_rw [sum_mul]
      rw [sum_comm]
      simp_rw [mul_assoc, ← mul_sum]
      rw [sum_eq_single h]
      · rw [hℓ h hh h hh, ite_eq_left rfl, mul_one]
      · intro y _ hy
        by_cases hyQ : y ∈ Q
        · rw [hℓ h hh y hyQ, ite_eq_right hy, mul_zero]
        · rw [hQ x hx y hyQ, zero_mul]
      · simp
    have rhs : ∑ w, (∑ z, a G x z * M G k z w) * ℓ h w = ∑ z, a G x z * E h z := by
      simp_rw [sum_mul]
      rw [sum_comm]
      refine sum_congr rfl fun z _ => ?_
      rw [EM h hh z, mul_sum]
      exact sum_congr rfl fun w _ => by ring
    rw [← lhs, ← rhs]
    exact sum_congr rfl fun w _ => by rw [comm hr]
  have Es : ∀ x y, E x y = E y x := by
    intro x y
    by_cases hxy : x ∈ Q ∧ y ∈ Q
    · obtain ⟨hx, hy⟩ := hxy
      -- sum `key'` at `h = x` against `ℓ y`
      have s1 : ∑ w, ℓ y w * M G k w x = E y x := by
        rw [EM y hy x]
        exact sum_congr rfl fun w _ => by rw [M_symm, mul_comm]
      have s2 : ∑ w, ℓ y w * M G k w x = E x y := by
        have : ∀ w, ℓ y w * M G k w x = ℓ y w * ∑ z, a G w z * E x z := by
          intro w
          by_cases hw : w ∈ Q
          · rw [hℓ0 y hy w hw, zero_mul, zero_mul]
          · rw [key' w hw x hx]
        rw [sum_congr rfl fun w _ => this w]
        simp_rw [mul_sum]
        rw [sum_comm]
        have : ∀ z, ∑ w, ℓ y w * (a G w z * E x z) = E x z * ∑ w, a G z w * ℓ y w := by
          intro z; rw [mul_sum]; exact sum_congr rfl fun w _ => by rw [a_symm G w z]; ring
        rw [sum_congr rfl fun z _ => this z, sum_eq_single y]
        · rw [hℓ y hy y hy, ite_eq_left rfl, mul_one]
        · intro z _ hz
          by_cases hzQ : z ∈ Q
          · rw [hℓ y hy z hzQ, ite_eq_right hz, mul_zero]
          · rw [E0 x z (Or.inr hzQ), zero_mul]
        · simp
      rw [← s1, s2]
    · rw [E0 x y (by tauto), E0 y x (by tauto)]
  have Er : ∀ x, ∑ y, E x y = 0 := by
    intro x
    by_cases hx : x ∈ Q
    · rw [sum_congr rfl fun y _ => EM x hx y, sum_comm]
      refine sum_eq_zero fun w _ => ?_
      rw [← sum_mul]
      have : ∑ y, M G k y w = 0 := by
        rw [← row hr hn w]; exact sum_congr rfl fun y _ => M_symm G y w
      rw [this, zero_mul]
    · exact sum_eq_zero fun y _ => E0 x y (Or.inl hx)
  let N : Matrix V V ℤ := fun x y => a G x y - E x y
  have N0 : ∀ x y, x ∉ Q ∨ y ∉ Q → N x y = a G x y := by
    intro x y h; simp only [N]; rw [E0 x y h, sub_zero]
  have Ns : ∀ x y, N x y = N y x := fun x y => by simp only [N]; rw [a_symm, Es]
  have Nr : ∀ x, ∑ y, N x y = k := fun x => by simp only [N]; rw [sum_sub_distrib, Er, deg hr]; simp
  let Z : Matrix V V ℤ := fun x y =>
    (∑ z, N x z * N z y) + N x y - 1 - (if x = y then (k : ℤ) - 1 else 0)
  have Z1 : ∀ x, x ∉ Q → ∀ y, Z x y = 0 := by
    intro x hx y
    have e : Z x y = M G k x y - ∑ z, a G x z * E z y := by
      simp only [Z]
      rw [N0 x y (Or.inl hx), sum_congr rfl fun z _ => by rw [N0 x z (Or.inl hx)]]
      have : ∑ z, a G x z * N z y = ∑ z, a G x z * a G z y - ∑ z, a G x z * E z y := by
        rw [← sum_sub_distrib]; exact sum_congr rfl fun z _ => by simp only [N]; ring
      rw [this]; unfold M; ring
    rw [e]
    by_cases hy : y ∈ Q
    · rw [key' x hx y hy, sub_eq_zero]; exact sum_congr rfl fun z _ => by rw [Es y z]
    · rw [hQ x hx y hy, sum_eq_zero fun z _ => by rw [E0 z y (Or.inr hy), mul_zero], sub_zero]
  have Zc : ∀ x y, ∑ z, N x z * Z z y = ∑ z, Z x z * N z y := by
    have hZ : Z = N * N + N - (Matrix.of fun _ _ => (1 : ℤ)) - ((k : ℤ) - 1) • (1 : Matrix V V ℤ) := by
      ext x y
      simp only [Z, Matrix.sub_apply, Matrix.add_apply, Matrix.mul_apply, Matrix.of_apply,
        Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
      split_ifs <;> ring
    have hJ : N * (Matrix.of fun _ _ => (1 : ℤ)) = (Matrix.of fun _ _ => (1 : ℤ)) * N := by
      ext x y
      simp only [Matrix.mul_apply, Matrix.of_apply, mul_one, one_mul]
      rw [Nr, sum_congr rfl fun z _ => Ns z y, Nr]
    have : N * Z = Z * N := by
      rw [hZ]
      simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_add, Matrix.add_mul, hJ, Matrix.mul_assoc,
        Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, Matrix.one_mul]
    intro x y
    have := congrFun (congrFun this x) y
    simpa [Matrix.mul_apply] using this
  have Z2 : ∀ x y, Z x y = 0 := by
    intro x y
    by_cases hx : x ∈ Q
    · -- sum `N Z = Z N` at row `w` against `ℓ x w`
      have t : ∑ w, ℓ x w * ∑ z, N w z * Z z y = ∑ w, ℓ x w * ∑ z, Z w z * N z y :=
        sum_congr rfl fun w _ => by rw [Zc w y]
      have r0 : ∑ w, ℓ x w * ∑ z, Z w z * N z y = 0 := by
        refine sum_eq_zero fun w _ => ?_
        by_cases hw : w ∈ Q
        · rw [hℓ0 x hx w hw, zero_mul]
        · rw [sum_eq_zero fun z _ => by rw [Z1 w hw z, zero_mul], mul_zero]
      have l1 : ∑ w, ℓ x w * ∑ z, N w z * Z z y = Z x y := by
        simp_rw [mul_sum]
        rw [sum_comm]
        have : ∀ z, ∑ w, ℓ x w * (N w z * Z z y) = Z z y * ∑ w, a G z w * ℓ x w := by
          intro z; rw [mul_sum]
          refine sum_congr rfl fun w _ => ?_
          by_cases hw : w ∈ Q
          · rw [hℓ0 x hx w hw]; ring
          · rw [N0 w z (Or.inl hw), a_symm G w z]; ring
        rw [sum_congr rfl fun z _ => this z, sum_eq_single x]
        · rw [hℓ x hx x hx, ite_eq_left rfl, mul_one]
        · intro z _ hz
          by_cases hzQ : z ∈ Q
          · rw [hℓ x hx z hzQ, ite_eq_right hz, mul_zero]
          · rw [Z1 z hzQ, zero_mul]
        · simp
      rw [← l1, t, r0]
    · exact Z1 x hx y
  obtain ⟨H, hH, hF, hA⟩ := of_matrix N Ns Nr Z2
  refine ⟨H, hH, hF, fun x y h => ?_⟩
  rw [hA, N0 x y h]; unfold a; split_ifs with c <;> simp [c]

end Finished

namespace Finished

open Finset SimpleGraph Classical

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} {k : ℕ}

/-- Two vertices outside `Q` with a second common neighbour would be a wrong pair. So two
vertices of `Q` have at most one common neighbour outside `Q`. -/
theorem out_common {Q : Finset V} (hQ : ∀ x, x ∉ Q → ∀ y, y ∉ Q → M G k x y = 0) {h h' x y : V} (hh : h ≠ h')
    (hx : x ∉ Q) (hy : y ∉ Q) (hxy : x ≠ y) (h1 : G.Adj x h) (h2 : G.Adj x h') (h3 : G.Adj y h)
    (h4 : G.Adj y h') : False := by
  have e := hQ x hx y hy
  unfold M at e
  rw [ite_eq_right hxy] at e
  have s : a G x h * a G h y + a G x h' * a G h' y ≤ ∑ z, a G x z * a G z y := by
    rw [← sum_pair (f := fun z => a G x z * a G z y) hh]
    exact sum_le_sum_of_subset_of_nonneg (subset_univ _) fun z _ _ =>
      mul_nonneg (a_nonneg G _ _) (a_nonneg G _ _)
  rw [a_adj G h1, a_adj G h2, a_adj G h3.symm, a_adj G h4.symm] at s
  have := a_nonneg G x y
  lia

/-- **Small covers need no condition.** If the wrong pairs all meet a set `Q` with
`2|Q| < k + 2`, then every vertex of `Q` has a private neighbour outside `Q`, so the graph is a
Moore graph changed only inside `Q`. At degree 57 this holds for `|Q| ≤ 29`. -/
theorem repair_small (hr : G.IsRegularOfDegree k) (hn : Fintype.card V = k ^ 2 + 1) (Q : Finset V)
    (hQ : ∀ x, x ∉ Q → ∀ y, y ∉ Q → M G k x y = 0) (hq : 2 * Q.card < k + 2) :
    ∃ H : SimpleGraph V, H.IsRegularOfDegree k ∧ (∀ x, Fin H x) ∧
      ∀ x y, x ∉ Q ∨ y ∉ Q → (H.Adj x y ↔ G.Adj x y) := by
  refine repair hr hn Q hQ fun h hh => ?_
  let O : Finset V := (G.neighborFinset h).filter (· ∉ Q)
  have hO : k + 1 ≤ O.card + Q.card := by
    have e1 : (G.neighborFinset h).card = k := by rw [card_neighborFinset_eq_degree, hr h]
    have e2 : ((G.neighborFinset h).filter (· ∈ Q)).card ≤ Q.card - 1 := by
      have : (G.neighborFinset h).filter (· ∈ Q) ⊆ Q.erase h := by
        intro z hz
        simp only [mem_filter, mem_neighborFinset] at hz
        exact mem_erase.2 ⟨fun e => by subst e; exact G.loopless.irrefl _ hz.1, hz.2⟩
      exact (card_le_card this).trans (by rw [card_erase_of_mem hh])
    have e3 := card_filter_add_card_filter_not (s := G.neighborFinset h) (fun z => z ∈ Q)
    have : 1 ≤ Q.card := card_pos.2 ⟨h, hh⟩
    simp only [O]; lia
  -- the neighbours in `O` shared with another vertex of `Q`: at most one for each
  let S : Finset V := (Q.erase h).biUnion fun h' => O.filter (G.Adj · h')
  have hS : S.card ≤ Q.card - 1 := by
    refine (card_biUnion_le).trans ?_
    rw [← card_erase_of_mem hh, card_eq_sum_ones]
    refine sum_le_sum fun h' hh' => ?_
    refine card_le_one.2 fun x hx y hy => ?_
    by_contra hxy
    simp only [O, mem_filter, mem_neighborFinset] at hx hy
    exact out_common hQ (Ne.symm (mem_erase.1 hh').1) hx.1.2 hy.1.2 hxy hx.1.1.symm hx.2
      hy.1.1.symm hy.2
  obtain ⟨x, hxO, hxS⟩ : ∃ x ∈ O, x ∉ S := by
    by_contra c; push Not at c
    have := card_le_card (show O ⊆ S from c)
    have : 1 ≤ Q.card := card_pos.2 ⟨h, hh⟩
    lia
  simp only [O, mem_filter, mem_neighborFinset] at hxO
  refine ⟨x, hxO.2, hxO.1.symm, fun h' hh' hx' => ?_⟩
  by_contra ne
  exact hxS (mem_biUnion.2 ⟨h', mem_erase.2 ⟨ne, hh'⟩, mem_filter.2
    ⟨by simp [O, hxO.1, hxO.2], hx'⟩⟩)

end Finished

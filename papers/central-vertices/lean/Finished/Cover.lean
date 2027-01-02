import Finished.Main

/-!
# Failures covered by a set of vertices come from a Moore graph

`M x y ≠ 0` says that `x` misses `y`, or reaches it in more than one way. If all such pairs touch
a set `Q`, and every vertex of `Q` has a neighbour outside `Q` with no other neighbour in `Q`, then
the edges inside `Q` can be changed so that the graph becomes a Moore graph.
-/

namespace Finished

open Finset SimpleGraph Classical Matrix

set_option linter.unusedSectionVars false

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} {k : ℕ}

theorem zero_one {e : ℤ} (h : e * e - e ≤ 0) : e = 0 ∨ e = 1 := by
  have h1 : 0 ≤ e := by by_contra c; nlinarith
  have h2 : e ≤ 1 := by by_contra c; nlinarith
  lia

theorem sq_sub_nonneg (e : ℤ) : 0 ≤ e * e - e := by
  rcases le_or_gt e 0 with h | h <;> nlinarith

/-- an integer matrix satisfying the Moore equation with row sums `k` is a Moore graph -/
theorem of_matrix (N : Matrix V V ℤ) (hs : ∀ x y, N x y = N y x) (hk : ∀ x, ∑ y, N x y = k)
    (hM : ∀ x y, (∑ z, N x z * N z y) + N x y - 1 - (if x = y then (k : ℤ) - 1 else 0) = 0) :
    ∃ H : SimpleGraph V, H.IsRegularOfDegree k ∧ (∀ x, Fin H x) ∧ ∀ x y, H.Adj x y ↔ N x y = 1 := by
  have key : ∀ x, N x x = 0 ∧ ∀ y, N x y = 0 ∨ N x y = 1 := by
    intro x
    have h1 := hM x x
    simp only [ite_true] at h1
    have h2 : ∑ y, (N x y * N x y - N x y) = - N x x := by
      rw [sum_sub_distrib, hk, sum_congr rfl fun y _ => by rw [hs x y]]
      have : ∑ z, N z x * N z x = ∑ z, N x z * N z x := sum_congr rfl fun z _ => by rw [hs x z]
      rw [this]; lia
    have h3 : ∀ y, N x y * N x y - N x y ≤ - N x x := fun y => by
      rw [← h2]; exact single_le_sum (fun y _ => sq_sub_nonneg (N x y)) (mem_univ y)
    have h4 : N x x = 0 := by have := h3 x; nlinarith
    exact ⟨h4, fun y => zero_one (by have := h3 y; lia)⟩
  obtain ⟨H, hH⟩ : ∃ H : SimpleGraph V, ∀ x y, H.Adj x y ↔ N x y = 1 :=
    ⟨{ Adj := fun x y => N x y = 1
       symm := ⟨fun x y h => by rw [hs]; exact h⟩
       loopless := ⟨fun x h => by have := (key x).1; lia⟩ }, fun _ _ => Iff.rfl⟩
  have ha : ∀ x y, a H x y = N x y := by
    intro x y
    unfold a
    rcases (key x).2 y with h | h <;> simp [hH, h]
  refine ⟨H, fun x => ?_, fun x y hy => ?_, hH⟩
  · have h1 := hk x
    simp_rw [← ha] at h1
    unfold a at h1
    rw [sum_boole] at h1
    rw [← card_neighborFinset_eq_degree, neighborFinset_eq_filter]; exact_mod_cast h1
  · by_contra c; push Not at c
    have h1 := hM x y
    have h2 : N x y = 0 := ((key x).2 y).resolve_right (fun e => c.1 ((hH x y).2 e))
    have h3 : ∑ z, N x z * N z y = 0 := by
      refine sum_eq_zero fun z _ => ?_
      rcases (key x).2 z with h | h
      · rw [h, zero_mul]
      · rw [((key z).2 y).resolve_right (fun e => c.2 z ((hH x z).2 h) ((hH z y).2 e)), mul_zero]
    rw [h2, h3, ite_eq_right hy.symm] at h1; lia

/-- **Theorem (repair).** Let `Q` meet every pair at which the Moore rule fails, and let every
vertex of `Q` have a neighbour outside `Q` with no other neighbour in `Q`. Then there is a Moore
graph of degree `k` on the same vertices with the same edges, except for edges inside `Q`. -/
theorem repair (hr : G.IsRegularOfDegree k) (hn : Fintype.card V = k ^ 2 + 1) (Q : Finset V)
    (hQ : ∀ x, x ∉ Q → ∀ y, y ∉ Q → M G k x y = 0)
    (hp : ∀ h ∈ Q, ∃ x, x ∉ Q ∧ G.Adj x h ∧ ∀ h' ∈ Q, G.Adj x h' → h' = h) :
    ∃ H : SimpleGraph V, H.IsRegularOfDegree k ∧ (∀ x, Fin H x) ∧
      ∀ x y, x ∉ Q ∨ y ∉ Q → (H.Adj x y ↔ G.Adj x y) := by
  choose! π h1 h2 h3 using hp
  have pa : ∀ h ∈ Q, ∀ h' ∈ Q, a G (π h) h' = if h' = h then 1 else 0 := by
    intro h hh h' hh'
    by_cases e : h' = h
    · subst e; simp [a, h2 h' hh']
    · simp only [e, ite_false]; unfold a; rw [ite_eq_right fun c => e (h3 h hh h' hh' c)]
  let E : V → V → ℤ := fun x y => if x ∈ Q ∧ y ∈ Q then M G k (π x) y else 0
  have E0 : ∀ x y, x ∉ Q ∨ y ∉ Q → E x y = 0 := by
    intro x y h; simp only [E]; rw [ite_eq_right (by tauto)]
  -- outside `Q` the matrix `M` is a combination of the rows of `E`
  have key : ∀ x, x ∉ Q → ∀ h ∈ Q, M G k x h = ∑ z, a G x z * M G k z (π h) := by
    intro x hx h hh
    rw [← comm hr, sum_eq_single h]
    · rw [a_adj G (h2 h hh).symm, mul_one]
    · intro y _ hy
      by_cases hyQ : y ∈ Q
      · rw [a_symm, pa h hh y hyQ, ite_eq_right hy, mul_zero]
      · rw [hQ x hx y hyQ, zero_mul]
    · simp
  have key' : ∀ x, x ∉ Q → ∀ h ∈ Q, M G k x h = ∑ z, a G x z * E h z := by
    intro x hx h hh
    rw [key x hx h hh]
    refine sum_congr rfl fun z _ => ?_
    by_cases hz : z ∈ Q
    · simp only [E]; rw [ite_eq_left ⟨hh, hz⟩, M_symm]
    · rw [E0 h z (Or.inr hz), hQ z hz _ (h1 h hh)]
  have Es : ∀ x y, E x y = E y x := by
    intro x y
    by_cases hxy : x ∈ Q ∧ y ∈ Q
    · obtain ⟨hx, hy⟩ := hxy
      have e1 : E x y = M G k (π x) y := by simp only [E]; rw [ite_eq_left ⟨hx, hy⟩]
      rw [e1, key' _ (h1 x hx) y hy, sum_eq_single x]
      · rw [a_adj G (h2 x hx), one_mul]
      · intro z _ hz
        by_cases hzQ : z ∈ Q
        · rw [pa x hx z hzQ, ite_eq_right hz, zero_mul]
        · rw [E0 y z (Or.inr hzQ), mul_zero]
      · simp
    · rw [E0 x y (by tauto), E0 y x (by tauto)]
  have Er : ∀ x, ∑ y, E x y = 0 := by
    intro x
    by_cases hx : x ∈ Q
    · rw [← row hr hn (π x)]
      refine sum_congr rfl fun y _ => ?_
      by_cases hy : y ∈ Q
      · simp only [E]; rw [ite_eq_left ⟨hx, hy⟩]
      · rw [E0 x y (Or.inr hy), hQ _ (h1 x hx) y hy]
    · exact sum_eq_zero fun y _ => E0 x y (Or.inl hx)
  let N : Matrix V V ℤ := fun x y => a G x y - E x y
  have N0 : ∀ x y, x ∉ Q ∨ y ∉ Q → N x y = a G x y := by
    intro x y h; simp only [N]; rw [E0 x y h, sub_zero]
  have Ns : ∀ x y, N x y = N y x := fun x y => by simp only [N]; rw [a_symm, Es]
  have Nr : ∀ x, ∑ y, N x y = k := fun x => by simp only [N]; rw [sum_sub_distrib, Er, deg hr]; simp
  let Z : Matrix V V ℤ := fun x y =>
    (∑ z, N x z * N z y) + N x y - 1 - (if x = y then (k : ℤ) - 1 else 0)
  have Zs : ∀ x y, Z x y = Z y x := by
    intro x y; simp only [Z]
    rw [Ns x y, sum_congr rfl fun z _ => by rw [Ns x z, Ns z y, mul_comm]]; simp only [eq_comm]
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
    · have := Zc (π x) y
      rw [sum_eq_zero (f := fun z => Z (π x) z * N z y) fun z _ => by rw [Z1 _ (h1 x hx), zero_mul],
        sum_eq_single x] at this
      · rwa [N0 _ _ (Or.inl (h1 x hx)), a_adj G (h2 x hx), one_mul] at this
      · intro z _ hz
        by_cases hzQ : z ∈ Q
        · rw [N0 _ _ (Or.inl (h1 x hx)), pa x hx z hzQ, ite_eq_right hz, zero_mul]
        · rw [Z1 z hzQ, mul_zero]
      · simp
    · exact Z1 x hx y
  obtain ⟨H, hH, hF, hA⟩ := of_matrix N Ns Nr Z2
  refine ⟨H, hH, hF, fun x y h => ?_⟩
  rw [hA, N0 x y h]; unfold a; split_ifs with c <;> simp [c]

end Finished

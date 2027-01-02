import DistanceRegular.FreeFlags

/-! # The other parity: an odd number of vertices

Theorems 1.2, 1.4 and 1.5 assume a parity. In the other parity the number of vertices is odd, and an
automorphism of order two then has a fixed vertex for that reason alone. -/

namespace DistanceRegular.Free
open Finset
set_option linter.unusedSectionVars false
variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj] {b c : ℕ → ℕ}

/-- Counting edges between two neighbouring spheres round `x`. -/
theorem IsDRG.sphere (h : IsDRG G b c) (x : V) (i : ℕ) :
    #{y | G.dist x y = i} * b i = #{y | G.dist x y = i + 1} * c (i + 1) := by
  refine card_mul_eq_card_mul (fun y z => G.Adj y z) (fun y hy => ?_) fun z hz => ?_
  · have hy : G.dist x y = i := (mem_filter.1 hy).2
    have := h.up x y
    rw [hy] at this
    rw [← this, bipartiteAbove]; congr 1; ext z; simp [and_comm]
  · have hz : G.dist x z = i + 1 := (mem_filter.1 hz).2
    have := h.down x z
    rw [hz] at this
    rw [← this, bipartiteBelow]; congr 1; ext y; simp [and_comm, G.adj_comm]

theorem IsDRG.card_eq (h : IsDRG G b c) {d : ℕ} (hd : b d = 0) (x : V) :
    Fintype.card V = ∑ i ∈ range (d + 1), #{y | G.dist x y = i} := by
  rw [← card_univ]
  exact card_eq_sum_card_fiberwise fun y _ => mem_coe.2 (mem_range.2 (Nat.lt_succ_of_le (h.dist_le hd x y)))

theorem IsDRG.sphere_zero (h : IsDRG G b c) (x : V) : #{y | G.dist x y = 0} = 1 := by
  rw [card_eq_one]; exact ⟨x, by ext y; simp [h.conn.dist_eq_zero_iff, eq_comm]⟩

theorem fixed_of_odd (ho : Odd (Fintype.card V)) (σ : V → V) (h2 : ∀ v, σ (σ v) = v) :
    ∃ v, σ v = v := by
  by_contra hc
  push Not at hc
  have e : ∑ _v : V, (1 : ZMod 2) = 0 :=
    sum_involution (fun v _ => σ v) (fun _ _ => by decide) (fun v _ _ => hc v) (fun _ _ => mem_univ _)
      (fun v _ => h2 v)
  rw [sum_const, card_univ, nsmul_one, ZMod.natCast_eq_zero_iff] at e
  exact Nat.not_even_iff_odd.2 ho (even_iff_two_dvd.2 e)

/-- **Theorem 1.2 for every order.** -/
theorem plane_flags_all {s : ℕ} (h : IsDRG G (hexB s 1) (hexC 1)) (hs1 : 1 < s)
    (σ : G ≃g G) (h2 : ∀ v, σ (σ v) = v) : ∃ v, σ v = v := by
  rcases Nat.even_or_odd s with he | ho
  · refine fixed_of_odd ?_ σ h2
    obtain ⟨x⟩ := h.conn.nonempty
    have e0 := h.sphere_zero x
    have e1 := h.sphere x 0
    have e2 := h.sphere x 1
    have e3 := h.sphere x 2
    rw [h.card_eq (d := 3) rfl x]
    simp only [sum_range_succ, range_zero, sum_empty, hexB, hexC, four, e0, Nat.reduceAdd, Nat.zero_add, Nat.mul_one, Nat.one_mul] at *
    have k1 : #{y | G.dist x y = 1} = 2 * s := by nlinarith
    rw [k1] at e2 ⊢
    have k2 : #{y | G.dist x y = 2} = 2 * s * s := by nlinarith
    rw [k2] at e3 ⊢
    have k3 : #{y | G.dist x y = 3} = s * s * s := by nlinarith
    rw [k3]
    obtain ⟨u, rfl⟩ := he
    exact ⟨4*u^3 + 4*u^2 + 2*u, by ring⟩
  · exact plane_flags h ho hs1 σ h2

/-- **Theorem 1.4 for every order.** -/
theorem hexagon_flags_all {s : ℕ} (h : IsDRG G (flB s) flC) (hs1 : 1 < s)
    (σ : G ≃g G) (h2 : ∀ v, σ (σ v) = v) : ∃ v, σ v = v := by
  rcases Nat.even_or_odd s with he | ho
  · refine fixed_of_odd ?_ σ h2
    obtain ⟨x⟩ := h.conn.nonempty
    have e0 := h.sphere_zero x
    have e1 := h.sphere x 0
    have e2 := h.sphere x 1
    have e3 := h.sphere x 2
    have e4 := h.sphere x 3
    have e5 := h.sphere x 4
    have e6 := h.sphere x 5
    rw [h.card_eq (d := 6) rfl x]
    simp only [sum_range_succ, range_zero, sum_empty, seven, e0, Nat.reduceAdd, Nat.zero_add, Nat.mul_one, Nat.one_mul] at *
    have k1 : #{y | G.dist x y = 1} = 2 * s := by nlinarith
    rw [k1] at e2 ⊢
    have k2 : #{y | G.dist x y = 2} = 2 * s ^ 2 := by nlinarith
    rw [k2] at e3 ⊢
    have k3 : #{y | G.dist x y = 3} = 2 * s ^ 3 := by nlinarith
    rw [k3] at e4 ⊢
    have k4 : #{y | G.dist x y = 4} = 2 * s ^ 4 := by nlinarith
    rw [k4] at e5 ⊢
    have k5 : #{y | G.dist x y = 5} = 2 * s ^ 5 := by nlinarith
    rw [k5] at e6 ⊢
    have k6 : #{y | G.dist x y = 6} = s ^ 6 := by nlinarith
    rw [k6]
    obtain ⟨u, rfl⟩ := he
    exact ⟨2*u + (2*u)^2 + (2*u)^3 + (2*u)^4 + (2*u)^5 + 32*u^6, by ring⟩
  · exact hexagon_flags h ho hs1 σ h2

/-- **Theorem 1.5 for every `q > 2`.** -/
theorem unitary_all {q : ℕ} (hq : 2 < q) (h : IsDRG G (uniB q) (uniC q))
    (σ : G ≃g G) (h2 : ∀ v, σ (σ v) = v) : ∃ v, σ v = v := by
  rcases Nat.even_or_odd q with he | ho
  · exact unitary hq he h σ h2
  · refine fixed_of_odd ?_ σ h2
    obtain ⟨x⟩ := h.conn.nonempty
    have e0 := h.sphere_zero x
    have e1 := h.sphere x 0
    have e2 := h.sphere x 1
    have e3 := h.sphere x 2
    rw [h.card_eq (d := 3) rfl x]
    obtain ⟨r, rfl⟩ : ∃ r, q = r + 3 := ⟨q - 3, by omega⟩
    have s1 : (r + 3)^2 - (r + 3) = r^2 + 5*r + 6 := by
      rw [Nat.sub_eq_iff_eq_add (by nlinarith)]; ring
    have s2 : (r + 3)^2 - (r + 3) - 2 = r^2 + 5*r + 4 := by omega
    have s3 : (r + 3)^2 - 2 * (r + 3) = (r + 1) * (r + 3) := by
      rw [Nat.sub_eq_iff_eq_add (by nlinarith)]; ring
    simp only [sum_range_succ, range_zero, sum_empty, four, e0, s1, s2, s3, Nat.reduceAdd, Nat.zero_add, Nat.mul_one, Nat.one_mul] at *
    have k1 : #{y | G.dist x y = 1} = r^2 + 5*r + 6 := by nlinarith
    rw [k1] at e2 ⊢
    have k2 : #{y | G.dist x y = 2} = (r^2 + 5*r + 6) * (r^2 + 5*r + 4) := by nlinarith
    rw [k2] at e3 ⊢
    have k3 : #{y | G.dist x y = 3} = (r + 2) * (r + 4) ^ 2 := by
      refine Nat.eq_of_mul_eq_mul_right (show 0 < (r + 1) * (r + 3) by positivity) ?_
      rw [← e3]; ring
    rw [k3]
    have hr : Even r := by
      obtain ⟨u, hu⟩ := ho; exact ⟨u - 1, by omega⟩
    obtain ⟨u, rfl⟩ := hr
    refine Nat.odd_iff.2 ?_
    ring_nf; omega

end DistanceRegular.Free

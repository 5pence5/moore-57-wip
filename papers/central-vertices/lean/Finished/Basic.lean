import Mathlib

/-!
# Graphs of Moore order in which most vertices reach everything within two steps

`G` is `k`-regular on `k^2+1` vertices. A vertex is *finished* if every other vertex is a
neighbour or shares a neighbour with it. `G` is a Moore graph iff every vertex is finished.
-/

namespace Finished

open Finset SimpleGraph Classical

set_option linter.unusedSectionVars false

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) {k : ℕ}

/-- entry of the adjacency matrix -/
noncomputable def a (x y : V) : ℤ := if G.Adj x y then 1 else 0

/-- walks of length one or two from `x` to `y`, minus one; zero on the diagonal -/
noncomputable def M (k : ℕ) (x y : V) : ℤ :=
  (∑ z, a G x z * a G z y) + a G x y - 1 - (if x = y then (k : ℤ) - 1 else 0)

def Fin (x : V) : Prop := ∀ y, y ≠ x → G.Adj x y ∨ ∃ z, G.Adj x z ∧ G.Adj z y

/-- the unfinished vertices -/
noncomputable def B : Finset V := univ.filter fun x => ¬ Fin G x

/-- number of unfinished neighbours -/
noncomputable def d (x : V) : ℤ := ∑ z ∈ B G, a G x z

theorem a_symm (x y : V) : a G x y = a G y x := by simp [a, G.adj_comm]
theorem a_self (x : V) : a G x x = 0 := by simp [a]
theorem a_nonneg (x y : V) : 0 ≤ a G x y := by unfold a; split_ifs <;> simp
theorem a_sq (x y : V) : a G x y * a G x y = a G x y := by unfold a; split_ifs <;> simp
theorem a_adj {x y : V} (h : G.Adj x y) : a G x y = 1 := by simp [a, h]
theorem a_le (x y : V) : a G x y ≤ 1 := by unfold a; split_ifs <;> simp

theorem M_symm (x y : V) : M G k x y = M G k y x := by
  unfold M
  rw [a_symm G x y]
  have : ∑ z, a G x z * a G z y = ∑ z, a G y z * a G z x :=
    sum_congr rfl fun z _ => by rw [a_symm G x z, a_symm G z y, mul_comm]
  rw [this]; simp only [eq_comm]

variable {G}

theorem deg (hr : G.IsRegularOfDegree k) (x : V) : ∑ y, a G x y = k := by
  unfold a; rw [sum_boole, ← hr x, ← G.card_neighborFinset_eq_degree, neighborFinset_eq_filter]

theorem deg' (hr : G.IsRegularOfDegree k) (x : V) : ∑ y, a G y x = k := by
  rw [← deg hr x]; exact sum_congr rfl fun y _ => a_symm G y x

theorem M_self (hr : G.IsRegularOfDegree k) (x : V) : M G k x x = 0 := by
  unfold M
  have : ∑ z, a G x z * a G z x = k := by
    rw [← deg hr x]; exact sum_congr rfl fun z _ => by rw [a_symm G z x, a_sq]
  rw [this, a_self]; simp

theorem M_ge (x y : V) (h : x ≠ y) : -1 ≤ M G k x y := by
  unfold M
  have := sum_nonneg fun z (_ : z ∈ univ) => mul_nonneg (a_nonneg G x z) (a_nonneg G z y)
  have := a_nonneg G x y
  simp only [h, ite_false]; linarith

theorem row (hr : G.IsRegularOfDegree k) (hn : Fintype.card V = k ^ 2 + 1) (x : V) :
    ∑ y, M G k x y = 0 := by
  unfold M
  rw [sum_sub_distrib, sum_sub_distrib, sum_add_distrib, sum_comm, deg hr]
  have : ∑ z, ∑ y, a G x z * a G z y = k * k := by
    simp_rw [← mul_sum, deg hr, ← sum_mul, deg hr]
  rw [this]; simp [hn]; ring

theorem fin_zero (hr : G.IsRegularOfDegree k) (hn : Fintype.card V = k ^ 2 + 1) {x : V}
    (hx : Fin G x) (y : V) : M G k x y = 0 := by
  have hge : ∀ y ∈ univ, 0 ≤ M G k x y := by
    intro y _
    by_cases h : x = y
    · subst h; rw [M_self hr]
    have h0 := a_nonneg G x y
    have hs := fun z (_ : z ∈ univ) => mul_nonneg (a_nonneg G x z) (a_nonneg G z y)
    have h1 := sum_nonneg hs
    unfold M; simp only [h, ite_false]
    rcases hx y (Ne.symm h) with h2 | ⟨z, h2, h3⟩
    · rw [a_adj G h2]; linarith
    · have := single_le_sum hs (mem_univ z)
      rw [a_adj G h2, a_adj G h3] at this; linarith
  exact (sum_eq_zero_iff_of_nonneg hge).1 (row hr hn x) y (mem_univ y)

theorem zero_of (hr : G.IsRegularOfDegree k) (hn : Fintype.card V = k ^ 2 + 1) {x y : V}
    (h : M G k x y ≠ 0) : x ∈ B G ∧ y ∈ B G := by
  simp only [B, mem_filter, mem_univ, true_and]
  exact ⟨fun hx => h (fin_zero hr hn hx y), fun hy => h (by rw [M_symm]; exact fin_zero hr hn hy x)⟩

/-- an unfinished vertex misses something -/
theorem exists_neg {x : V} (hx : x ∈ B G) : ∃ y, M G k x y < 0 := by
  have hx : ¬ Fin G x := by simpa [B] using hx
  unfold Fin at hx
  push Not at hx
  obtain ⟨y, hy, h1, h2⟩ := hx
  refine ⟨y, ?_⟩
  have : ∑ z, a G x z * a G z y = 0 := sum_eq_zero fun z _ => by
    by_cases h : G.Adj x z
    · simp [a, h2 z h]
    · simp [a, h]
  unfold M; rw [this]; simp [a, h1, Ne.symm hy]

theorem exists_pos (hr : G.IsRegularOfDegree k) (hn : Fintype.card V = k ^ 2 + 1) {x : V}
    (hx : x ∈ B G) : ∃ y, 0 < M G k x y := by
  by_contra h; push Not at h
  obtain ⟨y, hy⟩ := exists_neg (k := k) hx
  have := sum_lt_sum (fun i (_ : i ∈ univ) => h i) ⟨y, mem_univ y, hy⟩
  rw [row hr hn] at this; simp at this

/-- `M` commutes with the adjacency matrix -/
theorem comm (hr : G.IsRegularOfDegree k) (x g : V) :
    ∑ y, M G k x y * a G y g = ∑ z, a G x z * M G k z g := by
  have e1 : ∀ y, M G k x y * a G y g = (∑ z, a G x z * a G z y * a G y g) + a G x y * a G y g
      - a G y g - (if x = y then ((k : ℤ) - 1) * a G y g else 0) := by
    intro y; unfold M; rw [← sum_mul]; split_ifs <;> ring
  have e2 : ∀ z, a G x z * M G k z g = (∑ y, a G x z * a G z y * a G y g) + a G x z * a G z g
      - a G x z - (if z = g then ((k : ℤ) - 1) * a G x z else 0) := by
    intro z; unfold M
    have : ∑ y, a G x z * a G z y * a G y g = a G x z * ∑ y, a G z y * a G y g := by
      rw [mul_sum]; exact sum_congr rfl fun y _ => by ring
    rw [this]; split_ifs <;> ring
  simp_rw [e1, e2, sum_sub_distrib, sum_add_distrib]
  rw [sum_comm, deg hr, deg' hr]; simp

/-- at a finished vertex the values of each row cancel -/
theorem cancel (hr : G.IsRegularOfDegree k) (hn : Fintype.card V = k ^ 2 + 1) (x : V) {g : V}
    (hg : Fin G g) : ∑ y, M G k x y * a G y g = 0 := by
  rw [comm hr]; exact sum_eq_zero fun z _ => by rw [M_symm, fin_zero hr hn hg, mul_zero]

/-- two vertices have at most one common finished neighbour, and none if they are adjacent
(stated from the finished vertex `g`): `g` has at most one walk to any other vertex. -/
theorem one_walk (hr : G.IsRegularOfDegree k) (hn : Fintype.card V = k ^ 2 + 1) {g h y z : V}
    (hg : Fin G g) (hgh : g ≠ h) (h1 : G.Adj g y) (h2 : G.Adj y h) (h3 : G.Adj g z)
    (h4 : G.Adj z h) : y = z := by
  by_contra hyz
  have h0 := fin_zero hr hn hg h
  unfold M at h0
  simp only [hgh, ite_false] at h0
  have hs := fun z (_ : z ∈ univ) => mul_nonneg (a_nonneg G g z) (a_nonneg G z h)
  have := add_le_sum hs (mem_univ y) (mem_univ z) hyz
  rw [a_adj G h1, a_adj G h2, a_adj G h3, a_adj G h4] at this
  have := a_nonneg G g h; linarith

noncomputable def Pos (G : SimpleGraph V) (k : ℕ) (x : V) : Finset V := univ.filter fun y => 0 < M G k x y
noncomputable def Neg (G : SimpleGraph V) (k : ℕ) (x : V) : Finset V := univ.filter fun y => M G k x y < 0

theorem fin_nbrs (hr : G.IsRegularOfDegree k) (y : V) :
    ((univ.filter fun g => G.Adj g y ∧ Fin G g).card : ℤ) = k - d G y := by
  have h1 : ((univ.filter fun g => G.Adj g y ∧ Fin G g).card : ℤ)
      = ∑ g ∈ univ.filter (fun g => Fin G g), a G y g := by
    unfold a; rw [sum_boole, filter_filter]; congr 2; ext g; simp [and_comm, G.adj_comm]
  have h2 := sum_filter_add_sum_filter_not univ (fun g => Fin G g) (fun g => a G y g)
  rw [deg hr] at h2
  rw [h1]; unfold d B; linarith

/-- each finished neighbour of a vertex with one sign has its own neighbour of the other sign -/
theorem other_sign (hr : G.IsRegularOfDegree k) (hn : Fintype.card V = k ^ 2 + 1) (x y : V) :
    (M G k x y < 0 → (k : ℤ) - d G y ≤ (Pos G k x).card) ∧
    (0 < M G k x y → (k : ℤ) - d G y ≤ (Neg G k x).card) := by
  have key : ∀ (S : Finset V) (_ : y ∉ S) (_ : ∀ g, G.Adj g y → Fin G g → ∃ z ∈ S, G.Adj g z),
      (k : ℤ) - d G y ≤ S.card := by
    intro S hyS hS
    rw [← fin_nbrs hr]
    choose! f hf using hS
    norm_cast
    refine card_le_card_of_injOn f (fun g hg => ?_) fun g hg g' hg' e => ?_
    · simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq] at hg
      exact (hf g hg.1 hg.2).1
    · simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq] at hg hg'
      by_contra hne
      have h1 := hf g hg.1 hg.2
      have h2 := hf g' hg'.1 hg'.2
      have e : f g = f g' := e
      have := one_walk hr hn hg.2 hne hg.1 hg'.1.symm h1.2 (e ▸ h2.2.symm)
      exact hyS (this ▸ h1.1)
  constructor <;> intro h <;> refine key _ (by simp [Pos, Neg]; linarith) fun g hg hF => ?_ <;>
    by_contra hc <;> push Not at hc <;> have h0 := cancel hr hn x hF
  · have : ∑ z, M G k x z * a G z g < ∑ z : V, (0 : ℤ) := by
      refine sum_lt_sum (fun z _ => ?_) ⟨y, mem_univ y, by rw [a_adj G hg.symm]; linarith⟩
      by_cases hz : G.Adj g z
      · have : ¬ 0 < M G k x z := fun hp => hc z (by simp [Pos, hp]) hz
        rw [a_adj G hz.symm]; linarith
      · simp [a, G.adj_comm, hz]
    simp at this; linarith
  · have : ∑ z : V, (0 : ℤ) < ∑ z, M G k x z * a G z g := by
      refine sum_lt_sum (fun z _ => ?_) ⟨y, mem_univ y, by rw [a_adj G hg.symm]; linarith⟩
      by_cases hz : G.Adj g z
      · have : ¬ M G k x z < 0 := fun hp => hc z (by simp [Neg, hp]) hz
        rw [a_adj G hz.symm]; linarith
      · simp [a, G.adj_comm, hz]
    simp at this; linarith

/-- the two signs and `x` itself are different unfinished vertices -/
theorem card_signs (hr : G.IsRegularOfDegree k) (hn : Fintype.card V = k ^ 2 + 1) {x : V}
    (hx : x ∈ B G) : (Neg G k x).card + (Pos G k x).card + 1 ≤ (B G).card := by
  have hd : Disjoint (Neg G k x) (Pos G k x) := by
    rw [Finset.disjoint_left]; intro y; simp [Neg, Pos]; intro h; linarith
  have hx' : x ∉ Neg G k x ∪ Pos G k x := by simp [Neg, Pos, M_self hr]
  rw [← card_union_of_disjoint hd, ← card_insert_of_notMem hx']
  refine card_le_card fun y hy => ?_
  rw [mem_insert, mem_union] at hy
  rcases hy with rfl | hy | hy
  · exact hx
  · exact (zero_of hr hn (x := x) (by simp [Neg] at hy; exact hy.ne)).2
  · exact (zero_of hr hn (x := x) (by simp [Pos] at hy; exact hy.ne')).2

end Finished

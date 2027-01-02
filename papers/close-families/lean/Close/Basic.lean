import Mathlib

/-!
# Generalised quadrangles of order (q,q)

`Quad G s q`: `G` is the incidence graph of a generalised quadrangle of order `(q,q)`, and `s` tells
points from lines. `a G` is the adjacency matrix with integer entries.
-/

namespace Close

open Finset

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The incidence graph of a generalised quadrangle of order `(q,q)`, with colouring `s`. -/
structure Quad (G : SimpleGraph V) [DecidableRel G.Adj] (s : V → Bool) (q : ℕ) : Prop where
  /-- edges join a point and a line -/
  bip : ∀ u v, G.Adj u v → s u ≠ s v
  /-- every line has `q+1` points and every point is on `q+1` lines -/
  deg : ∀ v, G.degree v = q + 1
  /-- two points are on at most one common line -/
  quad : ∀ u v p r, G.Adj u p → G.Adj p v → G.Adj u r → G.Adj r v → u = v ∨ p = r
  /-- a point and a line that are not incident are joined by a path of length three -/
  path : ∀ x w, s x ≠ s w → ¬ G.Adj x w → ∃ y p, G.Adj x y ∧ G.Adj y p ∧ G.Adj p w
  /-- and by only one -/
  uniq : ∀ x w y p y' p', ¬ G.Adj x w → G.Adj x y → G.Adj y p → G.Adj p w →
    G.Adj x y' → G.Adj y' p' → G.Adj p' w → y = y' ∧ p = p'

/-- The adjacency matrix. -/
def a (G : SimpleGraph V) [DecidableRel G.Adj] (u v : V) : ℤ := if G.Adj u v then 1 else 0

abbrev ind (P : Prop) [Decidable P] : ℤ := if P then 1 else 0

section
variable {G : SimpleGraph V} [DecidableRel G.Adj]

theorem a_zo (u v : V) : a G u v = 0 ∨ a G u v = 1 := by unfold a; split_ifs <;> simp
theorem a_symm (u v : V) : a G u v = a G v u := by simp only [a, G.adj_comm]
@[simp] theorem a_self (u : V) : a G u u = 0 := by simp [a]
theorem a_of {u v : V} (h : G.Adj u v) : a G u v = 1 := if_pos h
theorem a_not {u v : V} (h : ¬ G.Adj u v) : a G u v = 0 := if_neg h
theorem a_nonneg (u v : V) : 0 ≤ a G u v := by rcases a_zo (G := G) u v with h | h <;> simp [h]
theorem a_le (u v : V) : a G u v ≤ 1 := by rcases a_zo (G := G) u v with h | h <;> simp [h]
theorem of_a {u v : V} (h : a G u v ≠ 0) : G.Adj u v := by by_contra h'; exact h (a_not h')
theorem a_sum (v : V) : ∑ u, a G v u = G.degree v := by
  rw [← SimpleGraph.card_neighborFinset_eq_degree, SimpleGraph.neighborFinset_eq_filter, card_filter]
  push_cast; rfl
end

/-- the sum of `h` over the neighbours of `x` -/
def nb (G : SimpleGraph V) [DecidableRel G.Adj] (h : V → ℤ) (x : V) : ℤ := ∑ y, a G x y * h y

/-- number of common neighbours -/
def cm (G : SimpleGraph V) [DecidableRel G.Adj] (x y : V) : ℤ := ∑ t, a G x t * a G t y

/-- the sum of `h` over the vertices of the other kind -/
def opp (s : V → Bool) (h : V → ℤ) (x : V) : ℤ := ∑ w, ind (s x ≠ s w) * h w

variable {G : SimpleGraph V} [DecidableRel G.Adj] {s : V → Bool} {q : ℕ}

theorem cm_symm (x y : V) : cm G x y = cm G y x :=
  sum_congr rfl fun t _ => by rw [a_symm x t, a_symm t y, mul_comm]

theorem cm_nonneg (x y : V) : 0 ≤ cm G x y := sum_nonneg fun t _ => mul_nonneg (a_nonneg _ _) (a_nonneg _ _)

theorem nb_nonneg {h : V → ℤ} (hh : ∀ x, 0 ≤ h x) (x : V) : 0 ≤ nb G h x :=
  sum_nonneg fun t _ => mul_nonneg (a_nonneg _ _) (hh _)

theorem nb_ge {h : V → ℤ} (hh : ∀ x, 0 ≤ h x) {x y : V} (hxy : G.Adj x y) : h y ≤ nb G h x := by
  have := single_le_sum (f := fun t => a G x t * h t) (fun t _ => mul_nonneg (a_nonneg _ _) (hh _)) (mem_univ y)
  simp only [a_of hxy, one_mul] at this; exact this

/-- two steps -/
theorem nb_nb (h : V → ℤ) (x : V) : nb G (nb G h) x = ∑ y, cm G x y * h y := by
  simp only [nb, cm, mul_sum, sum_mul]; rw [sum_comm]
  exact sum_congr rfl fun y _ => sum_congr rfl fun t _ => by ring

theorem nb_sym (g h : V → ℤ) : ∑ x, g x * nb G h x = ∑ x, nb G g x * h x := by
  simp only [nb, mul_sum, sum_mul]; rw [sum_comm]
  exact sum_congr rfl fun x _ => sum_congr rfl fun y _ => by rw [a_symm]; ring

namespace Quad

theorem row (h : Quad G s q) (v : V) : ∑ u, a G v u = q + 1 := by rw [a_sum, h.deg]; push_cast; rfl

theorem cm_self (h : Quad G s q) (x : V) : cm G x x = q + 1 := by
  rw [← h.row x, cm]
  exact sum_congr rfl fun t _ => by rw [a_symm t x]; rcases a_zo (G := G) x t with e | e <;> simp [e]

theorem cm_of (h : Quad G s q) {x y t : V} (hxy : x ≠ y) (h1 : G.Adj x t) (h2 : G.Adj t y) : cm G x y = 1 := by
  rw [cm, sum_eq_single t, a_of h1, a_of h2, one_mul]
  · intro u _ hu
    by_contra h3
    exact hu ((h.quad x y u t (of_a (left_ne_zero_of_mul h3)) (of_a (right_ne_zero_of_mul h3)) h1 h2).resolve_left hxy)
  · simp

theorem cm_pos {x y : V} (h : cm G x y ≠ 0) : ∃ t, G.Adj x t ∧ G.Adj t y := by
  obtain ⟨t, _, ht⟩ := exists_ne_zero_of_sum_ne_zero h
  exact ⟨t, of_a (left_ne_zero_of_mul ht), of_a (right_ne_zero_of_mul ht)⟩

theorem cm_zo (h : Quad G s q) {x y : V} (hxy : x ≠ y) : cm G x y = 0 ∨ cm G x y = 1 := by
  by_cases e : cm G x y = 0
  · exact .inl e
  · obtain ⟨t, h1, h2⟩ := cm_pos e; exact .inr (h.cm_of hxy h1 h2)

theorem side {u v : V} (h : Quad G s q) (e : G.Adj u v) : s v = !s u := by
  have := h.bip u v e; cases hu : s u <;> cases hv : s v <;> simp_all

/-- `A³ = 2q A + J'`, where `J'` joins every point to every line -/
theorem cube (h : Quad G s q) (x w : V) :
    ∑ y, a G x y * cm G y w = 2 * q * a G x w + ind (s x ≠ s w) := by
  by_cases hs : s x ≠ s w
  · by_cases hA : G.Adj x w
    · have : ∀ y, a G x y * cm G y w = a G x y + ind (w = y) * q := fun y => by
        by_cases e : w = y
        · subst e; rw [h.cm_self, a_of hA]; simp [ind]; ring
        · by_cases h1 : G.Adj x y
          · rw [h.cm_of (Ne.symm e) h1.symm hA]; simp [ind, e]
          · rw [a_not h1]; simp [ind, e]
      simp only [this, sum_add_distrib, h.row, a_of hA]
      simp [ind, hs]; ring
    · obtain ⟨y, p, h1, h2, h3⟩ := h.path x w hs hA
      have hyw : y ≠ w := fun e => hA (e ▸ h1)
      rw [sum_eq_single y, a_of h1, h.cm_of hyw h2 h3, a_not hA]
      · simp [ind, hs]
      · intro y' _ hne
        by_contra h4
        obtain ⟨p', h5, h6⟩ := cm_pos (right_ne_zero_of_mul h4)
        exact hne (h.uniq x w y' p' y p hA (of_a (left_ne_zero_of_mul h4)) h5 h6 h1 h2 h3).1
      · simp
  · have hA : ¬ G.Adj x w := fun e => hs (h.bip x w e)
    rw [a_not hA]
    simp only [ind, hs, ite_false, mul_zero, add_zero]
    refine sum_eq_zero fun y _ => ?_
    by_contra h4
    obtain ⟨p, h5, h6⟩ := cm_pos (right_ne_zero_of_mul h4)
    have e1 := h.side (of_a (left_ne_zero_of_mul h4)); have e2 := h.side h5; have e3 := h.side h6
    simp_all

theorem nb3 (h : Quad G s q) (g : V → ℤ) (x : V) : nb G (nb G (nb G g)) x = 2 * q * nb G g x + opp s g x := by
  have : nb G (nb G (nb G g)) x = ∑ w, (∑ y, a G x y * cm G y w) * g w := by
    rw [nb]; simp only [nb_nb, mul_sum, sum_mul]; rw [sum_comm]
    exact sum_congr rfl fun w _ => sum_congr rfl fun y _ => by ring
  rw [this, nb, opp, mul_sum, ← sum_add_distrib]
  exact sum_congr rfl fun w _ => by rw [h.cube]; ring

/-- the number of vertices of each kind -/
theorem size (h : Quad G s q) (x : V) : opp s (fun _ => 1) x = (q + 1) * (q ^ 2 + 1) := by
  have e : ∀ c : ℤ, nb G (fun _ => c) = fun _ => (q + 1) * c := fun c => by
    funext v; rw [nb, ← sum_mul, h.row]
  have := h.nb3 (fun _ => 1) x
  simp only [e] at this
  linarith

end Quad
end Close

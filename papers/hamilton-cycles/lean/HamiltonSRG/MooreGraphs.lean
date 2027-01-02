import HamiltonSRG.OneFan
import HamiltonSRG.Param
import HSUnique.Main
import MooreWindows.ShortHamilton
import MooreWindows.CycleMeaning

/-! # Strongly regular graphs with `μ = 1` and no triangles

Integrality leaves degrees 2, 3, 7 and 57. Degree 2 is the pentagon, degree 3 the Petersen graph.
Degree 7 is the Hoffman-Singleton graph, by uniqueness. At degree 57 we use the Hamilton cycle
constructed in `MooreWindows`; whether such a graph exists is open. -/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace HamSRG
open SimpleGraph Finset

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}

/-- A closed list through all vertices. -/
theorem ham_of_list {W : Type*} (l : List W) (e : W → V) (inj : Function.Injective e)
    (ch : l.IsChain fun x y => G.Adj (e x) (e y)) (nd : l.Nodup)
    (cl : ∀ x ∈ l.head?, ∀ y ∈ l.getLast?, G.Adj (e y) (e x)) (len : l.length = Fintype.card V)
    (h3 : 3 ≤ Fintype.card V) : G.IsHamiltonian := by
  have ne : l ≠ [] := by rintro rfl; simp at len; omega
  have nd' : (l.map e).Nodup := nd.map inj
  obtain ⟨a, ha⟩ : ∃ a, l.head? = some a := ⟨_, List.head?_eq_some_head ne⟩
  obtain ⟨b, hb⟩ : ∃ b, l.getLast? = some b := ⟨_, List.getLast?_eq_some_getLast ne⟩
  have p : Pth G (l.map e) (e a) (e b) := ⟨by rwa [List.isChain_map], by simp [ha], by simp [hb]⟩
  refine (p.ring (cl a ha b hb)).isHamiltonian nd' (fun x => ?_) h3
  have : (l.map e).toFinset = univ := by
    rw [← card_eq_iff_eq_univ, List.toFinset_card_of_nodup nd', List.length_map, len]
  rw [← List.mem_toFinset, this]; exact mem_univ x

def hsList : List HSUnique.W := [(false, 0, 0), (true, 4, 0), (true, 4, 3), (true, 4, 1), (true, 4, 4), (false, 1, 0), (true, 1, 1), (true, 1, 3), (false, 1, 2), (false, 1, 3), (true, 4, 2), (false, 3, 0), (false, 3, 4), (true, 0, 4), (false, 2, 4), (false, 2, 3), (true, 2, 2), (false, 3, 1), (true, 3, 0), (true, 3, 3), (false, 0, 3), (true, 0, 3), (false, 3, 3), (false, 3, 2), (true, 2, 3), (false, 4, 0), (true, 3, 2), (false, 1, 4), (true, 1, 0), (false, 4, 1), (true, 2, 4), (true, 2, 1), (false, 2, 2), (false, 2, 1), (false, 2, 0), (true, 0, 0), (true, 0, 2), (false, 0, 2), (true, 1, 2), (true, 1, 4), (false, 0, 4), (true, 3, 4), (false, 1, 1), (true, 0, 1), (false, 0, 1), (true, 3, 1), (false, 4, 4), (false, 4, 3), (false, 4, 2), (true, 2, 0)]

theorem hs_cycle : hsList.IsChain HSUnique.HS.Adj ∧ hsList.Nodup ∧
    HSUnique.HS.Adj (hsList.getLast (by decide)) (hsList.head (by decide)) ∧
    hsList.length = 50 := by decide +kernel

section
variable [DecidableRel G.Adj] {v k : ℕ}

theorem moore_of (hs : G.IsSRGWith v k 0 1) : HSUnique.Moore G k where
  regular := hs.regular
  tri := by
    intro x y z xy yz zx
    have := hs.of_adj x y xy
    rw [Fintype.card_eq_zero_iff] at this
    exact this.false ⟨z, zx.symm, yz⟩
  ex := fun ne na => one_ex hs ne na
  uniq := fun ne h1 h2 h3 h4 => by
    refine one_uniq hs ne (fun a => ?_) h1 h2 h3 h4
    have := hs.of_adj _ _ a
    rw [Fintype.card_eq_zero_iff] at this
    exact this.false ⟨_, h1.symm, h2.symm⟩

theorem ham_seven (h : HSUnique.Moore G 7) (c : Fintype.card V = 50) : G.IsHamiltonian := by
  have : Nonempty V := Fintype.card_pos_iff.1 (by omega)
  obtain ⟨e⟩ := HSUnique.unique_seven h
  obtain ⟨h1, h2, h3, h4⟩ := hs_cycle
  refine ham_of_list hsList e e.injective (h1.imp fun _ _ a => e.map_adj_iff.2 a) h2 ?_
    (by rw [h4, c]) (by omega)
  intro x hx y hy
  rw [List.head?_eq_some_head (by decide)] at hx
  rw [List.getLast?_eq_some_getLast (by decide)] at hy
  cases hx; cases hy
  exact e.map_adj_iff.2 h3

theorem ham_57 (h : HSUnique.Moore G 57) (c : Fintype.card V = 3250) : G.IsHamiltonian := by
  let e : V ≃ Fin 3250 := Fintype.equivFinOfCardEq c
  let M : MooreWindows.Short.Moore (Fin 3250) :=
    { order := Fintype.card_fin _
      N := fun x => (G.neighborFinset (e.symm x)).map e.toEmbedding
      reg := fun x => by rw [card_map, G.card_neighborFinset_eq_degree, h.regular.degree_eq]
      loopless := fun x hx => by simp at hx
      symm := fun {x y} hy => by simp at hy ⊢; exact hy.symm
      triangle := fun {x y} hy => by
        ext z
        simp only [mem_inter, mem_map_equiv, mem_neighborFinset, notMem_empty, iff_false] at hy ⊢
        exact fun ⟨a, b⟩ => h.tri hy b a.symm
      square := fun {x y} ne => by
        rw [card_le_one]
        intro a ha b hb
        simp only [mem_inter, mem_map_equiv, mem_neighborFinset] at ha hb
        exact e.symm.injective (h.uniq (fun q => ne (e.symm.injective q)) ha.1.symm ha.2.symm
          hb.1.symm hb.2.symm) }
  obtain ⟨C, hC⟩ := M.hamiltonian
  obtain ⟨f, f0, fs, fn, -⟩ := C.tour
  have hc : #C.S = 3250 := by rw [hC, card_univ, Fintype.card_fin]
  rw [hc] at f0 fn
  have ad : ∀ i, G.Adj (e.symm (f i)) (e.symm (f (i + 1))) := fun i => by
    have := fs i
    simpa [M] using this
  refine ham_of_list ((List.range 3250).map f) e.symm e.symm.injective ?_ ?_ ?_
    (by rw [List.length_map, List.length_range, c]) (by omega)
  · rw [List.isChain_map, List.isChain_iff_getElem]
    intro i hi
    simpa using ad i
  · refine List.Nodup.map_on ?_ List.nodup_range
    intro i hi j hj q
    rw [List.mem_range] at hi hj
    rcases lt_trichotomy i j with a | a | a
    · exact absurd q (fn i j a hj)
    · exact a
    · exact absurd q.symm (fn j i a hi)
  · intro x hx y hy
    have ex : x = f 0 := by
      rw [List.head?_map, List.head?_range] at hx
      simpa using hx.symm
    have ey : y = f 3249 := by
      rw [List.getLast?_map, List.getLast?_range] at hy
      simpa using hy.symm
    rw [ex, ey, ← f0]
    exact ad 3249

theorem ham_two (h : HSUnique.Moore G 2) (c : Fintype.card V = 5) : G.IsHamiltonian := by
  have : Nonempty V := Fintype.card_pos_iff.1 (by omega)
  obtain ⟨c0, c1, c2, c3, c4, p⟩ := h.exists_pent le_rfl
  have n02 : c0 ≠ c2 := fun e => h.tri p.h23 p.h34 (e ▸ p.h40)
  have n03 : c0 ≠ c3 := fun e => h.tri p.h01 p.h12 (e ▸ p.h23)
  have n13 : c1 ≠ c3 := fun e => h.tri p.h34 p.h40 (e ▸ p.h01)
  have n14 : c1 ≠ c4 := fun e => h.tri p.h12 p.h23 (e ▸ p.h34)
  have n24 : c2 ≠ c4 := fun e => h.tri p.h40 p.h01 (e ▸ p.h12)
  refine ham_of_list [c0, c1, c2, c3, c4] id Function.injective_id ?_ ?_ ?_ (by rw [c]; rfl)
    (by omega)
  · simp [p.h01, p.h12, p.h23, p.h34]
  · simp [p.h01.ne, p.h12.ne, p.h23.ne, p.h34.ne, p.h40.ne.symm, n02, n03, n13, n14, n24]
  · simp [p.h40]

/-- Degrees 2, 3, 7, 57. -/
theorem moore_degrees (hs : G.IsSRGWith v k 0 1) (h2 : 2 ≤ k) (v0 : 0 < v) :
    v = k * k + 1 ∧ (k = 2 ∨ k = 3 ∨ k = 7 ∨ k = 57) := by
  have p := IsSRGWith.param_eq G hs v0
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
  simp only [Nat.sub_zero, Nat.add_sub_cancel, mul_one] at p
  have hpos : 1 ≤ (j + 1) * j := by nlinarith
  have hv : v = (j + 1) * (j + 1) + 1 := by
    have : (j + 1) * (j + 1) = (j + 1) * j + (j + 1) := by ring
    omega
  refine ⟨hv, ?_⟩
  by_cases h3 : j = 1
  · left; omega
  right
  obtain ⟨r, m, f, r1, m1, h1, h2, h3⟩ := eigen hs (by
    have := Nat.mul_le_mul_right (j + 1) (show 3 ≤ j + 1 by omega)
    omega) (by omega)
  obtain rfl : m = r + 1 := by omega
  rw [hv, Nat.add_sub_cancel] at h3
  have hj : j = r * (r + 1) := by omega
  rw [hj] at h3
  have d : (2 * (r : ℤ) + 1) ∣ 15 := by
    refine ⟨16 * r ^ 4 + 40 * r ^ 3 + 60 * r ^ 2 + 34 * r + 15 - 32 * f, ?_⟩
    have h3 : ((r : ℤ) + (r + 1)) * f + (r * (r + 1) + 1) =
      (r + 1) * ((r * (r + 1) + 1) * (r * (r + 1) + 1)) := by exact_mod_cast h3
    linear_combination 32 * h3
  have d' : (2 * r + 1) ∣ 15 := by exact_mod_cast d
  have r7 : r ≤ 7 := by have := Nat.le_of_dvd (by norm_num) d'; omega
  rw [hj]
  clear h3 d p hpos hv h1 hj
  interval_cases r <;> simp_all

end
end HamSRG

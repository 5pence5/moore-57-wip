import Halving.Lower
import Halving.Count

/-!
# One majority step

From a set `S` form `maj G S`: a vertex of `S` stays if it has at least 28 neighbours in `S`, and
another vertex enters if it has at least 30. We count, over all `S` of a given size, how many
neighbours of a fixed vertex lie in `maj G S`, and how often two neighbours are treated alike.
-/

open Finset Polynomial

namespace Halving

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

/-- The rule: `e` says whether the vertex is in the set, `i` is the number of its neighbours. -/
def T (e : Bool) (i : ℕ) : Bool := if e then 28 ≤ i else 30 ≤ i

def maj (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V) : Finset V :=
  {u | T (u ∈ S) (p G S u) = true}

def A (e b : ℕ) : ℕ := ∑ r ∈ range 57, Nat.choose 56 r *
  ((if T false (e+r) then 0 else b^r) + (if T true (e+r) then 0 else b^(r+1)))
def B (e b : ℕ) : ℕ := ∑ r ∈ range 57, Nat.choose 56 r *
  ((if T false (e+r) then b^r else 0) + (if T true (e+r) then b^(r+1) else 0))

/-- The block of a neighbour `u` of `w`. -/
def C (G : SimpleGraph V) [DecidableRel G.Adj] (w u : V) : Finset V := (G.neighborFinset u).erase w
def D (G : SimpleGraph V) [DecidableRel G.Adj] (w u : V) : Finset V := insert u (C G w u)

lemma u_notMem_C (w u : V) : u ∉ C G w u := by simp [C]

section
variable (hG : G.IsSRGWith 3250 57 0 1)
include hG

lemma card_C {w u : V} (h : G.Adj w u) : #(C G w u) = 56 := by
  rw [C, card_erase_of_mem (by simpa using h.symm), SimpleGraph.card_neighborFinset_eq_degree,
    hG.regular u]

lemma no_tri {a b c : V} (h1 : G.Adj a b) (h2 : G.Adj b c) : ¬ G.Adj a c := fun h => by
  have := hG.of_adj a c h
  rw [Fintype.card_eq_zero_iff] at this
  exact this.elim ⟨b, h1, h2.symm⟩

lemma two_path {a b x y : V} (h : a ≠ b) (h1 : G.Adj a x) (h2 : G.Adj b x) (h3 : G.Adj a y)
    (h4 : G.Adj b y) : x = y :=
  card_le_one.1 (common_le hG h.symm) x (by simp [h1, h2]) y (by simp [h3, h4])

lemma exists_mid {a b : V} (h : a ≠ b) (h1 : ¬ G.Adj a b) : ∃ x, G.Adj a x ∧ G.Adj x b := by
  have := hG.of_not_adj h h1
  obtain ⟨⟨x, hx⟩⟩ := Fintype.card_pos_iff.1 (this ▸ Nat.one_pos)
  exact ⟨x, hx.1, hx.2.symm⟩

lemma D_disj (w : V) : ∀ i ∈ G.neighborFinset w, ∀ j ∈ G.neighborFinset w, i ≠ j →
    Disjoint (D G w i) (D G w j) := by
  intro i hi j hj hij
  simp only [SimpleGraph.mem_neighborFinset] at hi hj
  rw [disjoint_left]
  intro z hz hz'
  simp only [D, C, mem_insert, mem_erase, SimpleGraph.mem_neighborFinset] at hz hz'
  rcases hz with rfl | ⟨hw, hz⟩ <;> rcases hz' with e | ⟨hw', hz'⟩
  · exact hij e
  · exact no_tri hG hj hz' hi
  · subst e; exact no_tri hG hi hz hj
  · exact hw (two_path hG hij hi.symm hj.symm hz hz').symm

lemma w_notMem (w : V) : w ∉ (G.neighborFinset w).biUnion (D G w) := by
  simp only [mem_biUnion, SimpleGraph.mem_neighborFinset, D, C, mem_insert, mem_erase, not_exists,
    not_and, ne_eq, not_true, false_and, or_false]
  rintro u h rfl; exact G.loopless.irrefl _ h

lemma univ_eq (w : V) : (univ : Finset V) = insert w ((G.neighborFinset w).biUnion (D G w)) := by
  symm; rw [eq_univ_iff_forall]; intro z
  by_cases h : z = w
  · exact h ▸ mem_insert_self _ _
  refine mem_insert_of_mem (mem_biUnion.2 ?_)
  by_cases h1 : G.Adj w z
  · exact ⟨z, by simpa using h1, mem_insert_self _ _⟩
  · obtain ⟨x, hx, hx'⟩ := exists_mid hG (Ne.symm h) h1
    exact ⟨x, by simpa using hx, by simp [D, C, h, hx']⟩

/-- The weight of a block. -/
noncomputable def wt (G : SimpleGraph V) [DecidableRel G.Adj] (w : V) (b e : ℕ) (u : V)
    (R : Finset V) : ℕ[X] :=
  (b : ℕ[X]) ^ #R * if T (u ∈ R) (e + #(R ∩ C G w u)) then X else 1

omit hG in
lemma block_term (b : ℕ) (s : Bool) (r k : ℕ) : (b : ℕ[X])^k * (if T s r then X else 1) =
    ((if T s r then 0 else b^k : ℕ) : ℕ[X]) + ((if T s r then b^k else 0 : ℕ) : ℕ[X]) * X := by
  split_ifs <;> simp

lemma block_sum (b e : ℕ) {w u : V} (h : G.Adj w u) :
    ∑ R ∈ (D G w u).powerset, wt G w b e u R = (A e b : ℕ[X]) + (B e b : ℕ[X]) * X := by
  rw [D, sum_point (u_notMem_C w u)]
  have h1 : ∑ S ∈ (C G w u).powerset, wt G w b e u S =
      ∑ S ∈ (C G w u).powerset, (b:ℕ[X])^#S * if T false (e + #S) then X else 1 := by
    refine sum_congr rfl fun S hS => ?_
    have hS := mem_powerset.1 hS
    have : u ∉ S := fun h => u_notMem_C w u (hS h)
    rw [wt, inter_eq_left.2 hS]; simp [this]
  have h2 : ∑ S ∈ (C G w u).powerset, wt G w b e u (insert u S) =
      ∑ S ∈ (C G w u).powerset, (b:ℕ[X])^(#S+1) * if T true (e + #S) then X else 1 := by
    refine sum_congr rfl fun S hS => ?_
    have hS := mem_powerset.1 hS
    have : u ∉ S := fun h => u_notMem_C w u (hS h)
    rw [wt, insert_inter_of_notMem (u_notMem_C w u), inter_eq_left.2 hS, card_insert_of_notMem this]
    simp
  rw [h1, h2, sum_size _ fun r => (b:ℕ[X])^r * if T false (e + r) then X else 1,
    sum_size _ fun r => (b:ℕ[X])^(r+1) * if T true (e + r) then X else 1, card_C hG h]
  unfold A B
  push_cast
  rw [sum_mul, ← sum_add_distrib, ← sum_add_distrib]
  refine sum_congr rfl fun r _ => ?_
  rw [block_term b, block_term b]
  simp only [nsmul_eq_mul]; push_cast; ring

/-- The sum over the sets `S` with (`e = 1`) or without (`e = 0`) the vertex `w`. -/
lemma part_sum (b : ℕ) (w : V) (e : ℕ) (f : Finset V → Finset V)
    (hf : ∀ S ⊆ (G.neighborFinset w).biUnion (D G w), #(f S) = #S + e ∧
      (∀ u ∈ G.neighborFinset w, (u ∈ f S ↔ u ∈ S)) ∧
      ∀ u ∈ G.neighborFinset w, p G (f S) u = e + #(S ∩ C G w u)) :
    ∑ S ∈ ((G.neighborFinset w).biUnion (D G w)).powerset,
      (b : ℕ[X])^#(f S) * X ^ p G (maj G (f S)) w =
      (b : ℕ[X])^e * ((A e b : ℕ[X]) + (B e b : ℕ[X]) * X)^57 := by
  have h1 : ∏ u ∈ G.neighborFinset w, ((A e b : ℕ[X]) + (B e b : ℕ[X]) * X) =
      ((A e b : ℕ[X]) + (B e b : ℕ[X]) * X)^57 := by
    rw [prod_const, SimpleGraph.card_neighborFinset_eq_degree, hG.regular w]
  rw [← h1, ← prod_congr rfl fun u hu => block_sum hG b e (by simpa using hu),
    ← sum_blocks _ _ (D_disj hG w), mul_sum]
  refine sum_congr rfl fun S hS => ?_
  have hS := mem_powerset.1 hS
  obtain ⟨a1, a2, a3⟩ := hf S hS
  unfold wt
  rw [prod_mul_distrib, prod_pow_eq_pow_sum, ← mul_assoc, ← pow_add]
  congr 1
  · rw [a1, add_comm]; congr 2
    rw [← card_biUnion fun i hi j hj hij =>
      (D_disj hG w i hi j hj hij).mono inter_subset_right inter_subset_right,
      ← inter_biUnion, inter_eq_left.2 hS]
  · rw [prod_ite, prod_const, prod_const_one, mul_one]
    unfold p
    congr 2
    ext u
    simp only [mem_inter, mem_filter]
    refine and_congr_right fun hu => ?_
    have h2 : S ∩ D G w u ∩ C G w u = S ∩ C G w u := by
      rw [inter_assoc, inter_eq_right.2 (show C G w u ⊆ D G w u from subset_insert _ _)]
    rw [h2, maj, mem_filter, a3 u hu]
    simp [a2 u hu, D]

/-- The number of red neighbours after the majority step, by size of `S`. -/
theorem law_gen (b : ℕ) (w : V) (j : ℕ) :
    ∑ S : Finset V, b ^ #S * (if p G (maj G S) w = j then 1 else 0) =
      Nat.choose 57 j * (A 0 b ^ (57-j) * B 0 b ^ j + b * (A 1 b ^ (57-j) * B 1 b ^ j)) := by
  have hw := w_notMem hG w
  have h0 := part_sum hG b w 0 id (fun S hS => ⟨rfl, fun _ _ => Iff.rfl, fun u hu => by
    have : w ∉ S := fun h => hw (hS h)
    unfold p C; rw [id, zero_add]; congr 1; ext z
    simp only [mem_inter, mem_erase]
    exact ⟨fun h => ⟨h.2, fun e => this (e ▸ h.2), h.1⟩, fun h => ⟨h.2.2, h.1⟩⟩⟩)
  have h1 := part_sum hG b w 1 (insert w) (fun S hS => by
    have hwS : w ∉ S := fun h => hw (hS h)
    refine ⟨card_insert_of_notMem hwS, fun u hu => ?_, fun u hu => ?_⟩
    · have : u ≠ w := by rintro rfl; simp at hu
      simp [this]
    · have hu : G.Adj w u := by simpa using hu
      unfold p C
      rw [inter_insert_of_mem (by simpa using hu.symm), card_insert_of_notMem (by simp [hwS]), add_comm]
      congr 2; ext z
      simp only [mem_inter, mem_erase]
      exact ⟨fun h => ⟨h.2, fun e => hwS (e ▸ h.2), h.1⟩, fun h => ⟨h.2.2, h.1⟩⟩)
  have h2 : ∑ S : Finset V, (b : ℕ[X])^#S * X ^ p G (maj G S) w =
      ((A 0 b : ℕ[X]) + (B 0 b : ℕ[X]) * X)^57 +
        (b : ℕ[X]) * ((A 1 b : ℕ[X]) + (B 1 b : ℕ[X]) * X)^57 := by
    rw [← powerset_univ, univ_eq hG w, sum_point hw]
    simp only [id, pow_zero, one_mul, pow_one] at h0 h1
    rw [h0, h1]
  have cf : ∀ (m i : ℕ), lcoeff ℕ j (Polynomial.C m * X ^ i) = if i = j then m else 0 := by
    intro m i; rw [lcoeff_apply, coeff_C_mul_X_pow]; simp [eq_comm]
  have h3 := congrArg (lcoeff ℕ j) h2
  have h4 : ∀ a c : ℕ, lcoeff ℕ j (((a : ℕ[X]) + (c : ℕ[X]) * X)^57) =
      Nat.choose 57 j * (a^(57-j) * c^j) := by
    intro a c
    rw [add_comm, add_pow, map_sum]
    have : ∀ i ∈ range (57+1),
        lcoeff ℕ j (((c : ℕ[X]) * X)^i * (a : ℕ[X])^(57-i) * (Nat.choose 57 i : ℕ[X]))
        = if i = j then Nat.choose 57 i * (a^(57-i) * c^i) else 0 := by
      intro i _
      rw [← cf]; congr 1
      have e : ∀ m : ℕ, (Polynomial.C m : ℕ[X]) = (m : ℕ[X]) := fun m => by
        simpa using C_eq_natCast (R := ℕ) m
      rw [e]; push_cast; ring
    rw [sum_congr rfl this, sum_ite_eq']
    split_ifs with h
    · rfl
    · rw [Nat.choose_eq_zero_of_lt (by rw [mem_range] at h; omega), zero_mul]
  have h5 : ∀ P : ℕ[X], lcoeff ℕ j ((b : ℕ[X]) * P) = b * lcoeff ℕ j P := by
    intro P; rw [← nsmul_eq_mul, map_nsmul, smul_eq_mul]
  rw [map_sum, map_add, h5, h4, h4] at h3
  rw [mul_add, mul_left_comm _ b]
  rw [← h3]
  refine sum_congr rfl fun S _ => ?_
  rw [mul_ite, mul_one, mul_zero, ← cf]; congr 1; simp

end
end Halving

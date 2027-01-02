import Rigidity.Basic

/-!
# Lost and gained neighbours

`A` and `B` are Moore graphs of degree `k` on the same vertices. `f x` is the number of
neighbours that `x` loses. Everything here is local counting: no eigenvalues.
-/

namespace Rigidity

open Finset

variable {V : Type*} [Fintype V] [DecidableEq V]

abbrev ind (P : Prop) [Decidable P] : ℤ := if P then 1 else 0

variable (A B : SimpleGraph V) [DecidableRel A.Adj] [DecidableRel B.Adj] {k : ℕ}

/-- the number of neighbours of `x` in `A` that are not neighbours in `B` -/
def f (x : V) : ℤ := ∑ y, a A x y * (1 - a B x y)

/-- common neighbours of `x` in `A` and of `u` in `B` -/
def c (x u : V) : ℤ := ∑ y, a A x y * a B u y

/-- neighbours of `u` in `Z` -/
def cz (u : V) (Z : Finset V) : ℤ := ∑ y ∈ Z, a B u y

/-- gained neighbours of `u` in `Z` -/
def gn (u : V) (Z : Finset V) : ℤ := ∑ y ∈ Z, a B u y * (1 - a A u y)

variable {A B}

theorem a_nonneg {G : SimpleGraph V} [DecidableRel G.Adj] (u v : V) : 0 ≤ a G u v := by
  rcases a_zo (G := G) u v with h | h <;> simp [h]

theorem a_le {G : SimpleGraph V} [DecidableRel G.Adj] (u v : V) : a G u v ≤ 1 := by
  rcases a_zo (G := G) u v with h | h <;> simp [h]

theorem f_eq (hA : Moore A k) (x : V) : f A B x = k - c A B x x := by
  rw [f, c, ← hA.row x, ← sum_sub_distrib]; exact sum_congr rfl fun y _ => by ring

theorem f_swap (hA : Moore A k) (hB : Moore B k) (x : V) : f B A x = f A B x := by
  rw [f_eq hA, f_eq hB, c, c]; congr 1; exact sum_congr rfl fun y _ => mul_comm _ _

theorem f_nonneg (x : V) : 0 ≤ f A B x :=
  sum_nonneg fun y _ => mul_nonneg (a_nonneg _ _) (by linarith [a_le (G := B) x y])

theorem c_nonneg (x u : V) : 0 ≤ c A B x u :=
  sum_nonneg fun y _ => mul_nonneg (a_nonneg _ _) (a_nonneg _ _)

theorem cz_nonneg (u : V) (Z : Finset V) : 0 ≤ cz B u Z := sum_nonneg fun y _ => a_nonneg _ _

theorem gn_nonneg (u : V) (Z : Finset V) : 0 ≤ gn A B u Z :=
  sum_nonneg fun y _ => mul_nonneg (a_nonneg _ _) (by linarith [a_le (G := A) u y])

theorem gn_le (u : V) (Z : Finset V) : gn A B u Z ≤ cz B u Z :=
  sum_le_sum fun y _ => by
    rcases a_zo (G := A) u y with h | h <;> rcases a_zo (G := B) u y with h' | h' <;> simp [h, h']

/-- `u ≠ x` has at most one neighbour among the neighbours of `x`, and none if `u ~ x`. -/
theorem nbr_le (hA : Moore A k) {x u : V} {Z : Finset V} (hZ : ∀ y ∈ Z, A.Adj x y) (hu : u ≠ x) :
    cz A u Z ≤ 1 - a A u x := by
  have h := hA.sq u x
  rw [if_neg hu, add_zero] at h
  rw [← h, cz]
  calc ∑ y ∈ Z, a A u y = ∑ y ∈ Z, a A u y * a A y x :=
        sum_congr rfl fun y hy => by rw [a_of (hZ y hy).symm, mul_one]
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg (subset_univ _) fun y _ _ =>
        mul_nonneg (a_nonneg _ _) (a_nonneg _ _)

theorem cz_le_gn (hA : Moore A k) {x u : V} {Z : Finset V} (hZ : ∀ y ∈ Z, A.Adj x y) (hu : u ≠ x) :
    cz B u Z ≤ gn A B u Z + 1 - ind (u ∈ Z) := by
  have h1 : cz B u Z ≤ gn A B u Z + cz A u Z := by
    rw [cz, gn, cz, ← sum_add_distrib]
    exact sum_le_sum fun y _ => by
      rcases a_zo (G := A) u y with h | h <;> rcases a_zo (G := B) u y with h' | h' <;> simp [h, h']
  have h2 := nbr_le hA hZ hu
  have h3 : ind (u ∈ Z) ≤ a A u x := by
    by_cases h : u ∈ Z
    · simp [ind, h, a_of (hZ u h).symm]
    · simp [ind, h, a_nonneg]
  linarith

theorem sum_gn (hA : Moore A k) (hB : Moore B k) (Z : Finset V) :
    ∑ u, gn A B u Z = ∑ y ∈ Z, f A B y := by
  simp only [gn]
  rw [sum_comm]
  refine sum_congr rfl fun y _ => ?_
  rw [← f_swap hA hB, f]
  exact sum_congr rfl fun u _ => by rw [a_symm u y, a_symm (G := A) u y]

theorem cz_self (hA : Moore A k) {x : V} {Z : Finset V} (hZ : ∀ y ∈ Z, A.Adj x y) :
    cz B x Z ≤ k - f A B x := by
  rw [f_eq hA, sub_sub_cancel, c, cz]
  calc ∑ y ∈ Z, a B x y = ∑ y ∈ Z, a A x y * a B x y :=
        sum_congr rfl fun y hy => by rw [a_of (hZ y hy), one_mul]
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg (subset_univ _) fun y _ _ =>
        mul_nonneg (a_nonneg _ _) (a_nonneg _ _)

/-- Every ordered pair of distinct vertices is joined by an edge or a path of length two. -/
theorem pairs (hB : Moore B k) (S T : Finset V) :
    ∑ y ∈ S, ∑ z ∈ T, (1 - ind (y = z)) =
      ∑ u, cz B u S * cz B u T + ∑ y ∈ S, cz B y T - k * ∑ y ∈ S, ind (y ∈ T) := by
  have h : ∀ y z, 1 - ind (y = z) = ∑ u, a B y u * a B u z + a B y z - k * ind (y = z) := fun y z => by
    rw [hB.sq]; by_cases e : y = z <;> simp [ind, e] <;> ring
  simp only [h, sum_add_distrib, sum_sub_distrib]
  congr 1
  · congr 1
    rw [sum_congr rfl fun y _ => sum_comm, sum_comm]
    refine sum_congr rfl fun u _ => ?_
    rw [cz, cz, sum_mul_sum]
    exact sum_congr rfl fun y _ => sum_congr rfl fun z _ => by rw [a_symm y u]
  · simp [ind, mul_sum, mul_comm]

/-- **Block lemma.** Let `Z` be a set of neighbours of `x` in `A`, and let `v` be any vertex. If `v`
has `q` neighbours of `B` in `Z`, then `Z` loses at least `q (|Z| - q)` neighbours, up to the
`k - f x` kept neighbours of `x` when `v ≠ x`. -/
theorem block (hA : Moore A k) (hB : Moore B k) {x : V} {Z : Finset V} (hZ : ∀ y ∈ Z, A.Adj x y)
    (v : V) : cz B v Z * (Z.card - cz B v Z) ≤ ∑ y ∈ Z, f A B y + if v = x then 0 else k - f A B x := by
  set Q := Z.filter (B.Adj v)
  set O := Z.filter (fun y => ¬ B.Adj v y)
  have split : ∀ u, cz B u Z = cz B u Q + cz B u O := fun u => (sum_filter_add_sum_filter_not ..).symm
  have hQ : (Q.card : ℤ) = cz B v Z := by
    rw [cz]; simp only [a]; rw [← sum_filter]; simp [Q]
  have hO : (O.card : ℤ) = Z.card - cz B v Z := by
    have : Q.card + O.card = Z.card := card_filter_add_card_filter_not ..
    rw [← hQ, ← this]; push_cast; ring
  have hxZ : x ∉ Z := fun h => A.loopless.irrefl x (hZ x h)
  have vO : cz B v O = 0 := sum_eq_zero fun y hy => a_not (mem_filter.1 hy).2
  have disj : ∀ y ∈ O, y ∉ Q := fun y hy h => (mem_filter.1 hy).2 (mem_filter.1 h).2
  have cnt : (Q.card : ℤ) * O.card = ∑ u, (cz B u O * cz B u Q + ind (u ∈ O) * cz B u Q) := by
    have h := pairs hB O Q
    have h1 : ∑ y ∈ O, ∑ z ∈ Q, (1 - ind (y = z)) = (Q.card : ℤ) * O.card := by
      rw [sum_congr rfl fun y hy => sum_congr rfl fun z hz => ?_]
      · exact (by simp [mul_comm] : ∑ y ∈ O, ∑ z ∈ Q, (1 : ℤ) = (Q.card : ℤ) * O.card)
      · have : y ≠ z := fun e => disj y hy (e ▸ hz)
        simp [ind, this]
    have h2 : ∑ y ∈ O, ind (y ∈ Q) = 0 := sum_eq_zero fun y hy => if_neg (disj y hy)
    rw [← h1, h, h2, sum_add_distrib]
    simp [ind, ite_mul]
  have hk : 0 ≤ (k : ℤ) - f A B x := by rw [f_eq hA]; linarith [c_nonneg (A := A) (B := B) x x]
  rw [← hQ, hQ, ← hO, ← hQ, cnt, ← sum_gn hA hB]
  have : ∑ u, (gn A B u Z + ind (u = x) * (if v = x then 0 else (k : ℤ) - f A B x)) =
      ∑ u, gn A B u Z + if v = x then 0 else (k : ℤ) - f A B x := by
    rw [sum_add_distrib]; simp [ind, ite_mul]
  rw [← this]
  refine sum_le_sum fun u _ => ?_
  have hg := gn_nonneg (A := A) (B := B) u Z
  have q0 := cz_nonneg (B := B) u Q
  have o0 := cz_nonneg (B := B) u O
  have OZ : ind (u ∈ O) ≤ ind (u ∈ Z) := by
    by_cases h : u ∈ O
    · simp [ind, h, (mem_filter.1 h).1]
    · simp only [ind, h, if_false]; split_ifs <;> simp
  have O01 : ind (u ∈ O) = 0 ∨ ind (u ∈ O) = 1 := by by_cases h : u ∈ O <;> simp [ind, h]
  by_cases hux : u = x
  · subst hux
    have : ind (u ∈ O) = 0 := if_neg fun h => hxZ (mem_filter.1 h).1
    rw [this]
    by_cases hv : v = u
    · subst hv; rw [vO]; simpa using hg
    · have q1 := nbr_le hB (Z := Q) (fun y hy => (mem_filter.1 hy).2) (Ne.symm hv)
      have := a_nonneg (G := B) u v
      have h3 := cz_self (B := B) hA hZ
      rw [split] at h3
      simp only [hv, if_false, ind, if_true]
      nlinarith
  · have h1 := cz_le_gn (B := B) hA hZ hux
    rw [split] at h1
    simp only [ind, hux, if_false, zero_mul, add_zero]
    change _ + ind (u ∈ O) * _ ≤ _
    by_cases hv : u = v
    · subst hv
      rw [vO] at h1 ⊢
      rcases O01 with h | h <;> rw [h] at OZ ⊢ <;> linarith
    · have q1 := nbr_le hB (Z := Q) (fun y hy => (mem_filter.1 hy).2) hv
      have := a_nonneg (G := B) u v
      obtain h | h : cz B u Q = 0 ∨ cz B u Q = 1 := by omega
      · rw [h]; simpa using hg
      · rw [h] at h1 ⊢; linarith

/-- **Pair lemma** (Lemma 2.3 of the paper). If every `u ≠ x` has at most `q` neighbours of `B` in `L`, then `L` loses many
neighbours. -/
theorem pair_lemma (hA : Moore A k) (hB : Moore B k) {x : V} {L : Finset V} (hL : ∀ y ∈ L, A.Adj x y)
    {q : ℤ} (hq : ∀ u, u ≠ x → cz B u L ≤ q) :
    (L.card : ℤ) * (L.card - 1) ≤
      (k - f A B x) * (k - f A B x - 1) + q * ∑ y ∈ L, f A B y := by
  have hxL : x ∉ L := fun h => A.loopless.irrefl x (hL x h)
  have h := pairs hB L L
  have h1 : ∑ y ∈ L, ∑ z ∈ L, (1 - ind (y = z)) = (L.card : ℤ) * (L.card - 1) := by
    simp [ind, sum_sub_distrib]; ring
  have h2 : (k : ℤ) * ∑ y ∈ L, ind (y ∈ L) = ∑ u, cz B u L := by
    simp only [cz]; rw [sum_comm, mul_sum]
    refine sum_congr rfl fun y hy => ?_
    rw [← hB.row y, sum_congr rfl fun u _ => a_symm u y]; simp [ind, hy]
  have h3 : ∑ y ∈ L, cz B y L = ∑ u, ind (u ∈ L) * cz B u L := by simp [ind, ite_mul]
  rw [← h1, h, h2, h3, ← sum_gn hA hB, mul_sum, ← sum_add_distrib, ← sum_sub_distrib]
  have : ∑ u, (ind (u = x) * ((k - f A B x) * (k - f A B x - 1)) + q * gn A B u L) =
      (k - f A B x) * (k - f A B x - 1) + ∑ u, q * gn A B u L := by
    rw [sum_add_distrib]; simp [ind, ite_mul]
  rw [← this]
  refine sum_le_sum fun u _ => ?_
  have g0 := gn_nonneg (A := A) (B := B) u L
  have g1 := gn_le (A := A) (B := B) u L
  have c0 := cz_nonneg (B := B) u L
  by_cases hux : u = x
  · subst hux
    have h3 := cz_self (B := B) hA hL
    have gz : gn A B u L = 0 := sum_eq_zero fun y hy => by rw [a_of (hL y hy)]; ring
    rw [gz]; simp only [ind, hxL, if_false, if_true]
    obtain h | h : cz B u L = 0 ∨ 1 ≤ cz B u L := by omega
    · rw [h] at h3 ⊢
      obtain h' | h' : (k : ℤ) - f A B u = 0 ∨ 1 ≤ (k : ℤ) - f A B u := by omega
      · rw [h']; norm_num
      · nlinarith
    · nlinarith
  · have h1 := cz_le_gn (B := B) hA hL hux
    have h2 := hq u hux
    have q0 : 0 ≤ q := c0.trans h2
    simp only [ind, hux, if_false] at h1 ⊢
    by_cases hu : u ∈ L
    · simp only [hu, if_true] at h1 ⊢
      nlinarith [mul_nonneg c0 (sub_nonneg.2 h2), mul_nonneg q0 (by linarith : 0 ≤ gn A B u L - cz B u L)]
    · simp only [hu, if_false] at h1 ⊢
      obtain h | h : cz B u L = 0 ∨ 1 ≤ cz B u L := by omega
      · rw [h]; nlinarith [mul_nonneg q0 g0]
      · nlinarith [mul_nonneg (sub_nonneg.2 h2) (by linarith : 0 ≤ cz B u L - 1), mul_nonneg q0 (by linarith : 0 ≤ gn A B u L + 1 - cz B u L)]

/-- neighbour sum -/
def nb (A : SimpleGraph V) [DecidableRel A.Adj] (h : V → ℤ) (x : V) : ℤ := ∑ y, a A x y * h y

/-- **Flow lemma** (Corollary 2.2 of the paper): the block lemma for all neighbours of `x` and `v = x`. -/
theorem flow (hA : Moore A k) (hB : Moore B k) (x : V) :
    f A B x * (k - f A B x) ≤ nb A (f A B) x := by
  have h := block hA hB (Z := A.neighborFinset x) (fun y hy => by simpa using hy) x
  have h1 : cz B x (A.neighborFinset x) = k - f A B x := by
    rw [f_eq hA, sub_sub_cancel, cz, c, SimpleGraph.neighborFinset_eq_filter, sum_filter]
    exact sum_congr rfl fun y _ => by simp only [a]; split_ifs <;> simp
  have h2 : nb A (f A B) x = ∑ y ∈ A.neighborFinset x, f A B y := by
    rw [nb, SimpleGraph.neighborFinset_eq_filter, sum_filter]
    exact sum_congr rfl fun y _ => by simp only [a]; split_ifs <;> simp
  rw [h1, SimpleGraph.card_neighborFinset_eq_degree, hA.deg, if_pos rfl, add_zero] at h
  rw [h2]; linarith

/-- Sum over the whole graph, arranged by distance from `x`. -/
theorem spread (hA : Moore A k) (h : V → ℤ) (x : V) :
    ∑ w, h w = h x + ∑ y, a A x y * (nb A h y - h x + h y) := by
  have h1 : ∀ w, h w = ∑ t, a A x t * a A t w * h w + a A x w * h w - ind (x = w) * ((k - 1) * h w) := fun w => by
    rw [← sum_mul, hA.sq]; by_cases e : x = w <;> simp [ind, e] <;> ring
  have h2 : ∑ w, h w = ∑ w, ∑ t, a A x t * a A t w * h w + nb A h x - (k - 1) * h x := by
    rw [nb, ← sum_add_distrib]
    have : (k - 1) * h x = ∑ w, ind (x = w) * ((k - 1) * h w) := by simp [ind, ite_mul]
    rw [this, ← sum_sub_distrib]
    exact sum_congr rfl fun w _ => h1 w
  have h3 : ∑ y, a A x y * (nb A h y - h x + h y) = ∑ w, ∑ t, a A x t * a A t w * h w - k * h x + nb A h x := by
    rw [sum_comm, ← hA.row x, sum_mul, nb, ← sum_sub_distrib, ← sum_add_distrib]
    refine sum_congr rfl fun y _ => ?_
    rw [nb, mul_add, mul_sub, mul_sum]
    congr 2; exact sum_congr rfl fun w _ => by ring
  rw [h2, h3]; ring

end Rigidity

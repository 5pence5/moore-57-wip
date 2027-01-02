import Mathlib

/-!
# Antipodal covers of complete graphs

`Cover G rel k a μ`: the relation `rel` splits the vertices into fibres, `G` is `k`-regular, adjacent
vertices have `a` common neighbours, vertices that are neither adjacent nor in one fibre have `μ`,
and every vertex has exactly one neighbour in each fibre other than its own.
-/

open Finset

namespace Covers

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- The set of neighbours. -/
def nb (x : V) : Finset V := univ.filter (G.Adj x)

omit [DecidableEq V] in
@[simp] lemma mem_nb {x y : V} : y ∈ nb G x ↔ G.Adj x y := by simp [nb]

structure Cover (rel : V → V → Prop) (k a μ : ℕ) : Prop where
  refl : ∀ x, rel x x
  symm : ∀ {x y}, rel x y → rel y x
  trans : ∀ {x y z}, rel x y → rel y z → rel x z
  reg : ∀ x, (nb G x).card = k
  adj : ∀ x y, G.Adj x y → (nb G x ∩ nb G y).card = a
  two : ∀ x y, ¬ rel x y → ¬ G.Adj x y → (nb G x ∩ nb G y).card = μ
  na : ∀ {x y}, rel x y → ¬ G.Adj x y
  /-- two neighbours of one vertex are never in one fibre -/
  uniq : ∀ {x y z}, G.Adj x y → G.Adj x z → rel y z → y = z
  ex : ∀ x y, ¬ rel x y → ∃ w, rel y w ∧ G.Adj x w
  pos : 0 < μ

variable {G} {rel : V → V → Prop} [DecidableRel rel] {k a μ : ℕ}

/-- The fibre of `x`. -/
def fib (rel : V → V → Prop) [DecidableRel rel] (x : V) : Finset V := univ.filter (rel x)

omit [DecidableEq V] in
@[simp] lemma mem_fib {x y : V} : y ∈ fib rel x ↔ rel x y := by simp [fib]

namespace Cover

variable (h : Cover G rel k a μ)
include h

/-- All fibres have the same size. -/
lemma fib_card_le (x y : V) : (fib rel x).card ≤ (fib rel y).card := by
  by_cases q : rel x y
  · apply card_le_card
    intro z hz
    simp only [mem_fib] at *
    exact h.trans (h.symm q) hz
  · have hf : ∀ z ∈ fib rel x, ∃ w, rel y w ∧ G.Adj z w := by
      intro z hz
      simp only [mem_fib] at hz
      exact h.ex z y (fun t => q (h.trans hz t))
    choose! f h1 h2 using hf
    refine card_le_card_of_injOn f (fun z hz => by simpa using h1 z hz) ?_
    intro z hz w hw e
    have hz' := hz; have hw' := hw
    simp only [coe_filter, fib, mem_univ, true_and, Set.mem_ofPred_eq] at hz' hw'
    refine h.uniq (x := f z) (h2 z hz).symm ?_ (h.trans (h.symm hz') hw')
    rw [e]; exact (h2 w hw).symm

lemma fib_card_eq (x y : V) : (fib rel x).card = (fib rel y).card :=
  le_antisymm (h.fib_card_le x y) (h.fib_card_le y x)

/-- The number of vertices is fibre size times `k + 1`. -/
lemma card_eq (x : V) : Fintype.card V = (k + 1) * (fib rel x).card := by
  have hx : x ∉ nb G x := by simp
  have e : (univ : Finset V) = (insert x (nb G x)).biUnion (fib rel) := by
    ext z
    simp only [mem_univ, mem_biUnion, mem_insert, mem_nb, mem_fib, true_iff]
    by_cases q : rel x z
    · exact ⟨x, Or.inl rfl, q⟩
    · obtain ⟨w, h1, h2⟩ := h.ex x z q
      exact ⟨w, Or.inr h2, h.symm h1⟩
  have hd : Set.PairwiseDisjoint (↑(insert x (nb G x)) : Set V) (fib rel) := by
    intro y hy z hz hyz
    rw [Function.onFun, disjoint_left]
    intro t h1 h2
    simp only [mem_fib] at h1 h2
    have r : rel y z := h.trans h1 (h.symm h2)
    simp only [coe_insert, Set.mem_insert_iff, mem_coe, mem_nb] at hy hz
    rcases hy with rfl | hy <;> rcases hz with rfl | hz
    · exact hyz rfl
    · exact h.na r hz
    · exact h.na (h.symm r) hy
    · exact hyz (h.uniq hy hz r)
  rw [← card_univ, e, card_biUnion hd, sum_congr rfl (fun z _ => h.fib_card_eq z x), sum_const,
    card_insert_of_notMem hx, h.reg, smul_eq_mul]

/-- `k - 1 - a = (r - 1) μ`. -/
lemma count {x y : V} (e : G.Adj x y) : k = 1 + a + ((fib rel y).card - 1) * μ := by
  have hn : ∀ z, G.Adj x z → ¬ rel z y ∨ z = y := fun z hz => by
    by_cases q : rel z y
    · exact Or.inr (h.uniq hz e q)
    · exact Or.inl q
  have eq : (nb G x).erase y = (fib rel y).biUnion (fun t => nb G x ∩ nb G t) := by
    ext z
    simp only [mem_erase, mem_nb, mem_biUnion, mem_fib, mem_inter]
    constructor
    · rintro ⟨h1, h2⟩
      obtain ⟨w, h3, h4⟩ := h.ex z y ((hn z h2).resolve_right h1)
      exact ⟨w, h3, h2, h4.symm⟩
    · rintro ⟨t, h1, h2, h3⟩
      exact ⟨fun q => h.na (h.symm h1) (q ▸ h3), h2⟩
  have hd : Set.PairwiseDisjoint (↑(fib rel y) : Set V) (fun t => nb G x ∩ nb G t) := by
    intro s hs t ht hst
    rw [Function.onFun, disjoint_left]
    intro z h1 h2
    simp only [mem_inter, mem_nb] at h1 h2
    have hs' : rel y s := by simpa using hs
    have ht' : rel y t := by simpa using ht
    exact hst (h.uniq h1.2.symm h2.2.symm (h.trans (h.symm hs') ht'))
  have hy : y ∈ fib rel y := by simpa using h.refl y
  have c := card_erase_of_mem (s := nb G x) (a := y) (by simpa using e)
  rw [eq, card_biUnion hd, ← add_sum_erase _ _ hy, h.adj x y e, h.reg] at c
  rw [sum_congr rfl (g := fun _ => μ), sum_const, card_erase_of_mem hy, smul_eq_mul] at c
  · have : 0 < k := by rw [← h.reg x, card_pos]; exact ⟨y, by simpa using e⟩
    omega
  · intro t ht
    simp only [mem_erase, mem_fib] at ht
    have hxy : ¬ rel x y := fun q => h.na q e
    exact h.two x t (fun q => hxy (h.trans q (h.symm ht.2)))
      (fun q => ht.1 (h.uniq q e (h.symm ht.2)))

/-- The first inequality: `3 (k - a) ≥ k + 1`. -/
lemma first {x : V} (hr : 2 ≤ (fib rel x).card) (hk : 0 < k) : k + 1 ≤ 3 * (k - a) := by
  obtain ⟨y, hy⟩ : (nb G x).Nonempty := by rw [← card_pos, h.reg]; exact hk
  rw [mem_nb] at hy
  have hc := h.count hy
  rw [h.fib_card_eq y x] at hc
  have hb : μ ≤ ((fib rel x).card - 1) * μ := Nat.le_mul_of_pos_left _ (by omega)
  have hp := h.pos
  -- a neighbour of `x` that is not adjacent to `y`
  have : ((nb G x).erase y \ (nb G x ∩ nb G y)).Nonempty := by
    rw [← card_pos]
    have h1 := le_card_sdiff (nb G x ∩ nb G y) ((nb G x).erase y)
    rw [card_erase_of_mem (by simpa using hy), h.reg, h.adj x y hy] at h1
    omega
  obtain ⟨z, hz⟩ := this
  simp only [mem_sdiff, mem_erase, mem_nb, mem_inter, not_and] at hz
  obtain ⟨⟨hzy, hxz⟩, h3⟩ := hz
  have nyz : ¬ G.Adj y z := h3 hxz
  have nr : ¬ rel y z := fun q => hzy (h.uniq hy hxz q).symm
  set A := nb G x ∩ nb G y
  set B := nb G x ∩ nb G z
  have hA : A.card = a := h.adj x y hy
  have hB : B.card = a := h.adj x z hxz
  have hU : (A ∪ B).card ≤ k - 2 := by
    have : A ∪ B ⊆ ((nb G x).erase y).erase z := by
      intro t ht
      simp only [A, B, mem_union, mem_inter, mem_nb] at ht
      simp only [mem_erase, mem_nb]
      refine ⟨?_, ?_, ?_⟩
      · rintro rfl; rcases ht with ht | ht
        · exact nyz ht.2
        · exact G.loopless.irrefl _ ht.2
      · rintro rfl; rcases ht with ht | ht
        · exact G.loopless.irrefl _ ht.2
        · exact nyz ht.2.symm
      · rcases ht with ht | ht <;> exact ht.1
    have c := card_le_card this
    rw [card_erase_of_mem (by simp [hxz, hzy]), card_erase_of_mem (by simpa using hy), h.reg] at c
    omega
  have hI : (A ∩ B).card + 1 ≤ μ := by
    rw [← h.two y z nr nyz]
    have hx : x ∉ A ∩ B := by simp [A]
    rw [← card_insert_of_notMem hx]
    apply card_le_card
    intro t ht
    simp only [A, B, mem_insert, mem_inter, mem_nb] at ht
    simp only [mem_inter, mem_nb]
    rcases ht with rfl | ht
    · exact ⟨hy.symm, hxz.symm⟩
    · exact ⟨ht.1.2, ht.2.2⟩
  have := card_union_add_card_inter A B
  omega

/-- The second inequality: `3 (k - μ) ≥ k + 1`, outside the bipartite case. -/
lemma second {x : V} (hr : 2 ≤ (fib rel x).card) (hk : 0 < k)
    (hb : 3 ≤ (fib rel x).card ∨ 0 < a) : k + 1 ≤ 3 * (k - μ) := by
  obtain ⟨y, hy⟩ : (nb G x).Nonempty := by rw [← card_pos, h.reg]; exact hk
  rw [mem_nb] at hy
  have hc := h.count hy
  rw [h.fib_card_eq y x] at hc
  by_cases h3 : 3 ≤ (fib rel x).card
  · have : 2 * μ ≤ ((fib rel x).card - 1) * μ := Nat.mul_le_mul_right _ (by omega)
    omega
  have h2 : (fib rel x).card = 2 := by omega
  have ha : 0 < a := hb.resolve_left h3
  rw [h2] at hc
  obtain ⟨z, hz⟩ : (nb G x ∩ nb G y).Nonempty := by rw [← card_pos, h.adj x y hy]; exact ha
  simp only [mem_inter, mem_nb] at hz
  obtain ⟨hxz, hyz⟩ := hz
  set A := insert y (nb G x ∩ nb G y)
  set B := insert z (nb G x ∩ nb G z)
  have hA : A.card = a + 1 := by rw [card_insert_of_notMem (by simp), h.adj x y hy]
  have hB : B.card = a + 1 := by rw [card_insert_of_notMem (by simp), h.adj x z hxz]
  have hI : 2 ≤ (A ∩ B).card := by
    rw [← card_pair hyz.ne]
    apply card_le_card
    intro t ht
    simp only [mem_insert, mem_singleton] at ht
    rcases ht with rfl | rfl
    · simp [A, B, hy, hyz.symm]
    · simp [A, B, hxz, hyz]
  have hT : k - 2 * a ≤ (nb G x \ (A ∪ B)).card := by
    have h1 := le_card_sdiff (A ∪ B) (nb G x)
    have := card_union_add_card_inter A B
    rw [h.reg] at h1
    omega
  -- send such a vertex to the other vertex in its fibre
  have hf : ∀ w ∈ nb G x \ (A ∪ B), ∃ t, rel w t ∧ G.Adj y t ∧ G.Adj z t := by
    intro w hw
    simp only [A, B, mem_sdiff, mem_nb, mem_union, mem_insert, mem_inter, not_or, not_and] at hw
    obtain ⟨hxw, ⟨h4, h5⟩, h6, h7⟩ := hw
    have nyw : ¬ rel y w := fun q => h4 (h.uniq hxw hy (h.symm q))
    have nzw : ¬ rel z w := fun q => h6 (h.uniq hxw hxz (h.symm q))
    obtain ⟨s, h8, h9⟩ := h.ex y w nyw
    obtain ⟨t, h10, h11⟩ := h.ex z w nzw
    have hs : s = t := by
      by_contra hst
      have hws : w ≠ s := fun q => h5 hxw (q ▸ h9)
      have hwt : w ≠ t := fun q => h7 hxw (q ▸ h11)
      have : ({w, s, t} : Finset V) ⊆ fib rel w := by
        intro u hu
        simp only [mem_insert, mem_singleton] at hu
        rcases hu with rfl | rfl | rfl
        · simpa using h.refl _
        · simpa using h8
        · simpa using h10
      have c := card_le_card this
      rw [card_eq_three.mpr ⟨w, s, t, hws, hwt, hst, rfl⟩, h.fib_card_eq w x] at c
      omega
    exact ⟨s, h8, h9, hs ▸ h11⟩
  choose! f h4 h5 h6 using hf
  have hinj : (nb G x \ (A ∪ B)).card ≤ ((nb G y ∩ nb G z).erase x).card := by
    refine card_le_card_of_injOn f ?_ ?_
    · intro w hw
      have hw' := hw
      simp only [coe_sdiff, Set.mem_sdiff, mem_coe, mem_nb] at hw'
      simp only [coe_erase, Set.mem_sdiff, mem_coe, mem_inter, mem_nb, Set.mem_singleton_iff]
      refine ⟨⟨h5 w hw, h6 w hw⟩, fun q => ?_⟩
      exact h.na (h.symm (q ▸ h4 w hw)) hw'.1
    · intro w hw w' hw' q
      have e1 := hw; have e2 := hw'
      simp only [coe_sdiff, Set.mem_sdiff, mem_coe, mem_nb] at e1 e2
      exact h.uniq e1.1 e2.1 (h.trans (h4 w hw) (q ▸ h.symm (h4 w' hw')))
  rw [card_erase_of_mem (by simp [hy.symm, hxz.symm]), h.adj y z hyz] at hinj
  omega

/-- Two different vertices are told apart by at least `2 (k + 1) / 3` vertices. -/
lemma apart {x : V} (hr : 2 ≤ (fib rel x).card) (hk : 0 < k)
    (hb : 3 ≤ (fib rel x).card ∨ 0 < a) {u v : V} (huv : u ≠ v) :
    2 * (k + 1) ≤ 3 * (univ.filter (fun z => ¬ (G.Adj u z ↔ G.Adj v z))).card := by
  have h1 := h.first hr hk
  have h2 := h.second hr hk hb
  have hc : k + 1 ≤ 3 * (k - (nb G u ∩ nb G v).card) := by
    by_cases q : rel u v
    · have : nb G u ∩ nb G v = ∅ := by
        rw [eq_empty_iff_forall_notMem]
        intro t ht
        simp only [mem_inter, mem_nb] at ht
        exact huv (h.uniq ht.1.symm ht.2.symm q)
      rw [this]; simp; omega
    · by_cases e : G.Adj u v
      · rw [h.adj u v e]; exact h1
      · rw [h.two u v q e]; exact h2
  have hu : univ.filter (fun z => ¬ (G.Adj u z ↔ G.Adj v z)) = (nb G u \ nb G v) ∪ (nb G v \ nb G u) := by
    ext z; simp only [mem_filter, mem_univ, true_and, mem_union, mem_sdiff, mem_nb]; tauto
  rw [hu, card_union_of_disjoint]
  · have e1 := card_sdiff_add_card_inter (nb G u) (nb G v)
    have e2 := card_sdiff_add_card_inter (nb G v) (nb G u)
    rw [inter_comm, h.reg] at e2
    rw [h.reg] at e1
    omega
  · rw [disjoint_left]; intro z; simp only [mem_sdiff]; tauto

end Cover
end Covers

import DensePieces.HookedCycles

/-! # A dense piece whose size does not depend on the constant

If a graph of girth at least five has all degrees between `k` and `B k` and at most `B k²`
vertices, and `k` is large compared with `B`, then at most 30 of its vertices span a subgraph
of minimum degree three. The number 30 is the same for every `B`. -/

open Finset

namespace UniversalCores

open HookedCycles

/-! ### Finding disjoint copies on the same roots -/

lemma fiber_bound {α : Type*} [DecidableEq α] (S : Finset α) (R : α → α → Prop)
    [DecidableRel R]
    (h : ∀ a ∈ S, ∀ b ∈ S, ∀ c ∈ S, ¬ R a b → ¬ R a c → ¬ R b c → False) :
    S.card ^ 2 ≤ 10 * ∑ a ∈ S, (S.filter (R a)).card := by
  by_contra hcon
  push Not at hcon
  set N := S.card with hN
  have hN0 : 0 < N := by
    rcases Nat.eq_zero_or_pos N with h0 | h0
    · rw [h0] at hcon; simp at hcon
    · exact h0
  obtain ⟨a, ha, h1⟩ : ∃ a ∈ S, 10 * (S.filter (R a)).card < N := by
    by_contra h1
    push Not at h1
    have h2 := sum_le_sum h1
    rw [sum_const, smul_eq_mul, ← mul_sum, ← hN] at h2
    nlinarith
  set S' := S.filter (fun b => ¬ R a b) with hS'
  have h3 : (S.filter (R a)).card + S'.card = N := card_filter_add_card_filter_not _
  obtain ⟨b, hb, h4⟩ : ∃ b ∈ S', 5 * (S.filter (R b)).card < N := by
    by_contra h4
    push Not at h4
    have h5 := sum_le_sum h4
    rw [sum_const, smul_eq_mul, ← mul_sum] at h5
    have h6 : ∑ b ∈ S', (S.filter (R b)).card ≤ ∑ b ∈ S, (S.filter (R b)).card :=
      sum_le_sum_of_subset (filter_subset _ _)
    nlinarith
  have h5 : (S.filter (R a) ∪ S.filter (R b)).card < S.card := by
    have := card_union_le (S.filter (R a)) (S.filter (R b))
    omega
  obtain ⟨c, hc, hc'⟩ := exists_mem_notMem_of_card_lt_card h5
  simp only [mem_union, mem_filter, hc, true_and, not_or] at hc'
  exact h a ha b (mem_filter.1 hb).1 c hc (mem_filter.1 hb).2 hc'.1 hc'.2

/-- If few pairs on the same roots meet, then three copies on the same roots do not meet. -/
lemma pick {α β : Type*} [DecidableEq α] [Fintype β] [DecidableEq β] (C : Finset α) (ρ : α → β)
    (R : α → α → Prop) [DecidableRel R]
    (h : 10 * ((C ×ˢ C).filter fun p => ρ p.1 = ρ p.2 ∧ R p.1 p.2).card * Fintype.card β
      < C.card ^ 2) :
    ∃ a ∈ C, ∃ b ∈ C, ∃ c ∈ C, ρ a = ρ b ∧ ρ a = ρ c ∧ ¬ R a b ∧ ¬ R a c ∧ ¬ R b c := by
  by_contra hcon
  have h1 : ∀ z, ((C.filter fun a => ρ a = z).card) ^ 2 ≤
      10 * ∑ a ∈ C.filter (fun a => ρ a = z), ((C.filter fun a => ρ a = z).filter (R a)).card := by
    intro z
    apply fiber_bound
    intro a ha b hb c hc h2 h3 h4
    rw [mem_filter] at ha hb hc
    exact hcon ⟨a, ha.1, b, hb.1, c, hc.1, by rw [ha.2, hb.2], by rw [ha.2, hc.2], h2, h3, h4⟩
  have h2 : ∑ z, ∑ a ∈ C.filter (fun a => ρ a = z), ((C.filter fun a => ρ a = z).filter (R a)).card
      = ((C ×ˢ C).filter fun p => ρ p.1 = ρ p.2 ∧ R p.1 p.2).card := by
    have h3 : ∀ z, ∑ a ∈ C.filter (fun a => ρ a = z),
        ((C.filter fun a => ρ a = z).filter (R a)).card =
        ∑ a ∈ C.filter (fun a => ρ a = z), (C.filter fun b => ρ a = ρ b ∧ R a b).card := by
      intro z
      refine sum_congr rfl fun a ha => ?_
      rw [filter_filter]
      congr 1
      refine filter_congr fun b _ => ?_
      rw [(mem_filter.1 ha).2, eq_comm]
    simp only [h3]
    rw [sum_fiberwise]
    simp only [card_filter, sum_product]
  have h3 : C.card = ∑ z, (C.filter fun a => ρ a = z).card :=
    card_eq_sum_card_fiberwise (fun _ _ => by simp)
  have h4 := sq_sum_le_card_mul_sum_sq (s := (univ : Finset β))
    (f := fun z => (C.filter fun a => ρ a = z).card)
  rw [← h3, card_univ] at h4
  have h5 := sum_le_sum fun z (_ : z ∈ (univ : Finset β)) => h1 z
  rw [← mul_sum, h2] at h5
  have h6 := h4.trans (Nat.mul_le_mul_left _ h5)
  rw [mul_comm] at h6
  simp only [Nat.cast_id] at h6
  omega

/-! ### Pairs of copies that meet -/

/-- Two copies of a pattern with the same roots that meet outside the roots are few, when the
pattern is balanced: every proper part of its other vertices touches many edges. -/
lemma overlap_card {V : Type*} [Fintype V] [DecidableEq V] {m e r : ℕ}
    (P : Fin e → Fin m × Fin m) (ρ : Fin r → Fin m)
    (hP : ∀ i j, s((P i).1, (P i).2) = s((P j).1, (P j).2) → i = j) (hm : 0 < m)
    {G : SimpleGraph V} [DecidableRel G.Adj] {D B k s t : ℕ} (hD : 2 ≤ D)
    (hk : 1 ≤ k) (hg : ((2 * D + 1 : ℕ) : ℕ∞) ≤ G.egirth) (hn : Fintype.card V ≤ B * k ^ D)
    (hdeg : ∀ v : V, (univ.filter (fun w => G.Adj v w)).card ≤ B * k) (hB : 1 ≤ B)
    (hcore : ∀ W : Finset V, W.card ≤ s → ¬ IsCore D G W) (hX : 2 * m ≤ s)
    (hbal : ∀ T : Finset (Fin m), (∀ i, ρ i ∉ T) → (∃ j, j ∉ T ∧ ∀ i, ρ i ≠ j) →
      D * (m + T.card) ≤
        (D - 1) * (e + (univ.filter fun i => (P i).1 ∈ T ∨ (P i).2 ∈ T).card) + t)
    (W : Finset ((Fin m → V) × (Fin m → V)))
    (hW : ∀ p ∈ W, (Function.Injective p.1 ∧ ∀ i, G.Adj (p.1 (P i).1) (p.1 (P i).2)) ∧
      (Function.Injective p.2 ∧ ∀ i, G.Adj (p.2 (P i).1) (p.2 (P i).2)) ∧
      (∀ i, p.1 (ρ i) = p.2 (ρ i)) ∧ ∃ a b, (∀ i, ρ i ≠ b) ∧ p.1 a = p.2 b) :
    W.card ≤ (2 * m) ^ (2 * m) * B ^ (2 * m) * k ^ t := by
  classical
  have : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
  have hc : Fintype.card (Fin m ⊕ Fin m) = 2 * m := by simp [two_mul]
  let Φ : (Fin m → V) × (Fin m → V) → (Fin m ⊕ Fin m → V) := fun p => Sum.elim p.1 p.2
  have hΦ : Function.Injective Φ := by
    intro p q h
    exact Prod.ext (funext fun i => congrFun h (.inl i)) (funext fun i => congrFun h (.inr i))
  let F : Fin e ⊕ Fin e → (Fin m ⊕ Fin m) × (Fin m ⊕ Fin m) :=
    Sum.elim (fun i => (.inl (P i).1, .inl (P i).2)) (fun i => (.inr (P i).1, .inr (P i).2))
  have key := hom_count F hD hk hg hn hdeg hB hcore (by rw [hc]; exact hX) (t := t) (W.image Φ)
    ?_ ?_
  · rwa [card_image_of_injective _ hΦ, hc] at key
  · intro f hf
    obtain ⟨p, hp, rfl⟩ := mem_image.1 hf
    rintro (i | i)
    · exact (hW p hp).1.2 i
    · exact (hW p hp).2.1.2 i
  · intro f hf
    obtain ⟨⟨a, b⟩, hp, rfl⟩ := mem_image.1 hf
    obtain ⟨⟨ha, ha'⟩, ⟨hb, hb'⟩, hr, x, y, hy, hxy⟩ := hW _ hp
    dsimp only at ha ha' hb hb' hr hxy
    set A := univ.image a with hA
    have haA : ∀ i, a i ∈ A := fun i => mem_image_of_mem a (mem_univ i)
    set T := univ.filter fun i => b i ∉ A with hT
    have h1 := hbal T (fun i hi => (mem_filter.1 hi).2 (hr i ▸ haA _))
      ⟨y, fun h => (mem_filter.1 h).2 (hxy ▸ haA _), hy⟩
    have hv : (univ.image (Φ (a, b))).card ≤ m + T.card := by
      have : univ.image (Φ (a, b)) ⊆ A ∪ T.image b := by
        intro v hv
        obtain ⟨i | i, _, rfl⟩ := mem_image.1 hv
        · exact mem_union_left _ (haA i)
        · by_cases h : b i ∈ A
          · exact mem_union_left _ h
          · exact mem_union_right _ (mem_image_of_mem b (mem_filter.2 ⟨mem_univ _, h⟩))
      refine (card_le_card this).trans ((card_union_le _ _).trans (Nat.add_le_add ?_ card_image_le))
      exact card_image_le.trans (by simp)
    set Q := univ.filter fun i => (P i).1 ∈ T ∨ (P i).2 ∈ T with hQ
    have hinj : ∀ c : Fin m → V, Function.Injective c →
        Function.Injective fun i => s(c (P i).1, c (P i).2) := by
      intro c hc i j h
      apply hP
      apply Sym2.map.injective hc
      simpa [Sym2.map_mk] using h
    have he : e + Q.card ≤ (univ.image fun i => s(Φ (a, b) (F i).1, Φ (a, b) (F i).2)).card := by
      have h2 : Disjoint (univ.image fun i => s(a (P i).1, a (P i).2))
          (Q.image fun i => s(b (P i).1, b (P i).2)) := by
        rw [disjoint_left]
        intro z hz hz'
        obtain ⟨i, _, rfl⟩ := mem_image.1 hz
        obtain ⟨j, hj, h3⟩ := mem_image.1 hz'
        have h4 : b (P j).1 ∈ A ∧ b (P j).2 ∈ A := by
          rcases Sym2.eq_iff.1 h3 with ⟨h5, h6⟩ | ⟨h5, h6⟩ <;> rw [h5, h6] <;>
          exact ⟨haA _, haA _⟩
        rcases (mem_filter.1 hj).2 with h5 | h5
        · exact (mem_filter.1 h5).2 h4.1
        · exact (mem_filter.1 h5).2 h4.2
      have h3 := card_union_of_disjoint h2
      rw [card_image_of_injective _ (hinj a ha), card_image_of_injective _ (hinj b hb), card_univ,
        Fintype.card_fin] at h3
      rw [← h3]
      refine card_le_card (union_subset ?_ ?_)
      · intro z hz
        obtain ⟨i, _, rfl⟩ := mem_image.1 hz
        exact mem_image.2 ⟨.inl i, mem_univ _, rfl⟩
      · intro z hz
        obtain ⟨i, _, rfl⟩ := mem_image.1 hz
        exact mem_image.2 ⟨.inr i, mem_univ _, rfl⟩
    calc _ ≤ D * (m + T.card) := Nat.mul_le_mul_left _ hv
      _ ≤ _ := h1
      _ ≤ _ := by gcongr

/-! ### The pattern: three paths of length three, with a hook at each inner vertex -/

/-- Vertices `0, 1` are the ends, `2, …, 7` the inner vertices, `8, …, 13` the hook ends. -/
def Pt : Fin 15 → Fin 14 × Fin 14 :=
  ![(0, 2), (2, 3), (3, 1), (0, 4), (4, 5), (5, 1), (0, 6), (6, 7), (7, 1),
    (2, 8), (3, 9), (4, 10), (5, 11), (6, 12), (7, 13)]

def rt : Fin 6 → Fin 14 := ![8, 9, 10, 11, 12, 13]

lemma Pt_inj : ∀ i j, s((Pt i).1, (Pt i).2) = s((Pt j).1, (Pt j).2) → i = j := by decide +kernel

lemma Pt_bal₀ : ∀ T : Finset (Fin 8), T ≠ univ →
    2 * T.card ≤ (univ.filter fun i : Fin 15 => (∃ j ∈ T, (Pt i).1 = Fin.castAdd 6 j) ∨
      ∃ j ∈ T, (Pt i).2 = Fin.castAdd 6 j).card := by
  decide +kernel

lemma Pt_bal (T : Finset (Fin 14)) (h1 : ∀ i, rt i ∉ T) (h2 : ∃ j, j ∉ T ∧ ∀ i, rt i ≠ j) :
    2 * (14 + T.card) ≤
      (2 - 1) * (15 + (univ.filter fun i => (Pt i).1 ∈ T ∨ (Pt i).2 ∈ T).card) + 13 := by
  have hlow : ∀ j : Fin 14, (∀ i, rt i ≠ j) → ∃ i : Fin 8, j = Fin.castAdd 6 i := by decide
  have hlow' : ∀ i : Fin 8, ∀ j, rt j ≠ Fin.castAdd 6 i := by decide
  set T' : Finset (Fin 8) := univ.filter fun i => Fin.castAdd 6 i ∈ T with hT'
  have h3 : T = T'.image (Fin.castAdd 6) := by
    ext j
    simp only [mem_image, hT', mem_filter, mem_univ, true_and]
    constructor
    · intro hj
      obtain ⟨i, rfl⟩ := hlow j fun i h => h1 i (h ▸ hj)
      exact ⟨i, hj, rfl⟩
    · rintro ⟨i, hi, rfl⟩; exact hi
  have h4 : T.card = T'.card := by
    rw [h3, card_image_of_injective _ (Fin.castAdd_injective 8 6)]
  have h5 : T' ≠ univ := by
    intro h
    obtain ⟨j, hj, hj'⟩ := h2
    obtain ⟨i, rfl⟩ := hlow j hj'
    exact hj (mem_filter.1 (h ▸ mem_univ i : i ∈ T')).2
  have h6 := Pt_bal₀ T' h5
  have h7 : (univ.filter fun i : Fin 15 => (∃ j ∈ T', (Pt i).1 = Fin.castAdd 6 j) ∨
      ∃ j ∈ T', (Pt i).2 = Fin.castAdd 6 j) =
      univ.filter fun i => (Pt i).1 ∈ T ∨ (Pt i).2 ∈ T := by
    refine filter_congr fun i _ => ?_
    rw [h3]; simp only [mem_image, eq_comm]
  rw [h7] at h6
  omega

/-! ### Many copies of the pattern -/

open Classical in
/-- Injective copies of the pattern. -/
noncomputable def Cp {V : Type*} [Fintype V] (G : SimpleGraph V) : Finset (Fin 14 → V) :=
  univ.filter fun f => Function.Injective f ∧ ∀ i, G.Adj (f (Pt i).1) (f (Pt i).2)

lemma mem_Cp {V : Type*} [Fintype V] {G : SimpleGraph V} {f : Fin 14 → V} :
    f ∈ Cp G ↔ Function.Injective f ∧ ∀ i, G.Adj (f (Pt i).1) (f (Pt i).2) := by simp [Cp]

section Lower

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- Inner vertices of the paths of length three from `u` to `v`. -/
def Pa (u v : V) : Finset (V × V) :=
  univ.filter fun p => G.Adj u p.1 ∧ G.Adj p.1 p.2 ∧ G.Adj p.2 v ∧ p.1 ≠ v ∧ p.2 ≠ u

variable {G}

lemma mem_Pa {u v : V} {p : V × V} : p ∈ Pa G u v ↔
    G.Adj u p.1 ∧ G.Adj p.1 p.2 ∧ G.Adj p.2 v ∧ p.1 ≠ v ∧ p.2 ≠ u := by simp [Pa]

lemma paths_lower {k : ℕ} (hk : ∀ v, k ≤ G.degree v) :
    Fintype.card V * (k * (k - 1) ^ 2) ≤ ∑ p : V × V, (Pa G p.1 p.2).card := by
  have h1 : (((univ : Finset V).sigma fun b => G.neighborFinset b).sigma fun q =>
      ((G.neighborFinset q.1).erase q.2) ×ˢ ((G.neighborFinset q.2).erase q.1)).card ≤
      ((univ : Finset (V × V)).sigma fun p => Pa G p.1 p.2).card := by
    refine card_le_card_of_injOn (fun q => ⟨(q.2.1, q.2.2), (q.1.1, q.1.2)⟩) ?_ ?_
    · rintro ⟨⟨a, b⟩, u, v⟩ h
      simp only [coe_sigma, Set.mem_sigma_iff, mem_coe, mem_univ, true_and, mem_product,
        mem_erase, SimpleGraph.mem_neighborFinset] at h ⊢
      exact mem_Pa.2 ⟨h.2.1.2.symm, h.1, h.2.2.2, h.2.2.1.symm, h.2.1.1.symm⟩
    · rintro ⟨⟨a, b⟩, u, v⟩ _ ⟨⟨a', b'⟩, u', v'⟩ _ h
      simp only [Sigma.mk.injEq, Prod.mk.injEq, heq_eq_eq] at h
      obtain ⟨⟨rfl, rfl⟩, rfl, rfl⟩ := h
      rfl
  rw [card_sigma, card_sigma] at h1
  refine le_trans ?_ h1
  rw [sum_sigma]
  have h2 : ∀ b : V, k * (k - 1) ^ 2 ≤ ∑ c ∈ G.neighborFinset b,
      (((G.neighborFinset b).erase c) ×ˢ ((G.neighborFinset c).erase b)).card := by
    intro b
    calc k * (k - 1) ^ 2 ≤ (G.neighborFinset b).card * (k - 1) ^ 2 := by
          gcongr; rw [SimpleGraph.card_neighborFinset_eq_degree]; exact hk b
      _ = ∑ _c ∈ G.neighborFinset b, (k - 1) ^ 2 := by simp
      _ ≤ _ := sum_le_sum fun c hc => by
        rw [card_product, card_erase_of_mem hc, card_erase_of_mem (by
          rw [SimpleGraph.mem_neighborFinset] at hc ⊢; exact hc.symm),
          SimpleGraph.card_neighborFinset_eq_degree, SimpleGraph.card_neighborFinset_eq_degree, sq]
        exact Nat.mul_le_mul (Nat.sub_le_sub_right (hk b) 1) (Nat.sub_le_sub_right (hk c) 1)
  calc _ = ∑ _b : V, k * (k - 1) ^ 2 := by simp
    _ ≤ _ := sum_le_sum fun b _ => h2 b

/-- Three different members of a set, in order. -/
def Tr {α : Type*} [DecidableEq α] (S : Finset α) : Finset (α × α × α) :=
  (S ×ˢ S ×ˢ S).filter fun t => t.1 ≠ t.2.1 ∧ t.1 ≠ t.2.2 ∧ t.2.1 ≠ t.2.2

lemma card_Tr {α : Type*} [DecidableEq α] (S : Finset α) : (S.card - 2) ^ 3 ≤ (Tr S).card := by
  have h1 : (S.sigma fun a => (S.erase a).sigma fun b => (S.erase a).erase b).card ≤
      (Tr S).card := by
    refine card_le_card_of_injOn (fun q => (q.1, q.2.1, q.2.2)) ?_ ?_
    · rintro ⟨a, b, c⟩ h
      simp only [coe_sigma, Set.mem_sigma_iff, mem_coe, mem_erase] at h
      simp only [Tr, coe_filter, mem_product, Set.mem_ofPred_eq]
      exact ⟨⟨h.1, h.2.1.2, h.2.2.2.2⟩, h.2.1.1.symm, h.2.2.2.1.symm, h.2.2.1.symm⟩
    · rintro ⟨a, b, c⟩ _ ⟨a', b', c'⟩ _ h
      simp only [Prod.mk.injEq] at h
      obtain ⟨rfl, rfl, rfl⟩ := h
      rfl
  refine le_trans ?_ h1
  rw [card_sigma]
  have h2 : ∀ a ∈ S, (S.card - 2) ^ 2 ≤
      ((S.erase a).sigma fun b => (S.erase a).erase b).card := by
    intro a ha
    rw [card_sigma]
    calc (S.card - 2) ^ 2 ≤ (S.erase a).card * (S.card - 2) := by
          rw [sq, card_erase_of_mem ha]; gcongr; omega
      _ = ∑ _b ∈ S.erase a, (S.card - 2) := by simp
      _ ≤ _ := sum_le_sum fun b hb => by
        rw [card_erase_of_mem hb, card_erase_of_mem ha]; omega
  calc (S.card - 2) ^ 3 ≤ S.card * (S.card - 2) ^ 2 := by
        rw [pow_succ']; gcongr; omega
    _ = ∑ _a ∈ S, (S.card - 2) ^ 2 := by simp
    _ ≤ _ := sum_le_sum h2

/-- Choosing different members of `r` large sets. -/
lemma choices {α : Type*} [Fintype α] [DecidableEq α] : ∀ (r q : ℕ) (A : Fin r → Finset α),
    (∀ i, q + r ≤ (A i).card) →
    q ^ r ≤ (univ.filter fun z : Fin r → α => (∀ i, z i ∈ A i) ∧ Function.Injective z).card := by
  intro r
  induction r with
  | zero =>
    intro q A _
    rw [pow_zero, Nat.one_le_iff_ne_zero, ← Nat.pos_iff_ne_zero, card_pos]
    exact ⟨Fin.elim0, mem_filter.2 ⟨mem_univ _, fun i => i.elim0, fun i => i.elim0⟩⟩
  | succ r ih =>
    intro q A hA
    have h1 := ih q (fun i => A i.succ) fun i => by have := hA i.succ; omega
    set Z := univ.filter fun z : Fin r → α => (∀ i, z i ∈ A i.succ) ∧ Function.Injective z with hZ
    have h2 : (Z.sigma fun z => A 0 \ univ.image z).card ≤
        (univ.filter fun z : Fin (r + 1) → α => (∀ i, z i ∈ A i) ∧ Function.Injective z).card := by
      refine card_le_card_of_injOn (fun p => Fin.cons p.2 p.1) ?_ ?_
      · rintro ⟨z, x⟩ h
        simp only [coe_sigma, Set.mem_sigma_iff, mem_coe, hZ, mem_filter, mem_univ, true_and,
          mem_sdiff, mem_image, not_exists] at h
        simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq]
        refine ⟨fun i => ?_, Fin.cons_injective_iff.2 ⟨fun ⟨i, hi⟩ => h.2.2 i hi, h.1.2⟩⟩
        refine Fin.cases ?_ (fun i => ?_) i
        · simpa using h.2.1
        · simpa using h.1.1 i
      · rintro ⟨z, x⟩ _ ⟨z', x'⟩ _ h
        obtain ⟨rfl, rfl⟩ := Fin.cons_injective2 h
        rfl
    refine le_trans ?_ h2
    rw [card_sigma]
    calc q ^ (r + 1) = q ^ r * q := pow_succ _ _
      _ ≤ Z.card * q := by gcongr
      _ = ∑ _z ∈ Z, q := by simp
      _ ≤ _ := sum_le_sum fun z _ => by
        have h3 := le_card_sdiff (univ.image z) (A 0)
        have h4 : (univ.image z).card ≤ r := card_image_le.trans (by simp)
        have := hA 0
        omega

/-- The ends and inner vertices of three paths, as a sequence. -/
def sq8 (p : V × V) (t : (V × V) × (V × V) × (V × V)) : Fin 8 → V :=
  ![p.1, p.2, t.1.1, t.1.2, t.2.1.1, t.2.1.2, t.2.2.1, t.2.2.2]

lemma sq8_inj (h3 : ∀ a b c, G.Adj a b → G.Adj b c → ¬ G.Adj c a)
    (h4 : ∀ x y w w', x ≠ y → G.Adj x w → G.Adj w y → G.Adj x w' → G.Adj w' y → w = w')
    {p : V × V} {t : (V × V) × (V × V) × (V × V)} (ht : t ∈ Tr (Pa G p.1 p.2)) :
    Function.Injective (sq8 p t) := by
  obtain ⟨u, v⟩ := p
  obtain ⟨⟨a, b⟩, ⟨c, d⟩, ⟨e, f⟩⟩ := t
  simp only [Tr, mem_filter, mem_product, mem_Pa, ne_eq, Prod.mk.injEq] at ht
  obtain ⟨⟨h1, h2, h5⟩, h6, h7, h8⟩ := ht
  have own : ∀ a b, G.Adj u a ∧ G.Adj a b ∧ G.Adj b v ∧ ¬ a = v ∧ ¬ b = u →
      u ≠ v ∧ u ≠ a ∧ u ≠ b ∧ v ≠ a ∧ v ≠ b ∧ a ≠ b := by
    rintro a b ⟨g1, g2, g3, g4, g5⟩
    refine ⟨?_, g1.ne, Ne.symm g5, Ne.symm g4, g3.ne', g2.ne⟩
    rintro rfl
    exact h3 _ _ _ g1 g2 g3
  have two : ∀ a b c d, G.Adj u a ∧ G.Adj a b ∧ G.Adj b v ∧ ¬ a = v ∧ ¬ b = u →
      G.Adj u c ∧ G.Adj c d ∧ G.Adj d v ∧ ¬ c = v ∧ ¬ d = u → ¬ (a = c ∧ b = d) →
      a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d := by
    rintro a b c d ⟨g1, g2, g3, g4, g5⟩ ⟨k1, k2, k3, k4, k5⟩ hne
    refine ⟨?_, ?_, ?_, ?_⟩
    · rintro rfl
      exact hne ⟨rfl, h4 a v b d g4 g2 g3 k2 k3⟩
    · rintro rfl
      exact h3 _ _ _ g2 g3 k3.symm
    · rintro rfl
      exact h3 _ _ _ k2 k3 g3.symm
    · rintro rfl
      exact hne ⟨h4 u b a c (Ne.symm g5) g1 g2 k1 k2, rfl⟩
  have o1 := own _ _ h1
  have o2 := own _ _ h2
  have o3 := own _ _ h5
  have t1 := two _ _ _ _ h1 h2 h6
  have t2 := two _ _ _ _ h1 h5 h7
  have t3 := two _ _ _ _ h2 h5 h8
  clear own two h1 h2 h5 h6 h7 h8
  have hnd : (List.ofFn (sq8 (u, v) ((a, b), (c, d), (e, f)))).Nodup := by
    simp only [sq8, List.ofFn_succ, List.ofFn_zero, List.nodup_cons, List.mem_cons, Matrix.cons_val_zero,
      Matrix.cons_val_succ, List.not_mem_nil, or_false, not_or, not_false_eq_true, List.nodup_nil, and_true]
    simp only [and_assoc]
    tauto
  exact List.nodup_ofFn.1 hnd

lemma copies_lower {k : ℕ} (hk : ∀ v, k ≤ G.degree v)
    (h3 : ∀ a b c, G.Adj a b → G.Adj b c → ¬ G.Adj c a)
    (h4 : ∀ x y w w', x ≠ y → G.Adj x w → G.Adj w y → G.Adj x w' → G.Adj w' y → w = w') :
    (∑ p : V × V, ((Pa G p.1 p.2).card - 2) ^ 3) * (k - 14) ^ 6 ≤ (Cp G).card := by
  set hk' : (V × V) → ((V × V) × (V × V) × (V × V)) → Finset (Fin 6 → V) := fun p t =>
    univ.filter fun z => (∀ i, z i ∈ G.neighborFinset (sq8 p t (Fin.natAdd 2 i)) \
      univ.image (sq8 p t)) ∧ Function.Injective z with hhk
  have h1 : ((univ : Finset (V × V)).sigma fun p => (Tr (Pa G p.1 p.2)).sigma fun t =>
      hk' p t).card ≤ (Cp G).card := by
    refine card_le_card_of_injOn (fun q => Fin.append (sq8 q.1 q.2.1) q.2.2) ?_ ?_
    · rintro ⟨p, t, z⟩ h
      simp only [coe_sigma, Set.mem_sigma_iff, mem_coe, mem_univ, true_and, hhk, mem_filter,
        mem_sdiff, SimpleGraph.mem_neighborFinset, mem_image, not_exists] at h
      obtain ⟨ht, hz, hzi⟩ := h
      rw [mem_coe, mem_Cp]
      refine ⟨Fin.append_injective_iff.2 ⟨sq8_inj h3 h4 ht, hzi, fun i j h => (hz j).2 i h⟩, ?_⟩
      have hz' := fun i => (hz i).1
      simp only [Tr, mem_filter, mem_product, mem_Pa] at ht
      obtain ⟨⟨h1, h2, h5⟩, -⟩ := ht
      intro i
      fin_cases i
      exacts [h1.1, h1.2.1, h1.2.2.1, h2.1, h2.2.1, h2.2.2.1, h5.1, h5.2.1, h5.2.2.1,
        hz' 0, hz' 1, hz' 2, hz' 3, hz' 4, hz' 5]
    · rintro ⟨⟨u, v⟩, ⟨⟨a, b⟩, ⟨c, d⟩, ⟨e, f⟩⟩, z⟩ _ ⟨⟨u', v'⟩, ⟨⟨a', b'⟩, ⟨c', d'⟩, ⟨e', f'⟩⟩, z'⟩ _ h
      have hz : z = z' := by
        funext i
        have := congrFun h (Fin.natAdd 8 i)
        simpa only [Fin.append_right] using this
      have hs : ∀ i : Fin 8, sq8 (u, v) ((a, b), (c, d), (e, f)) i =
          sq8 (u', v') ((a', b'), (c', d'), (e', f')) i := by
        intro i
        have := congrFun h (Fin.castAdd 6 i)
        simpa only [Fin.append_left] using this
      obtain rfl : u = u' := hs 0
      obtain rfl : v = v' := hs 1
      obtain rfl : a = a' := hs 2
      obtain rfl : b = b' := hs 3
      obtain rfl : c = c' := hs 4
      obtain rfl : d = d' := hs 5
      obtain rfl : e = e' := hs 6
      obtain rfl : f = f' := hs 7
      rw [hz]
  refine le_trans ?_ h1
  rw [card_sigma, sum_mul]
  refine sum_le_sum fun p _ => ?_
  rw [card_sigma]
  calc _ ≤ (Tr (Pa G p.1 p.2)).card * (k - 14) ^ 6 := by gcongr; exact card_Tr _
    _ = ∑ _t ∈ Tr (Pa G p.1 p.2), (k - 14) ^ 6 := by simp
    _ ≤ _ := sum_le_sum fun t _ => by
      rcases lt_or_ge k 14 with hk14 | hk14
      · rw [show k - 14 = 0 by omega]; simp
      refine choices 6 (k - 14) _ fun i => ?_
      have h5 := le_card_sdiff (univ.image (sq8 p t)) (G.neighborFinset (sq8 p t (Fin.natAdd 2 i)))
      have h6 : (univ.image (sq8 p t)).card ≤ 8 := card_image_le.trans (by simp)
      have h7 := hk (sq8 p t (Fin.natAdd 2 i))
      rw [SimpleGraph.card_neighborFinset_eq_degree] at h5
      omega

end Lower

/-! ### The theorem -/

lemma core_of_three {V : Type*} {G : SimpleGraph V} {U : Finset V} (h0 : U.Nonempty)
    (h : ∀ u ∈ U, ∃ x ∈ U, ∃ y ∈ U, ∃ z ∈ U, x ≠ y ∧ x ≠ z ∧ y ≠ z ∧
      G.Adj u x ∧ G.Adj u y ∧ G.Adj u z) : IsCore 2 G U := by
  refine ⟨h0, fun u hu => ?_, ?_⟩
  · obtain ⟨x, hx, y, hy, z, hz, h1, h2, h3, h4, h5, h6⟩ := h u hu
    exact ⟨x, hx, y, hy, h1, h4, h5⟩
  · rintro ⟨q, hq, hU, hn⟩
    obtain ⟨x, hx, y, hy, z, hz, h1, h2, h3, h4, h5, h6⟩ := h (q 1) (hU 1 (by omega))
    have g1 := hn 1 (by omega) (by omega) x hx h4
    have g2 := hn 1 (by omega) (by omega) y hy h5
    have g3 := hn 1 (by omega) (by omega) z hz h6
    rcases g1 with g1 | g1 <;> rcases g2 with g2 | g2 <;> rcases g3 with g3 | g3 <;>
      first
      | exact h1 (g1.trans g2.symm)
      | exact h2 (g1.trans g3.symm)
      | exact h3 (g2.trans g3.symm)

lemma Pt_deg : ∀ i : Fin 8, ∃ x y z : Fin 14, x ≠ y ∧ x ≠ z ∧ y ≠ z ∧
    (∃ e, Pt e = (Fin.castAdd 6 i, x) ∨ Pt e = (x, Fin.castAdd 6 i)) ∧
    (∃ e, Pt e = (Fin.castAdd 6 i, y) ∨ Pt e = (y, Fin.castAdd 6 i)) ∧
    (∃ e, Pt e = (Fin.castAdd 6 i, z) ∨ Pt e = (z, Fin.castAdd 6 i)) := by decide +kernel

lemma Pt_root : ∀ i : Fin 6, ∃ j : Fin 8, ∃ e, Pt e = (Fin.castAdd 6 j, rt i) := by
  decide +kernel

lemma Pt_cases : ∀ j : Fin 14, (∃ i : Fin 8, j = Fin.castAdd 6 i) ∨ ∃ i, j = rt i := by decide

lemma rt_ne : ∀ (i : Fin 8) (j : Fin 6), rt j ≠ Fin.castAdd 6 i := by decide

lemma glue {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} {a b c : Fin 14 → V}
    (ha : a ∈ Cp G) (hb : b ∈ Cp G) (hc : c ∈ Cp G) (hab : ∀ i, a (rt i) = b (rt i))
    (hac : ∀ i, a (rt i) = c (rt i))
    (dab : ∀ i j : Fin 8, a (Fin.castAdd 6 i) ≠ b (Fin.castAdd 6 j))
    (dac : ∀ i j : Fin 8, a (Fin.castAdd 6 i) ≠ c (Fin.castAdd 6 j))
    (dbc : ∀ i j : Fin 8, b (Fin.castAdd 6 i) ≠ c (Fin.castAdd 6 j)) :
    ∃ U : Finset V, U.card ≤ 30 ∧ IsCore 2 G U := by
  rw [mem_Cp] at ha hb hc
  set U := univ.image (fun i => a (rt i)) ∪ (univ.image (fun i => a (Fin.castAdd 6 i)) ∪
    (univ.image (fun i => b (Fin.castAdd 6 i)) ∪ univ.image fun i => c (Fin.castAdd 6 i))) with hU
  have c6 : ∀ f : Fin 6 → V, (univ.image f).card ≤ 6 := fun f => card_image_le.trans (by simp)
  have c8 : ∀ f : Fin 8 → V, (univ.image f).card ≤ 8 := fun f => card_image_le.trans (by simp)
  have iA : ∀ j, a j ∈ U := by
    intro j
    rcases Pt_cases j with ⟨i, rfl⟩ | ⟨i, rfl⟩ <;> simp [hU]
  have iB : ∀ j, b j ∈ U := by
    intro j
    rcases Pt_cases j with ⟨i, rfl⟩ | ⟨i, rfl⟩
    · simp [hU]
    · rw [← hab]; exact iA _
  have iC : ∀ j, c j ∈ U := by
    intro j
    rcases Pt_cases j with ⟨i, rfl⟩ | ⟨i, rfl⟩
    · simp [hU]
    · rw [← hac]; exact iA _
  have inner : ∀ f : Fin 14 → V, (Function.Injective f ∧ ∀ i, G.Adj (f (Pt i).1) (f (Pt i).2)) →
      (∀ j, f j ∈ U) → ∀ i : Fin 8, ∃ x ∈ U, ∃ y ∈ U, ∃ z ∈ U, x ≠ y ∧ x ≠ z ∧ y ≠ z ∧
      G.Adj (f (Fin.castAdd 6 i)) x ∧ G.Adj (f (Fin.castAdd 6 i)) y ∧
      G.Adj (f (Fin.castAdd 6 i)) z := by
    intro f hf hfU i
    obtain ⟨x, y, z, h1, h2, h3, h4, h5, h6⟩ := Pt_deg i
    have ad : ∀ x, (∃ e, Pt e = (Fin.castAdd 6 i, x) ∨ Pt e = (x, Fin.castAdd 6 i)) →
        G.Adj (f (Fin.castAdd 6 i)) (f x) := by
      rintro x ⟨e, h | h⟩
      · have := hf.2 e; rwa [h] at this
      · have := (hf.2 e).symm; rwa [h] at this
    exact ⟨f x, hfU x, f y, hfU y, f z, hfU z, hf.1.ne h1, hf.1.ne h2, hf.1.ne h3, ad x h4,
      ad y h5, ad z h6⟩
  refine ⟨U, ?_, core_of_three ⟨a 0, iA 0⟩ ?_⟩
  · have h1 := card_union_le (univ.image fun i => b (Fin.castAdd 6 i))
      (univ.image fun i => c (Fin.castAdd 6 i))
    have h2 := card_union_le (univ.image fun i => a (Fin.castAdd 6 i))
      ((univ.image fun i => b (Fin.castAdd 6 i)) ∪ univ.image fun i => c (Fin.castAdd 6 i))
    have h3 := card_union_le (univ.image fun i => a (rt i)) ((univ.image fun i => a (Fin.castAdd 6 i))
      ∪ ((univ.image fun i => b (Fin.castAdd 6 i)) ∪ univ.image fun i => c (Fin.castAdd 6 i)))
    have := c6 fun i => a (rt i)
    have := c8 fun i => a (Fin.castAdd 6 i)
    have := c8 fun i => b (Fin.castAdd 6 i)
    have := c8 fun i => c (Fin.castAdd 6 i)
    rw [hU]
    omega
  · intro u hu
    simp only [hU, mem_union, mem_image, mem_univ, true_and] at hu
    rcases hu with ⟨i, rfl⟩ | ⟨i, rfl⟩ | ⟨i, rfl⟩ | ⟨i, rfl⟩
    · obtain ⟨j, e, he⟩ := Pt_root i
      have h1 := (ha.2 e).symm
      have h2 := (hb.2 e).symm
      have h3 := (hc.2 e).symm
      rw [he] at h1 h2 h3
      refine ⟨_, iA (Fin.castAdd 6 j), _, iB (Fin.castAdd 6 j), _, iC (Fin.castAdd 6 j),
        dab _ _, dac _ _, dbc _ _, h1, ?_, ?_⟩
      · rw [hab]; exact h2
      · rw [hac]; exact h3
    exacts [inner a ha iA i, inner b hb iB i, inner c hc iC i]

lemma arith_main {n k B M Q : ℕ} (hn0 : 0 < n) (hn : n ≤ B * k ^ 2) (hk0 : 0 < k)
    (h1 : n * k ^ 15 ≤ 2 ^ 12 * (n ^ 2 * M))
    (h2 : Q ≤ 28 ^ 28 * B ^ 28 * k ^ 13) (hk : 10 * 2 ^ 24 * 28 ^ 28 * B ^ 36 < k) :
    10 * Q * n ^ 6 < M ^ 2 := by
  have h3 : k ^ 15 ≤ 2 ^ 12 * (n * M) := by
    refine Nat.le_of_mul_le_mul_left (c := n) ?_ hn0
    calc _ ≤ _ := h1
      _ = _ := by ring
  have h4 : k ^ 13 ≤ 2 ^ 12 * B * M := by
    refine Nat.le_of_mul_le_mul_left (c := k ^ 2) ?_ (by positivity)
    calc k ^ 2 * k ^ 13 = k ^ 15 := by ring
      _ ≤ 2 ^ 12 * (n * M) := h3
      _ ≤ 2 ^ 12 * (B * k ^ 2 * M) := by gcongr
      _ = _ := by ring
  have hB : 0 < B := by
    rcases Nat.eq_zero_or_pos B with rfl | h
    · omega
    · exact h
  have h5 : k ^ 26 ≤ 2 ^ 24 * B ^ 2 * M ^ 2 := by
    calc k ^ 26 = (k ^ 13) ^ 2 := by ring
      _ ≤ (2 ^ 12 * B * M) ^ 2 := by gcongr
      _ = _ := by ring
  refine Nat.lt_of_mul_lt_mul_left (a := 2 ^ 24 * B ^ 2) ?_
  calc 2 ^ 24 * B ^ 2 * (10 * Q * n ^ 6)
      ≤ 2 ^ 24 * B ^ 2 * (10 * (28 ^ 28 * B ^ 28 * k ^ 13) * (B * k ^ 2) ^ 6) := by gcongr
    _ = (10 * 2 ^ 24 * 28 ^ 28 * B ^ 36) * k ^ 25 := by ring
    _ < k * k ^ 25 := by gcongr
    _ = k ^ 26 := by ring
    _ ≤ _ := h5

/-- **Thirty vertices are enough, whatever the constant.** In a graph of girth at least five with
at most `B k²` vertices and all degrees between `k` and `B k`, where `k > 10·2²⁴·28²⁸·B³⁶`, some
nonempty set of at most 30 vertices spans a subgraph of minimum degree at least three. -/
theorem thirty {V : Type*} [Fintype V] [Nonempty V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {k B : ℕ} (hg : 5 ≤ G.egirth) (hn : Fintype.card V ≤ B * k ^ 2)
    (hk : ∀ v, k ≤ G.degree v) (hK : ∀ v, G.degree v ≤ B * k)
    (hkB : 10 * 2 ^ 24 * 28 ^ 28 * B ^ 36 < k) :
    ∃ U : Finset V, U.Nonempty ∧ U.card ≤ 30 ∧
      ∀ u ∈ U, 3 ≤ (U.filter fun w => G.Adj u w).card := by
  classical
  suffices h : ∃ U : Finset V, U.card ≤ 30 ∧ IsCore 2 G U by
    obtain ⟨U, h1, h2⟩ := h
    exact ⟨U, h2.1, h1, h2.three⟩
  by_contra hcon
  have hcore : ∀ W : Finset V, W.card ≤ 30 → ¬ IsCore 2 G W := fun W h1 h2 => hcon ⟨W, h1, h2⟩
  have hn0 : 0 < Fintype.card V := Fintype.card_pos
  have hB : 1 ≤ B := by
    rcases Nat.eq_zero_or_pos B with rfl | h
    · omega
    · exact h
  have hB36 : B ≤ B ^ 36 := Nat.le_self_pow (by norm_num) B
  have hkl : 28 * B ≤ k := by
    have : 28 * B ≤ 10 * 2 ^ 24 * 28 ^ 28 * B ^ 36 := by gcongr; norm_num
    omega
  have hg' : ((2 * 2 + 1 : ℕ) : ℕ∞) ≤ G.egirth := by exact_mod_cast hg
  have h4 : ∀ x y w w', x ≠ y → G.Adj x w → G.Adj w y → G.Adj x w' → G.Adj w' y → w = w' := by
    intro x y w w' hxy a1 a2 a3 a4
    have nb : ∀ w, G.Adj x w → G.Adj w y →
        NB G (fun i => if i = 0 then x else if i = 1 then w else y) 2 := by
      intro w a1 a2
      refine ⟨fun i hi => ?_, fun i hi => ?_⟩
      · interval_cases i
        · simpa using a1
        · simpa using a2
      · obtain rfl : i = 0 := by omega
        simpa using hxy
    have := nb_unique hg' (nb w a1 a2) (nb w' a3 a4) le_rfl (by simp) (by simp) 1 (by omega)
    simpa using this
  have h3 : ∀ a b c, G.Adj a b → G.Adj b c → ¬ G.Adj c a := by
    intro a b c a1 a2 a3
    have nb : NB G (fun i => if i = 0 then a else if i = 1 then b else if i = 2 then c else a) 3 := by
      refine ⟨fun i hi => ?_, fun i hi => ?_⟩
      · interval_cases i
        · simpa using a1
        · simpa using a2
        · simpa using a3
      · have : i = 0 ∨ i = 1 := by omega
        rcases this with rfl | rfl
        · simpa using a3.ne'
        · simpa using a1.ne'
    have := nb_injOn hg' nb (by omega) 0 (by omega) 3 (by omega) (by simp)
    omega
  set n := Fintype.card V with hnV
  -- paths
  have p1 := paths_lower hk
  rw [← hnV] at p1
  set S := ∑ p : V × V, ((Pa G p.1 p.2).card - 2) with hS
  have p2 : ∑ p : V × V, (Pa G p.1 p.2).card ≤ S + 2 * n ^ 2 := by
    have : ∑ p : V × V, (Pa G p.1 p.2).card ≤ ∑ p : V × V, ((Pa G p.1 p.2).card - 2 + 2) :=
      sum_le_sum fun p _ => by omega
    refine this.trans (le_of_eq ?_)
    rw [sum_add_distrib, sum_const, card_univ, Fintype.card_prod, smul_eq_mul, ← hS]
    ring
  have p3 : n * k ^ 3 ≤ 4 * S := by
    have q1 : k ^ 2 ≤ 2 * (k - 1) ^ 2 := by
      obtain ⟨j, rfl⟩ : ∃ j, k = j + 4 := ⟨k - 4, by omega⟩
      simp only [Nat.add_sub_cancel, show j + 4 - 1 = j + 3 by omega]
      nlinarith
    have q2 : n * k ^ 3 ≤ 2 * (n * (k * (k - 1) ^ 2)) := by
      calc n * k ^ 3 = n * (k * k ^ 2) := by ring
        _ ≤ n * (k * (2 * (k - 1) ^ 2)) := by gcongr
        _ = _ := by ring
    have q3 : 8 * n ^ 2 ≤ n * k ^ 3 := by
      calc 8 * n ^ 2 = n * (8 * n) := by ring
        _ ≤ n * (8 * (B * k ^ 2)) := by gcongr
        _ = n * ((8 * B) * k ^ 2) := by ring
        _ ≤ n * (k * k ^ 2) := by gcongr; omega
        _ = _ := by ring
    omega
  have p4 : S ^ 3 ≤ (n ^ 2) ^ 2 * ∑ p : V × V, ((Pa G p.1 p.2).card - 2) ^ 3 := by
    have := pow_sum_le_card_mul_sum_pow (s := (univ : Finset (V × V)))
      (f := fun p => (Pa G p.1 p.2).card - 2) (fun _ _ => Nat.zero_le _) 2
    rw [card_univ, Fintype.card_prod, ← sq] at this
    exact this
  have p5 := copies_lower hk h3 h4
  set X := ∑ p : V × V, ((Pa G p.1 p.2).card - 2) ^ 3 with hX
  have p6 : n * k ^ 15 ≤ 2 ^ 12 * (n ^ 2 * (Cp G).card) := by
    have q1 : k ^ 6 ≤ 2 ^ 6 * (k - 14) ^ 6 := by
      rw [← mul_pow]; gcongr; omega
    refine Nat.le_of_mul_le_mul_left (c := n ^ 2) ?_ (by positivity)
    calc n ^ 2 * (n * k ^ 15) = (n * k ^ 3) ^ 3 * k ^ 6 := by ring
      _ ≤ (4 * S) ^ 3 * (2 ^ 6 * (k - 14) ^ 6) := by gcongr
      _ = 2 ^ 12 * (S ^ 3 * (k - 14) ^ 6) := by ring
      _ ≤ 2 ^ 12 * (((n ^ 2) ^ 2 * X) * (k - 14) ^ 6) := by gcongr
      _ = 2 ^ 12 * ((n ^ 2) ^ 2 * (X * (k - 14) ^ 6)) := by ring
      _ ≤ 2 ^ 12 * ((n ^ 2) ^ 2 * (Cp G).card) := by gcongr
      _ = _ := by ring
  let ρ : (Fin 14 → V) → (Fin 6 → V) := fun f i => f (rt i)
  let R : (Fin 14 → V) → (Fin 14 → V) → Prop := fun f g =>
    ∃ i j : Fin 8, f (Fin.castAdd 6 i) = g (Fin.castAdd 6 j)
  have hdeg' : ∀ v : V, (univ.filter (fun w => G.Adj v w)).card ≤ B * k := fun v => by
    have := hK v
    rwa [← SimpleGraph.card_neighborFinset_eq_degree, SimpleGraph.neighborFinset_eq_filter] at this
  have o1 := overlap_card Pt rt Pt_inj (by norm_num) (D := 2) (t := 13) le_rfl (by omega) hg' hn hdeg' hB
    hcore (by norm_num) Pt_bal
    (((Cp G) ×ˢ (Cp G)).filter fun p => ρ p.1 = ρ p.2 ∧ R p.1 p.2) (by
      rintro ⟨f, g⟩ hp
      rw [mem_filter, mem_product, mem_Cp, mem_Cp] at hp
      obtain ⟨⟨hf, hg⟩, hr, i, j, hij⟩ := hp
      exact ⟨hf, hg, fun i => congrFun hr i, _, _, fun l => rt_ne j l, hij⟩)
  have o2 := arith_main hn0 hn (by omega) p6 o1 hkB
  obtain ⟨a, ha, b, hb, c, hc, h5, h6, h7, h8, h9⟩ := pick (Cp G) ρ R (by
    rwa [Fintype.card_fun, Fintype.card_fin])
  exact hcon (glue ha hb hc (fun i => congrFun h5 i) (fun i => congrFun h6 i)
    (fun i j h => h7 ⟨i, j, h⟩) (fun i j h => h8 ⟨i, j, h⟩) (fun i j h => h9 ⟨i, j, h⟩))

/-- The same with real constants: for all `C` and `K` there is a `k₀` such that 30 vertices are
enough for every `k ≥ k₀`. -/
theorem thirty' (C : ℝ) (K : ℕ) :
    ∃ k₀ : ℕ, ∀ k ≥ k₀, ∀ (V : Type*) [Fintype V] [Nonempty V] (G : SimpleGraph V)
      [DecidableRel G.Adj], 5 ≤ G.egirth → (Fintype.card V : ℝ) ≤ C * (k : ℝ) ^ 2 →
      (∀ v, k ≤ G.degree v) → (∀ v, G.degree v ≤ K * k) →
      ∃ U : Finset V, U.Nonempty ∧ U.card ≤ 30 ∧
        ∀ u ∈ U, 3 ≤ (U.filter fun w => G.Adj u w).card := by
  set B := max ⌈C⌉₊ K with hB
  refine ⟨10 * 2 ^ 24 * 28 ^ 28 * B ^ 36 + 1, fun k hk V _ _ G _ h1 h2 h3 h4 => ?_⟩
  refine thirty G (B := B) h1 ?_ h3 (fun v => (h4 v).trans ?_) (by omega)
  · have : C ≤ (B : ℝ) := (Nat.le_ceil C).trans (by exact_mod_cast le_max_left _ _)
    have h5 : (Fintype.card V : ℝ) ≤ (B : ℝ) * (k : ℝ) ^ 2 := h2.trans (by gcongr)
    exact_mod_cast h5
  · exact Nat.mul_le_mul_right _ (le_max_right _ _)

end UniversalCores

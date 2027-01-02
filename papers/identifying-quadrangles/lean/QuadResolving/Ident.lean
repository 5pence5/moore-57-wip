import QuadResolving.Main

/-!
# Identifying codes of incidence graphs of generalised quadrangles

Strengthens the upper bound of Theorem 5.6 of A. Beke, arXiv:2612.06483. Points meeting every
line twice, together with lines covering every point twice, form an identifying code. At order
`(s, t)` with "exactly twice" on both sides it has `4(st + 1)` vertices.
-/

namespace QuadResolving

variable {P L : Type*}

namespace GQ

variable (G : GQ P L)

/-- The closed neighbourhoods meet `C` in distinct nonempty sets. -/
def Identifying (C : Set (P ⊕ L)) : Prop :=
  (∀ v, ∃ c ∈ C, c = v ∨ G.graph.Adj v c) ∧
  ∀ u v, (∀ c ∈ C, (c = u ∨ G.graph.Adj u c) ↔ (c = v ∨ G.graph.Adj v c)) → u = v

variable {G}

/-- The code made of points `A` and lines `B`. -/
def code (A : Set P) (B : Set L) : Set (P ⊕ L) := Sum.inl '' A ∪ Sum.inr '' B

/-- Each line has two points of `A`, each point has a line of `B`, and points outside `A` are told
apart by the lines of `B`. Then `A` and `B` together identify every vertex. -/
theorem identifying_of {A : Set P} {B : Set L}
    (hA : ∀ l, ∃ x ∈ A, ∃ y ∈ A, x ≠ y ∧ G.Inc x l ∧ G.Inc y l)
    (cov : ∀ p, ∃ l ∈ B, G.Inc p l)
    (sep : ∀ p q, p ∉ A → q ∉ A → (∀ l ∈ B, G.Inc p l ↔ G.Inc q l) → p = q) :
    G.Identifying (code A B) := by
  have mixed : ∀ (p : P) (l : L), ¬ ∀ c ∈ code A B,
      (c = Sum.inl p ∨ G.graph.Adj (.inl p) c) ↔ (c = Sum.inr l ∨ G.graph.Adj (.inr l) c) := by
    intro p l h
    obtain ⟨x, xA, y, yA, ne, xl, yl⟩ := hA l
    have hx := (h (.inl x) (.inl ⟨x, xA, rfl⟩)).2 (.inr xl)
    have hy := (h (.inl y) (.inl ⟨y, yA, rfl⟩)).2 (.inr yl)
    have ex : x = p := by simpa [graph] using hx
    have ey : y = p := by simpa [graph] using hy
    exact ne (ex.trans ey.symm)
  refine ⟨?_, ?_⟩
  · rintro (p | l)
    · obtain ⟨l, hl, i⟩ := cov p
      exact ⟨.inr l, .inr ⟨l, hl, rfl⟩, .inr i⟩
    · obtain ⟨x, xA, -, -, -, xl, -⟩ := hA l
      exact ⟨.inl x, .inl ⟨x, xA, rfl⟩, .inr xl⟩
  · rintro (p | l) (q | m) h
    · have lines : ∀ l ∈ B, G.Inc p l ↔ G.Inc q l := fun l hl => by
        have := h (.inr l) (.inr ⟨l, hl, rfl⟩)
        simpa [graph] using this
      have pts : ∀ x ∈ A, x = p ↔ x = q := fun x hx => by
        have := h (.inl x) (.inl ⟨x, hx, rfl⟩)
        simpa [graph] using this
      congr 1
      by_cases pA : p ∈ A
      · exact (pts p pA).1 rfl
      by_cases qA : q ∈ A
      · exact ((pts q qA).2 rfl).symm
      exact sep p q pA qA lines
    · exact (mixed p m h).elim
    · exact (mixed q l fun c hc => (h c hc).symm).elim
    · obtain ⟨x, xA, y, yA, ne, xl, yl⟩ := hA l
      have hx := (h (.inl x) (.inl ⟨x, xA, rfl⟩)).1 (.inr xl)
      have hy := (h (.inl y) (.inl ⟨y, yA, rfl⟩)).1 (.inr yl)
      have xm : G.Inc x m := by simpa [graph] using hx
      have ym : G.Inc y m := by simpa [graph] using hy
      congr 1
      exact (G.eq_or xl yl xm ym).resolve_left ne

/-- `A` meets every line in exactly `m` points (an `m`-ovoid). -/
def Exactly (G : GQ P L) (A : Set P) (m : ℕ) : Prop := ∀ l, {p | p ∈ A ∧ G.Inc p l}.ncard = m

lemma Exactly.pair {A : Set P} (h : G.Exactly A 2) (l : L) :
    ∃ x ∈ A, ∃ y ∈ A, x ≠ y ∧ G.Inc x l ∧ G.Inc y l := by
  obtain ⟨x, y, ne, e⟩ := Set.ncard_eq_two.1 (h l)
  have hx : x ∈ {p | p ∈ A ∧ G.Inc p l} := by rw [e]; simp
  have hy : y ∈ {p | p ∈ A ∧ G.Inc p l} := by rw [e]; simp
  exact ⟨x, hx.1, y, hy.1, ne, hx.2, hy.2⟩

lemma Exactly.one {A : Set P} (h : G.Exactly A 1) (l : L) :
    ∃ x ∈ A, G.Inc x l ∧ ∀ y ∈ A, G.Inc y l → y = x := by
  obtain ⟨x, e⟩ := Set.ncard_eq_one.1 (h l)
  have hx : x ∈ {p | p ∈ A ∧ G.Inc p l} := by rw [e]; simp
  refine ⟨x, hx.1, hx.2, fun y yA yl => ?_⟩
  have hy : y ∈ {p | p ∈ A ∧ G.Inc p l} := ⟨yA, yl⟩
  rw [e] at hy
  exact hy

/-- A set meeting every line exactly `m` times has `m(st + 1)` points. -/
theorem Exactly.ncard [Finite P] [Finite L] [Nonempty L] {s t m : ℕ} (o : G.Order s t) {A : Set P}
    (h : G.Exactly A m) : A.ncard = m * (s * t + 1) := by
  classical
  have := Fintype.ofFinite P
  have := Fintype.ofFinite L
  obtain ⟨l⟩ := ‹Nonempty L›
  let pts : Finset P := {u | G.Inc u l}
  let lin : P → Finset L := fun u => {k | G.Inc u k ∧ k ≠ l}
  let F : Finset (Σ _ : P, L) := pts.sigma lin
  let T : (Σ _ : P, L) → Finset P := fun f => {x | x ∈ A ∧ G.Inc x f.2 ∧ x ≠ f.1}
  have hp : pts.card = s + 1 := by
    rw [← o.line l, ← Set.ncard_coe_finset]; congr 1; ext; simp [pts]
  have hlin : ∀ u ∈ pts, (lin u).card = t := fun u hu => by
    have hu : G.Inc u l := by simpa [pts] using hu
    have e : insert l (lin u) = ({k | G.Inc u k} : Finset L) := by
      ext k; by_cases c : k = l <;> simp [lin, c, hu]
    have e2 : ({k | G.Inc u k} : Finset L).card = t + 1 := by
      rw [← o.point u, ← Set.ncard_coe_finset]; congr 1; ext; simp
    rw [← e, Finset.card_insert_of_notMem (by simp [lin])] at e2
    omega
  have hm : ∀ k, ({x | x ∈ A ∧ G.Inc x k} : Finset P).card = m := fun k => by
    rw [← h k, ← Set.ncard_coe_finset]; congr 1; ext; simp
  have hT : ∀ f ∈ F, (T f).card + (if f.1 ∈ A then 1 else 0) = m := by
    rintro ⟨u, k⟩ hf
    have uk : G.Inc u k := by
      simp only [F, lin, Finset.mem_sigma, Finset.mem_filter, Finset.mem_univ, true_and] at hf
      exact hf.2.1
    have e : T ⟨u, k⟩ = ({x | x ∈ A ∧ G.Inc x k} : Finset P).erase u := by
      ext x; simp only [T, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase]; tauto
    have := hm k
    rw [e]
    split_ifs with c
    · rw [Finset.card_erase_add_one (by simp [c, uk]), this]
    · rw [Finset.erase_eq_of_notMem (by simp [c]), this, add_zero]
  have hU : F.biUnion T = ({x | x ∈ A ∧ ¬ G.Inc x l} : Finset P) := by
    ext x
    simp only [F, T, pts, lin, Finset.mem_biUnion, Finset.mem_sigma, Finset.mem_filter,
      Finset.mem_univ, true_and]
    constructor
    · rintro ⟨⟨u, k⟩, ⟨ul, uk, ne⟩, xA, xk, xu⟩
      exact ⟨xA, fun xl => (G.eq_or xk uk xl ul).elim xu ne⟩
    · rintro ⟨xA, nx⟩
      obtain ⟨u, ul, k, xk, uk⟩ := G.exists_foot nx
      exact ⟨⟨u, k⟩, ⟨ul, uk, fun e => nx (e ▸ xk)⟩, xA, xk, fun e => nx (e ▸ ul)⟩
  have hD : (F : Set (Σ _ : P, L)).PairwiseDisjoint T := by
    rintro ⟨u, k⟩ hf ⟨v, n⟩ hg ne
    simp only [F, pts, lin, Finset.coe_sigma, Set.mem_sigma_iff, Finset.mem_coe, Finset.mem_filter,
      Finset.mem_univ, true_and] at hf hg
    refine Finset.disjoint_left.2 fun x hx hy => ne ?_
    simp only [T, Finset.mem_filter, Finset.mem_univ, true_and] at hx hy
    have nx : ¬ G.Inc x l := fun xl => (G.eq_or hx.2.1 hf.2.1 xl hf.1).elim hx.2.2 hf.2.2
    have := (G.proj nx).unique (y₁ := (u, k)) (y₂ := (v, n))
      ⟨hx.2.1, hf.2.1, hf.1⟩ ⟨hy.2.1, hg.2.1, hg.1⟩
    simp only [Prod.mk.injEq] at this
    obtain ⟨rfl, rfl⟩ := this
    rfl
  have c1 := Finset.card_biUnion hD
  have c2 := Finset.sum_congr rfl hT
  rw [Finset.sum_add_distrib, ← c1, hU, Finset.sum_const, smul_eq_mul, Finset.card_sigma,
    Finset.sum_congr rfl hlin, Finset.sum_const, hp, smul_eq_mul, Finset.sum_sigma] at c2
  have c3 : ∑ u ∈ pts, ∑ _k ∈ lin u, (if u ∈ A then 1 else 0) = t * m := by
    rw [Finset.sum_congr rfl fun u hu => by rw [Finset.sum_const, hlin u hu, smul_eq_mul],
      ← Finset.mul_sum, ← Finset.card_filter]
    congr 1
    rw [← hm l]; congr 1; ext x; simp [pts, and_comm]
  have c4 : A.ncard = ({x | x ∈ A ∧ G.Inc x l} : Finset P).card
      + ({x | x ∈ A ∧ ¬ G.Inc x l} : Finset P).card := by
    rw [← Set.ncard_coe_finset, ← Set.ncard_coe_finset, ← Set.ncard_union_eq]
    · congr 1; ext x; by_cases c : G.Inc x l <;> simp [c]
    · rw [Set.disjoint_left]; intro x; simp; tauto
  simp only [c3] at c2
  rw [c4, hm l]
  nlinarith

lemma ncard_code [Finite P] [Finite L] (A : Set P) (B : Set L) :
    (code A B).ncard = A.ncard + B.ncard := by
  rw [code, Set.ncard_union_eq, Set.ncard_image_of_injective _ Sum.inl_injective,
    Set.ncard_image_of_injective _ Sum.inr_injective]
  rw [Set.disjoint_left]
  rintro _ ⟨x, -, rfl⟩ ⟨l, -, e⟩
  cases e

/-- **Twice on both sides.** Points meeting every line exactly twice and lines covering every
point exactly twice form an identifying code with `4(st + 1)` vertices. -/
theorem identifying_twice [Finite P] [Finite L] [Nonempty L] [Nonempty P] {s t : ℕ}
    (o : G.Order s t) {A : Set P} {B : Set L} (hA : G.Exactly A 2) (hB : G.dual.Exactly B 2) :
    G.Identifying (code A B) ∧ (code A B).ncard = 4 * (s * t + 1) := by
  refine ⟨identifying_of hA.pair (fun p => ?_) fun p q _ _ h => ?_, ?_⟩
  · obtain ⟨l, hl, -, -, -, i, -⟩ := hB.pair p
    exact ⟨l, hl, i⟩
  · obtain ⟨l, hl, m, hm, ne, a, b⟩ := hB.pair p
    exact (G.eq_or a ((h l hl).1 a) b ((h m hm).1 b)).resolve_right ne
  · rw [ncard_code, hA.ncard o, hB.ncard o.dual]; ring

/-- **With a repair.** If the lines are instead two spreads sharing one line `l₀`, adding all but
one of the points of `l₀` gives an identifying code with `4st + s + 1` vertices. -/
theorem identifying_repaired [Finite P] [Finite L] [Nonempty P] {s t : ℕ} (hs : 2 ≤ s)
    (o : G.Order s t) {A : Set P} {B C : Set L} {l₀ : L} (hA : G.Exactly A 2)
    (hB : G.dual.Exactly B 1) (hC : G.dual.Exactly C 1) (e : B ∩ C = {l₀}) :
    ∃ S, G.Identifying S ∧ S.ncard = 4 * (s * t) + s + 1 := by
  have : Nonempty L := ⟨l₀⟩
  have h0 : l₀ ∈ B ∩ C := by rw [e]; rfl
  obtain ⟨z, zl, zA⟩ : ∃ z, G.Inc z l₀ ∧ z ∉ A := by
    by_contra c
    push Not at c
    have h1 : {p | G.Inc p l₀} ⊆ {p | p ∈ A ∧ G.Inc p l₀} := fun p hp => ⟨c p hp, hp⟩
    have := Set.ncard_le_ncard h1 (Set.toFinite _)
    rw [o.line, hA] at this
    omega
  let D : Set P := {p | G.Inc p l₀ ∧ p ∉ A} \ {z}
  have hD : D.ncard = s - 2 := by
    have h1 := Set.ncard_sdiff_singleton_add_one (s := {p | G.Inc p l₀ ∧ p ∉ A}) (a := z)
      ⟨zl, zA⟩ (Set.toFinite _)
    have h2 : {p | G.Inc p l₀}.ncard
        = {p | p ∈ A ∧ G.Inc p l₀}.ncard + {p | G.Inc p l₀ ∧ p ∉ A}.ncard := by
      rw [← Set.ncard_union_eq]
      · congr 1; ext x; by_cases c : x ∈ A <;> simp [c]
      · rw [Set.disjoint_left]; intro x; simp; tauto
    rw [o.line, hA] at h2
    change D.ncard + 1 = _ at h1
    omega
  refine ⟨code (A ∪ D) (B ∪ C), identifying_of (fun l => ?_) (fun p => ?_) fun p q np nq h => ?_, ?_⟩
  · obtain ⟨x, xA, y, yA, r⟩ := hA.pair l
    exact ⟨x, .inl xA, y, .inl yA, r⟩
  · obtain ⟨l, hl, i, -⟩ := hB.one p
    exact ⟨l, .inl hl, i⟩
  · obtain ⟨l, hl, pl, -⟩ := hB.one p
    obtain ⟨m, hm, pm, -⟩ := hC.one p
    have pl : G.Inc p l := pl
    have pm : G.Inc p m := pm
    have ql := (h l (.inl hl)).1 pl
    have qm := (h m (.inr hm)).1 pm
    rcases G.eq_or pl ql pm qm with r | r
    · exact r
    subst r
    have : l = l₀ := by have : l ∈ B ∩ C := ⟨hl, hm⟩; rwa [e] at this
    subst this
    have f : ∀ x, G.Inc x l → x ∉ A ∪ D → x = z := fun x xl nx => by
      by_contra c
      exact nx (.inr ⟨⟨xl, fun a => nx (.inl a)⟩, c⟩)
    exact (f p pl np).trans (f q ql nq).symm
  · have h1 := Set.ncard_union_add_ncard_inter B C
    rw [e, Set.ncard_singleton, hB.ncard o.dual, hC.ncard o.dual] at h1
    have h2 : (A ∪ D).ncard = A.ncard + D.ncard :=
      Set.ncard_union_eq (Set.disjoint_left.2 fun x xA xD => xD.1.2 xA)
    rw [ncard_code, h2, hD, hA.ncard o]
    have : t * s = s * t := mul_comm _ _
    omega

end GQ
end QuadResolving

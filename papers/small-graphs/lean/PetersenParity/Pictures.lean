import PetersenParity.LongCycle
/-! # Small induced subgraphs from pictures, and the graph `F₁` minus an edge (Proposition 4.2 of the paper) -/
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
namespace PetersenParity
variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj] {k : ℕ}

/-- The graph on 12 points with a given list of edges. -/
def gr (E : List (Fin 12 × Fin 12)) : SimpleGraph (Fin 12) where
  Adj x y := x ≠ y ∧ ((x, y) ∈ E ∨ (y, x) ∈ E)
  symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.symm⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

instance (E) : DecidableRel (gr E).Adj := fun x y =>
  inferInstanceAs (Decidable (x ≠ y ∧ ((x, y) ∈ E ∨ (y, x) ∈ E)))

/-- The graph with edge list `E` is an induced subgraph of `G`. -/
def Occurs (G : SimpleGraph V) (E : List (Fin 12 × Fin 12)) : Prop := Nonempty (gr E ↪g G)

/-- All nonadjacent pairs of `gr E` are at distance two or three, except those listed in `X`. -/
def Tight (E X : List (Fin 12 × Fin 12)) : Prop :=
  ∀ x y, x ≠ y → ¬ (gr E).Adj x y → ((x, y) ∈ X ∨ (y, x) ∈ X) ∨
    (∃ w, (gr E).Adj w x ∧ (gr E).Adj w y) ∨
    ∃ p, (gr E).Adj x p ∧ ∃ q, (gr E).Adj p q ∧ (gr E).Adj q y ∧ x ≠ q ∧ p ≠ y

instance (E X) : Decidable (Tight E X) := by unfold Tight; infer_instance

namespace Moore
variable (hG : Moore G k)
include hG

theorem occurs {E X : List (Fin 12 × Fin 12)} (ht : Tight E X) (f : Fin 12 → V)
    (hE : ∀ p ∈ E, G.Adj (f p.1) (f p.2)) (hf : Function.Injective f)
    (hX : ∀ p ∈ X, ¬ G.Adj (f p.1) (f p.2)) : Occurs G E := by
  have ha : ∀ x y, (gr E).Adj x y → G.Adj (f x) (f y) := by
    rintro x y ⟨_, h | h⟩
    · exact hE _ h
    · exact (hE _ h).symm
  refine ⟨⟨⟨f, hf⟩, ?_⟩⟩
  intro x y
  refine ⟨fun hxy => ?_, ha x y⟩
  by_contra hn
  have hxy : G.Adj (f x) (f y) := hxy
  rcases ht x y (by rintro rfl; exact G.irrefl hxy) hn with (h | h) | ⟨w, h1, h2⟩ |
    ⟨p, h1, q, h2, h3, h4, h5⟩
  · exact hX _ h hxy
  · exact hX _ h hxy.symm
  · exact hG.tri (ha _ _ h1) hxy (ha _ _ h2).symm
  · exact h5 (hf (hG.uniq (hf.ne h4) (ha _ _ h1).symm (ha _ _ h2) hxy.symm (ha _ _ h3).symm))
end Moore

/-- `F₁` without the edge `0-7`. -/
def F1_07 : List (Fin 12 × Fin 12) := [(0,5),(0,8),(1,6),(1,7),(1,11),(2,6),(2,8),(2,10),(3,7),(3,9),
  (3,10),(4,8),(4,9),(4,11),(5,10),(5,11),(6,9)]
def F1_05 : List (Fin 12 × Fin 12) := [(0,7),(0,8),(1,6),(1,7),(1,11),(2,6),(2,8),(2,10),(3,7),(3,9),
  (3,10),(4,8),(4,9),(4,11),(5,10),(5,11),(6,9)]
def F1_17 : List (Fin 12 × Fin 12) := [(0,5),(0,7),(0,8),(1,6),(1,11),(2,6),(2,8),(2,10),(3,7),(3,9),
  (3,10),(4,8),(4,9),(4,11),(5,10),(5,11),(6,9)]

theorem tight_07 : Tight F1_07 [(0,7),(7,8)] := by decide +kernel

/-- A claw at `o` and a walk twice round its branches which does not close: the Petersen graph
without the edge `w5 w0`. -/
structure Conf (G : SimpleGraph V) (o a b c w0 w1 w2 w3 w4 w5 : V) : Prop where
  oa : G.Adj o a
  ob : G.Adj o b
  oc : G.Adj o c
  ab : a ≠ b
  bc : b ≠ c
  ac : a ≠ c
  a0 : G.Adj a w0
  b1 : G.Adj b w1
  c2 : G.Adj c w2
  a3 : G.Adj a w3
  b4 : G.Adj b w4
  c5 : G.Adj c w5
  n0 : w0 ≠ o
  e1 : G.Adj w0 w1
  e2 : G.Adj w1 w2
  e3 : G.Adj w2 w3
  e4 : G.Adj w3 w4
  e5 : G.Adj w4 w5
  ne : ¬ G.Adj w5 w0

namespace Moore
variable (hG : Moore G k)
include hG

/-- The main picture. Without an induced `F₁ - 07`, a walk that does not close gives two others. -/
theorem two_confs (hF : ¬ Occurs G F1_07) {x A u v r D δ y m e : V} (P : Conf G x A u v r D δ y m e) :
    ∃ B C β γ β' , β ≠ m ∧ Conf G β u γ B x v β' m C r ∧ Conf G m u β' C x v γ β B r := by
  obtain ⟨oa, ob, oc, ab, bc, ac, a0, b1, c2, a3, b4, c5, n0, e1, e2, e3, e4, e5, ne⟩ := P
  have S : ∀ {a b}, G.Adj a b → G.Adj b a := fun h => h.symm
  have I : ∀ {a b}, G.Adj a b → a ≠ b := fun h => h.ne
  have T : ∀ {x y z}, G.Adj x y → G.Adj y z → G.Adj z x → False := hG.tri
  have U : ∀ {p q w w'}, p ≠ q → G.Adj w p → G.Adj w q → G.Adj w' p → G.Adj w' q → w = w' := hG.uniq
  have ry : r ≠ y := by grind
  have rm : ¬ G.Adj m r := by grind
  have rm' : m ≠ r := by grind
  obtain ⟨C, C1, C2⟩ := hG.ex rm' rm
  have CA : C ≠ A := by grind
  have CD : C ≠ D := by grind
  have vC : ¬ G.Adj v C := fun h => by
    have : C = e := U (show v ≠ m by rintro rfl; exact T ob b4 oc.symm) h.symm C1 c5.symm e5.symm
    exact ne (this ▸ C2)
  have vC' : v ≠ C := by grind
  obtain ⟨γ, g1, g2⟩ := hG.ex vC' vC
  have gu : ¬ G.Adj γ u := fun h => by
    have : γ = x := U bc h g1 ob oc
    exact CA (U n0 C2 (this ▸ g2.symm) a0 oa.symm)
  have gu' : γ ≠ u := by grind
  obtain ⟨β, b1', b2'⟩ := hG.ex gu' gu
  have br : ¬ G.Adj β r := fun h => by
    have h1 : β = D := U (show u ≠ r by grind) b2' h b1.symm e1.symm
    have h2 : γ = δ := U (show v ≠ D by grind) g1 (h1 ▸ b1'.symm) c2.symm e2.symm
    have h3 : C = y := U (show δ ≠ m by grind) (h2 ▸ g2.symm) C1 e3.symm e4
    exact T a0 (h3 ▸ C2.symm) a3.symm
  have br' : β ≠ r := by grind
  obtain ⟨B, B1, B2⟩ := hG.ex br' br
  have vB : ¬ G.Adj v B := fun h => by
    have : B = γ := U (show β ≠ v by grind) B1 h.symm b1'.symm g1
    exact T C2 B2.symm (this ▸ g2)
  have vB' : v ≠ B := by grind
  obtain ⟨β', p1, p2⟩ := hG.ex vB' vB
  have bm : β ≠ m := by grind
  by_cases hb : G.Adj β' m
  · refine ⟨B, C, β, γ, β', bm, ?_, ?_⟩ <;> constructor <;> first | grind | grind (instances := 8000)
  · exfalso
    have hy : ¬ G.Adj y β' := fun h => by
      have h1 : β' = δ := U (show v ≠ y by grind) p1 h.symm c2.symm e3
      have h2 : B = D := U (show r ≠ δ by grind) B2 (h1 ▸ p2.symm) e1.symm e2
      exact T (h2 ▸ B1) b2' b1
    have d0_1 : y ≠ B := by first | assumption | grind
    have d0_2 : y ≠ u := by first | assumption | grind
    have d0_3 : y ≠ v := by first | assumption | grind
    have d0_4 : y ≠ C := by first | assumption | grind
    have d0_5 : y ≠ A := by first | assumption | grind
    have d0_6 : y ≠ β := by first | assumption | grind
    have d0_7 : y ≠ β' := by first | assumption | grind
    have d0_8 : y ≠ m := by first | assumption | grind
    have d0_9 : y ≠ γ := by first | assumption | grind
    have d0_10 : y ≠ x := by first | assumption | grind
    have d0_11 : y ≠ r := by first | assumption | grind
    have d1_2 : B ≠ u := by first | assumption | grind
    have d1_3 : B ≠ v := by first | assumption | grind
    have d1_4 : B ≠ C := by first | assumption | grind
    have d1_5 : B ≠ A := by first | assumption | grind
    have d1_6 : B ≠ β := by first | assumption | grind
    have d1_7 : B ≠ β' := by first | assumption | grind
    have d1_8 : B ≠ m := by first | assumption | grind
    have d1_9 : B ≠ γ := by first | assumption | grind
    have d1_10 : B ≠ x := by first | assumption | grind
    have d1_11 : B ≠ r := by first | assumption | grind
    have d2_3 : u ≠ v := by first | assumption | grind
    have d2_4 : u ≠ C := by first | assumption | grind
    have d2_5 : u ≠ A := by first | assumption | grind
    have d2_6 : u ≠ β := by first | assumption | grind
    have d2_7 : u ≠ β' := by first | assumption | grind
    have d2_8 : u ≠ m := by first | assumption | grind
    have d2_9 : u ≠ γ := by first | assumption | grind
    have d2_10 : u ≠ x := by first | assumption | grind
    have d2_11 : u ≠ r := by first | assumption | grind
    have d3_4 : v ≠ C := by first | assumption | grind
    have d3_5 : v ≠ A := by first | assumption | grind
    have d3_6 : v ≠ β := by first | assumption | grind
    have d3_7 : v ≠ β' := by first | assumption | grind
    have d3_8 : v ≠ m := by first | assumption | grind
    have d3_9 : v ≠ γ := by first | assumption | grind
    have d3_10 : v ≠ x := by first | assumption | grind
    have d3_11 : v ≠ r := by first | assumption | grind
    have d4_5 : C ≠ A := by first | assumption | grind
    have d4_6 : C ≠ β := by first | assumption | grind
    have d4_7 : C ≠ β' := by first | assumption | grind
    have d4_8 : C ≠ m := by first | assumption | grind
    have d4_9 : C ≠ γ := by first | assumption | grind
    have d4_10 : C ≠ x := by first | assumption | grind
    have d4_11 : C ≠ r := by first | assumption | grind
    have d5_6 : A ≠ β := by first | assumption | grind
    have d5_7 : A ≠ β' := by first | assumption | grind
    have d5_8 : A ≠ m := by first | assumption | grind
    have d5_9 : A ≠ γ := by first | assumption | grind
    have d5_10 : A ≠ x := by first | assumption | grind
    have d5_11 : A ≠ r := by first | assumption | grind
    have d6_7 : β ≠ β' := by first | assumption | grind
    have d6_8 : β ≠ m := by first | assumption | grind
    have d6_9 : β ≠ γ := by first | assumption | grind
    have d6_10 : β ≠ x := by first | assumption | grind
    have d6_11 : β ≠ r := by first | assumption | grind
    have d7_8 : β' ≠ m := by first | assumption | grind
    have d7_9 : β' ≠ γ := by first | assumption | grind
    have d7_10 : β' ≠ x := by first | assumption | grind
    have d7_11 : β' ≠ r := by first | assumption | grind
    have d8_9 : m ≠ γ := by first | assumption | grind
    have d8_10 : m ≠ x := by first | assumption | grind
    have d8_11 : m ≠ r := by first | assumption | grind
    have d9_10 : γ ≠ x := by first | assumption | grind
    have d9_11 : γ ≠ r := by first | assumption | grind
    have d10_11 : x ≠ r := by first | assumption | grind
    have nd : [y, B, u, v, C, A, β, β', m, γ, x, r].Nodup := by
      simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, not_or, or_false, List.nodup_nil,
        and_true, not_false_eq_true]
      refine ⟨⟨d0_1, d0_2, d0_3, d0_4, d0_5, d0_6, d0_7, d0_8, d0_9, d0_10, d0_11⟩, ⟨d1_2, d1_3, d1_4, d1_5, d1_6, d1_7, d1_8, d1_9, d1_10, d1_11⟩, ⟨d2_3, d2_4, d2_5, d2_6, d2_7, d2_8, d2_9, d2_10, d2_11⟩, ⟨d3_4, d3_5, d3_6, d3_7, d3_8, d3_9, d3_10, d3_11⟩, ⟨d4_5, d4_6, d4_7, d4_8, d4_9, d4_10, d4_11⟩, ⟨d5_6, d5_7, d5_8, d5_9, d5_10, d5_11⟩, ⟨d6_7, d6_8, d6_9, d6_10, d6_11⟩, ⟨d7_8, d7_9, d7_10, d7_11⟩, ⟨d8_9, d8_10, d8_11⟩, ⟨d9_10, d9_11⟩, d10_11⟩
    refine hF (hG.occurs tight_07 ![y, B, u, v, C, A, β, β', m, γ, x, r] ?_ ?_ ?_)
    · simp only [F1_07, List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true]
      refine ⟨a3.symm, e4, B1, p2.symm, B2, b2'.symm, b4, ob.symm, p1.symm, g1.symm, oc.symm, C1, g2.symm, C2,
        oa.symm, a0, b1'⟩
    · exact List.nodup_ofFn.1 (by simpa [List.ofFn_succ] using nd)
    · simp only [List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true]
      exact ⟨hy, hb⟩

theorem conf_unique {o a b c w0 w1 w2 w3 w4 w5 a' w1' w2' w3' w4' w5' : V}
    (P : Conf G o a b c w0 w1 w2 w3 w4 w5) (Q : Conf G o a' b c w0 w1' w2' w3' w4' w5') :
    a = a' ∧ w1 = w1' ∧ w2 = w2' ∧ w3 = w3' ∧ w4 = w4' ∧ w5 = w5' := by
  obtain ⟨oa, ob, oc, ab, bc, ac, a0, b1, c2, a3, b4, c5, n0, e1, e2, e3, e4, e5, ne⟩ := P
  obtain ⟨oa', -, -, ab', -, ac', a0', b1', c2', a3', b4', c5', -, e1', e2', e3', e4', e5', -⟩ := Q
  have T : ∀ {x y z}, G.Adj x y → G.Adj y z → G.Adj z x → False := hG.tri
  have U : ∀ {p q w w'}, p ≠ q → G.Adj w p → G.Adj w q → G.Adj w' p → G.Adj w' q → w = w' := hG.uniq
  have h1 := U n0 a0.symm.symm oa.symm a0' oa'.symm
  subst h1
  have h2 := U (show b ≠ w0 by rintro rfl; exact T oa a0 ob.symm) b1.symm e1.symm b1'.symm e1'.symm
  subst h2
  have h3 := U (show c ≠ w1 by rintro rfl; exact T ob b1 oc.symm) c2.symm e2.symm c2'.symm e2'.symm
  subst h3
  have h4 := U (show a ≠ w2 by rintro rfl; exact T oc c2 oa.symm) a3.symm e3.symm a3'.symm e3'.symm
  subst h4
  have h5 := U (show b ≠ w3 by rintro rfl; exact T oa a3 ob.symm) b4.symm e4.symm b4'.symm e4'.symm
  subst h5
  have h6 := U (show c ≠ w4 by rintro rfl; exact T ob b4 oc.symm) c5.symm e5.symm c5'.symm e5'.symm
  exact ⟨rfl, rfl, rfl, rfl, rfl, h6⟩

/-- Without an induced `F₁ - 07` every walk closes: each one that does not gives two others, and
those two determine it, so a finite set would be at least twice as large as itself. -/
theorem no_conf (hF : ¬ Occurs G F1_07) (o a b c w0 w1 w2 w3 w4 w5 : V) :
    ¬ Conf G o a b c w0 w1 w2 w3 w4 w5 := by
  classical
  intro P0
  let Q : (Fin 10 → V) → Prop := fun f => Conf G (f 0) (f 1) (f 2) (f 3) (f 4) (f 5) (f 6) (f 7) (f 8) (f 9)
  let N : Finset (Fin 10 → V) := Finset.univ.filter Q
  have hN : ∀ f, f ∈ N ↔ Q f := fun f => by simp [N]
  let R : (Fin 10 → V) → (Fin 10 → V) → Prop := fun P t =>
    t 1 = P 2 ∧ t 4 = P 0 ∧ t 5 = P 3 ∧ t 9 = P 4
  have h := Finset.card_mul_le_card_mul (s := N) (t := N) (m := 2) (n := 1) R ?_ ?_
  · have : 0 < N.card := Finset.card_pos.2 ⟨![o, a, b, c, w0, w1, w2, w3, w4, w5], (hN _).2 P0⟩
    omega
  · intro P hP
    obtain ⟨B, C, β, γ, β', hne, h1, h2⟩ := hG.two_confs hF ((hN P).1 hP)
    have : ({![β, P 2, γ, B, P 0, P 3, β', P 8, C, P 4], ![P 8, P 2, β', C, P 0, P 3, γ, β, B, P 4]} :
        Finset (Fin 10 → V)) ⊆ N.bipartiteAbove R P := by
      intro t ht
      rw [Finset.mem_insert, Finset.mem_singleton] at ht
      rw [Finset.mem_bipartiteAbove]
      rcases ht with rfl | rfl
      · exact ⟨(hN _).2 h1, rfl, rfl, rfl, rfl⟩
      · exact ⟨(hN _).2 h2, rfl, rfl, rfl, rfl⟩
    refine le_trans ?_ (Finset.card_le_card this)
    rw [Finset.card_pair fun e => hne (congrFun e 0)]
  · intro t ht
    rw [Finset.card_le_one]
    intro P hP P' hP'
    rw [Finset.mem_bipartiteBelow, hN] at hP hP'
    obtain ⟨p, r1, r2, r3, r4⟩ := hP
    obtain ⟨p', s1, s2, s3, s4⟩ := hP'
    have e0 : P 0 = P' 0 := r2.symm.trans s2
    have e2 : P 2 = P' 2 := r1.symm.trans s1
    have e3 : P 3 = P' 3 := r3.symm.trans s3
    have e4 : P 4 = P' 4 := r4.symm.trans s4
    simp only [Q] at p p'
    rw [← e0, ← e2, ← e3, ← e4] at p'
    obtain ⟨e1, e5, e6, e7, e8, e9⟩ := hG.conf_unique p p'
    funext i; fin_cases i <;> assumption

/-- **`F₁` minus the edge `0-7` occurs** in every Moore graph with a return map that is not an involution. -/
theorem occurs_07 (hI : ¬ Involutional G) : Occurs G F1_07 := by
  by_contra hF
  apply hI
  intro r a b c u v z u' v' z' ra rb rc ab ac bc au bv cz au' bv' cz' ur uv vz zu' u'v' v'z'
  by_contra hne
  exact hG.no_conf hF r a b c u v z u' v' z' ⟨ra, rb, rc, ab, bc, ac, au, bv, cz, au', bv', cz', ur, uv, vz, zu',
    u'v', v'z', hne⟩

/-- Moving one edge: take an induced copy of `E`, remove the vertex `v` (joined to `q` and `s`), and
add the common neighbour of `p` and `q` instead. -/
theorem transfer {E E' : List (Fin 12 × Fin 12)} {v p q s : Fin 12}
    (h1 : p ≠ q ∧ ¬ (gr E).Adj p q) (h2 : ∀ i, ¬ ((gr E).Adj i p ∧ (gr E).Adj i q))
    (h3 : (gr E).Adj v q ∧ (gr E).Adj v s ∧ ¬ (gr E).Adj v p ∧ q ≠ s ∧ v ≠ p)
    (h4 : ∀ e ∈ E', (e.1 = v ∧ (e.2 = p ∨ e.2 = q)) ∨ (e.1 ≠ v ∧ e.2 = v ∧ (e.1 = p ∨ e.1 = q)) ∨
      (e.1 ≠ v ∧ e.2 ≠ v ∧ (gr E).Adj e.1 e.2)) (ht : Tight E' [(v, s)]) (hE : Occurs G E) : Occurs G E' := by
  obtain ⟨f⟩ := hE
  have hf : ∀ x y, G.Adj (f x) (f y) ↔ (gr E).Adj x y := fun x y => f.map_adj_iff
  obtain ⟨z, z1, z2⟩ := hG.ex (f.injective.ne h1.1) (fun h => h1.2 ((hf _ _).1 h))
  have hz : ∀ i, z ≠ f i := by
    rintro i rfl; exact h2 i ⟨(hf _ _).1 z1, (hf _ _).1 z2⟩
  have hqv : q ≠ v := h3.1.ne.symm
  have hsv : s ≠ v := h3.2.1.ne.symm
  have hpv : p ≠ v := h3.2.2.2.2.symm
  refine hG.occurs ht (fun i => if i = v then z else f i) ?_ ?_ ?_
  · rintro ⟨x, y⟩ he
    rcases h4 _ he with ⟨a, b⟩ | ⟨a, b, c⟩ | ⟨a, b, c⟩
    · simp only at a b; subst a
      rcases b with rfl | rfl
      · simpa [hpv] using z1
      · simpa [hqv] using z2
    · simp only at a b c; subst b
      rcases c with rfl | rfl
      · simpa [a] using z1.symm
      · simpa [a] using z2.symm
    · simp only at a b c
      simpa [a, b] using (hf _ _).2 c
  · intro i j hij
    by_cases hi : i = v <;> by_cases hj : j = v
    · rw [hi, hj]
    · simp only [hi, hj, if_true, if_false] at hij; exact absurd hij (hz j)
    · simp only [hi, hj, if_true, if_false] at hij; exact absurd hij.symm (hz i)
    · simp only [hi, hj, if_false] at hij; exact f.injective hij
  · intro e he
    rw [List.mem_singleton] at he; subst he
    simp only [if_true, if_neg hsv]
    intro h
    have : z = f v := hG.uniq (f.injective.ne h3.2.2.2.1) z2 h ((hf _ _).2 h3.1) ((hf _ _).2 h3.2.1)
    exact h3.2.2.1 ((hf _ _).1 (this ▸ z1))

/-- **Proposition 4.2 of the paper, and more.** If some return map is not an involution, all three kinds of `F₁`
minus an edge are induced subgraphs. -/
theorem occurs_F1 (hI : ¬ Involutional G) : Occurs G F1_07 ∧ Occurs G F1_05 ∧ Occurs G F1_17 := by
  have h := hG.occurs_07 hI
  refine ⟨h, ?_, ?_⟩
  · exact hG.transfer (v := 0) (p := 7) (q := 8) (s := 5) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) h
  · exact hG.transfer (v := 7) (p := 0) (q := 3) (s := 1) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) h
end Moore
end PetersenParity

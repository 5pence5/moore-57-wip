import Kept.Core

/-!
# Kept branches determine a Moore graph

`G` is a Moore graph of degree `k`, `r` a vertex and `E` a set of neighbours of `r`. The branch of
`e ∈ E` is `e` and its neighbours other than `r`. We erase these branches and keep the rest.
-/

namespace Kept

open Finset
open scoped Classical

/-- A Moore graph of diameter two and degree `k`. -/
structure Moore {V : Type*} [Fintype V] (G : SimpleGraph V) (k : ℕ) : Prop where
  tri : ∀ u v w, G.Adj u v → G.Adj v w → ¬ G.Adj u w
  quad : ∀ u v p q, G.Adj u p → G.Adj p v → G.Adj u q → G.Adj q v → u = v ∨ p = q
  deg : ∀ v, #{u | G.Adj v u} = k
  diam : ∀ u v, u ≠ v → ¬ G.Adj u v → ∃ w, G.Adj u w ∧ G.Adj w v

/-- `v` is kept when the branches of `E` are erased. -/
def IsKept {V : Type*} (G : SimpleGraph V) (r : V) (E : Finset V) (v : V) : Prop :=
  v = r ∨ (v ∉ E ∧ ∀ e ∈ E, ¬ G.Adj e v)

/-- Kept leaves. -/
abbrev Leaf {V : Type*} (G : SimpleGraph V) (r : V) (E : Finset V) :=
  {v : V // IsKept G r E v ∧ v ≠ r ∧ ¬ G.Adj r v}

/-- Erased leaves. -/
abbrev Lost {V : Type*} (G : SimpleGraph V) (r : V) (E : Finset V) :=
  {v : V // ¬ IsKept G r E v ∧ v ∉ E}

/-- No common kept neighbour. -/
def JJ {V : Type*} (G : SimpleGraph V) (r : V) (E : Finset V) (p q : Leaf G r E) : Prop :=
  p ≠ q ∧ ¬ G.Adj p.1 q.1 ∧ ∀ w, IsKept G r E w → G.Adj p.1 w → ¬ G.Adj w q.1

variable {V : Type*} [Fintype V] {G : SimpleGraph V} {r : V} {E : Finset V} {k : ℕ}

section
variable (hG : Moore G k) (hE : ∀ e ∈ E, G.Adj r e)
include hG hE

theorem lost_ne (x : Lost G r E) : x.1 ≠ r := fun h => x.2.1 (.inl h)

theorem lost_par (x : Lost G r E) : ∃ e : E, G.Adj e.1 x.1 := by
  have h := x.2.1
  simp only [IsKept, not_or, not_and, not_forall, not_not] at h
  obtain ⟨e, he, h1⟩ := h.2 x.2.2
  exact ⟨⟨e, he⟩, h1⟩

/-- The branch of an erased leaf. -/
noncomputable def brr (x : Lost G r E) : E := (lost_par hG hE x).choose

theorem brr_adj (x : Lost G r E) : G.Adj (brr hG hE x).1 x.1 := (lost_par hG hE x).choose_spec

theorem par_eq {v a b : V} (hv : v ≠ r) (ha : G.Adj r a) (ha' : G.Adj a v) (hb : G.Adj r b)
    (hb' : G.Adj b v) : a = b := (hG.quad r v a b ha ha' hb hb').resolve_left hv.symm

theorem brr_eq {x : Lost G r E} {e : E} : brr hG hE x = e ↔ G.Adj e.1 x.1 :=
  ⟨fun h => h ▸ brr_adj hG hE x, fun h => Subtype.ext
    (par_eq hG hE (lost_ne hG hE x) (hE _ (brr hG hE x).2) (brr_adj hG hE x) (hE _ e.2) h)⟩

theorem lost_root (x : Lost G r E) : ¬ G.Adj r x.1 :=
  hG.tri r _ _ (hE _ (brr hG hE x).2) (brr_adj hG hE x)

/-- A neighbour of a vertex of `E`, other than the root, is an erased leaf. -/
theorem isLost {e w : V} (he : e ∈ E) (hw : w ≠ r) (h : G.Adj e w) : ¬ IsKept G r E w ∧ w ∉ E :=
  ⟨fun h1 => h1.elim hw fun h2 => h2.2 e he h, fun h1 => hG.tri r e w (hE e he) h (hE w h1)⟩

/-- A kept neighbour of an erased leaf is a kept leaf. -/
theorem isLeaf (x : Lost G r E) {w : V} (hw : IsKept G r E w) (h : G.Adj x.1 w) :
    IsKept G r E w ∧ w ≠ r ∧ ¬ G.Adj r w := by
  have hr : w ≠ r := by rintro rfl; exact lost_root hG hE x h.symm
  refine ⟨hw, hr, fun h1 => ?_⟩
  have := par_eq hG hE (lost_ne hG hE x) h1 h.symm (hE _ (brr hG hE x).2) (brr_adj hG hE x)
  exact (hw.resolve_left hr).1 (this ▸ (brr hG hE x).2)

theorem leaf_E (p : Leaf G r E) {e : V} (he : e ∈ E) : ¬ G.Adj e p.1 :=
  (p.2.1.resolve_left p.2.2.1).2 e he

theorem size_aux (x : Lost G r E) : #{p : Leaf G r E | G.Adj x.1 p.1} = k - #E := by
  have h0 : #(({a | G.Adj r a} : Finset V) \ E) = k - #E := by
    rw [card_sdiff_of_subset (fun e he => by simpa using hE e he), hG.deg]
  rw [← h0]
  have hpar : ∀ p : Leaf G r E, ∃ a, G.Adj r a ∧ G.Adj a p.1 := fun p =>
    hG.diam r p.1 (Ne.symm p.2.2.1) p.2.2.2
  choose a ha1 ha2 using hpar
  refine card_bij (fun p _ => a p) ?_ ?_ ?_
  · intro p _
    simp only [mem_sdiff, mem_filter, mem_univ, true_and]
    exact ⟨ha1 p, fun h => leaf_E hG hE p h (ha2 p)⟩
  · intro p hp q hq e
    simp only [mem_filter, mem_univ, true_and] at hp hq
    have h1 := ha2 q
    rw [← e] at h1
    rcases hG.quad x.1 (a p) p.1 q.1 hp (ha2 p).symm hq h1.symm with h | h
    · exact absurd (h ▸ ha1 p) (lost_root hG hE x)
    · exact Subtype.ext h
  · intro b hb
    simp only [mem_sdiff, mem_filter, mem_univ, true_and] at hb
    have h1 : ¬ G.Adj x.1 b := fun h => hb.2 (by
      rw [par_eq hG hE (lost_ne hG hE x) hb.1 h.symm (hE _ (brr hG hE x).2) (brr_adj hG hE x)]
      exact (brr hG hE x).2)
    obtain ⟨w, hw1, hw2⟩ := hG.diam x.1 b (fun h => lost_root hG hE x (h ▸ hb.1)) h1
    have hwr : w ≠ r := by rintro rfl; exact lost_root hG hE x hw1.symm
    have hrw : ¬ G.Adj r w := fun h => hG.tri r w b h hw2 hb.1
    have hk : IsKept G r E w := .inr ⟨fun h => hrw (hE w h), fun e he h =>
      hb.2 (par_eq hG hE hwr hb.1 hw2.symm (hE e he) h ▸ he)⟩
    refine ⟨⟨w, hk, hwr, hrw⟩, by simpa using hw1, ?_⟩
    exact par_eq hG hE hwr (ha1 _) (ha2 _) hb.1 hw2.symm

/-- The erased part of a Moore graph, as a system on the kept leaves. -/
noncomputable def sys {t : ℕ} (ht : k - #E = t) :
    Sys (Leaf G r E) (Lost G r E) E (JJ G r E) (fun p q => G.Adj p.1 q.1) t where
  I x p := G.Adj x.1 p.1
  M x y := G.Adj x.1 y.1
  br := brr hG hE
  size x := (size_aux hG hE x).trans ht
  cover p e := by
    obtain ⟨w, h1, h2⟩ := hG.diam p.1 e.1 (fun h => p.2.2.2 (h ▸ hE _ e.2))
      (fun h => leaf_E hG hE p e.2 h.symm)
    have hw : w ≠ r := by rintro rfl; exact p.2.2.2 h1.symm
    exact ⟨⟨w, isLost hG hE e.2 hw h2.symm⟩, (brr_eq hG hE).2 h2.symm, h1.symm⟩
  cover_unique p x y h h1 h2 := by
    have h3 := brr_adj hG hE y
    rw [← h] at h3
    rcases hG.quad (brr hG hE x).1 p.1 x.1 y.1 (brr_adj hG hE x) h1 h3 h2 with h4 | h4
    · exact absurd (h4 ▸ hE _ (brr hG hE x).2) p.2.2.2
    · exact Subtype.ext h4
  joined p q := by
    constructor
    · rintro ⟨h1, h2, h3⟩
      obtain ⟨w, h4, h5⟩ := hG.diam p.1 q.1 (fun h => h1 (Subtype.ext h)) h2
      exact ⟨h1, ⟨w, fun h => h3 w h h4 h5, fun h => leaf_E hG hE p h h4.symm⟩, h4.symm, h5⟩
    · rintro ⟨h1, x, h2, h3⟩
      refine ⟨h1, hG.tri _ _ _ h2.symm h3, fun w hw h4 h5 => ?_⟩
      rcases hG.quad p.1 q.1 w x.1 h4 h5 h2.symm h3 with h6 | h6
      · exact h1 (Subtype.ext h6)
      · exact x.2.1 (h6 ▸ hw)
  lin x y p q h h1 h2 h3 h4 := Subtype.ext ((hG.quad p.1 q.1 x.1 y.1 h1.symm h2 h3.symm h4).resolve_left
    fun h5 => h (Subtype.ext h5))
  symm _ _ h := h.symm
  ne_br x y h h1 := hG.tri _ _ _ (brr_adj hG hE x) h (h1 ▸ brr_adj hG hE y)
  mate x e h := by
    have h1 : ¬ G.Adj x.1 e.1 := fun h1 => h ((brr_eq hG hE).2 h1.symm)
    obtain ⟨w, h2, h3⟩ := hG.diam x.1 e.1 (fun h2 => x.2.2 (h2 ▸ e.2)) h1
    have hw : w ≠ r := by rintro rfl; exact lost_root hG hE x h2.symm
    exact ⟨⟨w, isLost hG hE e.2 hw h3.symm⟩, (brr_eq hG hE).2 h3.symm, h2⟩
  mate_unique x y z h1 h2 h := by
    have h3 := brr_adj hG hE z
    rw [← h] at h3
    rcases hG.quad x.1 (brr hG hE y).1 y.1 z.1 h1 (brr_adj hG hE y).symm h2 h3.symm with h4 | h4
    · exact absurd (h4 ▸ (brr hG hE y).2) x.2.2
    · exact Subtype.ext h4
  disj x y p h h1 h2 := hG.tri _ _ _ h h2 h1
  diam x y h h1 := by
    obtain ⟨w, h2, h3⟩ := hG.diam x.1 y.1 (fun h2 => h (by rw [Subtype.ext h2])) h1
    have hwE : w ∉ E := fun h4 => h (((brr_eq hG hE (e := ⟨w, h4⟩)).2 h2.symm).trans
      ((brr_eq hG hE (e := ⟨w, h4⟩)).2 h3).symm)
    by_cases hw : IsKept G r E w
    · exact .inl ⟨⟨w, isLeaf hG hE x hw h2⟩, h2, h3.symm⟩
    · exact .inr ⟨⟨w, hw, hwE⟩, h2, h3.symm⟩
  reach x p h := by
    constructor
    · rintro ⟨q, h1, h2⟩ ⟨y, h3, h4⟩
      rcases hG.quad x.1 p.1 q.1 y.1 h1 h2 h3 h4 with h5 | h5
      · exact x.2.1 (h5 ▸ p.2.1)
      · exact y.2.1 (h5 ▸ q.2.1)
    · intro h1
      obtain ⟨w, h2, h3⟩ := hG.diam x.1 p.1 (fun h5 => x.2.1 (h5 ▸ p.2.1)) h
      by_cases hw : IsKept G r E w
      · exact ⟨⟨w, isLeaf hG hE x hw h2⟩, h2, h3⟩
      · exact absurd ⟨⟨w, hw, fun h4 => leaf_E hG hE p h4 h3⟩, h2, h3⟩ h1

theorem sys_tight {t : ℕ} (ht : k - #E = t) : (sys hG hE ht).Tight where
  tri x y z h1 h2 := hG.tri y.1 x.1 z.1 h1.symm h2
  sqr x y z w h h1 h2 h3 h4 := Subtype.ext ((hG.quad x.1 y.1 z.1 w.1 h1 h2.symm h3 h4.symm).resolve_left
    fun h5 => h (Subtype.ext h5))
  mix x y p z h h1 h2 h3 h4 := (hG.quad x.1 y.1 p.1 z.1 h1 h2.symm h3 h4.symm).elim
    (fun h5 => h (Subtype.ext h5)) fun h5 => z.2.1 (h5 ▸ p.2.1)

/-- The number of kept leaves. -/
theorem card_leaf : Fintype.card (Leaf G r E) = (k - #E) * (k - 1) := by
  have h0 : #(({a | G.Adj r a} : Finset V) \ E) = k - #E := by
    rw [card_sdiff_of_subset (fun e he => by simpa using hE e he), hG.deg]
  have hpar : ∀ p : Leaf G r E, ∃ a, G.Adj r a ∧ G.Adj a p.1 := fun p =>
    hG.diam r p.1 (Ne.symm p.2.2.1) p.2.2.2
  choose a ha1 ha2 using hpar
  rw [← card_univ, card_eq_sum_card_fiberwise (f := a) (t := ({a | G.Adj r a} : Finset V) \ E) (fun p _ => by
    simp only [coe_sdiff, Set.mem_sdiff, mem_coe, mem_filter, mem_univ, true_and]
    exact ⟨ha1 p, fun h => leaf_E hG hE p h (ha2 p)⟩), ← h0, ← smul_eq_mul]
  refine sum_eq_card_nsmul fun c hc => ?_
  simp only [mem_sdiff, mem_filter, mem_univ, true_and] at hc
  have h1 : #(({w | G.Adj c w} : Finset V).erase r) = k - 1 := by
    rw [card_erase_of_mem (by simpa using hc.1.symm), hG.deg]
  rw [← h1]
  refine card_bij (fun p _ => p.1) ?_ (fun _ _ _ _ h => Subtype.ext h) ?_
  · intro p hp
    simp only [mem_filter, mem_univ, true_and] at hp
    simp only [mem_erase, mem_filter, mem_univ, true_and]
    exact ⟨p.2.2.1, hp ▸ ha2 p⟩
  · intro w hw
    simp only [mem_erase, mem_filter, mem_univ, true_and] at hw
    have hrw := hG.tri r c w hc.1 hw.2
    refine ⟨⟨w, .inr ⟨fun h => hrw (hE w h), fun e he h =>
      hc.2 (par_eq hG hE hw.1 hc.1 hw.2 (hE e he) h ▸ he)⟩, hw.1, hrw⟩, ?_, rfl⟩
    simp only [mem_filter, mem_univ, true_and]
    exact par_eq hG hE hw.1 (ha1 _) (ha2 _) hc.1 hw.2

theorem leaf_nonempty (h1 : #E < k) (h2 : 2 ≤ k) : Nonempty (Leaf G r E) := by
  obtain ⟨a, ha, haE⟩ : ∃ a ∈ ({a | G.Adj r a} : Finset V), a ∉ E := by
    by_contra h; push Not at h
    have := card_le_card (fun a ha => h a ha : ({a | G.Adj r a} : Finset V) ⊆ E)
    rw [hG.deg] at this; omega
  have ha : G.Adj r a := by simpa using ha
  obtain ⟨w, hw, hwr⟩ := exists_mem_ne (s := ({w | G.Adj a w} : Finset V)) (by rw [hG.deg]; omega) r
  have hw : G.Adj a w := by simpa using hw
  have hrw := hG.tri r a w ha hw
  exact ⟨⟨w, .inr ⟨fun h => hrw (hE w h), fun e he h => haE (par_eq hG hE hwr ha hw (hE e he) h ▸ he)⟩,
    hwr, hrw⟩⟩
end

/-- Move a system along a bijection of kept leaves. -/
def Sys.pull {L L' X E : Type*} [Fintype L] [Fintype L'] [Fintype X] [Fintype E]
    {J N : L → L → Prop} {J' N' : L' → L' → Prop} {t : ℕ} (S : Sys L' X E J' N' t) (e : L ≃ L')
    (hJ : ∀ p q, J' (e p) (e q) ↔ J p q) (hN : ∀ p q, N' (e p) (e q) ↔ N p q) : Sys L X E J N t where
  I x p := S.I x (e p)
  M := S.M
  br := S.br
  size x := (card_bij (fun p _ => e p) (by simp) (fun _ _ _ _ h => e.injective h)
      fun q hq => ⟨e.symm q, by simpa using hq, by simp⟩).trans (S.size x)
  cover p := S.cover (e p)
  cover_unique p := S.cover_unique (e p)
  joined p q := by rw [← hJ, S.joined, e.injective.ne_iff]
  lin x y p q h := S.lin x y _ _ (e.injective.ne h)
  symm := S.symm
  ne_br := S.ne_br
  mate := S.mate
  mate_unique := S.mate_unique
  disj x y p := S.disj x y (e p)
  diam x y h1 h2 := (S.diam x y h1 h2).imp_left fun ⟨p, h⟩ => ⟨e.symm p, by simpa using h⟩
  reach x p h := by
    rw [← S.reach x (e p) h]
    exact ⟨fun ⟨q, h1, h2⟩ => ⟨e q, h1, (hN _ _).2 h2⟩,
      fun ⟨q, h1, h2⟩ => ⟨e.symm q, by simpa using h1, (hN _ _).1 (by simpa using h2)⟩⟩

theorem Sys.Tight.pull {L L' X E : Type*} [Fintype L] [Fintype L'] [Fintype X] [Fintype E]
    {J N : L → L → Prop} {J' N' : L' → L' → Prop} {t : ℕ} {S : Sys L' X E J' N' t} (T : S.Tight) (e : L ≃ L')
    (hJ : ∀ p q, J' (e p) (e q) ↔ J p q) (hN : ∀ p q, N' (e p) (e q) ↔ N p q) : (S.pull e hJ hN).Tight where
  tri := T.tri
  sqr := T.sqr
  mix x y p z := T.mix x y (e p) z

variable {V' : Type*} [Fintype V'] {G' : SimpleGraph V'} {r' : V'} {E' : Finset V'}

/-- The bijection of kept leaves. -/
def leafEquiv (φ : G.induce {v | IsKept G r E v} ≃g G'.induce {v | IsKept G' r' E' v})
    (hr : (φ ⟨r, .inl rfl⟩).1 = r') : Leaf G r E ≃ Leaf G' r' E' where
  toFun p := ⟨(φ ⟨p.1, p.2.1⟩).1, (φ ⟨p.1, p.2.1⟩).2,
    fun h => p.2.2.1 (congrArg Subtype.val (φ.injective (Subtype.ext (h.trans hr.symm)))),
    fun h => p.2.2.2 (by
      have h1 : G'.Adj (φ ⟨r, .inl rfl⟩).1 (φ ⟨p.1, p.2.1⟩).1 := by rw [hr]; exact h
      exact φ.map_rel_iff.1 h1)⟩
  invFun p := ⟨(φ.symm ⟨p.1, p.2.1⟩).1, (φ.symm ⟨p.1, p.2.1⟩).2,
    fun h => p.2.2.1 (by
      have h1 : φ.symm ⟨p.1, p.2.1⟩ = ⟨r, .inl rfl⟩ := Subtype.ext h
      have h2 := congrArg φ h1
      rw [RelIso.apply_symm_apply] at h2
      exact (congrArg Subtype.val h2).trans hr),
    fun h => p.2.2.2 (by
      have h1 : (G.induce {v | IsKept G r E v}).Adj ⟨r, .inl rfl⟩ (φ.symm ⟨p.1, p.2.1⟩) := h
      have h2 := φ.map_rel_iff.2 h1
      rw [RelIso.apply_symm_apply] at h2
      have h3 : G'.Adj (φ ⟨r, .inl rfl⟩).1 p.1 := h2
      rwa [hr] at h3)⟩
  left_inv p := by ext; simp
  right_inv p := by ext; simp

/-- From systems to graphs: if the erased part is determined as a system, then every isomorphism between
the kept parts which maps root to root extends. -/
theorem extends_of (hG : Moore G k) (hG' : Moore G' k) (hE : ∀ e ∈ E, G.Adj r e)
    (hE' : ∀ e ∈ E', G'.Adj r' e) (hc : #E = #E') (hk : 2 ≤ k) (h1 : #E < k)
    (U : ∀ (S : Sys (Leaf G r E) (Lost G r E) E (JJ G r E) (fun p q => G.Adj p.1 q.1) (k - #E))
      (S' : Sys (Leaf G r E) (Lost G' r' E') E' (JJ G r E) (fun p q => G.Adj p.1 q.1) (k - #E)),
      S.Tight → S'.Tight → ∃ (ψ : Lost G r E ≃ Lost G' r' E') (ε : E ≃ E'), (∀ x p, S'.I (ψ x) p ↔ S.I x p) ∧
      (∀ x y, S'.M (ψ x) (ψ y) ↔ S.M x y) ∧ ∀ x, S'.br (ψ x) = ε (S.br x))
    (φ : G.induce {v | IsKept G r E v} ≃g G'.induce {v | IsKept G' r' E' v})
    (hr : (φ ⟨r, .inl rfl⟩).1 = r') :
    ∃ ψ : G ≃g G', ∀ v : {v | IsKept G r E v}, ψ v.1 = (φ v).1 := by
  have hN : ∀ p q : Leaf G r E, G'.Adj (leafEquiv φ hr p).1 (leafEquiv φ hr q).1 ↔ G.Adj p.1 q.1 :=
    fun p q => φ.map_rel_iff
  have hJ : ∀ p q : Leaf G r E, JJ G' r' E' (leafEquiv φ hr p) (leafEquiv φ hr q) ↔ JJ G r E p q := by
    intro p q
    unfold JJ
    rw [(leafEquiv φ hr).injective.ne_iff, hN]
    refine and_congr_right fun _ => and_congr_right fun _ => ⟨fun h w hw h3 h4 => ?_,
      fun h w hw h3 h4 => ?_⟩
    · exact h _ (φ ⟨w, hw⟩).2 (φ.map_rel_iff.2 h3) (φ.map_rel_iff.2 h4)
    · obtain ⟨⟨u, hu⟩, huw⟩ := φ.surjective ⟨w, hw⟩
      have e : w = (φ ⟨u, hu⟩).1 := (congrArg Subtype.val huw).symm
      subst e
      exact h u hu (φ.map_rel_iff.1 h3) (φ.map_rel_iff.1 h4)
  obtain ⟨ψ, ε, hI, hM, hb⟩ := U (sys hG hE (t := k - #E) rfl)
    ((sys hG' hE' (t := k - #E) (by rw [hc])).pull (leafEquiv φ hr) hJ hN) (sys_tight hG hE rfl)
    ((sys_tight hG' hE' _).pull (leafEquiv φ hr) hJ hN)
  have hI : ∀ (x : Lost G r E) (p : Leaf G r E), G'.Adj (ψ x).1 (leafEquiv φ hr p).1 ↔ G.Adj x.1 p.1 := hI
  have hM : ∀ x y : Lost G r E, G'.Adj (ψ x).1 (ψ y).1 ↔ G.Adj x.1 y.1 := hM
  have hb : ∀ x : Lost G r E, brr hG' hE' (ψ x) = ε (brr hG hE x) := hb
  let F : V → V' := fun v => if h : IsKept G r E v then (φ ⟨v, h⟩).1 else
    if h2 : v ∈ E then (ε ⟨v, h2⟩).1 else (ψ ⟨v, h, h2⟩).1
  have EK : ∀ {e : V}, e ∈ E → ¬ IsKept G r E e := fun he h =>
    h.elim (fun h => G.loopless.irrefl r (by simpa [h] using hE _ he)) fun h => h.1 he
  have EK' : ∀ {e : V'}, e ∈ E' → ¬ IsKept G' r' E' e := fun he h =>
    h.elim (fun h => G'.loopless.irrefl r' (by simpa [h] using hE' _ he)) fun h => h.1 he
  have F1 : ∀ v (h : IsKept G r E v), F v = (φ ⟨v, h⟩).1 := fun v h => by simp [F, h]
  have F2 : ∀ v (h : v ∈ E), F v = (ε ⟨v, h⟩).1 := fun v h => by simp [F, h, EK h]
  have F3 : ∀ v (h : ¬ IsKept G r E v ∧ v ∉ E), F v = (ψ ⟨v, h⟩).1 := fun v h => by simp [F, h.1, h.2]
  have tri : ∀ v, IsKept G r E v ∨ v ∈ E ∨ (¬ IsKept G r E v ∧ v ∉ E) := fun v => by tauto
  have inj : Function.Injective F := by
    intro u v h
    rcases tri u with hu | hu | hu <;> rcases tri v with hv | hv | hv
    · rw [F1 u hu, F1 v hv] at h
      exact congrArg Subtype.val (φ.injective (Subtype.ext h))
    · rw [F1 u hu, F2 v hv] at h
      exact absurd (h ▸ (φ ⟨u, hu⟩).2) (EK' (ε ⟨v, hv⟩).2)
    · rw [F1 u hu, F3 v hv] at h
      exact absurd (h ▸ (φ ⟨u, hu⟩).2) (ψ ⟨v, hv⟩).2.1
    · rw [F2 u hu, F1 v hv] at h
      exact absurd (h ▸ (φ ⟨v, hv⟩).2) (EK' (ε ⟨u, hu⟩).2)
    · rw [F2 u hu, F2 v hv] at h
      exact congrArg Subtype.val (ε.injective (Subtype.ext h))
    · rw [F2 u hu, F3 v hv] at h
      exact absurd (h ▸ (ε ⟨u, hu⟩).2) (ψ ⟨v, hv⟩).2.2
    · rw [F3 u hu, F1 v hv] at h
      exact absurd (h ▸ (φ ⟨v, hv⟩).2) (ψ ⟨u, hu⟩).2.1
    · rw [F3 u hu, F2 v hv] at h
      exact absurd (h ▸ (ε ⟨v, hv⟩).2) (ψ ⟨u, hu⟩).2.2
    · rw [F3 u hu, F3 v hv] at h
      exact congrArg Subtype.val (ψ.injective (Subtype.ext h))
  have surj : Function.Surjective F := by
    intro w
    by_cases h : IsKept G' r' E' w
    · obtain ⟨⟨v, hv⟩, e⟩ := φ.surjective ⟨w, h⟩
      exact ⟨v, by rw [F1 v hv]; exact congrArg Subtype.val e⟩
    by_cases h2 : w ∈ E'
    · obtain ⟨⟨v, hv⟩, e⟩ := ε.surjective ⟨w, h2⟩
      exact ⟨v, by rw [F2 v hv]; exact congrArg Subtype.val e⟩
    · obtain ⟨⟨v, hv⟩, e⟩ := ψ.surjective ⟨w, h, h2⟩
      exact ⟨v, by rw [F3 v hv]; exact congrArg Subtype.val e⟩
  have Fr : F r = r' := by rw [F1 r (.inl rfl), hr]
  have kx : ∀ u v, IsKept G r E u → (¬ IsKept G r E v ∧ v ∉ E) → G.Adj u v → G'.Adj (F u) (F v) := by
    intro u v hu hv h
    rw [F1 u hu, F3 v hv]
    exact ((hI ⟨v, hv⟩ ⟨u, isLeaf hG hE ⟨v, hv⟩ hu h.symm⟩).2 h.symm).symm
  have ke : ∀ u v, IsKept G r E u → v ∈ E → G.Adj u v → G'.Adj (F u) (F v) := by
    intro u v hu hv h
    have : u = r := hu.resolve_right fun h1 => h1.2 v hv h.symm
    subst this
    rw [Fr, F2 v hv]; exact hE' _ (ε ⟨v, hv⟩).2
  have ex : ∀ u v, u ∈ E → (¬ IsKept G r E v ∧ v ∉ E) → G.Adj u v → G'.Adj (F u) (F v) := by
    intro u v hu hv h
    rw [F2 u hu, F3 v hv]
    exact (brr_eq hG' hE').1 ((hb ⟨v, hv⟩).trans
      (congrArg ε ((brr_eq hG hE (x := ⟨v, hv⟩) (e := ⟨u, hu⟩)).2 h)))
  have hom : ∀ u v, G.Adj u v → G'.Adj (F u) (F v) := by
    intro u v h
    rcases tri u with hu | hu | hu <;> rcases tri v with hv | hv | hv
    · rw [F1 u hu, F1 v hv]
      have h1 : (G.induce {v | IsKept G r E v}).Adj ⟨u, hu⟩ ⟨v, hv⟩ := h
      exact φ.map_rel_iff.2 h1
    · exact ke u v hu hv h
    · exact kx u v hu hv h
    · exact (ke v u hv hu h.symm).symm
    · exact absurd (hE v hv) (hG.tri r u v (hE u hu) h)
    · exact ex u v hu hv h
    · exact (kx v u hv hu h.symm).symm
    · exact (ex v u hv hu h.symm).symm
    · rw [F3 u hu, F3 v hv]; exact (hM ⟨u, hu⟩ ⟨v, hv⟩).2 h
  have back : ∀ u v, G'.Adj (F u) (F v) → G.Adj u v := by
    intro u v h
    have e : ({w | G.Adj u w} : Finset V).image F = ({w | G'.Adj (F u) w} : Finset V') := by
      refine eq_of_subset_of_card_le (fun w hw => ?_) ?_
      · obtain ⟨a, ha, rfl⟩ := mem_image.1 hw
        simpa using hom u a (by simpa using ha)
      · rw [card_image_of_injective _ inj, hG.deg, hG'.deg]
    have h3 : F v ∈ ({w | G.Adj u w} : Finset V).image F := by rw [e]; simpa using h
    obtain ⟨a, ha, h4⟩ := mem_image.1 h3
    rw [← inj h4]; simpa using ha
  exact ⟨⟨Equiv.ofBijective F ⟨inj, surj⟩, fun {u v} => ⟨back u v, hom u v⟩⟩, fun v => F1 v.1 v.2⟩

/-- **Main theorem.** Let `G` and `G'` be Moore graphs of degree `k`. Erase `m` whole branches at a
vertex of each, where `m + (m-1)² ≤ k` and `2m < k`. Every isomorphism between the kept parts which
maps root to root extends to an isomorphism of the whole graphs. -/
theorem extends_iso (hG : Moore G k) (hG' : Moore G' k) (hE : ∀ e ∈ E, G.Adj r e)
    (hE' : ∀ e ∈ E', G'.Adj r' e) (hc : #E = #E') (hk : 2 ≤ k) (h1 : #E + (#E - 1) ^ 2 ≤ k)
    (h2 : 2 * #E < k) (φ : G.induce {v | IsKept G r E v} ≃g G'.induce {v | IsKept G' r' E' v})
    (hr : (φ ⟨r, .inl rfl⟩).1 = r') :
    ∃ ψ : G ≃g G', ∀ v : {v | IsKept G r E v}, ψ v.1 = (φ v).1 :=
  have hN' : Nonempty (Leaf G r E) := leaf_nonempty hG hE (by omega) hk
  extends_of hG hG' hE hE' hc hk (by omega) (fun S S' _ _ => S.unique S' (by simpa using hc)
    (by simp only [Fintype.card_coe]; omega) (by simp only [Fintype.card_coe]; omega)) φ hr

/-- **Symmetries extend.** -/
theorem extends_aut (hG : Moore G k) (hE : ∀ e ∈ E, G.Adj r e) (hk : 2 ≤ k)
    (h1 : #E + (#E - 1) ^ 2 ≤ k) (h2 : 2 * #E < k)
    (φ : G.induce {v | IsKept G r E v} ≃g G.induce {v | IsKept G r E v})
    (hr : (φ ⟨r, .inl rfl⟩).1 = r) : ∃ ψ : G ≃g G, ∀ v : {v | IsKept G r E v}, ψ v.1 = (φ v).1 :=
  extends_iso hG hG hE hE rfl hk h1 h2 φ hr

/-- **Degree 57.** The graph on any 49 or more branches at a vertex determines the whole graph. -/
theorem extends_57 (hG : Moore G 57) (hG' : Moore G' 57) (hE : ∀ e ∈ E, G.Adj r e)
    (hE' : ∀ e ∈ E', G'.Adj r' e) (hc : #E = #E') (h : #E ≤ 8)
    (φ : G.induce {v | IsKept G r E v} ≃g G'.induce {v | IsKept G' r' E' v})
    (hr : (φ ⟨r, .inl rfl⟩).1 = r') :
    ∃ ψ : G ≃g G', ∀ v : {v | IsKept G r E v}, ψ v.1 = (φ v).1 :=
  extends_iso hG hG' hE hE' hc (by omega)
    (by have : (#E - 1) ^ 2 ≤ 7 ^ 2 := Nat.pow_le_pow_left (by omega) 2
        omega) (by omega) φ hr

end Kept

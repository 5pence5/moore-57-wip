/-
From arrays to graphs, windows with fewer branches, and the base windows of size `q ^ 8`.
The definitions `OnePath`, `IsPartial` and `HasBranches` are those of the Lean proofs of papers 12 and 21.
-/
import Every.Win

open Finset
set_option linter.unusedSectionVars false

namespace Every

/-- Exactly one path of length one or two between two different vertices. -/
def OnePath {V : Type} (G : SimpleGraph V) (u v : V) : Prop :=
  (G.Adj u v ∧ ∀ w, ¬(G.Adj u w ∧ G.Adj w v)) ∨ (¬G.Adj u v ∧ ∃! w, G.Adj u w ∧ G.Adj w v)

/-- The leaves are `B × S` (branch, leaf), and `ch` says which branches are chosen. Two branches, one
of them chosen, are joined by a perfect matching, chosen branches have no edges inside, and two
leaves in different chosen branches have exactly one path of length one or two. Nothing is asked of
edges that touch no chosen branch. -/
structure IsPartial {B S : Type} (ch : B → Prop) (G : SimpleGraph (B × S)) : Prop where
  inside : ∀ i, ch i → ∀ x y, ¬G.Adj (i, x) (i, y)
  matching : ∀ i j, i ≠ j → ch i ∨ ch j → ∀ x, ∃! y, G.Adj (i, x) (j, y)
  path : ∀ i j, i ≠ j → ch i → ch j → ∀ x y, OnePath G (i, x) (j, y)

/-- A partial graph of degree `k` with `t` chosen branches. -/
def HasBranches (t k : ℕ) : Prop :=
  ∃ G : SimpleGraph (Fin k × Fin (k - 1)), IsPartial (fun i : Fin k => (i : ℕ) < t) G

theorem HasBranches.mono {t u k : ℕ} (h : t ≤ u) (H : HasBranches u k) : HasBranches t k := by
  obtain ⟨G, a, b, c⟩ := H
  exact ⟨G, fun i hi => a i (by omega), fun i j hij h' => b i j hij (by omega),
    fun i j hij hi hj => c i j hij (by omega) (by omega)⟩

theorem IsPartial.transport {B S B' S' : Type} {ch : B → Prop} {G : SimpleGraph (B × S)}
    (h : IsPartial ch G) (e : B' ≃ B) (f : S' ≃ S) :
    IsPartial (fun i => ch (e i)) (G.comap (Equiv.prodCongr e f)) where
  inside := fun i hi x y => h.inside _ hi _ _
  matching := fun i j hij hc x => by
    obtain ⟨y, h1, h2⟩ := h.matching (e i) (e j) (fun t => hij (e.injective t)) hc (f x)
    refine ⟨f.symm y, by simpa using h1, fun z hz => ?_⟩
    rw [← h2 (f z) hz, Equiv.symm_apply_apply]
  path := fun i j hij hi hj x y => by
    rcases h.path (e i) (e j) (fun t => hij (e.injective t)) hi hj (f x) (f y) with
      ⟨h1, h2⟩ | ⟨h1, w, h2, h3⟩
    · exact .inl ⟨h1, fun w => h2 _⟩
    · refine .inr ⟨h1, (Equiv.prodCongr e f).symm w, ?_, fun z hz => ?_⟩
      · simp only [SimpleGraph.comap_adj]
        rw [Equiv.apply_symm_apply]; exact h2
      · rw [← h3 _ hz, Equiv.symm_apply_apply]

theorem OnePath.symm {V : Type} {G : SimpleGraph V} {u v : V} (h : OnePath G u v) : OnePath G v u := by
  rcases h with ⟨h1, h2⟩ | ⟨h1, w, h2, h3⟩
  · exact .inl ⟨h1.symm, fun w hw => h2 w ⟨hw.2.symm, hw.1.symm⟩⟩
  · exact .inr ⟨fun h => h1 h.symm, w, ⟨h2.2.symm, h2.1.symm⟩, fun z hz => h3 z ⟨hz.2.symm, hz.1.symm⟩⟩

open Classical in
theorem existsUnique_of_sum {A : Type} [Fintype A] {P : A → Prop} (h : ∑ a, (if P a then (1 : ℤ) else 0) = 1) :
    ∃! a, P a := by
  rw [Finset.sum_boole] at h
  have h : (univ.filter P).card = 1 := by exact_mod_cast h
  obtain ⟨a, ha⟩ := Finset.card_eq_one.1 h
  have m : ∀ b, P b ↔ b = a := fun b => by
    have := Finset.ext_iff.1 ha b
    simpa using this
  exact ⟨a, (m a).2 rfl, fun b hb => (m b).1 hb⟩

section Build

variable {I V C : Type} [LinearOrder I]

/-- Inside edges come from `M i j x y`, outside ones from the rows `Y`. -/
def adj (M : I → I → V → V → Prop) (Y : I → V → C → V) : (I ⊕ C) × V → (I ⊕ C) × V → Prop
  | (.inl i, x), (.inl j, y) => i ≠ j ∧ M i j x y
  | (.inl i, x), (.inr c, w) => Y i w c = x
  | (.inr c, w), (.inl i, x) => Y i w c = x
  | (.inr _, _), (.inr _, _) => False

theorem build (M : I → I → V → V → Prop) (Y : I → V → C → V)
    (Ms : ∀ i j x y, M i j x y → M j i y x) (Mu : ∀ i j x, ∃! y, M i j x y)
    (Yb : ∀ i c, Function.Bijective fun w => Y i w c)
    (H : ∀ i j, i < j → ∀ x y, ∃! a : (V × C) ⊕ {m : I // m ≠ i},
      Sum.elim (fun p => Y i p.1 p.2 = x ∧ Y j p.1 p.2 = y)
        (fun m => if m.1 = j then M i j x y else ∃ v, M i m.1 x v ∧ M m.1 j v y) a) :
    ∃ G : SimpleGraph ((I ⊕ C) × V), IsPartial (fun b => b.isLeft = true) G := by
  have as : ∀ u v, adj M Y u v → adj M Y v u := by
    rintro ⟨i | c, x⟩ ⟨j | d, y⟩ h
    · exact ⟨h.1.symm, Ms _ _ _ _ h.2⟩
    · exact h
    · exact h
    · exact h
  let G : SimpleGraph ((I ⊕ C) × V) := ⟨adj M Y, ⟨as⟩, ⟨by
    rintro ⟨i | c, x⟩ h
    · exact h.1 rfl
    · exact h⟩⟩
  have lt : ∀ i j, i < j → ∀ x y, OnePath G (.inl i, x) (.inl j, y) := by
    intro i j hij x y
    obtain ⟨a, ha, hu⟩ := H i j hij x y
    -- a common neighbour gives an index
    have back : ∀ w, G.Adj (.inl i, x) w ∧ G.Adj w (.inl j, y) →
        (∃ p : V × C, w = (.inr p.2, p.1) ∧ a = .inl p) ∨
        (∃ m : {m : I // m ≠ i}, m.1 ≠ j ∧ a = .inr m ∧ ∃ v, w = (.inl m.1, v) ∧ M i m.1 x v) := by
      rintro ⟨m | c, v⟩ ⟨h1, h2⟩
      · have h1 : i ≠ m ∧ M i m x v := h1
        have h2 : m ≠ j ∧ M m j v y := h2
        refine .inr ⟨⟨m, h1.1.symm⟩, h2.1, (hu (.inr ⟨m, h1.1.symm⟩) ?_).symm, v, rfl, h1.2⟩
        simp only [Sum.elim_inr, h2.1, ite_false]
        exact ⟨v, h1.2, h2.2⟩
      · exact .inl ⟨(v, c), rfl, (hu (.inl (v, c)) ⟨h1, h2⟩).symm⟩
    have backA : G.Adj (.inl i, x) (.inl j, y) → a = .inr ⟨j, hij.ne'⟩ := by
      intro h
      refine (hu (.inr ⟨j, hij.ne'⟩) ?_).symm
      simp only [Sum.elim_inr, ite_true]
      exact h.2
    rcases a with ⟨w, c⟩ | m
    · refine .inr ⟨fun h => by simpa using backA h, (.inr c, w), ⟨ha.1, ha.2⟩, fun z hz => ?_⟩
      rcases back z hz with ⟨p, h1, h2⟩ | ⟨m, -, h2, -⟩
      · rw [h1, ← Sum.inl.inj h2]
      · simp at h2
    · simp only [Sum.elim_inr] at ha
      by_cases hm : m.1 = j
      · rw [ite_eq_left hm] at ha
        refine .inl ⟨⟨hij.ne, ha⟩, fun w hw => ?_⟩
        rcases back w hw with ⟨p, h1, h2⟩ | ⟨m', h1, h2, -⟩
        · simp at h2
        · rw [← Sum.inr.inj h2] at h1; exact h1 hm
      · rw [ite_eq_right hm] at ha
        obtain ⟨v, h1, h2⟩ := ha
        refine .inr ⟨fun h => hm (congrArg Subtype.val (Sum.inr.inj (backA h))), (.inl m.1, v),
          ⟨⟨m.2.symm, h1⟩, ⟨hm, h2⟩⟩, fun z hz => ?_⟩
        rcases back z hz with ⟨p, h3, h4⟩ | ⟨m', h3, h4, v', h5, h6⟩
        · simp at h4
        · have := Sum.inr.inj h4
          subst this
          rw [h5, (Mu i m.1 x).unique h6 h1]
  refine ⟨G, ?_, ?_, ?_⟩
  · rintro (i | c) hi x y h
    · exact h.1 rfl
    · simp at hi
  · rintro (i | c) (j | d) hij hc x
    · have hne : i ≠ j := fun h => hij (congrArg _ h)
      obtain ⟨y, h1, h2⟩ := Mu i j x
      exact ⟨y, ⟨hne, h1⟩, fun z hz => h2 z hz.2⟩
    · obtain ⟨y, hy⟩ := (Yb i d).2 x
      exact ⟨y, hy, fun z hz => (Yb i d).1 (Eq.trans hz hy.symm)⟩
    · exact ⟨Y j x c, rfl, fun z hz => Eq.symm hz⟩
    · simp at hc
  · rintro (i | c) (j | d) hij hi hj x y
    · have hne : i ≠ j := fun h => hij (congrArg _ h)
      rcases lt_or_gt_of_ne hne with h | h
      · exact lt i j h x y
      · exact (lt j i h y x).symm
    · simp at hj
    · simp at hi
    · simp at hi

end Build


/-- A window of size `n` with `t` chosen branches. -/
def HasWin (t n : ℕ) : Prop := ∃ (V C R : Type) (_ : Fintype V) (_ : Fintype C),
  Fintype.card V = n ∧ Fintype.card C + t = n + 1 ∧ Nonempty (Win (Fin t) V C R)

theorem HasWin.branches {t n : ℕ} (ht : 0 < t) (h : HasWin t n) : HasBranches t (n + 1) := by
  classical
  obtain ⟨V, C, R, _, _, hV, hC, ⟨W⟩⟩ := h
  choose ro hro uro using fun c w => W.one ⟨0, ht⟩ c w
  have roe : ∀ r, ro (W.cl r) (W.Y ⟨0, ht⟩ r) = r := fun r => (uro _ _ r ⟨rfl, rfl⟩).symm
  obtain ⟨G, hG⟩ := build (C := C) (fun i j x y => W.g i j x = y) (fun i w c => W.Y i (ro c w))
    (fun i j x y h => by rw [← h, W.gg]) (fun i j x => ⟨_, rfl, fun y h => h.symm⟩)
    (fun i c => by
      constructor
      · intro w w' e
        have h1 := (W.one i c (W.Y i (ro c w'))).unique ⟨(hro c w).1, e⟩ ⟨(hro c w').1, rfl⟩
        rw [← (hro c w).2, h1, (hro c w').2]
      · intro x
        obtain ⟨r, ⟨h1, h2⟩, -⟩ := W.one i c x
        exact ⟨W.Y ⟨0, ht⟩ r, by simp only; rw [← h1, roe]; exact h2⟩)
    (fun i j hij x y => by
      obtain ⟨a, ha, hu⟩ := W.cov i j hij x y
      have e : ∀ m : {m : Fin t // m ≠ i}, (if m.1 = j then W.g i j x = y else
          ∃ v, W.g i m.1 x = v ∧ W.g m.1 j v = y) ↔
          (if m.1 = j then W.g i j x = y else W.g m.1 j (W.g i m.1 x) = y) := by
        intro m; split <;> simp
      rcases a with r | m
      · refine ⟨.inl (W.Y ⟨0, ht⟩ r, W.cl r), ?_, ?_⟩
        · simp only [Sum.elim_inl, roe]; exact ha
        · rintro (⟨w, c⟩ | m) hb
          · have := Sum.inl.inj (hu (.inl (ro c w)) hb)
            rw [← this, (hro c w).1, (hro c w).2]
          · exact absurd (hu (.inr m) ((e m).1 hb)) (by simp)
      · refine ⟨.inr m, (e m).2 ha, ?_⟩
        rintro (⟨w, c⟩ | m') hb
        · exact absurd (hu (.inl (ro c w)) hb) (by simp)
        · rw [Sum.inr.inj (hu (.inr m') ((e m').1 hb))])
  let c : Fin (Fintype.card C) ≃ C := (Fintype.equivFin C).symm
  have hk : n + 1 = t + Fintype.card C := by omega
  let e : Fin (n + 1) ≃ Fin t ⊕ C :=
    (finCongr hk).trans (finSumFinEquiv.symm.trans (Equiv.sumCongr (Equiv.refl _) c))
  let f : Fin (n + 1 - 1) ≃ V := (finCongr (by omega)).trans (Fintype.equivFin V).symm
  refine ⟨G.comap (Equiv.prodCongr e f), ?_⟩
  have := hG.transport e f
  convert this using 2 with i
  obtain ⟨q, rfl⟩ := ((finCongr hk).trans finSumFinEquiv.symm).symm.surjective i
  rcases q with q | q
  · have h1 : e (((finCongr hk).trans finSumFinEquiv.symm).symm (.inl q)) = .inl q := by simp [e]
    rw [h1]; simp
  · have h1 : e (((finCongr hk).trans finSumFinEquiv.symm).symm (.inr q)) = .inr (c q) := by simp [e]
    rw [h1]; simp

/-- One chosen branch becomes an ordinary branch. -/
theorem HasWin.pred {t n : ℕ} (h : HasWin (t + 1) n) : HasWin t n := by
  classical
  obtain ⟨V, C, R, _, _, hV, hC, ⟨W⟩⟩ := h
  let z := Fin.last t
  have zn : ∀ i : Fin t, z ≠ i.castSucc := fun i => (Fin.castSucc_lt_last i).ne'
  refine ⟨V, Option C, R ⊕ V, inferInstance, inferInstance, hV, by simp; omega, ⟨?_⟩⟩
  refine ⟨fun i j => W.g i.castSucc j.castSucc, fun i j x => W.gg _ _ x,
    fun i => Sum.elim (W.Y i.castSucc) (W.g z i.castSucc), Sum.elim (fun r => some (W.cl r)) fun _ => none,
    ?_, ?_⟩
  · rintro i (_ | c) x
    · refine ⟨.inr (W.g i.castSucc z x), ⟨rfl, W.gg _ _ _⟩, ?_⟩
      rintro (r | v) ⟨h1, h2⟩
      · simp at h1
      · simp only [Sum.elim_inr] at h2; rw [← h2, W.gg]
    · obtain ⟨r, ⟨h1, h2⟩, h3⟩ := W.one i.castSucc c x
      refine ⟨.inl r, ⟨by simp [h1], h2⟩, ?_⟩
      rintro (r' | v) ⟨h4, h5⟩
      · rw [h3 r' ⟨by simpa using h4, h5⟩]
      · simp at h4
  · intro i j hij x y
    obtain ⟨a, ha, hu⟩ := W.cov i.castSucc j.castSucc (Fin.castSucc_lt_castSucc_iff.2 hij) x y
    -- translate the indices
    let F : (R ⊕ V) ⊕ {m : Fin t // m ≠ i} → R ⊕ {m : Fin (t + 1) // m ≠ i.castSucc}
      | .inl (.inl r) => .inl r
      | .inl (.inr _) => .inr ⟨z, zn i⟩
      | .inr m => .inr ⟨m.1.castSucc, fun h => m.2 (Fin.castSucc_injective _ h)⟩
    have FP : ∀ b, Sum.elim (fun r => Sum.elim (W.Y i.castSucc) (W.g z i.castSucc) r = x ∧
          Sum.elim (W.Y j.castSucc) (W.g z j.castSucc) r = y)
        (fun m : {m : Fin t // m ≠ i} => if m.1 = j then W.g i.castSucc j.castSucc x = y else
          W.g m.1.castSucc j.castSucc (W.g i.castSucc m.1.castSucc x) = y) b →
        Sum.elim (fun r => W.Y i.castSucc r = x ∧ W.Y j.castSucc r = y)
          (fun m : {m : Fin (t + 1) // m ≠ i.castSucc} => if m.1 = j.castSucc then
            W.g i.castSucc j.castSucc x = y else
            W.g m.1 j.castSucc (W.g i.castSucc m.1 x) = y) (F b) := by
      rintro ((r | v) | m) h
      · exact h
      · simp only [Sum.elim_inl, Sum.elim_inr] at h
        simp only [F, Sum.elim_inr, zn j, ite_false]
        rw [← h.1, W.gg]; exact h.2
      · simpa [F, Fin.castSucc_inj] using h
    have ex : ∃ b, F b = a ∧ Sum.elim (fun r => Sum.elim (W.Y i.castSucc) (W.g z i.castSucc) r = x ∧
          Sum.elim (W.Y j.castSucc) (W.g z j.castSucc) r = y)
        (fun m : {m : Fin t // m ≠ i} => if m.1 = j then W.g i.castSucc j.castSucc x = y else
          W.g m.1.castSucc j.castSucc (W.g i.castSucc m.1.castSucc x) = y) b := by
      rcases a with r | ⟨m, hm⟩
      · exact ⟨.inl (.inl r), rfl, ha⟩
      · rcases Fin.eq_castSucc_or_eq_last m with ⟨m, rfl⟩ | rfl
        · refine ⟨.inr ⟨m, fun h => hm (congrArg _ h)⟩, rfl, ?_⟩
          simpa [Fin.castSucc_inj] using ha
        · refine ⟨.inl (.inr (W.g i.castSucc z x)), rfl, W.gg _ _ _, ?_⟩
          simpa [zn j, z] using ha
    obtain ⟨b, hb, hP⟩ := ex
    refine ⟨b, hP, fun b' hb' => ?_⟩
    have e : F b' = F b := (hu _ (FP b' hb')).trans hb.symm
    rcases b with (r | v) | m <;> rcases b' with (r' | v') | m' <;> simp only [F] at e
    · rw [Sum.inl.inj e]
    · simp at e
    · simp at e
    · simp at e
    · simp only [Sum.elim_inl, Sum.elim_inr] at hP hb'
      have h1 : v = W.g i.castSucc z x := by rw [← hP.1, W.gg]
      have h2 : v' = W.g i.castSucc z x := by rw [← hb'.1, W.gg]
      rw [h1, h2]
    · simp at e; exact absurd e.symm (zn _)
    · simp at e
    · simp at e; exact absurd e (zn _)
    · simp at e; rw [Subtype.ext e]

theorem HasWin.mono {t t' n : ℕ} (h : t ≤ t') (H : HasWin t' n) : HasWin t n := by
  induction t', h using Nat.le_induction with
  | base => exact H
  | succ m _ ih => exact ih H.pred

theorem sum_compl {V : Type} [Fintype V] (P : V → Prop) [DecidablePred P] [Fintype {v // ¬P v}]
    (F : V → ℤ) : ∑ b, (if P b then 0 else F b) = ∑ c : {v // ¬P v}, F c := by
  rw [← Finset.sum_subtype (univ.filter fun v => ¬P v) (by simp) F, Finset.sum_filter]
  exact Finset.sum_congr rfl fun b _ => by by_cases h : P b <;> simp [h]

theorem card_pairs (u : ℕ) :
    2 * Fintype.card {q : Fin (u + 1) × Fin (u + 1) // q.1 < q.2} = (u + 1) * u := by
  have h : Fintype.card (Bool × {q : Fin (u + 1) × Fin (u + 1) // q.1 < q.2}) =
      Fintype.card {q : Fin (u + 1) × Fin (u + 1) // q.1 ≠ q.2} := by
    refine Fintype.card_of_bijective (f := fun q => if q.1 then ⟨q.2.1, q.2.2.ne⟩ else ⟨q.2.1.swap, q.2.2.ne'⟩) ⟨?_, ?_⟩
    · rintro ⟨a, ⟨i, j⟩, h⟩ ⟨b, ⟨i', j'⟩, h'⟩ e
      simp only at h h'
      cases a <;> cases b <;> simp only [Bool.false_eq_true, ite_false, ite_true, Prod.swap,
        Subtype.mk.injEq, Prod.mk.injEq] at e <;> obtain ⟨rfl, rfl⟩ := e
      · rfl
      · exact absurd h' (lt_asymm h)
      · exact absurd h' (lt_asymm h)
      · rfl
    · rintro ⟨⟨i, j⟩, h⟩
      rcases lt_or_gt_of_ne h with h | h
      · exact ⟨(true, ⟨(i, j), h⟩), rfl⟩
      · exact ⟨(false, ⟨(j, i), h⟩), rfl⟩
  rw [Fintype.card_prod, Fintype.card_bool] at h
  rw [h]
  have h2 := Fintype.card_subtype_compl fun q : Fin (u + 1) × Fin (u + 1) => q.1 = q.2
  have h3 : Fintype.card {q : Fin (u + 1) × Fin (u + 1) // q.1 = q.2} = u + 1 := by
    refine Eq.trans ?_ (Fintype.card_fin (u + 1))
    exact (Fintype.card_of_bijective (f := fun i : Fin (u + 1) => (⟨(i, i), rfl⟩ : {q : Fin (u + 1) × Fin (u + 1) // q.1 = q.2}))
      ⟨fun a b h => (Prod.mk.inj (congrArg Subtype.val h)).1, fun ⟨⟨a, b⟩, h⟩ => ⟨a, Subtype.ext (Prod.ext rfl h)⟩⟩).symm
  rw [h3] at h2
  refine h2.trans ?_
  simp only [Fintype.card_prod, Fintype.card_fin]
  rw [← Nat.sub_one_mul]; simp [mul_comm]

section Base
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] [Fintype K] [Algebra (ZMod p) K]
  {u : ℕ} [NeZero u] {s : Fin (u + 1) → K}
local notation "κ" => algebraMap (ZMod p) K

theorem base_win (hs : Function.Injective s) (ta : K) (hp : p ≤ u)
    (ht : ∀ a b : ZMod p, κ a ≠ κ b + ta)
    (hc : Fintype.card K * (p + 1) * (Fintype.card (Th p u) * (2 * (p + 1))) < Fintype.card (T6 K)) :
    HasWin (u + 1) (Fintype.card ((K × K) × T6 K)) := by
  classical
  obtain ⟨φ, h1⟩ : ∃ φ : K →ₗ[ZMod p] ZMod p, φ 1 = 1 := by
    by_contra hn
    push Not at hn
    refine one_ne_zero (α := K) ((Module.forall_dual_apply_eq_zero_iff (ZMod p) (1 : K)).1 fun ψ => ?_)
    by_contra h0
    exact hn ((ψ 1)⁻¹ • ψ) (by simp [h0])
  obtain ⟨Y, hY, hS⟩ := base_sum hs ta hp ht φ h1 hc
  let V := (K × K) × T6 K
  let Z : Fin u → V := fun l => (0, zz s ta l)
  have Zi : Function.Injective Z := by
    intro l l' h
    have := congrFun (Prod.mk.inj h).2 4
    simp [zz] at this
    exact Fin.castSucc_injective _ (hs this)
  let C := {v : V // ¬∃ l, v = Z l}
  have cC : Fintype.card C + u = Fintype.card V := by
    have h2 : Fintype.card {v : V // ∃ l, v = Z l} = u := by
      have e : Fin u ≃ {v : V // ∃ l, v = Z l} := Equiv.ofBijective (fun l => ⟨Z l, l, rfl⟩)
        ⟨fun a b h => Zi (congrArg Subtype.val h), fun ⟨v, l, hl⟩ => ⟨l, Subtype.ext hl.symm⟩⟩
      rw [← Fintype.card_congr e, Fintype.card_fin]
    have h3 := Fintype.card_subtype_le fun v : V => ∃ l, v = Z l
    have h4 : Fintype.card C = Fintype.card V - Fintype.card {v : V // ∃ l, v = Z l} := by
      convert Fintype.card_subtype_compl fun v : V => ∃ l, v = Z l
    rw [h4, h2]; rw [h2] at h3; omega
  let g : Fin (u + 1) → Fin (u + 1) → V → V := fun i j v =>
    v + (0, gg s i j (φ v.1.1) + hh s i j (φ v.1.2))
  have f1 : ∀ (v : V) (t : T6 K), (v + ((0 : K × K), t)).1 = v.1 := fun v t => add_zero _
  have f2 : ∀ (v : V) (t t' : T6 K), v + ((0 : K × K), t) + ((0 : K × K), t') = v + ((0 : K × K), t + t') :=
    fun v t t' => by rw [add_assoc]; congr 1; exact Prod.ext (add_zero _) rfl
  refine ⟨V, C, V × C, inferInstance, inferInstance, rfl, (by
    change Fintype.card C + (u + 1) = Fintype.card V + 1; omega), ⟨⟨g, ?_, fun i r => Y i (r.1, r.2.1),
    fun r => r.2, ?_, ?_⟩⟩⟩
  · intro i j x
    simp only [g, f1, gg_neg s i j, hh_neg s i j]
    rw [f2]
    have : gg s i j (φ x.1.1) + hh s i j (φ x.1.2) + (-gg s i j (φ x.1.1) + -hh s i j (φ x.1.2)) = 0 := by abel
    rw [this]; exact add_zero x
  · intro i c x
    obtain ⟨w, hw⟩ := (hY i c.1).2 x
    refine ⟨(w, c), ⟨rfl, hw⟩, ?_⟩
    rintro ⟨w', c'⟩ ⟨rfl, h⟩
    exact Prod.ext ((hY i c'.1).1 (h.trans hw.symm)) rfl
  · intro i j hij v w
    apply existsUnique_of_sum
    have h := hS i j hij fun a b => if a = v ∧ b = w then 1 else 0
    have r : ∑ a : V, ∑ b : V, (if a = v ∧ b = w then (1 : ℤ) else 0) = 1 := by
      rw [Finset.sum_eq_single v, Finset.sum_eq_single w] <;> simp +contextual
    rw [r] at h
    refine (Fintype.sum_sum_type _).trans (Eq.trans ?_ h)
    congr 1
    · refine (Fintype.sum_prod_type (_ : V × C → ℤ)).trans
        (Eq.trans ?_ (Fintype.sum_prod_type (_ : V × V → ℤ)).symm)
      refine Finset.sum_congr rfl fun a _ => ?_
      refine Eq.trans ?_ (sum_compl (fun b : V => ∃ l, b = Z l)
        fun b => if Y i (a, b) = v ∧ Y j (a, b) = w then 1 else 0).symm
      exact Finset.sum_congr rfl fun c _ => by congr
    · rw [← Equiv.sum_comp (finSuccAboveEquiv i)]
      refine Finset.sum_congr rfl fun l _ => ?_
      rw [Finset.sum_eq_single v]
      · have e0 : ((finSuccAboveEquiv i l : {m // m ≠ i}) : Fin (u + 1)) = i.succAbove l := rfl
        simp only [Sum.elim_inr, e0, true_and]
        congr 1
        by_cases hl : i.succAbove l = j
        · simp only [hl, ite_true, GG, HH, gg_self, hh_self, add_zero, g]
        · simp only [hl, ite_false, GG, HH, g, f1]
          rw [f2, add_add_add_comm]
      · intro b _ hb; simp [hb]
      · simp

end Base

theorem size_bound {p u : ℕ} (h2 : 2 ≤ p) (hpq : p * p ≤ u + 1) (h8 : p = 2 → 8 ≤ u + 1) :
    2 * p * (p + 1) ^ 2 * u ^ 2 < (u + 1) ^ 4 := by
  have fin : ∀ c, c ≤ (u + 1) ^ 2 → 2 * p * (p + 1) ^ 2 ≤ c → 2 * p * (p + 1) ^ 2 * u ^ 2 < (u + 1) ^ 4 := by
    intro c h1 h3
    calc _ ≤ (u + 1) ^ 2 * u ^ 2 := Nat.mul_le_mul_right _ (h3.trans h1)
      _ < (u + 1) ^ 2 * (u + 1) ^ 2 := by
        apply Nat.mul_lt_mul_of_pos_left _ (by positivity)
        exact Nat.pow_lt_pow_left (by omega) (by norm_num)
      _ = _ := by ring
  rcases Nat.lt_or_ge p 4 with h | h
  · have h3 : p = 2 ∨ p = 3 := by omega
    rcases h3 with rfl | rfl
    · have := h8 rfl
      exact fin 64 (Nat.pow_le_pow_left this 2) (by norm_num)
    · -- here `96 u ^ 2 < (u + 1) ^ 4` with `u ≥ 8`
      have h9 : 8 ≤ u := by omega
      obtain ⟨w, rfl⟩ := Nat.exists_eq_add_of_le h9
      norm_num; ring_nf; nlinarith [sq_nonneg w, Nat.zero_le (w ^ 3), Nat.zero_le (w ^ 4)]
  · refine fin ((p * p) ^ 2) (Nat.pow_le_pow_left hpq 2) ?_
    obtain ⟨w, rfl⟩ := Nat.exists_eq_add_of_le h
    ring_nf; nlinarith [Nat.zero_le (w ^ 3), Nat.zero_le (w ^ 4), Nat.zero_le (w ^ 2)]

/-- **The base windows.** For a prime power `q = p ^ a` with `a ≥ 2` and `q ≠ 4`, all `t ≤ q`. -/
theorem base {p a t : ℕ} (hp : p.Prime) (ha : 2 ≤ a) (h4 : p ^ a ≠ 4) (ht : t ≤ p ^ a) :
    HasWin t ((p ^ a) ^ 8) := by
  classical
  refine HasWin.mono ht ?_
  have : Fact p.Prime := ⟨hp⟩
  let K := GaloisField p a
  let _ : Fintype K := Fintype.ofFinite _
  have cK : Fintype.card K = p ^ a := by
    rw [← Nat.card_eq_fintype_card, GaloisField.card p a (by omega)]
  have h2 := hp.two_le
  have hpq : p * p ≤ p ^ a := by rw [← sq]; exact Nat.pow_le_pow_right hp.pos ha
  obtain ⟨u, hu⟩ : ∃ u, p ^ a = u + 1 := ⟨p ^ a - 1, by have := Nat.pos_of_neZero (p ^ a); omega⟩
  have hpu : p ≤ u := by nlinarith
  have : NeZero u := ⟨by omega⟩
  let s : Fin (u + 1) ≃ K := (Fintype.equivFinOfCardEq (cK.trans hu)).symm
  obtain ⟨ta, hta⟩ : ∃ ta : K, ta ∉ Set.range (algebraMap (ZMod p) K) := by
    by_contra h
    push Not at h
    have := Fintype.card_le_of_surjective (algebraMap (ZMod p) K) h
    rw [cK, ZMod.card] at this; nlinarith
  have := base_win (s := s) s.injective ta hpu
    (fun x y h => hta ⟨x - y, by rw [map_sub, h]; ring⟩) ?_
  · rw [hu]
    convert this using 1
    simp [cK, hu]; ring
  · simp only [Fintype.card_prod, Fintype.card_fun, Fintype.card_fin, Fintype.card_bool, ZMod.card, cK, hu]
    have e1 : 2 * Fintype.card {q : Fin (u + 1) × Fin (u + 1) // q.1 < q.2} = (u + 1) * u := card_pairs u
    have e2 := size_bound h2 (u := u) (hu ▸ hpq) (by
      rintro rfl
      rw [← hu]
      have : a ≠ 2 := by rintro rfl; exact h4 (by norm_num)
      calc 8 = 2 ^ 3 := by norm_num
        _ ≤ 2 ^ a := Nat.pow_le_pow_right (by norm_num) (by omega))
    generalize Fintype.card {q : Fin (u + 1) × Fin (u + 1) // q.1 < q.2} = N at e1
    calc _ = (u + 1) * (p + 1) * ((2 * N) * (u * p * (2 * (p + 1)))) := by ring
      _ = (u + 1) ^ 2 * (2 * p * (p + 1) ^ 2 * u ^ 2) := by rw [e1]; ring
      _ < (u + 1) ^ 2 * (u + 1) ^ 4 := Nat.mul_lt_mul_of_pos_left e2 (by positivity)
      _ = _ := by ring

end Every

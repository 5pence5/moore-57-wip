/-
Main result: `power_branches`. For `a ≥ 2`, `e ≥ 16` and `t ≤ 2^a` there is a partial graph of
degree `(2^a)^e + 1` with `t` chosen branches. The definitions `OnePath`, `IsPartial` and
`HasBranches` are those of the three-branch paper (PetersenParity/ThreeBranches.lean).
-/
import Power.Window

open Finset
set_option linter.unusedSectionVars false

namespace Power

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

section Final
variable {K T : Type} [Field K] [CharP K 2] [AddCommGroup T] [Module K T] [Fintype K] [Fintype T]
variable {n u : ℕ}

theorem sum_compl {V : Type} [Fintype V] (P : V → Prop) [DecidablePred P] [Fintype {v // ¬P v}]
    (F : V → ℤ) : ∑ b, (if P b then 0 else F b) = ∑ c : {v // ¬P v}, F c := by
  rw [← Finset.sum_subtype (univ.filter fun v => ¬P v) (by simp) F, Finset.sum_filter]
  exact Finset.sum_congr rfl fun b _ => by by_cases h : P b <;> simp [h]

theorem gam_diag (al : Fin (n + 1) ≃ K × K) (x : W n u → T) (i : Fin (u + 1)) (b : K × K) :
    gam al x s(i, i) b = 0 := by
  unfold gam G; simp

theorem window (s : Fin (u + 1) → K) (al : Fin (n + 1) ≃ K × K)
    (hs : Function.Injective s) (hn : 3 ≤ n) (ho : n % 2 = 1) (hu : 2 ≤ u)
    (hA : (Fintype.card (Ix n u) * 2 + u) ^ 2 < Fintype.card T)
    (hB : (6 * Fintype.card (Ix n u) * Fintype.card K) ^ 2 +
      6 * Fintype.card (Ix n u) * Fintype.card K * u < Fintype.card T) :
    HasBranches (u + 1) (Fintype.card ((K × K) × T) + 1) := by
  classical
  obtain ⟨x, Y, hz, hY, hS⟩ := array s al hs hn ho hu hA hB
  let V := (K × K) × T
  let Z : Fin u → V := fun l => (0, x (.inr l))
  have Zi : Function.Injective Z := fun a b h => hz (Prod.mk.inj h).2
  let C := {v : V // ¬∃ l, v = Z l}
  let M : Fin (u + 1) → Fin (u + 1) → V → V → Prop := fun i j v w => w = (v.1, v.2 + gam al x s(i, j) v.1)
  have dT : ∀ a b : T, a + b + b = a := add_add_self (K := K)
  obtain ⟨G, hG⟩ := build (C := C) M (fun i w c => Y i (w, c.1))
    (by
      rintro i j v w rfl
      refine Prod.ext rfl ?_
      simp only
      rw [Sym2.eq_swap (a := j), dT])
    (fun i j v => ⟨_, rfl, fun w h => h⟩) (fun i c => hY i c.1)
    (by
      intro i j hij v w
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
          · simp only [hl, ite_true, gam_diag, add_zero]
            exact propext eq_comm
          · simp only [hl, ite_false]
            refine propext ⟨?_, ?_⟩
            · rintro ⟨_, rfl, rfl⟩
              simp [add_assoc]
            · intro e
              exact ⟨_, rfl, by rw [← e]; exact Prod.ext rfl (add_assoc _ _ _).symm⟩
        · intro b _ hb; simp [hb]
        · simp)
  have cC : Fintype.card C + u = Fintype.card V := by
    have h1 := Fintype.card_subtype_compl fun v : V => ∃ l, v = Z l
    have h2 : Fintype.card {v : V // ∃ l, v = Z l} = u := by
      have e : Fin u ≃ {v : V // ∃ l, v = Z l} := Equiv.ofBijective (fun l => ⟨Z l, l, rfl⟩)
        ⟨fun a b h => Zi (congrArg Subtype.val h), fun ⟨v, l, hl⟩ => ⟨l, Subtype.ext hl.symm⟩⟩
      rw [← Fintype.card_congr e, Fintype.card_fin]
    have h3 := Fintype.card_subtype_le fun v : V => ∃ l, v = Z l
    have h4 : Fintype.card C = Fintype.card V - Fintype.card {v : V // ∃ l, v = Z l} := by
      convert h1
    rw [h4, h2]; rw [h2] at h3; omega
  let c : Fin (Fintype.card C) ≃ C := (Fintype.equivFin C).symm
  have hk : Fintype.card V + 1 = (u + 1) + Fintype.card C := by omega
  let e : Fin (Fintype.card V + 1) ≃ Fin (u + 1) ⊕ C :=
    (finCongr hk).trans (finSumFinEquiv.symm.trans (Equiv.sumCongr (Equiv.refl _) c))
  let f : Fin (Fintype.card V + 1 - 1) ≃ V := (finCongr (by omega)).trans (Fintype.equivFin V).symm
  refine ⟨G.comap (Equiv.prodCongr e f), ?_⟩
  · have := hG.transport e f
    convert this using 2 with i
    obtain ⟨q, rfl⟩ := ((finCongr hk).trans finSumFinEquiv.symm).symm.surjective i
    rcases q with q | q
    · have h1 : e (((finCongr hk).trans finSumFinEquiv.symm).symm (.inl q)) = .inl q := by simp [e]
      rw [h1]; simp; omega
    · have h1 : e (((finCongr hk).trans finSumFinEquiv.symm).symm (.inr q)) = .inr (c q) := by simp [e]
      rw [h1]; simp; omega

theorem card_lt_pairs (u : ℕ) :
    2 * Fintype.card {p : Fin (u + 1) × Fin (u + 1) // p.1 < p.2} ≤ (u + 1) ^ 2 := by
  have h : Fintype.card (Bool × {p : Fin (u + 1) × Fin (u + 1) // p.1 < p.2}) ≤
      Fintype.card (Fin (u + 1) × Fin (u + 1)) := by
    refine Fintype.card_le_of_injective (fun q => if q.1 then q.2.1 else q.2.1.swap) ?_
    rintro ⟨a, ⟨i, j⟩, h⟩ ⟨b, ⟨i', j'⟩, h'⟩ e
    simp only at h h'
    cases a <;> cases b <;> simp only [Bool.false_eq_true, ite_false, ite_true, Prod.swap, Prod.mk.injEq] at e <;>
      obtain ⟨rfl, rfl⟩ := e
    · rfl
    · exact absurd h' (lt_asymm h)
    · exact absurd h' (lt_asymm h)
    · rfl
  simpa [Fintype.card_prod, sq] using h

/-- **Main theorem.** Degree `q^e + 1` with `q = 2^a ≥ 4`, `e ≥ 16` has partial graphs on up to `q`
branches. -/
theorem power_branches (a e t : ℕ) (ha : 2 ≤ a) (he : 16 ≤ e) (ht : t ≤ 2 ^ a) :
    HasBranches t ((2 ^ a) ^ e + 1) := by
  refine HasBranches.mono ht ?_
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let K := GaloisField 2 a
  have : Fintype K := Fintype.ofFinite K
  have cK : Fintype.card K = 2 ^ a := by
    rw [← Nat.card_eq_fintype_card]; exact GaloisField.card 2 a (by omega)
  obtain ⟨q, hq⟩ : ∃ q, q = 2 ^ a := ⟨_, rfl⟩
  have q4 : 4 ≤ q := by rw [hq]; exact (show 4 = 2 ^ 2 from rfl) ▸ Nat.pow_le_pow_right (by norm_num) ha
  have qe : q % 2 = 0 := by
    rw [hq]; obtain ⟨b, rfl⟩ : ∃ b, a = b + 1 := ⟨a - 1, by omega⟩
    rw [pow_succ]; omega
  rw [← hq] at cK ⊢
  obtain ⟨u, rfl⟩ : ∃ u, q = u + 1 := ⟨q - 1, by omega⟩
  obtain ⟨n, hn⟩ : ∃ n, (u + 1) ^ 2 = n + 1 := ⟨(u + 1) ^ 2 - 1,
    (Nat.succ_pred_eq_of_pos (Nat.pow_pos (Nat.succ_pos u))).symm⟩
  have hn16 : 16 ≤ n + 1 := by rw [← hn]; nlinarith
  have no : n % 2 = 1 := by
    have : (u + 1) ^ 2 % 2 = 0 := by rw [Nat.pow_mod, qe]
    omega
  let T := Fin (e - 2) → K
  have cT : Fintype.card T = (u + 1) ^ (e - 2) := by simp [T, cK]
  have cT' : (u + 1) ^ 14 ≤ Fintype.card T := by
    rw [cT]; exact Nat.pow_le_pow_right (by omega) (by omega)
  let s : Fin (u + 1) ≃ K := Fintype.equivOfCardEq (by simp [cK])
  let al : Fin (n + 1) ≃ K × K := Fintype.equivOfCardEq (by simp [cK, ← hn, sq])
  have cI : 2 * Fintype.card (Ix n u) ≤ (u + 1) ^ 5 := by
    have h1 := card_lt_pairs u
    rw [Fintype.card_prod, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
    calc _ = (2 * Fintype.card {p : Fin (u + 1) × Fin (u + 1) // p.1 < p.2}) * u * n := by ring
      _ ≤ (u + 1) ^ 2 * (u + 1) * (u + 1) ^ 2 := by gcongr <;> omega
      _ = _ := by ring
  generalize Fintype.card (Ix n u) = m at cI
  have key : ∀ m : ℕ, 2 * m ≤ (u + 1) ^ 5 → (m * 2 + u) ^ 2 < (u + 1) ^ 14 ∧
      (6 * m * (u + 1)) ^ 2 + 6 * m * (u + 1) * u < (u + 1) ^ 14 := by
    intro m hm
    have p1 : 1 ≤ (u + 1) ^ 5 := Nat.one_le_pow _ _ (by omega)
    have h16 : 16 * (u + 1) ^ 12 ≤ (u + 1) ^ 14 := by
      calc 16 * (u + 1) ^ 12 ≤ (u + 1) ^ 2 * (u + 1) ^ 12 := by gcongr; nlinarith
        _ = _ := by ring
    have h6 : 6 * m * (u + 1) ≤ 3 * (u + 1) ^ 6 := by
      calc 6 * m * (u + 1) = 3 * (2 * m) * (u + 1) := by ring
        _ ≤ 3 * (u + 1) ^ 5 * (u + 1) := by gcongr
        _ = _ := by ring
    have hu6 : u ≤ (u + 1) ^ 6 := (Nat.le_succ u).trans (Nat.le_self_pow (by norm_num) _)
    have hu5 : u ≤ (u + 1) ^ 5 := (Nat.le_succ u).trans (Nat.le_self_pow (by norm_num) _)
    have p12 : 0 < (u + 1) ^ 12 := by positivity
    constructor
    · calc (m * 2 + u) ^ 2 ≤ ((u + 1) ^ 5 + (u + 1) ^ 5) ^ 2 := by gcongr; omega
        _ = 4 * (u + 1) ^ 10 := by ring
        _ ≤ 4 * (u + 1) ^ 12 := by gcongr; omega
        _ < (u + 1) ^ 14 := by omega
    · calc _ ≤ (3 * (u + 1) ^ 6) ^ 2 + 3 * (u + 1) ^ 6 * (u + 1) ^ 6 := by gcongr
        _ = 12 * (u + 1) ^ 12 := by ring
        _ < (u + 1) ^ 14 := by omega
  have cV : Fintype.card ((K × K) × T) = (u + 1) ^ e := by
    rw [Fintype.card_prod, Fintype.card_prod, cT, cK, ← sq, ← pow_add]; congr 1; omega
  have cI' : 2 * Fintype.card (Ix n u) ≤ (u + 1) ^ 5 := by
    have h1 := card_lt_pairs u
    rw [Fintype.card_prod, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
    calc _ = (2 * Fintype.card {p : Fin (u + 1) × Fin (u + 1) // p.1 < p.2}) * u * n := by ring
      _ ≤ (u + 1) ^ 2 * (u + 1) * (u + 1) ^ 2 := by gcongr <;> omega
      _ = _ := by ring
  have k := key _ cI'
  rw [← cV]
  exact window s al s.injective (by omega) no (by omega) (k.1.trans_le cT')
    (by rw [cK]; exact k.2.trans_le cT')

end Final

end Power

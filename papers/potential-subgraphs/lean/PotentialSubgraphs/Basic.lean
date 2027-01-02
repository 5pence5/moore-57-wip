/-
Potential subgraphs of a Moore graph (paper 2).

`exists_transversal`: if some branches of a Moore graph form the pattern `X`, then any two leaves of `X` in
different branches that have no path of length one or two inside `X` lie in a common transversal.
So one pair of leaves without a transversal is enough to exclude a pattern.
-/
import Mathlib

open Finset

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace Potential

variable {V : Type*} [Fintype V] [DecidableEq V] in
/-- A Moore graph of diameter two and degree `k`: `k`-regular,
adjacent vertices have no common neighbour, distinct nonadjacent vertices have exactly one. -/
structure Moore (G : SimpleGraph V) [DecidableRel G.Adj] (k : ℕ) : Prop where
  regular : G.IsRegularOfDegree k
  tri : ∀ {x y z}, G.Adj x y → G.Adj y z → G.Adj z x → False
  ex : ∀ {p q}, p ≠ q → ¬ G.Adj p q → ∃ w, G.Adj w p ∧ G.Adj w q
  uniq : ∀ {p q w w'}, p ≠ q → G.Adj w p → G.Adj w q → G.Adj w' p → G.Adj w' q → w = w'

variable {B S : Type} [Fintype B] [DecidableEq B] [Fintype S] [DecidableEq S]

/-- A potential subgraph, described by the graph on its leaves `(branch, leaf)`: a perfect matching
between any two branches, no edge inside a branch, no triangle and no quadrangle. -/
structure IsPotential (X : SimpleGraph (B × S)) : Prop where
  inside : ∀ b x y, ¬X.Adj (b, x) (b, y)
  matching : ∀ b c, b ≠ c → ∀ x, ∃! y, X.Adj (b, x) (c, y)
  tri : ∀ u v w, X.Adj u v → X.Adj v w → ¬X.Adj u w
  quad : ∀ u v w w', u ≠ v → X.Adj u w → X.Adj v w → X.Adj u w' → X.Adj v w' → w = w'

/-- Add a centre to every branch. -/
def withCentres (X : SimpleGraph (B × S)) : SimpleGraph (B ⊕ B × S) where
  Adj u v := match u, v with
    | .inl _, .inl _ => False
    | .inl b, .inr x => x.1 = b
    | .inr x, .inl b => x.1 = b
    | .inr x, .inr y => X.Adj x y
  symm := ⟨by
    rintro (a | a) (b | b) h
    · exact h
    · exact h
    · exact h
    · exact X.symm.symm _ _ h⟩
  loopless := ⟨by rintro (a | a) h; exacts [h, X.loopless.irrefl _ h]⟩

/-- With its centres, a potential subgraph still has no triangle and no quadrangle. -/
theorem centres_girth {X : SimpleGraph (B × S)} (h : IsPotential X) :
    (∀ u v w, (withCentres X).Adj u v → (withCentres X).Adj v w → ¬(withCentres X).Adj u w) ∧
    ∀ u v w w', u ≠ v → (withCentres X).Adj u w → (withCentres X).Adj v w →
      (withCentres X).Adj u w' → (withCentres X).Adj v w' → w = w' := by
  have ins : ∀ x y : B × S, x.1 = y.1 → ¬X.Adj x y := by
    rintro ⟨b, x⟩ ⟨c, y⟩ e; obtain rfl : b = c := e; exact h.inside b x y
  have one : ∀ x y z : B × S, y.1 = z.1 → X.Adj x y → X.Adj x z → y = z := by
    rintro ⟨b, x⟩ ⟨c, y⟩ ⟨d, z⟩ e h1 h2
    obtain rfl : c = d := e
    have hb : b ≠ c := fun e => ins _ _ (by exact e) h1
    rw [(h.matching b c hb x).unique h1 h2]
  constructor
  · rintro (u | u) (v | v) (w | w) h1 h2 h3
    · exact h1
    · exact h1
    · exact h3
    · exact ins v w (Eq.trans h1 (Eq.symm h3)) h2
    · exact h2
    · exact ins u w (Eq.trans h1 (Eq.symm h2)) h3
    · exact ins u v (Eq.trans h3 (Eq.symm h2)) h1
    · exact h.tri u v w h1 h2 h3
  · rintro (u | u) (v | v) (w | w) (w' | w') huv h1 h2 h3 h4 <;>
      first | (exact h1.elim) | (exact h2.elim) | (exact h3.elim) | (exact h4.elim) | skip
    · exact absurd (congrArg Sum.inl (Eq.trans (Eq.symm h1) h2)) huv
    · exact congrArg Sum.inr (one v w w' (Eq.trans h1 (Eq.symm h3)) h2 h4)
    · exact congrArg Sum.inr (one u w w' (Eq.trans h2 (Eq.symm h4)) h1 h3)
    · exact congrArg Sum.inl (Eq.trans (Eq.symm h1) h3)
    · exact absurd (congrArg Sum.inr (one w' u v (Eq.trans h1 (Eq.symm h2)) (X.symm.symm _ _ h3) (X.symm.symm _ _ h4))) huv
    · exact absurd (congrArg Sum.inr (one w u v (Eq.trans h3 (Eq.symm h4)) (X.symm.symm _ _ h1) (X.symm.symm _ _ h2))) huv
    · exact congrArg Sum.inr (h.quad u v w w' (fun e => huv (by rw [e])) h1 h2 h3 h4)

/-- One leaf from every branch, any two without a path of length one or two in `X`. -/
def Transversal (X : SimpleGraph (B × S)) (T : B → S) : Prop :=
  ∀ b c, b ≠ c → ¬X.Adj (b, T b) (c, T c) ∧ ∀ w, ¬(X.Adj (b, T b) w ∧ X.Adj (c, T c) w)

/-- `X` is the graph on the leaves of some of the branches at the vertex `r` of `M`: `a b` is the
centre of the branch `b`, and its neighbours are `r` and the leaves `f (b, s)`. -/
structure AtRoot {V : Type} (X : SimpleGraph (B × S)) (M : SimpleGraph V) (r : V) (a : B → V)
    (f : B × S → V) : Prop where
  leaf : Function.Injective f
  ne_root : ∀ u, f u ≠ r
  branch : ∀ b v, M.Adj (a b) v ↔ v = r ∨ ∃ s, v = f (b, s)
  adj : ∀ u v, M.Adj (f u) (f v) ↔ X.Adj u v

/-- **The pair condition.** In a Moore graph of any degree, two leaves in different branches that
have no path of length one or two inside the chosen branches lie in a common transversal. -/
theorem exists_transversal {V : Type} [Fintype V] [DecidableEq V] {X : SimpleGraph (B × S)}
    {M : SimpleGraph V} [DecidableRel M.Adj] {k : ℕ} (hM : Moore M k) {r : V} {a : B → V}
    {f : B × S → V} (h : AtRoot X M r a f) {b c : B} (hbc : b ≠ c) (x y : S)
    (h1 : ¬X.Adj (b, x) (c, y)) (h2 : ∀ w, ¬(X.Adj (b, x) w ∧ X.Adj (c, y) w)) :
    ∃ T, Transversal X T ∧ T b = x ∧ T c = y := by
  have ab : ∀ d s, M.Adj (a d) (f (d, s)) := fun d s => (h.branch d _).2 (.inr ⟨s, rfl⟩)
  have ar : ∀ d, M.Adj (a d) r := fun d => (h.branch d _).2 (.inl rfl)
  have af : ∀ d e s, M.Adj (a d) (f (e, s)) → e = d := fun d e s h3 => by
    rcases (h.branch d _).1 h3 with h4 | ⟨s', h4⟩
    · exact absurd h4 (h.ne_root _)
    · exact congrArg Prod.fst (h.leaf h4)
  have hne : f (b, x) ≠ f (c, y) := fun e => hbc (congrArg Prod.fst (h.leaf e))
  obtain ⟨z, z1, z2⟩ := hM.ex hne (fun e => h1 ((h.adj _ _).1 e))
  have zf : ∀ w, z ≠ f w := by
    rintro w rfl
    exact h2 w ⟨X.symm.symm _ _ ((h.adj _ _).1 z1), X.symm.symm _ _ ((h.adj _ _).1 z2)⟩
  have za : ∀ d, z ≠ a d := by
    rintro d rfl
    exact hbc ((af _ _ _ z1).trans (af _ _ _ z2).symm)
  have zr : ¬M.Adj z r := fun e => za b (hM.uniq (h.ne_root _) z1 e (ab b x) (ar b))
  have zr' : z ≠ r := by
    rintro rfl
    exact hM.tri z1 (ab b x).symm (ar b)
  have H : ∀ d, ∃ s, M.Adj z (f (d, s)) := fun d => by
    have h3 : ¬M.Adj z (a d) := fun e => by
      rcases (h.branch d _).1 e.symm with h4 | ⟨s, h4⟩
      exacts [zr' h4, zf _ h4]
    obtain ⟨v, v1, v2⟩ := hM.ex (za d) h3
    rcases (h.branch d _).1 v2.symm with rfl | ⟨s, rfl⟩
    exacts [(zr v1.symm).elim, ⟨s, v1.symm⟩]
  choose T hT using H
  have uq : ∀ d s, M.Adj z (f (d, s)) → T d = s := fun d s e =>
    congrArg Prod.snd (h.leaf (hM.uniq (za d) (hT d).symm (ab d _).symm e.symm (ab d _).symm))
  refine ⟨T, fun d e hde => ⟨fun h3 => hM.tri (hT d) ((h.adj _ _).2 h3) (hT e).symm, ?_⟩,
    uq _ _ z1, uq _ _ z2⟩
  rintro w ⟨w1, w2⟩
  exact zf w (hM.uniq (fun e' => hde (congrArg Prod.fst (h.leaf e'))) (hT d) (hT e)
    ((h.adj _ _).2 w1).symm ((h.adj _ _).2 w2).symm)

/-- If one more branch can be added to `X`, every leaf of `X` lies in a transversal. -/
theorem transversal_of_extension {X : SimpleGraph (B × S)} {Y : SimpleGraph (Option B × S)}
    (hY : IsPotential Y) (h : ∀ u v : B × S, Y.Adj (some u.1, u.2) (some v.1, v.2) ↔ X.Adj u v)
    (b : B) (x : S) : ∃ T, Transversal X T ∧ T b = x := by
  obtain ⟨s, hs, -⟩ := hY.matching (some b) none (by simp) x
  choose T hT hT' using fun d : B => hY.matching none (some d) (by simp) s
  refine ⟨T, fun d e hde => ⟨fun h3 => ?_, ?_⟩, ((hT' b) x (Y.symm.symm _ _ hs)).symm⟩
  · exact hY.tri _ _ _ (hT d) ((h (d, T d) (e, T e)).2 h3) (hT e)
  · rintro w ⟨w1, w2⟩
    have := hY.quad (some d, T d) (some e, T e) (none, s) (some w.1, w.2)
      (fun e' => hde (by simpa using congrArg Prod.fst e')) (Y.symm.symm _ _ (hT d)) (Y.symm.symm _ _ (hT e))
      ((h (d, T d) w).2 w1) ((h (e, T e) w).2 w2)
    simp at this

/-! ### The semiplane over a finite field -/

section Semiplane

variable {F : Type} [Field F] [Fintype F] [DecidableEq F]

/-- the vector of length `l` in the direction `m` -/
def vec : Option F → F → F × F
  | none, l => (0, l)
  | some m, l => (l, l * m)

/-- the area form -/
def area (P L : F × F) : F := P.1 * L.2 - P.2 * L.1

theorem area_same (m : Option F) (l l' : F) : area (vec m l) (vec m l') = 0 := by
  cases m <;> simp [vec, area]; ring

theorem area_smul (m n : Option F) (l l' : F) :
    area (vec m l) (vec n l') = l * l' * area (vec m 1) (vec n 1) := by
  cases m <;> cases n <;> simp [vec, area] <;> ring

theorem area_ne {m n : Option F} (h : m ≠ n) : area (vec m (1 : F)) (vec n 1) ≠ 0 := by
  cases m <;> cases n <;> simp_all [vec, area, sub_eq_zero, eq_comm]

theorem exists_vec {v : F × F} (h : v ≠ 0) : ∃ m, ∃ l : Fˣ, vec m (l : F) = v := by
  obtain ⟨x, y⟩ := v
  by_cases hx : x = 0
  · subst hx
    have hy : y ≠ 0 := fun e => h (by simp [e])
    exact ⟨none, Units.mk0 y hy, rfl⟩
  · exact ⟨some (y / x), Units.mk0 x hx, by simp [vec, mul_div_cancel₀, hx]⟩

/-- two equations `area P L = 1`, `area P' L = 1` with `P`, `P'` independent have one solution -/
theorem area_unique {P P' L L' : F × F} (h : area P P' ≠ 0) (h1 : area P L = 1)
    (h2 : area P' L = 1) (h3 : area P L' = 1) (h4 : area P' L' = 1) : L = L' := by
  unfold area at *
  ext
  · apply mul_left_cancel₀ h; linear_combination P'.1 * (h1 - h3) - P.1 * (h2 - h4)
  · apply mul_left_cancel₀ h; linear_combination P'.2 * (h1 - h3) - P.2 * (h2 - h4)

theorem area_exists {P P' : F × F} (h : area P P' ≠ 0) : ∃ L, area P L = 1 ∧ area P' L = 1 := by
  refine ⟨((P'.1 - P.1) / area P P', (P'.2 - P.2) / area P P'), ?_, ?_⟩
  all_goals
    have h1 : ∀ x y z w : F, x * (y / area P P') - z * (w / area P P') =
      (x * y - z * w) / area P P' := fun x y z w => by ring
    simp only [area] at h1 h ⊢
    rw [h1, div_eq_one_iff_eq h]
    ring

/-- Points (`false`) and lines (`true`) of the affine plane, without the origin and the lines through
it, as nonzero vectors, grouped by direction. A point `P` is on the line `L` when `area P L = 1`. -/
def semiplane (F : Type) [Field F] : SimpleGraph (Option F × (Fˣ × Bool)) where
  Adj u v := (u.2.2 = false ∧ v.2.2 = true ∧ area (vec u.1 u.2.1) (vec v.1 v.2.1) = 1) ∨
    (v.2.2 = false ∧ u.2.2 = true ∧ area (vec v.1 v.2.1) (vec u.1 u.2.1) = 1)
  symm := ⟨fun _ _ h => h.symm⟩
  loopless := ⟨fun u h => by rcases h with ⟨h1, h2, -⟩ | ⟨h1, h2, -⟩ <;> simp [h1] at h2⟩

theorem vec_inj {m n : Option F} {l l' : Fˣ} (h : vec m (l : F) = vec n (l' : F)) :
    m = n ∧ l = l' := by
  have h0 : m = n := by
    by_contra h0
    have h1 := area_smul m n (l : F) l'
    rw [h, area_same] at h1
    exact mul_ne_zero (mul_ne_zero l.ne_zero l'.ne_zero) (area_ne h0) h1.symm
  subst h0
  refine ⟨rfl, Units.ext ?_⟩
  cases m <;> simp_all [vec]

theorem area_ne' {m n : Option F} (h : m ≠ n) (l l' : Fˣ) :
    area (vec m (l : F)) (vec n (l' : F)) ≠ 0 := by
  rw [area_smul]; exact mul_ne_zero (mul_ne_zero l.ne_zero l'.ne_zero) (area_ne h)

theorem area_anti (P L : F × F) : area P L = -area L P := by unfold area; ring

/-- two points, or two lines, in different branches have a common neighbour -/
theorem semiplane_near {m n : Option F} (h : m ≠ n) (l l' : Fˣ) (e : Bool) :
    ∃ w, (semiplane F).Adj (m, l, e) w ∧ (semiplane F).Adj (n, l', e) w := by
  obtain ⟨L, h1, h2⟩ := area_exists (area_ne' h l l')
  have h0 : L ≠ 0 := by rintro rfl; simp [area] at h1
  cases e
  · obtain ⟨d, s, rfl⟩ := exists_vec h0
    exact ⟨(d, s, true), .inl ⟨rfl, rfl, h1⟩, .inl ⟨rfl, rfl, h2⟩⟩
  · obtain ⟨d, s, hs⟩ := exists_vec (neg_ne_zero.2 h0)
    refine ⟨(d, s, false), .inr ⟨rfl, rfl, ?_⟩, .inr ⟨rfl, rfl, ?_⟩⟩
    · rw [hs, ← h1]; simp [area]; ring
    · rw [hs, ← h2]; simp [area]; ring

/-- **The semiplane over any finite field is a potential subgraph** with `q + 1` branches of
`2 (q - 1)` leaves. -/
theorem semiplane_potential : IsPotential (semiplane F) where
  inside b x y h := by
    rcases h with ⟨-, -, h⟩ | ⟨-, -, h⟩ <;> simp [area_same] at h
  matching b c h x := by
    obtain ⟨l, e⟩ := x
    have key : ∀ m n : Option F, m ≠ n → ∀ l : Fˣ, ∃! s : Fˣ,
        area (vec m (l : F)) (vec n (s : F)) = 1 := fun m n h l => by
      have h0 := area_ne h
      refine ⟨(l * Units.mk0 _ h0)⁻¹, ?_, fun s hs => ?_⟩
      · have h1 : ((l * Units.mk0 _ h0 : Fˣ) : F) * ((l * Units.mk0 _ h0)⁻¹ : Fˣ) = 1 :=
          Units.mul_inv _
        rw [Units.val_mul, Units.val_mk0] at h1
        beta_reduce
        rw [area_smul]; linear_combination h1
      · beta_reduce at hs
        rw [area_smul] at hs
        apply eq_inv_of_mul_eq_one_left
        ext; simp; linear_combination hs
    have key' : ∀ m n : Option F, m ≠ n → ∀ l : Fˣ, ∃! s : Fˣ,
        area (vec n (s : F)) (vec m (l : F)) = 1 := fun m n h l => by
      obtain ⟨s, hs, hu⟩ := key m n h (-l)
      have hh : ∀ s : Fˣ, area (vec n (s : F)) (vec m (l : F)) =
          area (vec m ((-l : Fˣ) : F)) (vec n (s : F)) := fun s => by
        rw [area_anti, area_smul m n (l : F), area_smul m n ((-l : Fˣ) : F), Units.val_neg]; ring
      exact ⟨s, (hh s).trans hs, fun s' h' => hu s' ((hh s').symm.trans h')⟩
    cases e
    · obtain ⟨s, hs, hu⟩ := key b c h l
      refine ⟨(s, true), .inl ⟨rfl, rfl, hs⟩, ?_⟩
      rintro ⟨s', e'⟩ (⟨-, h2, h3⟩ | ⟨-, h2, -⟩)
      · obtain rfl : e' = true := h2
        rw [hu s' h3]
      · simp at h2
    · obtain ⟨s, hs, hu⟩ := key' b c h l
      refine ⟨(s, false), .inr ⟨rfl, rfl, hs⟩, ?_⟩
      rintro ⟨s', e'⟩ (⟨h2, -, -⟩ | ⟨h2, -, h3⟩)
      · simp at h2
      · obtain rfl : e' = false := h2
        rw [hu s' h3]
  tri := by
    rintro ⟨b, l, e⟩ ⟨c, l', e'⟩ ⟨d, l'', e''⟩ h1 h2 h3
    cases e <;> cases e' <;> cases e'' <;> simp [semiplane] at h1 h2 h3
  quad := by
    rintro ⟨b, l, e⟩ ⟨c, l', e'⟩ ⟨d, s, o⟩ ⟨d', s', o'⟩ hne h1 h2 h3 h4
    have hbc : e = e' → b ≠ c := by
      rintro rfl rfl
      apply hne
      cases e <;> cases o <;> simp [semiplane] at h1 h2
      · rw [area_smul] at h1 h2
        have : (l : F) = l' := by
          have h0 : (s : F) * area (vec b 1) (vec d 1) ≠ 0 := by
            intro h0; rw [mul_assoc, h0] at h1; simp at h1
          apply mul_right_cancel₀ h0; linear_combination h1 - h2
        rw [Units.ext this]
      · rw [area_smul] at h1 h2
        have : (l : F) = l' := by
          have h0 : (s : F) * area (vec d 1) (vec b 1) ≠ 0 := by
            intro h0; rw [mul_comm (s : F), mul_assoc, h0] at h1; simp at h1
          apply mul_right_cancel₀ h0; linear_combination h1 - h2
        rw [Units.ext this]
    cases e <;> cases e' <;> cases o <;> cases o' <;> simp [semiplane] at h1 h2 h3 h4
    · obtain ⟨rfl, rfl⟩ := vec_inj (area_unique (area_ne' (hbc rfl) l l') h1 h2 h3 h4)
      rfl
    · have sw : ∀ {P L : F × F}, area P L = 1 → area L P = -1 := fun h => by
        rw [area_anti, h]
      have h0 := area_ne' (hbc rfl) l l'
      have : vec d (s : F) = vec d' (s' : F) := by
        have := area_unique (P := -vec b (l : F)) (P' := -vec c (l' : F)) (L := vec d (s : F))
          (L' := vec d' (s' : F)) (by simpa [area] using h0)
          (by rw [← h1]; simp [area]; ring) (by rw [← h2]; simp [area]; ring)
          (by rw [← h3]; simp [area]; ring) (by rw [← h4]; simp [area]; ring)
        exact this
      obtain ⟨rfl, rfl⟩ := vec_inj this
      rfl

/-- The semiplane has no transversal: of three leaves in different branches two are both points or
both lines. -/
theorem semiplane_no_transversal (T : Option F → Fˣ × Bool) : ¬Transversal (semiplane F) T := by
  intro hT
  have key : ∀ m n : Option F, m ≠ n → (T m).2 ≠ (T n).2 := fun m n h e => by
    obtain ⟨w, w1, w2⟩ := semiplane_near h (T m).1 (T n).1 (T m).2
    exact (hT m n h).2 w ⟨w1, by rw [e] at w2; exact w2⟩
  have h1 := key none (some 0) (by simp)
  have h2 := key none (some 1) (by simp)
  have h3 := key (some 0) (some 1) (by simp)
  cases h : (T none).2 <;> cases h' : (T (some 0)).2 <;> cases h'' : (T (some 1)).2 <;> simp_all

/-- No further branch can be added to the semiplane. -/
theorem semiplane_maximal {Y : SimpleGraph (Option (Option F) × (Fˣ × Bool))} (hY : IsPotential Y)
    (h : ∀ u v, Y.Adj (some u.1, u.2) (some v.1, v.2) ↔ (semiplane F).Adj u v) : False := by
  obtain ⟨T, hT, -⟩ := transversal_of_extension hY h none (1, false)
  exact semiplane_no_transversal T hT

/-- For `q > 2` the semiplane does not lie at a vertex of a Moore graph of any degree. -/
theorem semiplane_not_moore (hF : 2 < Fintype.card F) {V : Type} [Fintype V] [DecidableEq V]
    {M : SimpleGraph V} [DecidableRel M.Adj] {k : ℕ} (hM : Moore M k) {r : V} {a : Option F → V}
    {f : Option F × (Fˣ × Bool) → V} (h : AtRoot (semiplane F) M r a f) : False := by
  -- a point and a line in different branches, not incident
  have h0 : (area (vec none (1 : F)) (vec (some 0) 1)) = -1 := by simp [vec, area]
  obtain ⟨l, hl⟩ : ∃ l : Fˣ, l ≠ -1 := by
    have : Nontrivial Fˣ := Fintype.one_lt_card_iff_nontrivial.1 (by rw [Fintype.card_units]; omega)
    exact exists_ne _
  obtain ⟨T, hT, -⟩ := exists_transversal hM h (b := none) (c := some 0) (by simp) (1, false) (l, true)
    (by
      rintro (⟨-, -, h1⟩ | ⟨h1, -⟩)
      · have h2 : area (vec none (1 : F)) (vec (some 0) (l : F)) = 1 := by simpa using h1
        rw [area_smul, h0] at h2
        exact hl (Units.ext (by rw [Units.val_neg, Units.val_one]; linear_combination -h2))
      · simp at h1)
    (by
      rintro ⟨d, s, o⟩ ⟨h1, h2⟩
      cases o <;> simp [semiplane] at h1 h2)
  exact semiplane_no_transversal T hT

end Semiplane

end Potential

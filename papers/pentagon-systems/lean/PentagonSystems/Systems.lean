/-
Systems of 5-cycles (paper 14).

A system of 5-cycles in which every path with two edges lies in exactly `l` members is counted
modulo 3 over the edges between two halves of the vertices. This excludes `l` prime to 3 for the
Hoffman-Singleton graph and for every cover of it whose degree is prime to 3.
-/
import Mathlib

open Finset

set_option synthInstance.maxHeartbeats 400000
set_option synthInstance.maxSize 1024

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace Pentagons

/-- The Petersen graph: an outer five-cycle, an inner pentagram and five spokes. -/
def petersen : SimpleGraph (ZMod 5 × Bool) where
  Adj x y := (x.1 = y.1 ∧ x.2 ≠ y.2) ∨
    (x.2 = false ∧ y.2 = false ∧ (y.1 = x.1 + 1 ∨ x.1 = y.1 + 1)) ∨
    (x.2 = true ∧ y.2 = true ∧ (y.1 = x.1 + 2 ∨ x.1 = y.1 + 2))
  symm := ⟨by rintro ⟨a, b⟩ ⟨c, d⟩ h; revert a b c d; decide⟩
  loopless := ⟨by rintro ⟨a, b⟩ h; revert a b; decide⟩

instance : DecidableRel petersen.Adj := fun x y => by unfold petersen; infer_instance

variable {V W ι : Type} [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W] [Fintype ι]

/-- A 5-cycle, with a starting point and a direction. -/
structure IsPentagon (G : SimpleGraph V) (c : ZMod 5 → V) : Prop where
  inj : Function.Injective c
  adj : ∀ j, G.Adj (c j) (c (j + 1))

/-- The 5-cycle `c` contains the path `u - v - w`. -/
def Contains (c : ZMod 5 → V) (u v w : V) : Prop :=
  ∃ j, c j = v ∧ (c (j - 1) = u ∧ c (j + 1) = w ∨ c (j - 1) = w ∧ c (j + 1) = u)

instance (c : ZMod 5 → V) (u v w : V) : Decidable (Contains c u v w) := by
  unfold Contains; infer_instance

/-- A collection of 5-cycles, possibly with repeats, in which every path with two edges lies in
exactly `l` members. -/
structure IsSystem (G : SimpleGraph V) (c : ι → ZMod 5 → V) (l : ℕ) : Prop where
  pent : ∀ i, IsPentagon G (c i)
  cover : ∀ u v w, G.Adj v u → G.Adj v w → u ≠ w → #{i | Contains (c i) u v w} = l

/-- The vertices are divided into two halves, and no 5-cycle has exactly one vertex in its half. -/
def NoSingle (G : SimpleGraph V) (s : V → Bool) : Prop :=
  ∀ c, IsPentagon G c → ∀ j, ∃ k, k ≠ j ∧ s (c k) = s (c j)

/-- Number of neighbours in the other half. -/
def across (G : SimpleGraph V) [DecidableRel G.Adj] (s : V → Bool) (v : V) : ℕ :=
  #{u | G.Adj v u ∧ s u ≠ s v}

/-- Around a 5-cycle, either none or three of the vertices have both neighbours in the other half. -/
theorem none_or_three : ∀ s : ZMod 5 → Bool, (∀ j, ∃ k, k ≠ j ∧ s k = s j) →
    #{j | s (j - 1) ≠ s j ∧ s (j + 1) ≠ s j} = 0 ∨ #{j | s (j - 1) ≠ s j ∧ s (j + 1) ≠ s j} = 3 := by
  decide +kernel

/-- **The count modulo 3.** -/
theorem three_dvd (G : SimpleGraph V) [DecidableRel G.Adj] (s : V → Bool) (hs : NoSingle G s)
    (c : ι → ZMod 5 → V) (l : ℕ) (h : IsSystem G c l) :
    6 ∣ l * ∑ v, across G s v * (across G s v - 1) := by
  classical
  -- ordered crossing paths
  let P : Finset (V × V × V) := univ.filter fun p =>
    (G.Adj p.2.1 p.1 ∧ s p.1 ≠ s p.2.1) ∧ (G.Adj p.2.1 p.2.2 ∧ s p.2.2 ≠ s p.2.1) ∧ p.1 ≠ p.2.2
  have cP : #P = ∑ v, across G s v * (across G s v - 1) := by
    rw [card_eq_sum_card_fiberwise (f := fun p : V × V × V => p.2.1) (t := univ) (by simp)]
    refine sum_congr rfl fun v _ => ?_
    rw [Nat.mul_sub, mul_one]
    unfold across
    rw [← offDiag_card]
    refine card_bij (fun p _ => (p.1, p.2.2)) ?_ ?_ ?_
    · rintro ⟨u, v', w⟩ hp
      simp only [P, mem_filter, mem_univ, true_and] at hp
      obtain ⟨⟨h1, h2, h3⟩, rfl⟩ := hp
      simp only [mem_offDiag, mem_filter, mem_univ, true_and]
      exact ⟨h1, h2, h3⟩
    · rintro ⟨u, v', w⟩ hp ⟨u', v'', w'⟩ hp' e
      simp only [P, mem_filter, mem_univ, true_and] at hp hp'
      simp only [Prod.mk.injEq] at e ⊢
      exact ⟨e.1, hp.2.trans hp'.2.symm, e.2⟩
    · rintro ⟨u, w⟩ hp
      simp only [mem_offDiag, mem_filter, mem_univ, true_and] at hp
      exact ⟨(u, v, w), by simp only [P, mem_filter, mem_univ, true_and]; exact ⟨hp, trivial⟩, rfl⟩
  have e1 : ∑ p ∈ P, #{i | Contains (c i) p.1 p.2.1 p.2.2} = l * #P := by
    rw [sum_congr rfl fun p hp => ?_, sum_const, smul_eq_mul, mul_comm]
    simp only [P, mem_filter, mem_univ, true_and] at hp
    exact h.cover _ _ _ hp.1.1 hp.2.1.1 hp.2.2
  have e2 : ∑ p ∈ P, #{i | Contains (c i) p.1 p.2.1 p.2.2}
      = ∑ i, #{p ∈ P | Contains (c i) p.1 p.2.1 p.2.2} := by
    simp only [card_filter]
    rw [sum_comm]
  rw [← cP, ← e1, e2]
  refine dvd_sum fun i _ => ?_
  have hp := h.pent i
  have n2 : ∀ j : ZMod 5, j - 1 ≠ j + 1 := by decide
  let J : Finset (ZMod 5) := {j | s (c i (j - 1)) ≠ s (c i j) ∧ s (c i (j + 1)) ≠ s (c i j)}
  let g : ZMod 5 × Bool → V × V × V := fun q =>
    if q.2 then (c i (q.1 - 1), c i q.1, c i (q.1 + 1)) else (c i (q.1 + 1), c i q.1, c i (q.1 - 1))
  have gi : Function.Injective g := by
    rintro ⟨j, b⟩ ⟨j', b'⟩ e
    have m : ∀ q, (g q).2.1 = c i q.1 := by rintro ⟨j, _ | _⟩ <;> rfl
    have e3 : j = j' := hp.inj (by have := congrArg (fun p => p.2.1) e; simpa only [m] using this)
    subst e3
    have e4 := congrArg Prod.fst e
    cases b <;> cases b'
    · rfl
    · exact absurd (hp.inj e4).symm (n2 j)
    · exact absurd (hp.inj e4) (n2 j)
    · rfl
  have back : ∀ j, G.Adj (c i j) (c i (j - 1)) := fun j => by
    have := hp.adj (j - 1); rw [sub_add_cancel] at this; exact this.symm
  have e3 : ({p ∈ P | Contains (c i) p.1 p.2.1 p.2.2} : Finset _) = (J ×ˢ univ).image g := by
    ext ⟨u, v, w⟩
    simp only [P, J, mem_filter, mem_univ, true_and, mem_image, mem_product, and_true, Prod.exists]
    constructor
    · rintro ⟨⟨⟨a1, a2⟩, ⟨a3, a4⟩, a5⟩, j, rfl, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
      · exact ⟨j, true, ⟨a2, a4⟩, rfl⟩
      · exact ⟨j, false, ⟨a4, a2⟩, rfl⟩
    · rintro ⟨j, b, ⟨a1, a2⟩, e⟩
      cases b
      · simp only [g, Bool.false_eq_true, ↓reduceIte, Prod.mk.injEq] at e
        obtain ⟨rfl, rfl, rfl⟩ := e
        exact ⟨⟨⟨hp.adj j, a2⟩, ⟨back j, a1⟩, fun e => n2 j (hp.inj e).symm⟩, j, rfl, .inr ⟨rfl, rfl⟩⟩
      · simp only [g, ↓reduceIte, Prod.mk.injEq] at e
        obtain ⟨rfl, rfl, rfl⟩ := e
        exact ⟨⟨⟨back j, a1⟩, ⟨hp.adj j, a2⟩, fun e => n2 j (hp.inj e)⟩, j, rfl, .inl ⟨rfl, rfl⟩⟩
  rw [e3, card_image_of_injective _ gi, card_product, card_univ, Fintype.card_bool]
  rcases none_or_three (fun j => s (c i j)) (hs _ hp) with e | e
  · have : #J = 0 := e
    rw [this]; norm_num
  · have : #J = 3 := e
    rw [this]

/-- A cover: `f` maps the neighbours of `v` one-to-one onto the neighbours of `f v`. -/
structure IsCover (H : SimpleGraph W) (G : SimpleGraph V) (f : W → V) (n : ℕ) : Prop where
  hom : ∀ u v, H.Adj u v → G.Adj (f u) (f v)
  nbr : ∀ u y, G.Adj (f u) y → ∃! v, H.Adj u v ∧ f v = y
  fibre : ∀ y, #{u | f u = y} = n

/-- **Covers.** If the count excludes `l` prime to 3 for `G`, it does so for every cover of `G` of
degree prime to 3. -/
theorem cover_three_dvd {G : SimpleGraph V} [DecidableRel G.Adj] {H : SimpleGraph W} {f : W → V}
    {n : ℕ} (hf : IsCover H G f n) (hn : ¬3 ∣ n) (s : V → Bool) (hs : NoSingle G s)
    (hT : ¬3 ∣ ∑ v, across G s v * (across G s v - 1)) (c : ι → ZMod 5 → W) (l : ℕ)
    (h : IsSystem H c l) : 3 ∣ l := by
  classical
  have inj : ∀ u v w, H.Adj u v → H.Adj u w → f v = f w → v = w := fun u v w h1 h2 e =>
    (hf.nbr u (f w) (hf.hom _ _ h2)).unique ⟨h1, e⟩ ⟨h2, rfl⟩
  have hs' : NoSingle H fun v => s (f v) := by
    intro d hd
    refine hs (fun j => f (d j)) ⟨?_, fun j => hf.hom _ _ (hd.adj j)⟩
    have a1 : ∀ j, f (d j) ≠ f (d (j + 1)) := fun j => (hf.hom _ _ (hd.adj j)).ne
    have a2 : ∀ j, f (d j) ≠ f (d (j + 2)) := fun j e => by
      have h1 := hd.adj (j + 1)
      rw [add_assoc, show (1 : ZMod 5) + 1 = 2 by rfl] at h1
      have h2 := hd.inj (inj _ _ _ (hd.adj j).symm h1 e)
      have h3 : ∀ j : ZMod 5, j ≠ j + 2 := by decide
      exact h3 j h2
    intro i j e
    have : ∀ i j : ZMod 5, i = j ∨ j = i + 1 ∨ j = i + 2 ∨ i = j + 1 ∨ i = j + 2 := by decide
    rcases this i j with h | rfl | rfl | rfl | rfl
    · exact h
    · exact absurd e (a1 _)
    · exact absurd e (a2 _)
    · exact absurd e.symm (a1 _)
    · exact absurd e.symm (a2 _)
  have e1 : ∀ u, across H (fun v => s (f v)) u = across G s (f u) := by
    intro u
    refine card_bij (fun v _ => f v) ?_ ?_ ?_
    · intro v hv
      simp only [mem_filter, mem_univ, true_and] at hv ⊢
      exact ⟨hf.hom _ _ hv.1, hv.2⟩
    · intro v hv w hw e
      simp only [mem_filter, mem_univ, true_and] at hv hw
      exact inj _ _ _ hv.1 hw.1 e
    · intro y hy
      simp only [mem_filter, mem_univ, true_and] at hy
      obtain ⟨v, ⟨h1, rfl⟩, -⟩ := hf.nbr u y hy.1
      exact ⟨v, by simp only [mem_filter, mem_univ, true_and]; exact ⟨h1, hy.2⟩, rfl⟩
  have e2 := three_dvd H (fun v => s (f v)) hs' c l h
  simp only [e1] at e2
  have e3 : ∑ u, across G s (f u) * (across G s (f u) - 1)
      = n * ∑ v, across G s v * (across G s v - 1) := by
    rw [← sum_fiberwise (g := f), mul_sum]
    refine sum_congr rfl fun y _ => ?_
    rw [sum_congr rfl fun u hu => by rw [(mem_filter.1 hu).2], sum_const, hf.fibre, smul_eq_mul]
  rw [e3] at e2
  have e4 : 3 ∣ l * (n * ∑ v, across G s v * (across G s v - 1)) := Dvd.dvd.trans (by norm_num) e2
  have p3 := Nat.prime_three
  rcases p3.dvd_mul.1 e4 with h | h
  · exact h
  · rcases p3.dvd_mul.1 h with h | h
    · exact absurd h hn
    · exact absurd h hT

/-- To have a system it is enough that every path lies in at least `l` members, if the numbers fit. -/
theorem system_of_le (G : SimpleGraph V) [DecidableRel G.Adj] (c : ι → ZMod 5 → V) (l : ℕ)
    (hp : ∀ i, IsPentagon G (c i))
    (hc : ∀ v u w, G.Adj v u → G.Adj v w → u ≠ w → l ≤ #{i | Contains (c i) u v w})
    (hn : 10 * Fintype.card ι ≤ l * ∑ v, G.degree v * (G.degree v - 1)) : IsSystem G c l := by
  classical
  let P : Finset (V × V × V) := univ.filter fun p => G.Adj p.1 p.2.1 ∧ G.Adj p.1 p.2.2 ∧ p.2.1 ≠ p.2.2
  have cP : #P = ∑ v, G.degree v * (G.degree v - 1) := by
    rw [card_eq_sum_card_fiberwise (f := fun p : V × V × V => p.1) (t := univ) (by simp)]
    refine sum_congr rfl fun v _ => ?_
    rw [Nat.mul_sub, mul_one, ← G.card_neighborFinset_eq_degree, ← offDiag_card]
    refine card_bij (fun p _ => p.2) ?_ ?_ ?_
    · rintro ⟨v', u, w⟩ hp
      simp only [P, mem_filter, mem_univ, true_and] at hp
      obtain ⟨h, rfl⟩ := hp
      simpa using h
    · rintro ⟨v', p⟩ hp ⟨v'', p'⟩ hp' e
      simp only [P, mem_filter, mem_univ, true_and] at hp hp'
      exact Prod.ext (hp.2.trans hp'.2.symm) e
    · rintro ⟨u, w⟩ hp
      exact ⟨(v, u, w), by simpa [P] using hp, rfl⟩
  have up : ∀ i, #{p ∈ P | Contains (c i) p.2.1 p.1 p.2.2} ≤ 10 := by
    intro i
    let g : ZMod 5 × Bool → V × V × V := fun q =>
      if q.2 then (c i q.1, c i (q.1 - 1), c i (q.1 + 1)) else (c i q.1, c i (q.1 + 1), c i (q.1 - 1))
    have : ({p ∈ P | Contains (c i) p.2.1 p.1 p.2.2} : Finset _) ⊆ univ.image g := by
      rintro ⟨v, u, w⟩ hp
      obtain ⟨j, rfl, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ := (mem_filter.1 hp).2
      · exact mem_image.2 ⟨(j, true), mem_univ _, rfl⟩
      · exact mem_image.2 ⟨(j, false), mem_univ _, rfl⟩
    exact (card_le_card this).trans card_image_le
  have e2 : ∑ p ∈ P, #{i | Contains (c i) p.2.1 p.1 p.2.2}
      = ∑ i, #{p ∈ P | Contains (c i) p.2.1 p.1 p.2.2} := by
    simp only [card_filter]
    rw [sum_comm]
  have lo : ∀ p ∈ P, l ≤ #{i | Contains (c i) p.2.1 p.1 p.2.2} := by
    rintro ⟨v, u, w⟩ hp
    simp only [P, mem_filter, mem_univ, true_and] at hp
    exact hc v u w hp.1 hp.2.1 hp.2.2
  have tot : ∑ p ∈ P, #{i | Contains (c i) p.2.1 p.1 p.2.2} ≤ ∑ p ∈ P, l := by
    rw [e2, sum_const, smul_eq_mul, mul_comm, cP]
    refine le_trans (sum_le_sum fun i _ => up i) ?_
    rw [sum_const, card_univ, smul_eq_mul, mul_comm]; exact hn
  have eq := (sum_eq_sum_iff_of_le lo).1 (le_antisymm (sum_le_sum lo) tot)
  exact ⟨hp, fun u v w h1 h2 h3 =>
    (eq (v, u, w) (by simp only [P, mem_filter, mem_univ, true_and]; exact ⟨h1, h2, h3⟩)).symm⟩

/-! ### Pieces -/

/-- The path `u - v - w` lies in the copy `f` of `F`. -/
def InCopy {F : SimpleGraph W} {G : SimpleGraph V} (f : F →g G) (u v w : V) : Prop :=
  ∃ a b d, F.Adj b a ∧ F.Adj b d ∧ f a = u ∧ f b = v ∧ f d = w

open Classical in
/-- If every path of `G` lies in exactly `l` of the copies `f i` of `F`, and `F` has an `m`-fold
system, then `G` has an `lm`-fold system. -/
theorem compose {F : SimpleGraph W} {G : SimpleGraph V} {κ : Type} [Fintype κ] (f : ι → F →g G)
    (fi : ∀ i, Function.Injective (f i)) (l m : ℕ)
    (hf : ∀ u v w, G.Adj v u → G.Adj v w → u ≠ w →
      #{i | InCopy (f i) u v w} = l)
    (c : κ → ZMod 5 → W) (hc : IsSystem F c m) :
    IsSystem G (fun (p : ι × κ) j => f p.1 (c p.2 j)) (l * m) := by
  classical
  refine ⟨fun p => ⟨(fi _).comp (hc.pent _).inj, fun j => (f _).map_adj ((hc.pent _).adj j)⟩, ?_⟩
  intro u v w h1 h2 h3
  rw [card_filter, Fintype.sum_prod_type, ← hf u v w h1 h2 h3, card_filter, sum_mul]
  refine sum_congr rfl fun i _ => ?_
  rw [← card_filter]
  split_ifs with h
  · obtain ⟨a, b, d, k1, k2, rfl, rfl, rfl⟩ := h
    rw [one_mul, ← hc.cover a b d k1 k2 fun e => h3 (by rw [e])]
    congr 1; ext k
    simp only [Contains, (fi i).eq_iff]
  · rw [zero_mul, card_eq_zero, filter_eq_empty_iff]
    rintro k - ⟨j, rfl, hj⟩
    have a1 := (hc.pent k).adj j
    have a2 := (hc.pent k).adj (j - 1)
    rw [sub_add_cancel] at a2
    rcases hj with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact h ⟨_, _, _, a2.symm, a1, rfl, rfl, rfl⟩
    · exact h ⟨_, _, _, a1, a2.symm, rfl, rfl, rfl⟩

end Pentagons

/-
The Hoffman-Singleton graph has no system of 5-cycles (paper 14), and neither have its covers of degree
prime to 3.
-/
import PentagonSystems.Systems

open Finset

set_option synthInstance.maxHeartbeats 400000
set_option synthInstance.maxSize 1024
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace Pentagons

variable {V W ι : Type} [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W] [Fintype ι]

/-! ### The Hoffman-Singleton graph -/

/-- Robertson's construction. Points `(false, x, y)` and lines `(true, m, b)`. -/
abbrev HV := Bool × ZMod 5 × ZMod 5

def hsAdj (u v : HV) : Bool :=
  match u, v with
  | (false, x, y), (false, x', y') => x = x' && (y' = y + 1 || y = y' + 1)
  | (true, x, y), (true, x', y') => x = x' && (y' = y + 2 || y = y' + 2)
  | (false, x, y), (true, m, b) => b = m * x + y
  | (true, m, b), (false, x, y) => b = m * x + y

def hs : SimpleGraph HV where
  Adj u v := hsAdj u v = true
  symm := ⟨by decide +kernel⟩
  loopless := ⟨by decide +kernel⟩

instance : DecidableRel hs.Adj := fun u v => inferInstanceAs (Decidable (hsAdj u v = true))

/-- It is the Moore graph of degree 7: 50 vertices, no triangles, and exactly one common neighbour
for any two vertices that are not adjacent. -/
theorem hs_srg : hs.IsSRGWith 50 7 0 1 where
  card := by decide +kernel
  regular := by unfold SimpleGraph.IsRegularOfDegree; decide +kernel
  of_adj := by decide +kernel
  of_not_adj := by
    have : ∀ u v : HV, u ≠ v → ¬hs.Adj u v → Fintype.card (hs.commonNeighbors u v) = 1 := by
      decide +kernel
    exact fun u v h => this u v h

theorem hs_noSingle : NoSingle hs Prod.fst := by
  have k1 : ∀ a b : HV, (hs.Adj a b ∧ a.1 = b.1) → ∀ c, (hs.Adj b c ∧ b.1 = c.1 ∧ a ≠ c) →
      ∀ d, (hs.Adj c d ∧ c.1 = d.1 ∧ b ≠ d) → a.1 = d.1 ∧ a.2.1 = d.2.1 ∧ a ≠ d := by
    decide +kernel
  have k2 : ∀ x a : HV, (hs.Adj x a ∧ a.1 ≠ x.1) → ∀ d, (hs.Adj d x ∧ d.1 ≠ x.1) →
      a.2.1 = d.2.1 → a = d := by decide +kernel
  have bb : ∀ p q r : Bool, p ≠ r → q ≠ r → p = q := by decide
  have key : ∀ x a, (hs.Adj x a ∧ a.1 ≠ x.1) → ∀ b, (hs.Adj a b ∧ b.1 ≠ x.1) →
      ∀ c, (hs.Adj b c ∧ c.1 ≠ x.1 ∧ a ≠ c) → ∀ d, (hs.Adj c d ∧ d.1 ≠ x.1 ∧ b ≠ d) →
      ¬hs.Adj d x := by
    intro x a ha b hb c hc d hd h
    obtain ⟨-, h1, h2⟩ := k1 a b ⟨hb.1, bb _ _ _ ha.2 hb.2⟩ c ⟨hc.1, bb _ _ _ hb.2 hc.2.1, hc.2.2⟩ d
      ⟨hd.1, bb _ _ _ hc.2.1 hd.2.1, hd.2.2⟩
    exact h2 (k2 x a ha d ⟨h, hd.2.1⟩ h1)
  intro c hc j
  by_contra hn
  push Not at hn
  have ne : ∀ i k : ZMod 5, i ≠ k → c i ≠ c k := fun i k h e => h (hc.inj e)
  have s : ∀ i, c (j + i + 1) = c (j + (i + 1)) := fun i => by rw [add_assoc]
  have d1 : ∀ i : ZMod 5, i ≠ 0 → j + i ≠ j := fun i hi => by simpa using hi
  have a1 := hc.adj j
  have a2 := hc.adj (j + 1)
  have a3 := hc.adj (j + 2)
  have a4 := hc.adj (j + 3)
  have a5 := hc.adj (j + 4)
  rw [s] at a2 a3 a4 a5
  rw [show j + (4 + 1) = j by rw [show (4 : ZMod 5) + 1 = 0 by rfl, add_zero]] at a5
  have b1 : j + 1 ≠ j + (2 + 1) := fun e => absurd (add_left_cancel e) (by decide)
  have b2 : j + (1 + 1) ≠ j + (3 + 1) := fun e => absurd (add_left_cancel e) (by decide)
  exact key _ _ ⟨a1, hn _ (d1 1 (by decide))⟩ _ ⟨a2, hn _ (d1 _ (by decide))⟩ _
    ⟨a3, hn _ (d1 _ (by decide)), ne _ _ b1⟩ _ ⟨a4, hn _ (d1 _ (by decide)), ne _ _ b2⟩ a5

theorem hs_across : ∑ v, across hs Prod.fst v * (across hs Prod.fst v - 1) = 1000 := by
  decide +kernel

/-- **If every path of the Hoffman-Singleton graph lies in exactly `l` members, then 3 divides `l`.** -/
theorem hs_three_dvd (c : ι → ZMod 5 → HV) (l : ℕ) (h : IsSystem hs c l) : 3 ∣ l := by
  have := three_dvd hs Prod.fst hs_noSingle c l h
  rw [hs_across] at this; omega

/-- **No cover of the Hoffman-Singleton graph of degree prime to 3 is polygonal**, and an `l`-fold
system on it needs 3 to divide `l`. -/
theorem hs_cover {H : SimpleGraph W} {f : W → HV} {n : ℕ} (hf : IsCover H hs f n) (hn : ¬3 ∣ n)
    (c : ι → ZMod 5 → W) (l : ℕ) (h : IsSystem H c l) : 3 ∣ l :=
  cover_three_dvd hf hn Prod.fst hs_noSingle (by rw [hs_across]; norm_num) c l h

/-! ### Petersen subgraphs -/

/-- Six 5-cycles of the Petersen graph: the inner one, and five that use two spokes. -/
def petersenCyc : Option (ZMod 5) → ZMod 5 → ZMod 5 × Bool
  | none, j => (2 * j, true)
  | some i, j => ![(i, false), (i + 1, false), (i + 2, false), (i + 2, true), (i, true)] j

theorem petersen_system : IsSystem petersen petersenCyc 1 := by
  refine ⟨fun i => ⟨?_, ?_⟩, ?_⟩
  · revert i; decide +kernel
  · revert i; decide +kernel
  · decide +kernel

open Classical in
/-- **The Hoffman-Singleton graph has no set of Petersen subgraphs with every path in exactly one**,
and for exactly `l` members 3 must divide `l`. -/
theorem hs_petersens (f : ι → petersen →g hs) (fi : ∀ i, Function.Injective (f i)) (l : ℕ)
    (hf : ∀ u v w, hs.Adj v u → hs.Adj v w → u ≠ w →
      #{i | InCopy (f i) u v w} = l) :
    3 ∣ l := by
  have h := hs_three_dvd _ _ (compose f fi l 1 hf _ petersen_system)
  rwa [mul_one] at h

/-- The position of a vertex in a list. -/
def num (v : HV) : ℕ := (if v.1 then 25 else 0) + 5 * v.2.1.val + v.2.2.val

/-- The neighbours of a vertex, in a fixed order. -/
def nbr (v : HV) (p : Fin 7) : HV :=
  if p.val < 2 then (v.1, v.2.1, v.2.2 + (if p.val = 0 then 1 else -1) * (if v.1 then 2 else 1))
  else if v.1 then (false, ((p.val - 2 : ℕ) : ZMod 5), v.2.2 - ((p.val - 2 : ℕ) : ZMod 5) * v.2.1)
  else (true, ((p.val - 2 : ℕ) : ZMod 5), ((p.val - 2 : ℕ) : ZMod 5) * v.2.1 + v.2.2)

theorem nbr_all : ∀ v u : HV, hs.Adj v u → ∃ p, nbr v p = u := by decide +kernel

end Pentagons

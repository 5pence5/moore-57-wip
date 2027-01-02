import Mathlib
/-! # Moore graphs of diameter two, pentagons and far vertices -/
set_option linter.unusedSectionVars false
namespace HSUnique

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- A Moore graph of diameter two and degree `k`: `k`-regular, adjacent vertices have no common
neighbour, distinct nonadjacent vertices have exactly one. -/
structure Moore (G : SimpleGraph V) [DecidableRel G.Adj] (k : ℕ) : Prop where
  regular : G.IsRegularOfDegree k
  tri : ∀ {x y z}, G.Adj x y → G.Adj y z → G.Adj z x → False
  ex : ∀ {p q}, p ≠ q → ¬ G.Adj p q → ∃ w, G.Adj w p ∧ G.Adj w q
  uniq : ∀ {p q w w'}, p ≠ q → G.Adj w p → G.Adj w q → G.Adj w' p → G.Adj w' q → w = w'

variable {G : SimpleGraph V} [DecidableRel G.Adj] {k : ℕ}

/-- A closed walk of length five. In a Moore graph this is a pentagon (`Pent.ne`). -/
structure Pent (G : SimpleGraph V) (c0 c1 c2 c3 c4 : V) : Prop where
  h01 : G.Adj c0 c1
  h12 : G.Adj c1 c2
  h23 : G.Adj c2 c3
  h34 : G.Adj c3 c4
  h40 : G.Adj c4 c0

/-- `x` is not adjacent to any of the five vertices. It then differs from all of them too. -/
def Far (G : SimpleGraph V) (c0 c1 c2 c3 c4 x : V) : Prop :=
  ¬ G.Adj x c0 ∧ ¬ G.Adj x c1 ∧ ¬ G.Adj x c2 ∧ ¬ G.Adj x c3 ∧ ¬ G.Adj x c4

instance (c0 c1 c2 c3 c4 x : V) : Decidable (Far G c0 c1 c2 c3 c4 x) := by
  unfold Far; infer_instance

/-- The pentagon `c` and the further neighbour `p` of `c0` lie in a common Petersen graph: the
inner pentagram through `p` closes. -/
def Closed (G : SimpleGraph V) (c1 c2 c3 c4 p : V) : Prop :=
  ∃ x1 x2 x3 x4, G.Adj x1 c1 ∧ G.Adj x2 c2 ∧ G.Adj x3 c3 ∧ G.Adj x4 c4 ∧
    G.Adj p x2 ∧ G.Adj x2 x4 ∧ G.Adj x4 x1 ∧ G.Adj x1 x3 ∧ G.Adj x3 p

instance (c1 c2 c3 c4 p : V) : Decidable (Closed G c1 c2 c3 c4 p) := by
  unfold Closed; infer_instance

theorem Pent.rot {c0 c1 c2 c3 c4 : V} (h : Pent G c0 c1 c2 c3 c4) : Pent G c1 c2 c3 c4 c0 :=
  ⟨h.h12, h.h23, h.h34, h.h40, h.h01⟩

theorem Pent.refl {c0 c1 c2 c3 c4 : V} (h : Pent G c0 c1 c2 c3 c4) : Pent G c0 c4 c3 c2 c1 :=
  ⟨h.h40.symm, h.h34.symm, h.h23.symm, h.h12.symm, h.h01.symm⟩

theorem far_rot {c0 c1 c2 c3 c4 x : V} : Far G c1 c2 c3 c4 c0 x ↔ Far G c0 c1 c2 c3 c4 x := by
  unfold Far; tauto

theorem far_refl {c0 c1 c2 c3 c4 x : V} : Far G c0 c4 c3 c2 c1 x ↔ Far G c0 c1 c2 c3 c4 x := by
  unfold Far; tauto

namespace Moore
variable (hG : Moore G k)
include hG

open Classical in
/-- common neighbour (junk value when there is none) -/
noncomputable def cn (p q : V) : V :=
  if h : p ≠ q ∧ ¬ G.Adj p q then (hG.ex h.1 h.2).choose else p

theorem cn_spec {p q : V} (h : p ≠ q) (h' : ¬ G.Adj p q) :
    G.Adj (hG.cn p q) p ∧ G.Adj (hG.cn p q) q := by
  rw [cn, dite_eq_left ⟨h, h'⟩]; exact (hG.ex h h').choose_spec

theorem cn_eq {p q w : V} (h : p ≠ q) (h1 : G.Adj w p) (h2 : G.Adj w q) : hG.cn p q = w :=
  have h' := hG.cn_spec h (fun e => hG.tri h1 e h2.symm)
  hG.uniq h h'.1 h'.2 h1 h2

end Moore
end HSUnique

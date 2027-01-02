import Mathlib
/-! # Moore graphs of diameter two -/
namespace DistanceRegular

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- A Moore graph of diameter two and degree `k`, in working form: `k`-regular,
adjacent vertices have no common neighbour, distinct nonadjacent vertices have exactly one. -/
structure Moore (G : SimpleGraph V) [DecidableRel G.Adj] (k : ℕ) : Prop where
  regular : G.IsRegularOfDegree k
  tri : ∀ {x y z}, G.Adj x y → G.Adj y z → G.Adj z x → False
  ex : ∀ {p q}, p ≠ q → ¬ G.Adj p q → ∃ w, G.Adj w p ∧ G.Adj w q
  uniq : ∀ {p q w w'}, p ≠ q → G.Adj w p → G.Adj w q → G.Adj w' p → G.Adj w' q → w = w'

end DistanceRegular

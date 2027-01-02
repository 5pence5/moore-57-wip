import Countable.Tiles
/-! # A new graph from sixteen tiles on a torus

Corners are 0 to 15 (the points of a 4 by 4 grid that wraps around), and tile `t` has the middle edge `16 + t, 32 + t`.
A computer search found none of the graphs of Heawood, Pappus, Möbius–Kantor and Desargues inside this graph. That search is not part of this proof. -/
set_option maxRecDepth 20000
namespace Countable
open Finset

/-- The corners of the tiles. -/
def torusCorners : Fin 16 → Fin 4 → Fin 48 := ![![0, 4, 5, 1], ![5, 6, 2, 1], ![2, 6, 7, 3], ![7, 4, 0, 3], ![8, 9, 5, 4], ![5, 9, 10, 6], ![10, 11, 7, 6], ![7, 11, 8, 4], ![8, 12, 13, 9], ![13, 14, 10, 9], ![10, 14, 15, 11], ![15, 12, 8, 11], ![0, 1, 13, 12], ![13, 1, 2, 14], ![2, 3, 15, 14], ![15, 3, 0, 12]]
def torusGraph : SimpleGraph (Fin 48) := ofList [(0,16),(5,16),(4,32),(1,32),(16,32),(5,17),(2,17),(6,33),(1,33),(17,33),(2,18),(7,18),(6,34),(3,34),(18,34),(7,19),(0,19),(4,35),(3,35),(19,35),(8,20),(5,20),(9,36),(4,36),(20,36),(5,21),(10,21),(9,37),(6,37),(21,37),(10,22),(7,22),(11,38),(6,38),(22,38),(7,23),(8,23),(11,39),(4,39),(23,39),(8,24),(13,24),(12,40),(9,40),(24,40),(13,25),(10,25),(14,41),(9,41),(25,41),(10,26),(15,26),(14,42),(11,42),(26,42),(15,27),(8,27),(12,43),(11,43),(27,43),(0,28),(13,28),(1,44),(12,44),(28,44),(13,29),(2,29),(1,45),(14,45),(29,45),(2,30),(15,30),(3,46),(14,46),(30,46),(15,31),(0,31),(3,47),(12,47),(31,47)] (by decide)
instance : DecidableRel torusGraph.Adj := inferInstanceAs (DecidableRel (ofList _ _).Adj)
theorem torusGraph_noFour : NoFour torusGraph := ofList_noFour (by decide +kernel)

def torusTiles : Tiles (Fin 48) (Fin 16) torusGraph where
  c := torusCorners
  P t := ⟨16 + t.val, by omega⟩
  Q t := ⟨32 + t.val, by omega⟩
  o := 0
  p0 := by decide +kernel
  p2 := by decide +kernel
  q1 := by decide +kernel
  q3 := by decide +kernel
  pq := by decide +kernel
  pc := by decide +kernel
  ne := by decide +kernel
  once := by decide +kernel
  sides := by decide +kernel

/-- **The graph of sixteen tiles on a torus is not countable.** -/
theorem torusGraph_not_countable : ¬ IsCountable torusGraph := tiles_not_countable torusGraph_noFour ⟨SimpleGraph.Copy.id _⟩ torusTiles

end Countable

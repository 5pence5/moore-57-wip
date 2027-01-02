import PlanarSwap

#print axioms PlanarSwap.crossing
#print axioms PlanarSwap.pentagon_formula
#print axioms PlanarSwap.pent_moore
#print axioms PlanarSwap.swap_formula

/-- The definition is not empty: the pentagon is a Moore graph of degree 2. -/
example : PlanarSwap.Moore (SimpleGraph.cycleGraph 5) 2 where
  tri := by decide
  quad := by decide
  deg := by decide
  diam := by decide

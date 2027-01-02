import Rigidity

#print axioms Rigidity.rigidity
#print axioms Rigidity.isomorphic
#print axioms Rigidity.gap
#print axioms Rigidity.lost_swap
#print axioms Rigidity.near_automorphism
#print axioms Rigidity.block
#print axioms Rigidity.pair_lemma
#print axioms Rigidity.flow
#print axioms Rigidity.half
#print axioms Rigidity.large

/-- The definition is not empty: the pentagon is a Moore graph of degree 2. -/
example : Rigidity.Moore (SimpleGraph.cycleGraph 5) 2 where
  tri := by decide
  quad := by decide
  deg := by decide
  diam := by decide

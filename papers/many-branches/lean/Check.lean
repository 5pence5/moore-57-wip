import Power
open Power
#print axioms power_branches
#check @power_branches
example : HasBranches 4 (4 ^ 16 + 1) := power_branches 2 16 4 le_rfl le_rfl le_rfl

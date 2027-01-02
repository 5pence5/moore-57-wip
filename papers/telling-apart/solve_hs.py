"""Smallest locating-dominating set of the Hoffman-Singleton graph: 12. Needs NumPy and ortools.

Not part of check.py. Took one to four minutes on four cores; the time varies between runs."""
import sys
from ortools.sat.python import cp_model
from check_apart import hs

A=hs(); n=50; m=cp_model.CpModel(); x=[m.NewBoolVar(str(i)) for i in range(n)]
for u in range(n):
    for v in range(u): m.AddBoolOr([x[w] for w in range(n) if w in (u,v) or A[u][w]!=A[v][w]])
    m.AddBoolOr([x[w] for w in range(n) if w==u or A[u][w]])
m.Add(sum(x)<=12)                       # the construction gives 12
m.Minimize(sum(x))
s=cp_model.CpSolver(); s.parameters.num_workers=8
s.parameters.max_time_in_seconds=float(sys.argv[1]) if len(sys.argv)>1 else 3600
status=s.Solve(m); print(s.StatusName(status),s.ObjectiveValue(),"after",round(s.WallTime()),"seconds")
assert status==cp_model.OPTIMAL and s.ObjectiveValue()==12

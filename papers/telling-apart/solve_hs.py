"""Smallest locating-dominating set of the Hoffman-Singleton graph. Needs NumPy and ortools.

Not part of check.py. Takes up to a few minutes."""
from ortools.sat.python import cp_model
from check_apart import hs

A=hs(); n=50; m=cp_model.CpModel(); x=[m.NewBoolVar(str(i)) for i in range(n)]
for u in range(n):
    m.AddBoolOr([x[w] for w in range(n) if w==u or A[u][w]])
    for v in range(u): m.AddBoolOr([x[w] for w in range(n) if w in (u,v) or A[u][w]!=A[v][w]])
m.Minimize(sum(x)); s=cp_model.CpSolver(); s.parameters.max_time_in_seconds=600
status=s.Solve(m); print(s.StatusName(status),int(s.ObjectiveValue()))
assert status==cp_model.OPTIMAL and s.ObjectiveValue()==12

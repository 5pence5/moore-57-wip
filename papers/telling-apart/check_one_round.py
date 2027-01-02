"""Largest class left after one round of 2k-2-r probes (two neighbourhoods) in the Hoffman-Singleton graph, and the lower bound."""
import numpy as np
from collections import Counter
V=[(t,i,j) for t in (0,1) for i in range(5) for j in range(5)]
def adj(u,v):
    if u[0]==v[0]: return u[1]==v[1] and (u[2]-v[2])%5 in ((1,4) if u[0]==0 else (2,3))
    if u[0]: u,v=v,u
    return (u[1]*v[1]+u[2]-v[2])%5==0
A=np.array([[adj(u,v) for v in V] for u in V]); k=7
assert (A.sum(0)==k).all() and ((A.astype(int)@A+A)==6*np.eye(50)+1).all()
def lower(k,r):
    s=0
    while s*s+2*k*(k*k+1-r)>(k*k+3*k+1+r*(k-1))*s: s+=1
    return s
a=0;b=int(np.flatnonzero(A[a])[0])
rows=[x for x in np.flatnonzero(A[a]) if x!=b]; cols=[x for x in np.flatnonzero(A[b]) if x!=a]
for t in range(0,k-1):
    S=rows+cols[:t]; r=max(Counter(tuple(A[v,S]) for v in range(50) if v not in S).values())
    assert r==(k if t==0 else k-1-t); print("probes",len(S),"largest class",r,"lower bound",lower(k,r))
print("k=57:",[(r,lower(57,r),111+1-r if r<56 else 56) for r in (1,2,10,20,28,40,55,57)])

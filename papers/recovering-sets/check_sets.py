"""Test of the set theorem on m sets: for every maximal family of types T -> T' (subsets of an
m-set, intersection sizes kept) with no set in common, maximise n subject to every old set
having weight >= n and every two old sets meeting in weight <= 1.  The theorem says n <= (m+2)/2."""
import sys,itertools,networkx as nx,numpy as np
from scipy.optimize import linprog
m=int(sys.argv[1]); lim=int(sys.argv[2]) if len(sys.argv)>2 else 10**9
pc=lambda x:bin(x).count('1')
P=[(a,b) for a in range(1,2**m) for b in range(1,2**m) if pc(a)==pc(b)]
G=nx.Graph(); G.add_nodes_from(P)
for p,q in itertools.combinations(P,2):
    if pc(p[0]&q[0])==pc(p[1]&q[1]): G.add_edge(p,q)
best=0;cnt=0;common=0;hist={};seen=set()
def key(C):   # columns up to order on both sides (cheap canonical form)
    return None
for C in nx.find_cliques(G):
    col=lambda s,i:tuple((c[s]>>i)&1 for c in C)
    old=[col(0,i) for i in range(m)];new=[col(1,i) for i in range(m)]
    if any(any(c) and c in new for c in old) : common+=1; continue
    if not all(any(c) for c in old): continue
    cnt+=1
    X=np.array(old)  # m x types
    k=tuple(sorted(map(tuple,X.T.tolist())))
    if k in seen: continue
    seen.add(k)
    N=X.shape[1]
    A=[list(-X[i])+[1] for i in range(m)]+[list(X[i]*X[j])+[0] for i in range(m) for j in range(i)]
    b=[0]*m+[1]*(m*(m-1)//2)
    r=linprog([0]*N+[-1],A_ub=A,b_ub=b); v=-r.fun
    hist[round(v,3)]=hist.get(round(v,3),0)+1; best=max(best,v)
    if cnt>lim: print("stopped at limit");break
print("m",m,"families without a common set",cnt,"with",common,"largest n/M",round(best,6),"allowed",(m+2)/2,sorted(hist.items())[-4:])

# The examples of paper 44.
# Lines of PG(3,q): stars of points against planes. Same pairs, blocks of size q^2+q+1, q+1 at each line,
# also the version with a fixed line (blocks of size q^2), and M-fold copies.
from itertools import product,combinations
from collections import Counter
def check(q):
    V=[v for v in product(range(q),repeat=4) if any(v) and next(c for c in v if c)==1]
    idx={v:i for i,v in enumerate(V)}
    def n(v):
        c=next(c for c in v if c);i=pow(c,-1,q);return tuple(x*i%q for x in v)
    L=set()
    for a,b in combinations(V,2):
        L.add(frozenset([idx[a]]+[idx[n(tuple((x*c+y)%q for x,y in zip(a,b)))] for c in range(q)]))
    L=sorted(map(sorted,L));LS=[set(l) for l in L]
    planes=[{i for i,v in enumerate(V) if sum(a*b for a,b in zip(h,v))%q==0} for h in V]
    def pairs(F):
        c=Counter()
        for f in F:
            for p in combinations(sorted(f),2):c[p]+=1
        return c
    def rep(T,U,name,size):
        assert pairs(T)==pairs(U) and not set(map(frozenset,T))&set(map(frozenset,U))
        m=Counter(x for f in T for x in f);assert m==Counter(x for f in U for x in f)
        assert set(m.values())=={q+1} and {len(f) for f in T+U}=={size}
        print("q",q,name,"block sizes",{len(f) for f in T+U},"at each point",set(m.values()),"blocks",len(T),"points",len(m))
    T=[{i for i,l in enumerate(LS) if p in l} for p in range(len(V))]
    U=[{i for i,l in enumerate(LS) if l<=P} for P in planes]
    rep(T,U,"all lines",q*q+q+1)
    M=2;rep([{(i,c) for i in f for c in range(M)} for f in T],[{(i,c) for i in f for c in range(M)} for f in U],"doubled",2*(q*q+q+1))
    l0=LS[0];sk={i for i,l in enumerate(LS) if not l&l0}
    rep([T[p]&sk for p in range(len(V)) if p not in l0],[u&sk for u,P in zip(U,planes) if not l0<=P],"skew to a line",q*q)
for q in(2,3):check(q)
# Heawood graph: one edge moved at every vertex gives another generalised hexagon of order (1,2)
def hea(d):return {frozenset((i,(i+(d if i%2==0 else -d))%14)) for i in range(14)}|{frozenset((i,(i+1)%14)) for i in range(14)}
def girth6diam3(E):
    N={i:[j for j in range(14) if frozenset((i,j)) in E] for i in range(14)}
    for v in N:
        B=[{v}];seen={v}
        while len(seen)<14:
            B.append({w for u in B[-1] for w in N[u]}-seen);seen|=B[-1]
        if [len(b) for b in B]!=[1,3,6,4] or any(len(n)!=3 for n in N.values()):return False
    return True
A,B=hea(5),hea(-5);moved={sum(i in e for e in A-B) for i in range(14)}
assert girth6diam3(A) and girth6diam3(B) and moved=={1};print("Heawood: both are hexagons, edges changed at a vertex",moved)
# two Fano planes that share exactly the three lines on the point 0
F=[{0,1,2},{0,3,4},{0,5,6},{1,3,5},{1,4,6},{2,3,6},{2,4,5}]
T=[f for f in F if 0 not in f]
U=[set(u) for u in combinations(range(1,7),3) if not any(len(set(u)&f)==2 for f in F if 0 in f) and set(u) not in T]
G=[f for f in F if 0 in f]+U
for H in(F,G):assert len(H)==7 and all(sum({a,b}<=g for g in H)==1 for a,b in combinations(range(7),2))
moved=[sum(p in t for t in T) for p in range(7)];assert moved==[0]+[2]*6;print("Fano: both are planes, lines changed at a point",moved)
print("all checks passed")

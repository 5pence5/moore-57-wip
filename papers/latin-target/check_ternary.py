"""Plays the three-round strategy of Theorem 1.4 on (Z/3)^k. Arguments: k (3) and the number of last rounds to play (all)."""
import sys,itertools,random
from collections import defaultdict
k=int(sys.argv[1]) if len(sys.argv)>1 else 3; V=list(itertools.product(range(3),repeat=k))
ad=lambda *a:tuple(sum(t)%3 for t in zip(*a)); mu=lambda c,a:tuple(c*t%3 for t in a)
E=[((0,1),(0,1)),((1,1),(1,2)),((0,2),(0,0)),((2,1),(2,0)),((2,1),(2,1)),((2,2),(1,1)),((0,1),(0,0)),((0,0),(1,0))]
def cell(x,y): return (x,y,mu(2,ad(x,y)))
def answers(P,T):
    ix=[defaultdict(list) for _ in range(3)]
    for i,p in enumerate(P):
        for j in range(3): ix[j][p[j]].append(i)
    g=defaultdict(list)
    for c in T: 
        s=frozenset(ix[0][c[0]]+ix[1][c[1]]+ix[2][c[2]]); g[(s,next((i for i in s if P[i]==c),-1))].append(c)
    return list(g.values())
ALL=[cell(x,y) for x in V for y in V]
def moves(G):
    L=[{c[j] for c in G} for j in range(3)]; return [c for c in ALL if any(c[j] in L[j] for j in range(3))]
m=2*3**(k-1)+2
g1=answers([(y,)*3 for y in V if y[0]!=0],ALL); big=max(g1,key=len); assert all(len(g)<=6 for g in g1 if g is not big) and all(t[0]==0 for c in big for t in c)
g2=answers([(y,)*3 for y in V if y[0]!=1],moves(big)); assert max(map(len,g2))<=6
K=[g for g in g1 if g is not big and len(g)>1]+[g for g in g2 if len(g)>1]
ks={frozenset(g) for g in K}; print("k",k,"m",m,"triples",len(ks)); ks=random.Random(1).sample(list(ks),min(len(ks),int(sys.argv[2]) if len(sys.argv)>2 else len(ks)))
def final(x0,d):
    # basis d,e,rest
    B=[d]
    span={mu(a,d) for a in range(3)}
    for i in range(k):
        u=tuple(int(i==j) for j in range(k))
        if u not in span: B.append(u); span={ad(s,mu(a,u)) for s in span for a in range(3)}
    assert len(B)==k
    def vec(f,b,w): return ad(x0,mu(f,B[1]),mu(b,d),*[mu(a,B[2+i]) for i,a in enumerate(w)])
    P=[cell(vec(a[0],a[1],(0,)*(k-2)),vec(b[0],b[1],(0,)*(k-2))) for a,b in E]
    for w in itertools.product(range(3),repeat=k-2):
        if any(w):
            e=next(t for t in w if t)
            for b in range(3): P+=[cell(vec(0,b,w),vec(e,b,w)),cell(vec(e,b,w),vec(-e%3,b,w))]
    assert len(P)==m; return P
for g in ks:
    c=next(iter(g)); d=ad(c[1],mu(2,c[0])); assert any(d)
    assert all(len(h)==1 for h in answers(final(c[0],d),moves(g)))
print("every final round finds the target;",len(ks),"cases")

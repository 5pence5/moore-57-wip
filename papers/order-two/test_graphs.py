"""Tests Theorem 2.2 of order-two.tex on automorphisms of order two of eleven graphs.
Needs NumPy, NetworkX and igraph."""
import numpy as np, itertools, random, networkx as nx
random.seed(1)
def params(A):
    A2=A@A;n=len(A);k=A[0].sum();l=A2[A==1];m=A2[(A==0)&(np.eye(n)==0)]
    assert (A.sum(0)==k).all() and l.min()==l.max() and m.min()==m.max(),"not srg"
    return n,int(k),int(l[0]),int(m[0])
def charmod2(M):
    # multiplicity of root 1 for alternating M: nullity of (M+I)^N mod 2
    f=len(M)
    if f==0: return 0
    P=(M+np.eye(f,dtype=int))%2
    for _ in range(9): P=P@P%2
    B=P.copy();r=0
    for c in range(f):
        p=[i for i in range(r,f) if B[i,c]]
        if not p: continue
        B[[r,p[0]]]=B[[p[0],r]]
        for i in range(f):
            if i!=r and B[i,c]: B[i]^=B[r]
        r+=1
    return f-r
def check(name,A,limit=40):
    n,k,l,m=params(A); d=round(((l-m)**2+4*(k-m))**.5); r=(l-m+d)//2; s=(l-m-d)//2
    assert (l-m)%2; od,ev=(r,s) if r%2 else (s,r)
    import igraph as ig
    g=ig.Graph.Adjacency(A.tolist(),mode='undirected'); gens=[np.array(x) for x in g.automorphism_group()]
    seen=set(); x=np.arange(n); inv=0
    for t in range(4000):
        x=x[random.choice(gens)] if random.random()<.8 else random.choice(gens)[x]
        y=x; o=1
        while (y!=np.arange(n)).any(): y=x[y]; o+=1
        if o%2: continue
        y=np.arange(n)
        for _ in range(o//2): y=x[y]
        F=np.where(y==np.arange(n))[0]; mv=np.where(y!=np.arange(n))[0]; f=len(F)
        a1=int(A[np.arange(n),y].sum()); dF=A[:,F].sum(1)
        assert f>0
        assert (A[mv,y[mv]]==(dF[mv]%2==l%2)).all()
        i=charmod2(A[np.ix_(F,F)]); assert i%2==0
        a=i-k%2; b=f-i-(1-k%2); assert a1==k+od*a+ev*b,(name,f,i,a1)
        inv+=1; seen.add((f,i,a1))
    print(name,(n,k,l,m),"involutions",inv,"types (f,i,a1):",sorted(seen))
def adj(V,t): return np.array([[int(x!=y and t(x,y)) for y in V] for x in V])
tri=lambda n:adj(list(itertools.combinations(range(n),2)),lambda x,y:len(set(x)&set(y))==1)
pet=1-tri(5)-np.eye(10,dtype=int)
check("Petersen",pet)
for n in (7,9,13): check(f"T({n})",tri(n))
for q in (3,5,7): check(f"L2({q})",adj(list(itertools.product(range(q),repeat=2)),lambda x,y:x[0]==y[0] or x[1]==y[1]))
for q in (5,7,9): check(f"Latin Z{q}",adj(list(itertools.product(range(q),repeat=2)),lambda x,y:x[0]==y[0] or x[1]==y[1] or (x[0]+x[1]-y[0]-y[1])%q==0))
V=[(t,a,b) for t in(0,1) for a in range(5) for b in range(5)]
def hs(x,y):
    if x[0]>y[0]: x,y=y,x
    if x[0]==y[0]==0: return x[1]==y[1] and (x[2]-y[2])%5 in(1,4)
    if x[0]==y[0]==1: return x[1]==y[1] and (x[2]-y[2])%5 in(2,3)
    return (x[1]*y[1]+x[2]-y[2])%5==0
check("Hoffman-Singleton",adj(V,hs))

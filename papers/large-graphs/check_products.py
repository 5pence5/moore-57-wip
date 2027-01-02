import itertools,random
# looped polarity graphs as 0/1 structures; check walk property and products
def brown(q):
    P=[(1,a,b) for a in range(q) for b in range(q)]+[(0,1,a) for a in range(q)]+[(0,0,1)]
    return [[j for j,b in enumerate(P) if sum(x*y for x,y in zip(a,b))%q==0] for a in P]
def prod(A,B):
    m=len(B); return [[i*m+j for i in a for j in b] for a in A for b in B]
def info(A,D):
    n=len(A);M=[sum(1<<j for j in a) for a in A];full=(1<<n)-1
    R=[1<<i for i in range(n)]
    for _ in range(D):
        R2=[]
        for i in range(n):
            r=0
            for j in A[i]: r|=R[j]
            R2.append(r)
        R=R2
    sym=all(i in A[j] for i in range(n) for j in A[i]) if n<2000 else None
    return n,max(map(len,A)),min(map(len,A)),all(r==full for r in R),sym
for q,r in((2,3),(3,5),(5,7)): print('D=2',q,r,info(prod(brown(q),brown(r)),2))
def PxL(inc): # inc: for point list of lines ; vertices (p,l), (p,l)~(p2,l2) iff p in l2, p2 in l
    nP=len(inc);nL=1+max(map(max,inc));pts=[[p for p in range(nP) if l in set(inc[p])] for l in range(nL)]
    return [[p2*nL+l2 for p2 in pts[l] for l2 in inc[p]] for p in range(nP) for l in range(nL)]
def gq(q): # W(q): points PG(3,q), totally isotropic lines
    P=[t for t in itertools.product(range(q),repeat=4) if any(t) and next(x for x in t if x)==1]
    idx={p:i for i,p in enumerate(P)}
    f=lambda a,b:(a[0]*b[1]-a[1]*b[0]+a[2]*b[3]-a[3]*b[2])%q
    def norm(t):
        s=next(x for x in t if x);v=pow(s,-1,q);return tuple(x*v%q for x in t)
    L=set()
    for a,b in itertools.combinations(P,2):
        if f(a,b)==0:
            L.add(frozenset([idx[a]]+[idx[norm(tuple((x*c+y)%q for x,y in zip(a,b)))] for c in range(q)]))
    L=list(L); return [[j for j,l in enumerate(L) if i in l] for i in range(len(P))]
print('D=3 GQ q=2',info(PxL(gq(2)),3)); print('D=3 GQ q=3',info(PxL(gq(3)),3))
# flags in F_q^t, t=4: even part = 2-spaces, odd part=(1-space,3-space)
def flags4(q):
    V=[v for v in itertools.product(range(q),repeat=4)]
    nz=[t for t in V if any(t) and next(x for x in t if x)==1]
    dot=lambda a,b:sum(x*y for x,y in zip(a,b))%q
    two=set()
    for a,b in itertools.combinations(nz,2):
        two.add(frozenset(p for p in nz if any(all((x*c+y*d-z*1)%q==0 for x,y,z in zip(a,b,p)) for c in range(q) for d in range(q))))
    two=list(two); odd=[(p,h) for p in nz for h in nz if dot(p,h)==0]; oi={o:i for i,o in enumerate(odd)}
    inc=[[oi[(p,h)] for p in l for h in nz if all(dot(x,h)==0 for x in l)] for l in two]
    return inc
a=PxL(flags4(2)); print('D=3 flags q=2',info(a,3),'(q+1)^3=27')

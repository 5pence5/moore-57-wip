"""Checks for "Different projective planes differ in many incidences".
Needs numpy. Runs in under a minute."""
import itertools, json, os
import numpy as np
HERE=os.path.dirname(os.path.abspath(__file__))
DS={2:[0,1,3],3:[0,1,3,9],4:[0,1,4,14,16],5:[0,1,3,8,12,18],7:[0,1,3,13,32,36,43,52]}
def desarguesian(n):
    """rows = points p, columns = lines w; p on w iff p+w is in a cyclic difference set"""
    v=n*n+n+1; return np.array([[int((p+w)%v in DS[n]) for w in range(v)] for p in range(v)])
def is_plane(M):
    v=len(M); k=int(M[0].sum()); n=k-1
    return v==n*n+n+1 and (M@M.T==n*np.eye(v,dtype=int)+1).all() and (M.T@M==n*np.eye(v,dtype=int)+1).all()
def check(A,B):
    """Lemmas 2.1 and 2.2 for one labelling; returns T and max f"""
    v=len(A);k=int(A[0].sum());n=k-1
    L=A*(1-B);fp=L.sum(1);fl=L.sum(0);T=int(L.sum())
    for M in (A,B):
        assert (M@fl>=fp*(k-fp)).all() and (M.T@fp>=fl*(k-fl)).all()
    r=int(max(fp.max(),fl.max()))
    assert r*((k-r)**2-n)<=T<=r*v
    return T,r
def stable(A,B):
    """no exchange of two point labels or two line labels of B lowers T"""
    for X,Y in ((A,B),(A.T,B.T)):
        C=X@Y.T; d=np.diag(C)
        if (C+C.T>d[:,None]+d[None,:]).any(): return False
    return True
def order9():
    """Desarguesian plane of order 9 and the Hall plane obtained by derivation"""
    els=[(a,b) for a in range(3) for b in range(3)];ix={e:i for i,e in enumerate(els)}
    add=lambda x,y:ix[((els[x][0]+els[y][0])%3,(els[x][1]+els[y][1])%3)]
    mul=lambda x,y:ix[((els[x][0]*els[y][0]-els[x][1]*els[y][1])%3,(els[x][0]*els[y][1]+els[x][1]*els[y][0])%3)]
    sub=[0,ix[(1,0)],ix[(2,0)]];D=[81+s for s in sub]+[90]
    L=[([9*x+add(mul(m,x),b) for x in range(9)],81+m) for m in range(9) for b in range(9)]+[([9*c+y for y in range(9)],90) for c in range(9)]
    reps=[];seen=set()
    for a in range(1,9):
        s=frozenset(mul(a,t) for t in sub)
        if s not in seen: seen.add(s);reps.append(a)
    new=[]
    for a,inf in zip(reps,D):
        new+=[(list(s),inf) for s in {tuple(sorted(9*add(mul(a,s),u)+add(mul(a,t),w) for s in sub for t in sub)) for u in range(9) for w in range(9)}]
    it=iter(new);H=[next(it) if inf in D else (p,inf) for p,inf in L]
    out=[]
    for K in (L,H):
        M=np.zeros((91,91),int)
        for j,(p,inf) in enumerate(K): M[p,j]=1;M[inf,j]=1
        M[81:,90]=1;assert is_plane(M);out.append(M)
    return out
rng=np.random.default_rng(1)
for n in DS:
    A=desarguesian(n);assert is_plane(A);v=len(A)
    for t in range(300):
        p,q=np.arange(v),np.arange(v)
        for z in (p,q):
            m=int(rng.integers(1,v+1)) if t%2 else int(rng.integers(1,4))
            s=rng.choice(v,m,replace=False);z[s]=z[rng.permutation(s)]
        check(A,A[p][:,q])
A,H=order9();T,r=check(A,H);assert T<=9*4*10
print("lemmas hold; order 9 by derivation: T =",T,"at most",9*4*10)
for t in range(100): check(A,H[rng.permutation(91)][:,rng.permutation(91)])
for e in json.load(open(os.path.join(HERE,'examples.json'))):
    n=e['n'];A=desarguesian(n);B=A.copy()
    for p,w in e['lost']: assert B[p,w]==1;B[p,w]=0
    for p,w in e['gained']: assert B[p,w]==0;B[p,w]=1
    assert is_plane(B);T,r=check(A,B);assert (T,r)==(e['T'],1);st=stable(A,B)
    print("n =",n,"T =",T,"max f =",r,"v =",len(A),"stable" if st else "NOT stable")
F=desarguesian(2);best=99
for p in itertools.permutations(range(7)):
    C=F.T@F[list(p)]
    if (C.max(1)==3).all(): continue          # p is a collineation; handled below
    f={0:0}                                    # best assignment of line labels, by subsets
    for i in range(7):
        g={}
        for S,c in f.items():
            for j in range(7):
                if not S>>j&1:
                    x=c+2*(3-int(C[i,j]))
                    if x<g.get(S|1<<j,99): g[S|1<<j]=x
        f=g
    best=min(best,f[127])
# after a collineation the lines are permuted, and two different lines differ in 4 points, so at least 8 changes
best=min(best,8)
print("Fano plane: least nonzero number of changes",best)

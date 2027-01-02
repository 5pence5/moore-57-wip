"""Two families of partial triple systems.
A: v = 3*2^m - 1, every point on at least (v-2)/3 triples, two automorphisms with disjoint supports.
B: v = 10*2^m - 1, every point on at least (3v-7)/10 triples: a pair that is quantum isomorphic
   (4x4 matrices, checked entry by entry) and not isomorphic (linear algebra mod 2)."""
import itertools, sys
import numpy as np
I2=np.eye(2);X=np.array([[0,1],[1,0]]);Z=np.diag([1,-1]);XZ=X@Z
k=np.kron
def check(tr,v):
    seen=set()
    for t in tr:
        assert len(set(t))==3
        for p in itertools.combinations(sorted(t),2):
            assert p not in seen; seen.add(p)
    deg=[0]*v
    for t in tr:
        for p in t: deg[p]+=1
    return min(deg)
def base(m,classes):
    n=2**m; F=lambda a:a-1; O=lambda s,a:n-1+s*n+a
    tr=[(F(a),F(b),F(a^b)) for a in range(1,n) for b in range(a+1,n) if a^b>b]
    for s in range(classes): tr+=[(O(s,a),O(s,b),F(a^b)) for a in range(n) for b in range(a+1,n)]
    return n,F,O,tr
for m in range(1,5):
    n,F,O,tr=base(m,2); v=3*n-1; d=check(tr,v)
    S={frozenset(t) for t in tr}
    for s in (0,1):
        f=list(range(v))
        for a in range(n): f[O(s,a)]=O(s,a^1)
        assert {frozenset(f[p] for p in t) for t in S}==S
    print('A',m,'v',v,'min degree',d,'(v-2)/3 =',(v-2)/3)
# magic square: real 4x4 matrices of square 1; rows multiply to 1, columns to 1,1,-1
M=[k(X,I2),k(I2,X),k(X,X),k(I2,Z),k(Z,I2),k(Z,Z),None,None,None]
M[6]=M[0]@M[3];M[7]=M[1]@M[4];M[8]=M[6]@M[7]
lines=[(0,1,2),(3,4,5),(6,7,8),(0,3,6),(1,4,7),(2,5,8)]
sg=[]
for l in lines:
    p=M[l[0]]@M[l[1]]@M[l[2]]; e=0 if np.allclose(p,np.eye(4)) else 1
    assert np.allclose(p,(-1)**e*np.eye(4)); sg.append(e)
    for a,b in itertools.combinations(l,2): assert np.allclose(M[a]@M[b],M[b]@M[a])
for A in M: assert np.allclose(A@A,np.eye(4)) and np.allclose(A,A.T)
assert sum(sg)%2==1
for m in range(1,4):
    n,F,O,tr=base(m,9); v=10*n-1; c=1
    def sysm(eps): return tr+[(O(l[0],a),O(l[1],b),O(l[2],a^b^(c*e))) for l,e in zip(lines,eps) for a in range(n) for b in range(n)]
    T0,T1=sysm([0]*6),sysm(sg); d=check(T0,v); assert d==check(T1,v)==3*n-1
    # magic unitary on points
    u={}
    for p in range(n-1): u[p]={p:np.eye(4)}
    for s in range(9):
        for a in range(n): u[O(s,a)]={O(s,a):(np.eye(4)+M[s])/2,O(s,a^c):(np.eye(4)-M[s])/2}
    S1={frozenset(t) for t in T1}; cols={}
    for p in u:
        assert np.allclose(sum(u[p].values()),np.eye(4))
        for x,P in u[p].items(): cols[x]=cols.get(x,0)+P
    assert all(np.allclose(cols[x],np.eye(4)) for x in range(v))
    # blocks: w(B,C) = product over B; zero unless C is a block of the second system
    wc={}
    for t in T0:
        tot=0
        for xs in itertools.product(*[u[p] for p in t]):
            P=u[t[0]][xs[0]]@u[t[1]][xs[1]]@u[t[2]][xs[2]]
            if frozenset(xs) in S1:
                assert np.allclose(P,P.T) and np.allclose(P@P,P); tot=tot+P; f=frozenset(xs); wc[f]=wc.get(f,0)+P
            else: assert np.allclose(P,0)
        assert np.allclose(tot,np.eye(4))
    assert set(wc)==S1 and all(np.allclose(P,np.eye(4)) for P in wc.values())
    print('B',m,'v',v,'min degree',d,'ratio',d/v)

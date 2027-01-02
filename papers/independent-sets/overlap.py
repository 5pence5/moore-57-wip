"""Two largest independent sets in a strongly regular graph: paper 15, Section 5.
Lists all independent sets of Hoffman size in 17 well-known graphs, and tests that two of them
share at most r(k-m)/mu vertices, with the stated structure at equality."""
import itertools, sys
from fractions import Fraction as F
from collections import Counter
import numpy as np

def srg(A):
    v=len(A); k=int(A[0].sum()); B=A@A
    assert (A.sum(1)==k).all()
    l=set(B[A==1]); u=set(B[(A==0)&~np.eye(v,dtype=bool)])
    assert len(l)==len(u)==1
    l,u=int(l.pop()),int(u.pop())
    d=((l-u)**2+4*(k-u))**.5; r=round((l-u+d)/2); m=round(-(l-u-d)/2)
    assert r*m==k-u and r-m==l-u
    return v,k,l,u,r,m

def cocliques(A,c,m,limit=10**7):
    """all independent sets of size c; every outside vertex must have exactly m neighbours inside"""
    v=len(A); nb=[sum(1<<int(j) for j in np.nonzero(A[i])[0]) for i in range(v)]
    out=[]
    def rec(C,cand,banned):
        # banned: vertices decided to be outside; each needs m neighbours in C
        if len(out)>=limit: return
        need=c-bin(C).count('1')
        if bin(cand).count('1')<need: return
        if need==0: out.append(C); return
        best=None; bs=99
        x=banned
        while x:
            b=x&-x; i=b.bit_length()-1; x^=b
            have=bin(nb[i]&C).count('1')
            if have>m: return
            opt=nb[i]&cand; n=bin(opt).count('1')
            if have+n<m: return
            if have<m and n<bs: bs=n; best=opt
        if best is None: best=cand
        # branch on first vertex of best that is in C
        o=best
        b=o&-o; i=b.bit_length()-1
        rec(C|b,cand&~b&~nb[i],(banned|nb[i])&~0)
        rec(C,cand&~b,banned|b)
    rec(0,(1<<v)-1,0)
    return out

def petersen():
    V=list(itertools.combinations(range(5),2)); return rel(V,lambda a,b:not set(a)&set(b))
def rel(V,f): return np.array([[int(i!=j and f(a,b)) for j,b in enumerate(V)] for i,a in enumerate(V)])
def kneser(n):
    V=list(itertools.combinations(range(n),2)); return rel(V,lambda a,b:not set(a)&set(b))
def hs():
    V=[(t,i,j) for t in (0,1) for i in range(5) for j in range(5)]
    def f(a,b):
        if a[0]==b[0]:
            return a[1]==b[1] and (a[2]-b[2])%5 in ((1,4) if a[0]==0 else (2,3))
        if a[0]: a,b=b,a
        return (b[1]*a[1]+b[2]-a[2])%5==0
    return rel(V,f)
def witt22():
    """S(3,6,22) from the extended binary Golay code"""
    g=0b101011100011
    words={0}
    for i in range(12): words|={w^(g<<i) for w in words}
    ext=[w|((bin(w).count('1')&1)<<23) for w in words]
    oct_=[w for w in ext if bin(w).count('1')==8]; assert len(oct_)==759
    return [w>>2 for w in oct_ if w&3==3]
def m22():
    B=witt22(); assert len(B)==77; return rel(B,lambda a,b:not a&b)
def gewirtz():
    B=[b for b in witt22() if not b&1]; assert len(B)==56; return rel(B,lambda a,b:not a&b)
def clebsch():   # folded 5-cube, valency 5
    return rel(range(16),lambda a,b:bin(a^b).count('1') in (1,4))
def gq_w(q):  # symplectic quadrangle W(q), q prime: points of PG(3,q)
    P=[p for p in itertools.product(range(q),repeat=4) if any(p) and next(x for x in p if x)==1]
    return rel(P,lambda a,b:(a[0]*b[1]-a[1]*b[0]+a[2]*b[3]-a[3]*b[2])%q==0)
def gq_q(q):  # Q(4,q): x0^2 + x1x2 + x3x4 = 0
    P=[p for p in itertools.product(range(q),repeat=5) if any(p) and next(x for x in p if x)==1 and (p[0]**2+p[1]*p[2]+p[3]*p[4])%q==0]
    return rel(P,lambda a,b:(2*a[0]*b[0]+a[1]*b[2]+a[2]*b[1]+a[3]*b[4]+a[4]*b[3])%q==0)
def skewlines(q):
    P=[p for p in itertools.product(range(q),repeat=4) if any(p) and next(x for x in p if x)==1]
    def n(x):
        i=next(i for i in x if i); inv=pow(i,-1,q); return tuple(y*inv%q for y in x)
    L=set()
    for a,b in itertools.combinations(P,2):
        L.add(frozenset([a,b]+[n(tuple((t*x+y)%q for x,y in zip(a,b))) for t in range(1,q)]))
    return rel(sorted(map(sorted,L)),lambda a,b:not set(map(tuple,a))&set(map(tuple,b)))
def lattice(n): 
    V=list(itertools.product(range(n),repeat=2)); return rel(V,lambda a,b:a[0]==b[0] or a[1]==b[1])
def comp(A): return 1-A-np.eye(len(A),dtype=int)
def schlafli():  # 27 lines: complement of collinearity of GQ(2,4)
    V=[('a',i) for i in range(6)]+[('b',i) for i in range(6)]+[('c',)+p for p in itertools.combinations(range(6),2)]
    def meet(x,y):
        if x[0]>y[0]: x,y=y,x
        t=x[0]+y[0]
        if t in('aa','bb'): return False
        if t=='ab': return x[1]!=y[1]
        if t in('ac','bc'): return x[1] in y[1:]
        return not set(x[1:])&set(y[1:])
    return comp(rel(V,meet))

G=[('Petersen',petersen()),('Clebsch (5)',clebsch()),('Hoffman-Singleton',hs()),('Gewirtz',gewirtz()),('M22 graph',m22()),
   ('Kneser(6,2)',kneser(6)),('Kneser(8,2)',kneser(8)),('3x3 grid',lattice(3)),('4x4 grid',lattice(4)),('compl. 4x4 grid',comp(lattice(4))),
   ('W(2)',gq_w(2)),('Q(4,3)',gq_q(3)),('W(3)',gq_w(3)),('skew lines PG(3,2)',skewlines(2)),('skew lines PG(3,3)',skewlines(3)),('Schlafli',schlafli()),('compl. Schlafli',comp(schlafli()))]
if len(sys.argv)>1: G=[g for g in G if sys.argv[1] in g[0]]
for name,A in G:
    v,k,l,u,r,m=srg(A); H=F(v*m,k+m); bound=F(r*(k-m),u) if u else None
    if H.denominator!=1: print(name,(v,k,l,u),'r',r,'m',m,'Hoffman size not whole'); continue
    C=cocliques(A,int(H),m)
    assert H==F(m*(k-r),u)
    cap=C if len(C)<=3000 else C[:300]
    c=Counter(bin(x&y).count('1') for x in cap for y in C if x!=y)
    top=max(c) if c else None
    print(f'{name:20} {(v,k,l,u)} r={r} m={m} size {H} number {len(C)} bound {bound} largest overlap {top} overlaps {sorted(c)}',flush=True)
    assert top is None or top<=bound or top==None
    if top is not None and top==bound:   # equality structure
        x,y=next((x,y) for x in cap for y in C if x!=y and bin(x&y).count('1')==top)
        parts=[x&~y,y&~x,x&y,((1<<v)-1)&~(x|y)]
        M=[]
        for p in parts:
            if not p: M.append('-'); continue
            rows={tuple(int(sum(A[i][j] for j in range(v) if q>>j&1)) for q in parts) for i in range(v) if p>>i&1}
            M.append(rows.pop() if len(rows)==1 else 'NOT EQUITABLE')
        print('    equality; parts',[bin(p).count('1') for p in parts],'matrix',M)
        pc=lambda q:bin(q).count('1')
        n=0
        for e in C:
            if e in (x,y): continue
            a,b,c3=(pc(e&parts[j]) for j in range(3))
            assert c3==F(r*(a+b),m-r)-F(r*m,u); n+=1
        print('    third set: c = r(a+b)/(m-r) - rm/mu holds for',n,'sets')

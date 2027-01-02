"""Erase S from a Moore graph; look for a second way to restore it.
A second way exists iff some restored graph has an erased vertex whose remaining
neighbourhood is new, or all remaining neighbourhoods agree but edges inside S differ.
Usage: check_erased.py petersen | rook  (Hoffman-Singleton: check_hs.py)"""
import sys, itertools, random
from pysat.solvers import Cadical153
from pysat.card import CardEnc
def petersen():
    P=[frozenset(c) for c in itertools.combinations(range(5),2)]
    return [{j for j,t in enumerate(P) if not s&t} for s in P]
def hs():
    A=[set() for _ in range(50)]
    def e(a,b):A[a].add(b);A[b].add(a)
    for h in range(5):
        for j in range(5):
            e(5*h+j,5*h+(j+1)%5); e(25+5*h+j,25+5*h+(j+2)%5)
            for i in range(5): e(5*h+j,25+5*i+(h*i+j)%5)
    return A
def moore(A):
    k=len(A[0])
    return all(len(A[u])==k and all(len(A[u]&A[v])==(v not in A[u]) for v in range(u)) for u in range(len(A)))
def second(A,S):
    """Return None if the restoration is unique, else a second graph."""
    n=len(A);k=len(A[0]);S=sorted(S);I=set(S);O=[v for v in range(n) if v not in I]
    var={};c=[0]
    def new(): c[0]+=1; return c[0]
    for a,b in itertools.combinations(range(n),2):
        if a in I or b in I: var[a,b]=new()
    E=lambda a,b:var[min(a,b),max(a,b)]
    cl=[]
    for v in range(n):
        need=k-len(A[v]-I) if v not in I else k
        L=[E(v,x) for x in range(n) if x!=v and (v in I or x in I)]
        f=CardEnc.equals(L,need,top_id=c[0],encoding=1); c[0]=max(c[0],f.nv); cl+=f.clauses
    # no triangle or 4-cycle; with k-regularity on k^2+1 vertices this is the Moore property
    def lit(a,b):  # True/False/var
        return E(a,b) if a in I or b in I else (b in A[a])
    for a,b in itertools.combinations(range(n),2):
        ab=lit(a,b); P=[]
        for z in range(n):
            if z in(a,b):continue
            x,y=lit(a,z),lit(b,z)
            if x is False or y is False: continue
            t=[-q for q in (x,y) if q is not True]
            P.append(t)
            if ab is True: cl.append(t)
            elif ab is not False: cl.append(t+[-ab])
        for t,u in itertools.combinations(P,2): cl.append(t+u)
    tr={x:frozenset(A[x]-I) for x in S}
    out=[]
    # (1) vertex S[0] (any one, by symmetry of the new labels) gets a trace not already present
    d=[]
    for t in set(tr.values()):
        d.append([-E(S[0],p) if p in t else E(S[0],p) for p in O])
    with Cadical153(bootstrap_with=cl+d) as s:
        if s.solve(): m=s.get_model()
        else: m=None
    if m is None:
        # (2) same traces, different inside
        fix=[[E(x,p) if p in tr[x] else -E(x,p)] for x in S for p in O]
        d=[[-E(x,y) if y in A[x] else E(x,y) for x,y in itertools.combinations(S,2)]]
        with Cadical153(bootstrap_with=cl+fix+d) as s:
            if not s.solve(): return None
            m=s.get_model()
    pos={v for v in m if v>0}
    B=[set(A[v]-I) if v not in I else set() for v in range(n)]
    for (a,b),q in var.items():
        if q in pos: B[a].add(b);B[b].add(a)
    assert moore(B) and B!=A
    return B
if __name__=='__main__':
    w=sys.argv[1]
    if w=='petersen':
        A=petersen();assert moore(A)
        for s in range(1,6):
            bad=[S for S in itertools.combinations(range(10),s) if second(A,S)]
            print('Petersen: erase',s,'not unique:',len(bad),'of',len(list(itertools.combinations(range(10),s))),flush=True)
            if s==4: print('  all N(p)+N(q)-{p,q}, p~q:',sorted(bad)==sorted({tuple(sorted((A[p]|A[q])-{p,q})) for p in range(10) for q in A[p]}))
    if w=='rook':
        V=[(i,j) for i in range(4) for j in range(4)];ix={v:i for i,v in enumerate(V)}
        A=[{ix[w] for w in V if w!=v and (w[0]==v[0] or w[1]==v[1])} for v in V]
        S={ix[i,i] for i in range(4)};B=[set(a) for a in A]
        for x in S:
            for p in range(16):
                if p not in S:
                    assert len(A[p]&S)==2
                    for a,b in((x,p),(p,x)): B[a]^={b}
        srg=lambda A:{(len(A[u]),v in A[u],len(A[u]&A[v])) for u in range(16) for v in range(u)}
        k4=lambda A:sum(all(b in A[a] for a,b in itertools.combinations(c,2)) for c in itertools.combinations(range(16),4))
        print('4x4 rook graph and its change at 4 vertices:',srg(A)==srg(B),'complete K4s',k4(A),k4(B))

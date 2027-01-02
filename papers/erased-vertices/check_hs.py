"""Hoffman-Singleton graph (k=7): is every erased set of 11 restored uniquely, and where does 12 fail?
Remaining vertices p,p' with no remaining common neighbour and no edge form a graph Gamma. A restoration
splits the edges of Gamma into cliques (the remaining neighbourhoods), with t(p) cliques at p.
No second split => the neighbourhoods are forced; then edges inside S are tested separately.
A second split is turned into a full second graph before it is counted as a failure.
Usage: check_hs.py SAMPLES SEED"""
import sys, itertools, random
from pysat.solvers import Cadical153
from pysat.card import CardEnc
from check_erased import hs, moore
def second(A,S):
    n=len(A);k=len(A[0]);S=sorted(S);I=set(S);O=[v for v in range(n) if v not in I];s=len(S)
    R={v:A[v]-I for v in O};t={p:len(A[p]&I) for p in O}
    G={p:{q for q in O if q!=p and q not in R[p] and not R[p]&R[q]} for p in O}
    orig={frozenset(A[x]-I) for x in S}
    cl=[]                                   # cliques of size 1..k (a trace may be a single point)
    def ext(c,cand):
        cl.append(frozenset(c))
        if len(c)<k:
            for q in sorted(cand):
                if q>c[-1]: ext(c+[q],cand&G[q])
    for p in O:
        if t[p]: ext([p],G[p])
    cnf=[];top=len(cl)
    def eq(L,r):
        nonlocal top
        if len(L)<r: cnf.append([]);return
        f=CardEnc.equals(L,r,top_id=top,encoding=1) if r else None
        if r==0: cnf.extend([-l] for l in L);return
        top=max(top,f.nv);cnf.extend(f.clauses)
    byp={p:[] for p in O};bye={}
    for i,c in enumerate(cl,1):
        if len(c)>1:
            for p in c: byp[p].append(i)
            for e in itertools.combinations(sorted(c),2): bye.setdefault(e,[]).append(i)
    for p in O:
        for q in G[p]:
            if p<q: eq(bye.get((p,q),[]),1)
        if byp[p]:
            f=CardEnc.atmost(byp[p],t[p],top_id=top,encoding=1);top=max(top,f.nv);cnf+=f.clauses
    cnf.append([i for i,c in enumerate(cl,1) if len(c)>1 and c not in orig])
    with Cadical153(bootstrap_with=cnf) as sol:
        for _ in range(200):
            if not sol.solve(): traces=None;break
            m=sol.get_model();ch=[i for i in range(1,len(cl)+1) if m[i-1]>0 and len(cl[i-1])>1]
            T=[cl[i-1] for i in ch]
            for p in O: T+= [frozenset([p])]*(t[p]-sum(p in c for c in T))
            if len(T)<=s:
                T+=[frozenset()]*(s-len(T)); B=inside(A,S,O,R,T,False)
                if B: return B
            sol.add_clause([-i for i in ch]+[])
        else: raise RuntimeError('undecided')
    return inside(A,S,O,R,[frozenset(A[x]-I) for x in S],True)
def inside(A,S,O,R,T,differ):
    """Edges inside S compatible with traces T (and different from A's if differ)."""
    s=len(S);k=len(A[0]);v={};c=[0]
    def new(): c[0]+=1;return c[0]
    for e in itertools.combinations(range(s),2): v[e]=new()
    V=lambda a,b:v[min(a,b),max(a,b)]
    cnf=[]
    def one(L,r):
        if len(L)<r: cnf.append([]);return
        if r==0: cnf.extend([-l] for l in L);return
        f=CardEnc.equals(L,r,top_id=c[0],encoding=1);c[0]=max(c[0],f.nv);cnf.extend(f.clauses)
    for a in range(s):
        if len(T[a])>k: return None
        one([V(a,b) for b in range(s) if b!=a],k-len(T[a]))
        for p in O:
            near=(p in T[a])
            one([V(a,b) for b in range(s) if b!=a and p in T[b]],0 if near or R[p]&T[a] else 1)
            if len(R[p]&T[a])>(0 if near else 1): return None
    for a,b in v:
        m=len(T[a]&T[b])
        if m>1: return None
        P=[]
        for z in range(s):
            if z not in(a,b):
                q=new();x,y=V(a,z),V(b,z);cnf.extend([[-q,x],[-q,y],[q,-x,-y]]);P.append(q)
        one(P+[v[a,b]],1-m)
    if differ: cnf.append([-q if S[b] in A[S[a]] else q for (a,b),q in v.items()])
    with Cadical153(bootstrap_with=cnf) as sol:
        if not sol.solve(): return None
        m=set(x for x in sol.get_model() if x>0)
    B=[set() for _ in A]
    for p in O:B[p]=set(R[p])
    for a in range(s):
        for p in T[a]: B[S[a]].add(p);B[p].add(S[a])
    for (a,b),q in v.items():
        if q in m: B[S[a]].add(S[b]);B[S[b]].add(S[a])
    assert moore(B) and B!=A
    return B
if __name__=='__main__':
    import time;t0=time.time()
    A=hs();assert moore(A);N=int(sys.argv[1]);random.seed(int(sys.argv[2]));V=range(50)
    bases={}
    q=min(A[0]);r=next(v for v in V if v and v not in A[0])
    for name,b in (('adjacent',(A[0]^A[q])-{0,q}),('nonadjacent',A[0]^A[r])):
        print('12, neighbours of an',name,'pair: fails',second(A,b) is not None)
        print('  minus one vertex (11): failures',sum(second(A,b-{x}) is not None for x in b),'of 12')
        reps=[(b-{x})|{y} for x in b for y in V if y not in b]
        if int(sys.argv[2])==1: print('  one vertex replaced (12): failures',sum(second(A,S) is not None for S in reps),'of',len(reps),flush=True)
    def grow(s,mode):
        S={random.randrange(50)}
        while len(S)<s:
            L=[v for v in V if v not in S]
            g={'random':lambda v:0,'dense':lambda v:len(A[v]&S),'sparse':lambda v:-len(A[v]&S),
               'star':lambda v:max(len(A[z]&(S|{v})) for z in V)}[mode]
            L.sort(key=lambda v:(g(v),random.random()));S.add(L[-1] if random.random()<.85 else random.choice(L))
        return S
    pairs={frozenset((A[a]^A[b])-{a,b}) for a in V for b in range(a)}
    for s in (11,12,13):
        for mode in('random','dense','sparse','star'):
            f=[S for S in (grow(s,mode) for _ in range(N)) if second(A,S)]
            print(s,mode,'failures',len(f),'of',N,'| failures not containing a pair set:',sum(not any(P<=S for P in pairs) for S in f),round(time.time()-t0),'s',flush=True)

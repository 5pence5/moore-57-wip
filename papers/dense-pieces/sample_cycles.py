"""Sample the average number of hooked cycles on a random root set Z.
Expected: (h-1)!/2 on a polarity graph (D=2, h=6), 3 on the quadrangle W(q) (D=3, h=4),
6 on a plane's incidence graph (D=2, 3 points and 3 lines).  Also counts root sets on
which enough pairwise disjoint cycles occur, and checks the resulting union is a D-core."""
import random, itertools, sys
random.seed(1)
def proj(d,q):
    return [v for v in itertools.product(range(q),repeat=d) if any(v) and next(x for x in v if x)==1]
def polarity(q):
    P=proj(3,q); A=[set() for _ in P]
    for i,u in enumerate(P):
        for j,v in enumerate(P):
            if i!=j and sum(a*b for a,b in zip(u,v))%q==0: A[i].add(j)
    return A,None
def bip(P,lines):
    n=len(P); A=[set() for _ in range(n+len(lines))]
    for j,l in enumerate(lines):
        for i in l: A[i].add(n+j); A[n+j].add(i)
    return A,n
def plane(q):
    P=proj(3,q); return bip(P,[[i for i,u in enumerate(P) if sum(a*b for a,b in zip(u,v))%q==0] for v in P])
def wq(q):
    P=proj(4,q); ix={p:i for i,p in enumerate(P)}; L=set()
    f=lambda u,v:(u[0]*v[1]-u[1]*v[0]+u[2]*v[3]-u[3]*v[2])%q
    def nm(v):
        c=pow(next(x for x in v if x),-1,q); return tuple(c*x%q for x in v)
    for i,u in enumerate(P):
        for v in P[i+1:]:
            if f(u,v)==0: L.add(frozenset([ix[u]]+[ix[nm(tuple((t*a+b)%q for a,b in zip(u,v)))] for t in range(q)]))
    return bip(P,[sorted(l) for l in L])
def step(A,v,z,D,ban):
    # unique path of length D from v to z, all inner vertices outside ban
    if D==2:
        r=[(w,) for w in A[v]&A[z] if w not in ban]
    else:
        r=[(x,w) for x in A[v] if x not in ban for w in A[x]&A[z] if w not in ban and w!=v]
    assert len(r)<=1
    return r[0] if r else None
def cycles(A,Z,D):
    out=set(); Zs=set(Z)
    for o in itertools.permutations(Z[1:]):
        if o[0]>o[-1]: continue
        for b in A[Z[0]]:
            if b in Zs: continue
            S=[b]; v=b; ok=True
            for z in o+(Z[0],):
                p=step(A,v,z,D,Zs)
                if p is None: ok=False;break
                S+=p; v=p[-1]
            if ok and v==b and len(set(S[:-1]))==len(S)-1: out.add((o,frozenset(S[:-1])))
    return out
def core(A,U,D):
    N={u:A[u]&U for u in U}
    if min(map(len,N.values()))<2: return False
    return min(map(len,N.values()))>=3 if D==2 else not any(len(N[u])==2 and any(len(N[w])==2 for w in N[u]) for u in U)
def run(name,A,n,D,h,m,T):
    tot=good=0
    for _ in range(T):
        if name=='plane': Z=random.sample(range(n),3)+random.sample(range(n,len(A)),3)
        else: Z=random.sample(range(n or len(A)),h)
        C=[s for _,s in cycles(A,Z,D)]; tot+=len(C)
        for c in itertools.combinations(C,m):
            if all(a.isdisjoint(b) for a,b in itertools.combinations(c,2)):
                U=set(Z).union(*c); assert len(U)==h+m*h*(D-1) and core(A,U,D); good+=1; break
    print(name,'D',D,'h',h,'average %.3f'%(tot/T),'root sets with',m,'disjoint cycles:',good,'of',T,flush=True)
if __name__=='__main__':
    for q in (7,13,31): A,n=polarity(q); run('polarity q=%d'%q,A,n,2,6,3,60)
    for q in (7,13,31): A,n=plane(q); run('plane',A,n,2,6,3,300)
    for q in (5,7,13): A,n=wq(q); run('W(%d)'%q,A,n,3,4,2,1000)

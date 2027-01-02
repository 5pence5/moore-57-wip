"""Check the resolving sets of Theorem 2.1 by comparing all distances. Needs NumPy and galois."""
from quadrangle import *
def T2O(q):
    # q even, oval = {(1,t,t^2)} u {(0,0,1)u(0,1,0)} minus the point t=1 (a non-conic oval for q=8)
    F=galois.GF(q); E=list(itertools.product(range(q),repeat=3))
    idx={e:i for i,e in enumerate(E)}
    O=[(1,t,int(F(t)**2)) for t in range(q) if t!=1]+[(0,0,1),(0,1,0)]
    assert len(O)==q+1
    add=lambda u,v:tuple(int(F(x)+F(y)) for x,y in zip(u,v)); mul=lambda c,v:tuple(int(F(c)*F(x)) for x in v)
    dot=lambda u,v:int(sum((F(x)*F(y) for x,y in zip(u,v)),F(0)))
    duals=[v for v in itertools.product(range(q),repeat=3) if any(v) and [x for x in v if x][0]==1]
    n=q**3; pts=n; tang=[]
    for i,o in enumerate(O):
        t=[d for d in duals if dot(d,o)==0 and all(dot(d,p)!=0 for p in O if p!=o)]
        assert len(t)==1; tang.append(t[0])
    lines=[]
    mults=[[mul(c,o) for c in range(q)] for o in O]
    for i,o in enumerate(O):
        seen=set()
        for e in E:
            if e in seen: continue
            l=[add(e,m) for m in mults[i]]; seen|=set(l)
            lines.append([idx[x] for x in l]+[n+i*q+dot(tang[i],e)])
    inf=n+(q+1)*q
    for i in range(q+1): lines.append([n+i*q+c for c in range(q)]+[inf])
    N=inf+1; inc=np.zeros((N,len(lines)),bool)
    for k,l in enumerate(lines): inc[l,k]=True
    I=inc.astype(int); G=I@I.T; col=G>0
    assert N==len(lines) and (I.sum(1)==q+1).all() and (I.sum(0)==q+1).all() and (G-np.diag(np.diag(G))).max()==1
    assert (I.T@I-(q+1)*np.eye(N,dtype=int)).max()==1
    assert ((G.clip(0,1)@I)[~inc]==1).all()   # GQ axiom
    return col,inc,(I.T@I)>0,[tuple(l) for l in lines],inf
def dist_ok(inc,col,lc,P,L):
    D=[]
    n=len(col)
    Dpp=np.where(col,2,4)-2*np.eye(n,dtype=int); Dll=np.where(lc,2,4)-2*np.eye(n,dtype=int); Dpl=np.where(inc,1,3)
    K=np.vstack([np.hstack([Dpp[:,P],Dpl[:,L]]),np.hstack([Dpl.T[:,P],Dll[:,L]])])
    return len(np.unique(K,axis=0))==2*n
def chain(lines,inc,O,mode,rng):
    thru=lambda p:[int(x) for x in np.nonzero(inc[p])[0]]
    a=rng.choice(thru(O)) if not isinstance(O,tuple) else O[1]
    b=rng.choice([l for l in thru(O) if l!=a]); A=rng.choice([x for x in lines[a] if x!=O])
    m=rng.choice([l for l in thru(A) if l!=a]); B=rng.choice([x for x in lines[m] if x!=A])
    o1=rng.choice([l for l in thru(O) if l not in(a,b)]) if rng.random()<.8 else b
    be1=rng.choice([l for l in thru(B) if l!=m]); m1=rng.choice([x for x in lines[m] if x!=A])
    if mode=='reg':
        b1=rng.choice([x for x in lines[b] if x!=O])
        P=(set(lines[a])|set(lines[b])|set(lines[m]))-{O,A,b1,m1}; L=(set(thru(O))|set(thru(A))|set(thru(B)))-{a,m,o1,be1}
    else:
        X=rng.choice([x for x in lines[a] if x not in(O,A)]); a2=rng.choice([x for x in lines[a] if x not in(O,A,X)])
        cand=[]
        for xi in [l for l in thru(X) if l!=a]:
            # second line meeting o1, m, xi must not pass through m1
            cand.append(xi)
        xi=rng.choice(cand); 
        I=inc; lcm=lambda u,v:bool((I[:,u]&I[:,v]).any())
        bad=[l for l in thru(m1) if l!=m and lcm(l,o1) and lcm(l,xi)]
        if bad: return None
        P=(set(lines[a])|set(lines[b])|set(lines[m]))-{O,A,a2,m1}; L=(set(thru(O))|set(thru(A))|set(thru(B))|set(thru(X)))-{a,m,o1,be1,xi}
    return sorted(P),sorted(L)
if __name__=='__main__':
    rng=random.Random(1)
    for q,mode in ((2,'reg'),(4,'reg'),(8,'reg'),(3,'anti'),(5,'anti'),(7,'anti'),(9,'anti')):
        col,inc,lc,lines=W(q); ok=tot=0; size=set()
        while tot<(6 if q>6 else 40):
            r=chain(lines,inc,rng.randrange(len(lines)),mode,rng)
            if r is None: continue
            tot+=1; size.add(len(r[0])+len(r[1])); ok+=dist_ok(inc,col,lc,*r)
        print('W(%d)'%q,mode,'size',size,'formula',6*q-6 if mode=='reg' else 7*q-7,'resolving',ok,'/',tot,flush=True)
    q=8; col,inc,lc,lines,inf=T2O(q)
    r=[chain(lines,inc,inf,'reg',rng) for _ in range(6)]
    print('T2(O), O non-conic, q=8',{len(x[0])+len(x[1]) for x in r},sum(dist_ok(inc,col,lc,*x) for x in r),'/',6)
    r=[chain(lines,inc,0,'reg',rng) for _ in range(6)]
    print('  starting from an ordinary point instead',sum(dist_ok(inc,col,lc,*x) for x in r),'/',6)

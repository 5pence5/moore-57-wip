"""PG(3,q), q = 2, 4: points (u,w), planes (phi,psi) in F_q^2 x F_q^2.
G : phi.u + psi.w = 0.   G': phi.u + psi.w + sqrt(q1(phi) q2(w)) = 0, q1(a,b) = q2(a,b) = ab.
Builds the magic unitary with entries E^w_{u+u'} and F^phi_{psi+psi'} and checks it exactly."""
import numpy as np, itertools
def run(q):
    if q==2: mul=lambda a,b:a&b; tr=lambda a:a
    else:
        def mul(a,b):
            r=(a if b&1 else 0)^((a<<1) if b&2 else 0)
            return r^7 if r&4 else r
        tr=lambda a:(a^mul(a,a))&1
    F=range(q); sq={mul(a,a):a for a in F}
    V=list(itertools.product(F,F)); dot=lambda a,b:mul(a[0],b[0])^mul(a[1],b[1])
    add=lambda a,b:(a[0]^b[0],a[1]^b[1]); sc=lambda l,a:(mul(l,a[0]),mul(l,a[1]))
    beta=lambda a,b:mul(a[0],b[1])^mul(a[1],b[0])
    c=lambda phi,w:sq[mul(mul(phi[0],phi[1]),mul(w[0],w[1]))]
    idx={v:i for i,v in enumerate(V)}; N=len(V); I=np.eye(N,dtype=int)
    def X(phi,w):   # shift by phi1*w, then sign tr beta(phi2*w, .)
        a,b=sc(phi[0],w),sc(phi[1],w); M=np.zeros((N,N),int)
        for v in V: M[idx[add(v,a)],idx[v]]=(-1)**tr(beta(b,v))
        return M
    P={(f,w):X(f,w) for f in V for w in V}
    E={(w,s):sum((-1)**tr(dot(f,s))*P[f,w] for f in V) for w in V for s in V}     # times q^2
    H={(f,t):sum((-1)**(tr(dot(t,w))^tr(c(f,w)))*P[f,w] for w in V) for f in V for t in V}
    for D in (E,H):
        for a in V:
            assert (sum(D[a,s] for s in V)==N*I).all()
            for s in V: assert (D[a,s]==D[a,s].T).all() and (D[a,s]@D[a,s]==N*D[a,s]).all()
    bad=0
    for w in V:
        for f in V:
            for s in V:
                for t in V:
                    if dot(f,s)^dot(t,w)^c(f,w): bad+=(E[w,s]@H[f,t]).any()
    print("q",q,"projections and sums ok; failures of the adjacency rule:",bad)
    com=all((E[a,s]@E[b,t]==E[b,t]@E[a,s]).all() for a in V for b in V for s in V for t in V)
    print("entries commute:",com); assert bad==0 and not com
    def rep(v): 
        k=next((x for x in v if x),0); return k==1
    pts=[v for v in itertools.product(F,repeat=4) if rep(v)]
    def inc(tw): return np.array([[int((dot(h[:2],p[:2])^dot(h[2:],p[2:])^(c(h[:2],p[2:]) if tw else 0))==0) for h in pts] for p in pts])
    for tw in (0,1):
        M=inc(tw); S=M@M.T; lam=q+1
        assert set(S[~np.eye(len(S),dtype=bool)])=={lam} and set(M.sum(1))=={q*q+q+1}
        sizes={}
        for i in range(len(pts)):
            for j in range(i): 
                k=int((M[:,(M[i]&M[j])==1].all(1)).sum()); sizes[k]=sizes.get(k,0)+1
        assert (set(sizes)=={q+1})==(tw==0)
        print("twisted" if tw else "PG(3,q)",len(pts),"points; sizes of lines, counted by pairs:",sizes)

for q in (2,4): run(q)
print("all checks passed")

"""The constructions of Sections 4 and 6 in characteristic p, for small t: build every changed class and compare
the covered pairs with the target.  Elements of K = F_q (q = p^a) are 0..q-1 (digits base p); V = K^2 + K^r.
Each leaf coordinate is stored for one representative of every coset of T = K^r and, inside K^2, for all q^2 elements."""
import itertools, sys
import numpy as np
POL={(2,2):[1,1],(2,3):[1,1,0],(3,2):[2,2],(5,2):[2,4],(3,1):[0],(2,1):[0],(5,1):[0]}   # x^a = -(low coefficients)
def field(p,a):
    q=p**a; lo=POL[p,a]; dig=lambda x:[x//p**i%p for i in range(a)]; num=lambda v:sum(c*p**i for i,c in enumerate(v))
    def mul(x,y):
        v=[0]*(2*a-1)
        for i,c in enumerate(dig(x)):
            for j,d in enumerate(dig(y)): v[i+j]=(v[i+j]+c*d)%p
        for i in range(2*a-2,a-1,-1):
            for j in range(a): v[i-a+j]=(v[i-a+j]-v[i]*lo[j])%p
            v[i]=0
        return num(v[:a])
    M=np.array([[mul(x,y) for y in range(q)] for x in range(q)],np.uint8)
    A=np.array([[num([(c+d)%p for c,d in zip(dig(x),dig(y))]) for y in range(q)] for x in range(q)],np.uint8)
    neg=np.array([num([-c%p for c in dig(x)]) for x in range(q)],np.uint8)
    inv=[0]+[next(y for y in range(q) if M[x,y]==1) for x in range(1,q)]
    def tr(x):
        s=0;y=x
        for _ in range(a):
            s=A[s,y]; z=y
            for _ in range(p-1): z=M[z,y]
            y=z
        return int(s)
    return q,M,A,neg,inv,[tr(x) for x in range(q)]
def run(t,p,a,r,seed=1,spread=False):
    assert not spread or p==2
    q,M,Ad,neg,inv,tr=field(p,a); rng=np.random.default_rng(seed); assert p+1<=t<=q
    add=lambda x,y:Ad[x,y]; sub=lambda x,y:Ad[x,neg[y]]; sm=lambda c,x:M[c][x]
    D=2+r; T=lambda:np.concatenate([np.zeros(2,np.uint8),rng.integers(0,q,r,dtype=np.uint8)])
    th=next(x for x in range(q) if tr[x]==1)             # representatives (x th, y th)... Tr(k th x)
    # V/L = F_p^2 by (k1,k2)->(Tr k1,Tr k2); representative of (x,y): (x*th,y*th) is not closed under K-multiples,
    # so use the form k -> Tr(th k) and representatives with entries in F_p.
    lin=[tr[M[th][x]] for x in range(q)]                 # lin(c)=c for c in F_p
    assert all(lin[c]==c for c in range(p))
    rep=lambda x,y:np.array([x%p,y%p]+[0]*r,np.uint8)
    s=list(range(t)); F=range(p); ker=[c for c in range(q) if lin[c]==0]; one=[c for c in range(q) if lin[c]==1]
    g={};h={}
    for i,j in itertools.combinations(range(t),2):
        for x in F:
            g[i,j,x]=T();h[i,j,x]=T()
            if spread: g[i,j,x][1]=rng.choice(ker); h[i,j,x][0]=rng.choice(ker)
            g[j,i,x]=neg[g[i,j,x]];h[j,i,x]=neg[h[i,j,x]]
    for i in range(t):
        for x in F: g[i,i,x]=h[i,i,x]=rep(0,0)
    z=[T() for _ in range(t-1)]
    sets=[]                                              # (branch, u0, v0, omega)
    def cross_sets(i,j,a_,B,w,A,ds):                     # j-shear moves B[c] to B[c]+ds*w
        R=inv[sub(s[i],s[j])]
        row=lambda x,y:((lambda v:(sub(x,sm(s[i],v)),v))(sm(R,sub(x,y))))
        sets.append((j,*row(a_,B[0]),w if ds>0 else neg[w]))
        for c in F: sets.append((i,*row(a_,B[c]),sub(A[c],a_)))
    def mulF(c,x): return sm(c%p,x)
    def transfer(i,j,pt,dl,beta,d,eta):                  # line pt(c)=pt+c*dl, tokens d[c] -> d[c]+eta
        if spread: return transfer2(i,j,pt,dl,d,eta)
        hh=T(); w=add(rep(*dl),hh); B=[add(rep(*pt),mulF(c,w)) for c in F]
        A=[sub(B[c],d[c]) for c in F]
        cross_sets(i,j,add(rep(*beta),T()),B,w,A,1)
        w2=sub(w,eta); B2=[add(rep(pt[0]+dl[0],pt[1]+dl[1]),mulF(c,w2)) for c in F]
        A2=[sub(sub(B2[c],w),d[c]) for c in F]
        cross_sets(i,j,add(rep(*beta),T()),B2,w2,A2,-1)
        return [add(x,eta) for x in d]
    def transfer2(i,j,pt,dl,d,eta):                      # p = 2, all of L in use: see Section 6
        k=1 if dl==(0,1) else 0                          # K^2-coordinate along dl; 1-k is the other one
        def vec(e,f):
            v=T(); v[1-k]=e; v[k]=f; return v
        xor=lambda *c:int(np.bitwise_xor.reduce(np.array(c,np.uint8)))
        lam=int(rng.choice(one)); w=vec(0,lam); B=[rep(*pt),add(rep(*pt),w)]; A=[sub(B[c],d[c]) for c in F]
        e0,e1,f1=int(d[0][k]),int(d[1][k]),int(d[1][1-k])
        cross_sets(i,j,sub(B[0],vec(xor(lam,e0,e1,f1),e0)),B,w,A,1)
        w2=sub(w,eta); assert w2[1-k]==0; B2=[rep(pt[0]+dl[0],pt[1]+dl[1])]; B2.append(add(B2[0],w2))
        A2=[sub(sub(B2[c],w),d[c]) for c in F]
        cross_sets(i,j,sub(B2[0],vec(xor(f1,e0,e1,w2[k]),xor(lam,e0))),B2,w2,A2,-1)
        return [add(x,eta) for x in d]
    pairs=list(itertools.combinations(range(t),2)); Np={}
    for i,j in pairs:
        ms=[m for m in range(t) if m!=i]; Np[i,j]=[]
        for l,m in enumerate(ms):
            G=[add(g[i,m,x],g[m,j,x]) for x in F]; H=[add(h[i,m,y],h[m,j,y]) for y in F]
            W=[sm(sub(s[j],s[i]),z[(l+x)%(t-1)]) for x in F]
            tok={(x,y):add(G[x],H[y]) for x in F for y in F}
            for k,v in tok.items(): Np[i,j].append((k,v))
            for x in F:
                o=transfer(i,j,(x,0),(0,1),(x+1,0),[tok[x,y] for y in F],sub(W[x],G[x]))
                for y in F: tok[x,y]=o[y]
            for y in F:
                o=transfer(i,j,(0,y),(1,0),(0,y+1),[tok[x,y] for x in F],neg[H[y]])
                for x in F: assert (o[x]==W[x]).all()
    w=rng.integers(0,1<<63,(D,q),dtype=np.int64)
    key=lambda X:np.bitwise_xor.reduce(w[np.arange(D),X],axis=-1)
    N=q*q; U=np.array([(x,y)+(0,)*r for x in range(q) for y in range(q)],np.uint8)
    nb=lambda X:X[...,0].astype(int)*q+X[...,1]
    L0=[k for k in range(q) if lin[k]==0]; L0=np.array([(x,y)+(0,)*r for x in L0 for y in L0],np.uint8)
    cls={};lst=[]
    def cid(v):
        b=v.tobytes()
        if b not in cls: cls[b]=len(lst); lst.append(v)
        return cls[b]
    HH=[(f,u0,[cid(add(v0,sm(y,om))) for y in range(q)],om) for f,u0,v0,om in sets]
    C=np.array(lst); assert all(x.tobytes() not in cls for x in z)
    phi=np.zeros((t,len(C),N,D),np.uint8); used=np.zeros((t,len(C),N),bool)
    for f,u0,cs,om in HH:
        us=np.unique(nb(add(np.array([add(u0,sm(x,om)) for x in range(q)])[:,None],L0[None])))
        ix=np.ix_(cs,us); assert not used[f][ix].any(); used[f][ix]=True; phi[f][ix]=om
    x=[add(add(U[None],sm(s[i],C)[:,None]),phi[i]) for i in range(t)]
    for i in range(t): assert (np.sort(nb(x[i]),axis=1)==np.arange(N)).all()
    P=np.int64(1000003); tot=0
    pts=lambda X:lin_t[X[...,0]]*p+lin_t[X[...,1]]; lin_t=np.array(lin)
    bys={k:[n for n in range(N) if lin[n//q]==k[0] and lin[n%q]==k[1]] for k in itertools.product(F,F)}
    for i,j in pairs:
        new=(key(sub(x[j],x[i]))+nb(x[i])*P).ravel()
        b=[add(U[None],np.broadcast_to(sm(s[m],C)[:,None],(len(C),N,D))) for m in(i,j)]
        old=(key(sub(b[1],b[0]))+nb(b[0])*P).ravel()
        ins=np.array([key(v)+np.int64(n)*P for k,v in Np[i,j] for n in bys[k]])
        dele=np.array([key(sm(sub(s[j],s[i]),zz))+np.int64(n)*P for zz in z for n in range(N)])
        assert (np.sort(np.concatenate([new,ins]))==np.sort(np.concatenate([old,dele]))).all(); tot+=len(new)
    print('spread' if spread else 'plain','t',t,'q',q,'p',p,'shears',len(sets),'changed classes',len(C),'pairs of leaves checked',tot,'ok',flush=True)
if __name__=='__main__':
    run(3,2,2,20); run(4,2,2,20); run(4,3,2,16); run(3,2,2,20,spread=True); run(4,2,2,20,spread=True); run(4,2,3,14,spread=True)

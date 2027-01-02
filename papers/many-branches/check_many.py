"""Windows with t <= q branches at degree q^e+1, q = 2^a.  Works with row orbits under T.
Elements of V = K^2 + T (K = F_q, T = K^r): integer arrays of a bit planes are packed as Python/numpy
columns: one array of shape (...,2+r) over range(q)."""
import sys, itertools, random
import numpy as np
def field(a):
    pol={1:3,2:7,3:11,4:19}[a]; q=1<<a
    def m(x,y):
        z=0
        while y:
            if y&1: z^=x
            x<<=1
            if x>>a: x^=pol
            y>>=1
        return z
    M=np.array([[m(x,y) for y in range(q)] for x in range(q)],np.uint8)
    inv=[0]+[next(y for y in range(q) if M[x][y]==1) for x in range(1,q)]
    return q,M,inv
def run(t,a,r,seed=1):
    q,M,inv=field(a); rng=np.random.default_rng(seed); assert t<=q
    D=2+r; N=q*q
    Bs=[np.array(b+(0,)*r,np.uint8) for b in itertools.product(range(q),repeat=2)]
    T=lambda:np.concatenate([np.zeros(2,np.uint8),rng.integers(0,q,r,dtype=np.uint8)])
    s=list(range(t)); sm=lambda c,x:M[c][x]
    def off(x,y):                                        # a point of K^2 off the line through x,y
        d=x^y
        for b in Bs:
            e=b^x
            if M[d[0]][e[1]]!=M[d[1]][e[0]]: return b
    pairs=list(itertools.combinations(range(t),2))
    z=[T() for _ in range(t-1)]
    g={}
    for p in pairs:
        L=[np.zeros(D,np.uint8)]+[T() for _ in range(N-1)]+[np.zeros(D,np.uint8)]
        g[p]=[L[k]^L[k-1] for k in range(1,N+1)]         # the N labels gamma, sum 0
    G=lambda i,j,k:g[min(i,j),max(i,j)][k]
    hosts=[]                                             # (fibre shifted, u0, v0, omega)
    def switch(i,j,A0,B0,A1,B1,a_):
        si=inv[s[i]^s[j]]
        v0=sm(si,a_^B0); v1=sm(si,a_^B1)
        hosts.append((i,a_^sm(s[i],v0),v0,A0^a_)); hosts.append((i,a_^sm(s[i],v1),v1,A1^a_))
        hosts.append((j,a_^sm(s[i],v0),v0,B0^B1))
    Np={p:[] for p in pairs}
    for i,j in pairs:
        ch=[lambda k:G(i,j,k)]+[(lambda m:lambda k:G(i,m,k)^G(m,j,k))(m) for m in range(t) if m not in(i,j)]
        for l,f in enumerate(ch):
            F=[f(k) for k in range(N)]; Np[i,j]+=list(zip(range(N),F))
            W=[sm(s[i]^s[j],z[(l+1)%(t-1)] if k in(0,N-1) else z[l]) for k in range(N)]
            rk=F[0]
            for k in range(N-1):
                al,be=Bs[k],Bs[k+1]; d,d1=rk,F[k+1]; o=off(al,be); h=T()
                switch(i,j,al,al^d,be^h,be^h^d1,o^T())
                h1=W[k]^h^d
                switch(i,j,al,be^h^d1,be^h1,al^h1^h^d,o^T())
                rk=d^d1^W[k]
            assert (rk==W[-1]).all()
    w=rng.integers(0,1<<63,(D,q),dtype=np.int64)         # Zobrist key for elements of V
    key=lambda X:np.bitwise_xor.reduce(w[np.arange(D),X],axis=-1)
    K=np.arange(q)
    cls={};lst=[]
    def cid(v):
        b=v.tobytes()
        if b not in cls: cls[b]=len(lst); lst.append(v)
        return cls[b]
    H=[(f,u0,[cid(v0^sm(y,om)) for y in K],om) for f,u0,v0,om in hosts]
    C=np.array(lst); zi=[cls.get(x.tobytes()) for x in z]; assert zi==[None]*len(z)
    nb=lambda X:X[...,0].astype(int)*q+X[...,1]
    phi=np.zeros((t,len(C),N,D),np.uint8); used=np.zeros((t,len(C),N),bool)
    for f,u0,cs,om in H:
        us=[nb(u0^sm(x,om)) for x in K]
        ix=np.ix_(cs,us); assert not used[f][ix].any(); used[f][ix]=True; phi[f][ix]=om
    U=np.array(Bs)
    x=[U[None]^sm(s[i],C)[:,None]^phi[i] for i in range(t)]
    for i in range(t):                                   # each class is parallel
        assert (np.sort(nb(x[i]),axis=1)==np.arange(N)).all()
    mult=lambda P,Q:np.sort(key(P^Q)+nb(P)*np.int64(1000003))
    tot=0
    for i,j in pairs:
        new=mult(x[i],x[j]).ravel()
        b=[U[None]^np.broadcast_to(sm(s[m],C)[:,None],(len(C),N,D)) for m in(i,j)]
        old=(key(b[0]^b[1])+nb(b[0])*np.int64(1000003)).ravel()
        enc=lambda L:np.array([key(d)+np.int64(al)*np.int64(1000003) for al,d in L])
        Ws=[(al,sm(s[i]^s[j],zz)) for al in range(N) for zz in z]
        lhs=np.sort(np.concatenate([new,enc(Np[i,j])])); rhs=np.sort(np.concatenate([old,enc(Ws)]))
        assert (lhs==rhs).all(); tot+=len(new)
    print('t',t,'q',q,'hosts',len(hosts),'changed classes',len(C),'pairs of leaves checked',tot,'ok')
if __name__=='__main__':
    run(3,2,25); run(4,2,25); run(5,3,20)

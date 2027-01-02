"""Check the identifying codes of Theorem 1.2 on every vertex. Needs NumPy and galois."""
import random, itertools, sys
import numpy as np, galois

def idcode(inc,P,L):
    """identifying code test on the incidence graph"""
    n,m=inc.shape
    A=np.zeros((n+m,n+m),bool); A[:n,n:]=inc; A[n:,:n]=inc.T; A|=np.eye(n+m,dtype=bool)
    C=[*P]+[n+l for l in L]; R=A[:,C]
    return R.any(1).all() and len(np.unique(np.packbits(R,axis=1),axis=0))==n+m
def build(q):
    F=galois.GF(q**4); g=F.primitive_element; N=(q**4-1)//(q-1)
    a=next(g**i for i in range(q**4) if (g**i)**(q*q)==-(g**i))
    X=g**np.arange(N); Y=X**(q*q); M=a*np.multiply.outer(X,Y); T=M+M**q+M**(q*q)+M**(q**3)
    col=np.array(T)==0; lines=set()
    for i in range(N):
        for j in np.nonzero(col[i])[0]:
            if j>i: lines.add(tuple(map(int,np.nonzero(col[i]&col[j])[0])))
    lines=sorted(lines); inc=np.zeros((N,N),bool)
    for k,l in enumerate(lines): inc[list(l),k]=True
    return F,g,a,T,col,inc,lines,N
def two_ovoids(q,F,g,a,N):
    # classes: x^(q^2+1) in h GF(q)*  <->  exponent of x mod (q+1) up to ...
    Q=q*q-1; step=q*q+1
    # N(g^i)=g^(i(q^2+1)); GF(q)* = exponents multiple of (q^4-1)/(q-1)=step*(q+1); so class = i mod (q+1)
    la=int(np.log(a))                     # h h' a^2 in GF(q)*
    assert (2*la)%step==0
    s=(-2*la//step)%(q+1)
    out=[]
    for i in range(q+1):
        j=(s-i)%(q+1)
        if i<j: out.append([x for x in range(N) if x%(q+1) in (i,j)])
    return out
def w_case(q):
    rng = random.Random(1)
    F,g,a,T,col,inc,lines,N=build(q); ov=two_ovoids(q,F,g,a,N)
    ok=[bool((inc[o].sum(0)==2).all()) for o in ov]
    print(q,'2-ovoids by formula:',len(ov),all(ok),{len(o) for o in ov},flush=True)
    if q%2: # two spreads sharing one line
        idx={l:k for k,l in enumerate(lines)}; Z=(q**4-1)//(q*q-1)
        S1=[idx[tuple(sorted({(i+j*Z)%N for j in range(q+1)}))] for i in range(Z)]
        X=[g**i for i in range(N)]; A=F(np.array([int(x) for x in X]))
        lam=(q**4-1)//(q-1)
        while True:
            y=A.copy()
            for _ in range(rng.choice([1,2])):
                p=A[rng.randrange(N)]; c=(g**lam)**rng.randrange(q-1)
                m=a*y*p**(q*q); B=m+m**q+m**(q*q)+m**(q**3); y=y+c*B*p
            im=np.log(y).astype(int)%N
            S2=[idx[tuple(sorted(int(im[x]) for x in lines[l]))] for l in S1]
            if len(set(S1)&set(S2))==1: break
        l0=(set(S1)&set(S2)).pop(); L=sorted(set(S1)|set(S2)); P=set(ov[0])
        extra=[x for x in lines[l0] if x not in P][:-1]; P=sorted(P|set(extra))
        form=4*q*q+q+1
    else:
        # lines set dual to a 2-ovoid: use exact cover search through orbits of the same cyclic group
        perm=[(x+q*q-1)%N for x in range(N)]; idx={l:k for k,l in enumerate(lines)}
        lp=[idx[tuple(sorted(perm[x] for x in l))] for l in lines]; seen=set();orb=[]
        for l in range(N):
            if l in seen: continue
            o=[];x=l
            while x not in seen: seen.add(x);o.append(x);x=lp[x]
            orb.append(o)
        L=None
        for r in range(1,5):
            for c in itertools.combinations(range(len(orb)),r):
                s=sum((orb[i] for i in c),[])
                if len(s)==2*q*q+2 and (inc[:,s].sum(1)==2).all(): L=s;break
            if L: break
        P=ov[0]; form=4*q*q+4
    print('   code size',len(P)+len(L),'formula',form,'identifying:',bool(idcode(inc,P,L)),' Beke upper',4*q*q+2*((q+1)//2)*(q-1)+2*q-2,flush=True)

def t2star(q):
    F=galois.GF(q); E=[int(x) for x in F.elements]
    mul=np.array(F(E)[:,None]*F(E)[None,:]).astype(int); add=np.array(F(E)[:,None]+F(E)[None,:]).astype(int)
    O=[(1,t,int(mul[t][t])) for t in E]+[(0,0,1),(0,1,0)]
    pts=list(itertools.product(E,repeat=3)); ix={p:i for i,p in enumerate(pts)}
    classes=[]
    for d in O:
        cl=set()
        for p in pts: cl.add(frozenset(ix[tuple(int(add[p[k]][mul[s][d[k]]]) for k in range(3))] for s in E))
        classes.append(sorted(map(sorted,cl)))
    lines=sum(classes,[]); inc=np.zeros((q**3,len(lines)),bool)
    for j,l in enumerate(lines): inc[l,j]=True
    dot=lambda n,p:int(add[add[mul[n[0]][p[0]]][mul[n[1]][p[1]]]][mul[n[2]][p[2]]])
    n=next(n for n in pts if any(n) and all(dot(n,d) for d in O))
    P=[i for i,p in enumerate(pts) if dot(n,p) in (0,1)]; L=list(range(2*q*q))
    print('T2*(O) q',q,'size',len(P)+len(L),'=4q^2',4*q*q,bool(idcode(inc,P,L)),'twice',(inc[P].sum(0)==2).all(),(inc[:,L].sum(1)==2).all())

for q in (3, 4, 5, 7): w_case(q)
for q in (4, 8): t2star(q)

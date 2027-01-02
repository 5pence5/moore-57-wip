"""Four erased vertices of the symplectic graph on 2^(2d)-1 vertices can be restored as a different graph."""
import itertools,numpy as np
def rank2(A):
    R=[int(''.join(map(str,r)),2) for r in A];k=0
    while R:
        p=R.pop()
        if p:
            k+=1;b=p.bit_length()-1;R=[r^p if r>>b&1 else r for r in R]
    return k
for d in (2,3,4):
    V=np.array(list(itertools.product((0,1),repeat=2*d))[1:]);J=np.zeros((2*d,2*d),int)
    for i in range(d): J[2*i,2*i+1]=J[2*i+1,2*i]=1
    A=(V@J@V.T)%2;ix={tuple(v):i for i,v in enumerate(V)}
    e=np.eye(2*d,dtype=int);found=False
    v=len(V)
    for a,b,c in itertools.combinations(range(v),3):
        w=(V[a]+V[b]+V[c])%2
        if not w.any(): continue
        S=[a,b,c,ix[tuple(w)]]
        if len(set(S))<4 or len({A[np.ix_(S,S)].sum(1)[i] for i in range(4)})>1: continue
        B=A.copy();h=[x for x in range(v) if x not in S and A[x,S].sum()==2]
        if not h or any(A[x,S].sum() not in(0,2,4) for x in range(v) if x not in S): continue
        for x in h:
            for s in S: B[x,s]^=1;B[s,x]^=1
        k=A[0].sum();lam={int(z) for z in (B@B)[B==1]};mu={int(z) for z in (B@B)[(B==0)&~np.eye(v,dtype=bool)]}
        if rank2(B)!=rank2(A): found=True;break
    print("d",d,"v",v,"k",k,"lambda,mu",lam,mu,"2-ranks",rank2(A),rank2(B),"different graph" if found else "no change of rank seen")

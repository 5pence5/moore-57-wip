"""Check the two further families: parameters used in the lower bound, and the fixed probe sets."""
import itertools, numpy as np
def dist(A):
    F=A.astype(np.float32); C=F@F; np.fill_diagonal(C,0)
    D=np.where(A,1,np.where(C>0,2,3)); np.fill_diagonal(D,0); return D,C
def furedi(q,t):
    H=[h for h in range(1,q) if pow(h,t,q)==1]; assert len(H)==t
    cls={};rep=[]
    for x in itertools.product(range(q),repeat=2):
        if x!=(0,0) and x not in cls:
            for h in H: cls[(x[0]*h%q,x[1]*h%q)]=len(rep)
            rep.append(x)
    R=np.array(rep); A=np.isin(R@R.T%q,H); np.fill_diagonal(A,False)
    D,C=dist(A); deg=A.sum(0)
    assert deg.min()>=q-1 and deg.max()<=q and C.max()<=t
    assert (D!=2).sum(0).max()<=q+(q-1)//t
    Tset={(a*b-c)*pow(1-a,-1,q)%q for a in H for b in H for c in H if a!=1 and b!=c}-{0}
    fam=lambda p:{cls[(c*p[0]%q,c*p[1]%q)] for c in range(1,q)}
    base=fam((1,0))|fam((0,1))
    cs=[] if t==1 else [1] if not Tset else next(([1,c] for c in range(2,q) if not any(u*c%q in Tset for u in Tset)),None)
    if cs is None: print("furedi",q,t,"q too small for the two extra families"); return
    S=base.union(*[fam((1,c)) for c in cs]); ok=len(np.unique(D[:,sorted(S)],axis=0))==len(rep)
    print("furedi",q,t,"n",len(rep),"probes",len(S),"=",2+len(cs),"(q-1)/t; all located:",ok); assert ok
def space(d,q):
    P=[x for x in itertools.product(range(q),repeat=d+1) if any(x) and next(c for c in x if c)==1]
    R=np.array(P); A=(R@R.T%q==0); np.fill_diagonal(A,False); D,C=dist(A)
    k=(q**d-1)//(q-1); l=(q**(d-1)-1)//(q-1)
    assert D.max()==2 and A.sum(0).min()>=k-1 and A.sum(0).max()<=k and C.max()<=l
    S=[i for i,x in enumerate(P) if sum(c!=0 for c in x)<=2]
    assert len(S)==d+1+(d+1)*d//2*(q-1)
    ok=len(np.unique(D[:,S],axis=0))==len(P); print("space",d,q,"n",len(P),"probes",len(S),ok); assert ok
for a in ((11,1),(13,2),(31,2),(31,3),(61,3),(61,4),(41,5),(61,5)): furedi(*a)
for a in ((2,5),(2,11),(3,3),(3,5),(3,7),(3,11),(4,3),(4,5)): space(*a)

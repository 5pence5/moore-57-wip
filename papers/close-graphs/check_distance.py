"""Checks for 'How close can two strongly regular graphs be?'  Needs numpy. Runs in under a minute."""
import itertools, collections, random
import numpy as np

def params(A):
    n=len(A);A2=A@A;off=~np.eye(n,dtype=bool)
    assert (A==A.T).all() and not A.diagonal().any()
    k=set(A.sum(0).tolist());l=set(A2[A==1].tolist());m=set(A2[(A==0)&off].tolist())
    assert len(k)==len(l)==len(m)==1
    return n,k.pop(),l.pop(),m.pop()
def roots(p):
    n,k,l,mu=p;c=l-mu;N=round((c*c+4*(k-mu))**.5);assert N*N==c*c+4*(k-mu);return (c+N)//2,(c-N)//2
def graph(V,f):return np.array([[int(a!=b and f(a,b)) for b in V] for a in V])
def symp(d):
    V=[v for v in itertools.product(range(2),repeat=d) if any(v)]
    return graph(V,lambda a,b:sum(a[i]*b[i+1]-a[i+1]*b[i] for i in range(0,d,2))%2==0)
pairs=lambda n:list(itertools.combinations(range(n),2))
tri=lambda n:graph(pairs(n),lambda a,b:bool(set(a)&set(b)))
rook=lambda n:graph(list(itertools.product(range(n),repeat=2)),lambda a,b:a[0]==b[0] or a[1]==b[1])
petersen=graph(pairs(5),lambda a,b:not set(a)&set(b))
pentagon=graph(range(5),lambda a,b:(a-b)%5 in(1,4))

def switchings(A,m):
    """all two-set switchings with sets of size m; yields e, number switched, new graph"""
    n=len(A);sets=list(itertools.combinations(range(n),m));X=np.zeros((len(sets),n),int)
    for i,s in enumerate(sets):X[i,list(s)]=1
    R=X@A
    for i in range(len(sets)):
        f=R[i]-R[i+1:];inn=X[i]+X[i+1:];out=inn==0;e=f*(X[i]-X[i+1:])
        ok=(inn.max(1)==1)&np.where(out,(f==0)|(abs(f)==m),True).all(1)
        ok&=np.where(out,-99,e).max(1)==np.where(out,99,e).min(1)
        for j in np.nonzero(ok)[0]:
            w=np.where(out[j]&(abs(f[j])==m),np.sign(f[j]),0)
            if w.any():
                D=np.outer(X[i]-X[i+1+j],w)
                yield int(np.where(out[j],-99,e[j]).max()),int(abs(w).sum()),A-D-D.T

def minimum(A):
    """least positive L over ALL relabellings"""
    n=len(A);E=[(i,j) for i,j in pairs(n) if A[i,j]];best=10**9;it=itertools.permutations(range(n))
    while True:
        P=np.array(list(itertools.islice(it,200000)),dtype=np.int8)
        if not len(P):return best
        L=len(E)-sum(A[P[:,i],P[:,j]] for i,j in E);L=L[L>0]
        if len(L):best=min(best,int(L.min()))
for nm,A in (("pentagon",pentagon),("3x3 rook graph",rook(3)),("Petersen graph",petersen)):
    L=minimum(A);print(nm,params(A),"least L over all relabellings:",L);assert L==(2 if nm=="pentagon" else 4)

G26=open(__file__.replace("check_distance.py","graph26.txt")).read().split()
A=np.array([[int(x) for x in r] for r in G26]);p=params(A);found=0
def k4(A):return sorted(int(np.trace(np.linalg.matrix_power(A[np.ix_(N,N)],3))) for N in (np.nonzero(r)[0] for r in A))
for e,h,B in switchings(A,2):
    if int((A-B).clip(0).sum()//2)==8:
        assert params(B)==p;found+=1;last=B
print("26-vertex graph",p,"switchings with L=8:",found,"| profiles of K4 counts differ (so not isomorphic):",k4(A)!=k4(last))
assert p==(26,10,3,4) and found>0 and k4(A)!=k4(last)

tot=0
for nm,A in (("T(8)",tri(8)),("rook 4x4",rook(4)),("Sp(4,2)",symp(4)),("Sp(6,2)",symp(6)),("26",A)):
    p=params(A);r,s=roots(p);least=10**9
    for m in (1,2):
        for e,h,B in itertools.islice(switchings(A,m),400):
            L=int((A-B).clip(0).sum()//2)
            assert params(B)==p and h*m==2*(r-e)*(e-s) and L==h*m;least=min(least,L);tot+=1
    n,k,l,mu=p
    if abs(l-mu+1)<=1:assert least>=min(k-mu,k-l-1)+2
print("two-set count verified on",tot,"switchings")

random.seed(3);tot=0
for A in (tri(8),rook(4),symp(6)):
    n,k,l,mu=params(A);c=l-mu
    for _ in range(20000):
        C=random.sample(range(n),4);S=A[np.ix_(C,C)]
        if len(set(S.sum(0)))>1:continue
        d=int(S[0].sum());cs=A[C].sum(0);out=[v for v in range(n) if v not in C]
        if any(cs[v]%2 for v in out):continue
        h=sum(cs[v]==2 for v in out);assert 4*h==4*(3*(k-mu)-(4+c)*d+d*d);tot+=1
print("one-set count verified on",tot,"sets")

left=[]
for q in range(4,99,2):
    for d in range(0,min(q,15)):
        x=4*((q-1)*(12-d)+d*d)
        if x>0 and x%q==0 and x//q<=99-q and x*(q-2)<=8*q*(q-1) and 9*d<=27+q:left.append((q,d))
print("parameters (99,14,1,2): possible (q,d) left:",left)
assert not left

"""Look for the six lines of Theorem 1.3 at q = 2, 3 or 4 and test the code on every point.

Run: python3 check_six_lines.py q. Needs NumPy and galois."""
import sys,itertools,random,numpy as np,galois,time
q=int(sys.argv[1]); Q=q*q; F=galois.GF(Q); rng=np.random.default_rng(1)
norm=F(np.arange(Q))**(q+1)
pts=[]
for lead in range(5):
    k=4-lead
    for t in itertools.product(range(Q),repeat=k):
        pts.append((0,)*lead+(1,)+t)
V=F(np.array(pts)); V=V[np.array((V**(q+1)).sum(1))==0]; n=len(V); assert n==(Q+1)*(q**5+1)
bar=V**q
def perp(W): return np.array(V@(W**q).T)==0       # V x W
def norml(W):
    W=np.array(W); i=(W!=0).argmax(1); return F(W)/F(W[np.arange(len(W)),i])[:,None]
def line():
    x=V[rng.integers(n)][None]; c=np.nonzero(perp(x)[:,0])[0]
    while True:
        y=V[rng.choice(c)]
        if (y!=x[0]).any(): break
    el=F(np.arange(Q))
    return norml(np.vstack([x,y[None]+el[:,None]*x]))
def classes(C):
    _,cnt=np.unique(np.packbits(perp(C),axis=1),axis=0,return_counts=True); return n-len(cnt)
def test(k,tries):
    res=[]
    for _ in range(tries):
        L=[line() for _ in range(k)]; u=classes(F(np.vstack(L))); res.append(u)
        if u==0:
            C=F(np.vstack([l[:-1] for l in L])); D=perp(C); C2=np.unique(np.array(C),axis=0)
            if D.any(1).all() and classes(C)==0: return res,len(C2)
    return res,None
t=time.time()
print('q',q,'points',n,'six lines:',*test(6,40 if q<4 else 12),'target',6*Q,round(time.time()-t,1))
print('   five lines, unresolved',test(5,8 if q<4 else 3)[0])

"""Random exchanges in planes of order 2, 3, 4: least number of wrong lines found that is not 0.
A search, not a proof. Orders 2 and 3 take a few seconds. Use --full to add order 4 and longer
runs, which takes a few minutes."""
import random,math,sys
def plane(n): # cyclic difference sets
    D={2:[0,1,3],3:[0,1,3,9],4:[0,1,4,14,16],5:[0,1,3,8,12,18]}[n]; N=n*n+n+1
    return N,[sorted((d+i)%N for d in D) for i in range(N)]
def run(n,T,seed):
    random.seed(seed); N,L=plane(n); L=[set(l) for l in L]
    X=[[len(L[i]&L[j])!=1 if i!=j else False for j in range(N)] for i in range(N)]
    def w(): return sum(any(r) for r in X)
    cur=0;best=99;t=2.0
    bad=0
    for s in range(T):
        i,j=random.sample(range(N),2); A=list(L[i]-L[j]);B=list(L[j]-L[i])
        if not A: continue
        a=random.choice(A);b=random.choice(B)
        def ap(a,b):
            L[i].remove(a);L[i].add(b);L[j].remove(b);L[j].add(a)
            for k in (i,j):
                for m in range(N):
                    if m!=k: X[k][m]=X[m][k]=len(L[k]&L[m])!=1
        ap(a,b); new=w()
        t=0.3+1.2*(1+math.cos(s/3000))/2
        cost=lambda v: v if v else 6*n   # keep away from planes
        if cost(new)<=cost(cur) or random.random()<math.exp((cost(cur)-cost(new))/t):
            cur=new
            if 0<cur<best: best=cur
        else: ap(b,a)
    return best
full = "--full" in sys.argv
ok = True
for n in (2, 3, 4) if full else (2, 3):
    found = [run(n, 40000 if full else 8000, s) for s in range(4 if full else 2)]
    print(f"order {n}: least number of wrong lines found {min(found)}, 2n = {2 * n}", flush=True)
    ok = ok and min(found) == 2 * n
print("all checks passed" if ok else "different from the paper")
sys.exit(not ok)

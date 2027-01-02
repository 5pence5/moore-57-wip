# feasible (a,b,s) : all Gauss weights rational. degrees k=a+1<=l=b+1. y=t-a-b
import sys
from flint import fmpz_poly as Z, fmpq_poly as Q, fmpq
from multiprocessing import Pool
def fam(a,b,s,odd):
    y=Z([0,1]); P=[Z([1]), Z([-1,1]) if odd else Z([a-1,1])]
    for i in range(1,s):
        c=a*b if (odd or i>1) else a*(b+1)
        P.append(y*P[i]-c*P[i-1])
    return P
def test(a,b,s,odd):
    P=fam(a,b,s,odd); p=P[s]
    d=p.derivative()*P[s-1]
    if odd: d=d*Z([a+b,1])
    c,f=p.factor()
    for g,e in f:
        if g.degree()>1 and (d%g).degree()>0: return None
    return [[int(x) for x in g.coeffs()] for g,e in f]
def work(x):
    a,B,S=x; r=[]
    for b in range(a,B+1):
        for s in range(2,S+1):
            for odd in (0,1):
                t=test(a,b,s,odd)
                if t: r.append((2*s+odd,a+1,b+1,t))
    return r
if __name__=="__main__":
    A,B,S=map(int,sys.argv[1:])
    with Pool(4) as p:
        for r in p.imap(work,[(a,B,S) for a in range(1,A+1)],chunksize=1):
            for x in r: print(*x)

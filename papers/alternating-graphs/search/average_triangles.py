# average number of triangles per vertex = 3t/n = C/r in lowest terms; which degrees k survive?
from math import gcd,isqrt
from sympy import divisors
def run(r):
    out=set()
    # 4k-3 not a square: n | 65 r
    for d in divisors(65*r):
        k=isqrt(d-1)
        if k>=2 and k*k+1==d and isqrt(4*k-3)**2!=4*k-3:
            num=r*k*(k-2)*(4*k-7); n=k*k+1
            if num%(8*n)==0 and gcd(num//(8*n),r)==1: out.add((k,num//(8*n)))
    # square: 65C=(4k-7)i, 2C<=rk
    for i in range(0,20*r):
        for D in divisors(975*r+200*i):
            if D<3 or D%2==0: continue
            k=(D*D+3)//4;q=4*k-7;n=k*k+1
            if q*i%65: continue
            C=q*i//65
            if 2*C>r*k or gcd(C,r)!=1: continue
            if n*C%(3*r) or 2*n*C%(r*q): continue   # t whole, w whole
            w=2*n*C//(r*q); y=k*k-2*k-4*w
            if y%D: continue
            s=k*k-2*w; d=y//D
            if (s+d)%2 or abs(d)>s: continue
            out.add((k,C))
    return sorted(out)
for r in range(1,11): print(r,run(r))

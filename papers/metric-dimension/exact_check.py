from sympy import divisors
from math import log
from fractions import Fraction as F
import sys
def full(k,b1,b2,c2,c3,ths):
    a=[0,k-1-b1,k-b2-c2,k-c3]
    if min(a)<0 or k*b1%c2: return 0
    k2=k*b1//c2
    if k2*b2%c3: return 0
    K=[1,k,k2,k2*b2//c3]; v=sum(K)
    if any(x*y%2 for x,y in zip(K,a)): return 0
    U=[];M=[]
    for x in ths:
        u=[F(1),F(x,k)];u.append(((x-a[1])*u[1]-1)/b1);u.append(((x-a[2])*u[2]-c2*u[1])/b2)
        assert (x-a[3])*u[3]==c3*u[2]
        m=v/sum(p*q*q for p,q in zip(K,u)); 
        if m.denominator!=1: return 0
        U.append(u);M.append(int(m))
    for i in range(3):
        for j in range(i,3):
            for l in range(j,3):
                if sum(K[t]*U[i][t]*U[j][t]*U[l][t] for t in range(4))<0: return 0
    C=[0,1,c2,c3];B=[k,b1,b2,0]
    M1=[[C[h] if j==h-1 else a[h] if j==h else B[h] if j==h+1 else 0 for j in range(4)] for h in range(4)]
    mul=lambda X,Y:[[sum(X[i][l]*Y[l][j] for l in range(4)) for j in range(4)] for i in range(4)]
    Z=mul(M1,M1);M2=[[F(Z[i][j]-a[1]*M1[i][j]-(i==j)*k,c2) for j in range(4)] for i in range(4)]
    Z=mul(M1,M2);M3=[[F(Z[i][j]-a[2]*M2[i][j]-b1*M1[i][j],c3) for j in range(4)] for i in range(4)]
    if any(w<0 or w.denominator!=1 for m in (M2,M3) for r in m for w in r): return 0
    L=v-k2; return dict(v=v,L=L,e=log(L)/log(v),m=M,K=K,p333=M3[3][3])
if __name__=='__main__':
  for q in range(1,31):
    R=q**2*(2*q+1)**2*(2*q*q+2*q+1)*(q*q+q+1)*(q+1)
    out=[]
    for D in divisors(R):
        if (D+2*q+1)%(q+1): continue
        n=(D+2*q+1)//(q+1)
        if n<=2: continue
        k=q*n*(n-1)
        r=full(k,(n-2)*(n*q+1),q+1,q+1,k-q*n,(q*n,q*n-2*q-1,-n))
        if r: out.append((n,D,round(r['e'],4)))
    top=q*(2*q+1)*(q*q+q+1)*(2*q*q+2*q+1)
    print(q,len(out),[(n,D,e,str(F(D,top))) for n,D,e in out[-4:]])

"""Checks for Parts III and IV: the Arf formula on all six-vertex graphs with A^3=A mod 2, the Petersen and
Hoffman--Singleton graphs, the determinant rule modulo 8, and the arithmetic. Needs NumPy 2 and SymPy."""
import numpy as np, sympy, sys
from itertools import combinations
def basis(rows):
    B=[]
    for r in rows:
        for b in B:r=min(r,r^b)
        if r:B.append(r)
    return B
def span(B):
    a=np.zeros(1,np.uint64)
    for b in B:a=np.concatenate([a,a^np.uint64(b)])
    return a
def par(x):
    return np.bitwise_count(x)&1
def quad(x,A,diag=0):
    n=len(A);t=np.zeros(len(x),np.uint8)
    for i in range(n):
        row=sum(int(A[i,j])<<j for j in range(i+1,n))+(diag<<i)
        t^=((x>>np.uint64(i))&np.uint64(1)).astype(np.uint8)&par(x&np.uint64(row)).astype(np.uint8)
    return t
def s2(F):
    F=F%2; t=int(np.trace(F)); return ((t*t-int(np.trace(F@F)))//2)%2
def test(A,name,verbose=True):
    n=len(A);R=np.triu(A,1)
    C=basis([sum(int(b)<<j for j,b in enumerate(r)) for r in A%2]);m=len(C)//2
    x=span(C);S=int((1-2*quad(x,A).astype(int)).sum())
    F=(A@R)%2
    pred=(s2(F)+m*(m-1)//2)%2
    assert abs(S)==2**m and (S<0)==pred,(name,S,pred)
    if verbose: print(name,'dim C',2*m,'sum',S,'=2^%d'%m,'predicted Arf',pred)
# all graphs on 6 vertices with A^3=A mod 2
c=neg=0
E=list(combinations(range(6),2))
for M in range(1,1<<15):
    A=np.zeros((6,6),int)
    for e,(i,j) in enumerate(E):
        if M>>e&1:A[i,j]=A[j,i]=1
    if ((A@A@A-A)%2).any(): continue
    test(A,'',False);c+=1
print('6-vertex graphs with A^3=A mod 2:',c,'all agree')
# Petersen
V=list(combinations(range(5),2));Pt=np.array([[int(not set(a)&set(b)) for b in V] for a in V]);test(Pt,'Petersen')
n=50;A=np.zeros((n,n),int)
for h in range(5):
  for j in range(5):
    for a,b in [(5*h+j,5*h+(j+1)%5),(25+5*h+j,25+5*h+(j+2)%5)]: A[a,b]=A[b,a]=1
    for i in range(5):
      a,b=5*h+j,25+5*i+(h*i+j)%5;A[a,b]=A[b,a]=1
test(A,'Hoffman-Singleton')
# det mod 8 rule on both eigenlattices whose reduction mod 2 is K: Petersen -2 (dim4), HS 2 (dim28)
from sympy import Matrix
from sympy.matrices.normalforms import smith_normal_form
def det_lat(Pnum,den):  # order of P Z^n / Z^n
    d=smith_normal_form(Matrix(Pnum.tolist()),domain=sympy.ZZ);D=1
    for i in range(len(Pnum)):
        v=abs(int(d[i,i]))
        if v: D*=den//np.gcd(den,v)
    return int(D)
def K_arf(A):
    N=len(A);Q=(np.eye(N,dtype=int)+A@A)%2
    K=basis([sum(int(b)<<j for j,b in enumerate(r)) for r in Q]);x=span(K[:]) if len(K)<25 else None
    if x is not None:
        w=np.bitwise_count(x).astype(int);assert not (w&1).any();s=int((1-2*((w//2)&1)).sum());return len(K),s
    # split: sum over chunks
    lo=span(K[:22]);s=0
    for h in span(K[22:]):
        w=np.bitwise_count(lo^h).astype(int);s+=int((1-2*((w>>1)&1)).sum())
    return len(K),s
for nm,G,lam,oth,k in (('Petersen',Pt,-2,1,3),('HS',A,2,-3,7)):
    N=len(G);den=(lam-oth)*N  # P=(A-oth I)/(lam-oth) - (k-oth)/((lam-oth)N) J
    Pn=N*(G-oth*np.eye(N,dtype=int))-(k-oth)
    if den<0: Pn,den=-Pn,-den
    D=det_lat(Pn,den);dK,s=K_arf(G);m=dK//2
    print(nm,'det',sympy.factorint(D),'mod8',D%8,'K dim',dK,'sum',s,'rule',((-1)**m*5**(s<0))%8)
# arithmetic of Part III, Section 6 and Part IV, Section 3
from math import comb
from fractions import Fraction
upper=comb(440,2)-92625-1596-381+381
assert upper==2359 and Fraction(57*381**2,381+56*55)>2390
assert comb(92625,2)%2==0 and comb(57,2)%2==0 and comb(865,2)%2==0
D=lambda r3,r5:13*3**(r3-1)*5**r5
assert D(753,753)<2**2945 and D(431,975)<2**2950 and D(1213,441)<2**2950
assert 295113*1>=295000 and min(a+b for a in range(431,1522,2) for b in range(441,1522,2) if D(a,b)>2**2951)==1408
print('arithmetic checks pass')

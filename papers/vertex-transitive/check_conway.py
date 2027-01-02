#!/usr/bin/env python3
"""Finite checks for "Vertex-transitive graphs in Conway's family". Plain Python, no packages.
The list of primitive groups is made separately by search/primitive_groups.g, which needs GAP."""
def primes(n):
    f=[];d=2
    while d*d<=n:
        if n%d==0:
            f.append(d)
            while n%d==0: n//=d
        d+=1
    return set(f+([n] if n>1 else []))
def allowed(n,ps):
    for p in ps:
        while n%p==0: n//=p
    return n==1
def order(a,p):
    e,x=1,a%p
    while x!=1: x=x*a%p;e+=1
    return e
def phi(e,x):
    v=x**e-1
    for d in range(1,e):
        if e%d==0: v//=phi(d,x)
    return v
# Conway's family: k=u^2+u+2, n=(k^2+2)/2, the multiplicity of u is a whole number
fam={}
for u in range(1,2000):
    k=u*u+u+2;n=(k*k+2)//2
    if ((u+1)*(n-1)-k)%(2*u+1)==0: fam[k]=(n,u)
assert fam=={4:(9,1),14:(99,3),22:(243,4),112:(6273,10),994:(494019,31)}
def rule(k,s,t,p,r):
    return (k-s)%p==0==(k-t)%r and (s-t)%p and (s-t)%r and (p-1)%r and (r-1)%p
for k,p,r,stab,others in ((112,17,41,{3,5,7,11},{2,17,41}),(994,107,19,{3,5,7,11,31,71},{2,19,107})):
    n,u=fam[k]
    assert rule(k,u,-u-1,p,r) and n%p==0==n%r and n%p**2 and n%r**2
    small=[0,2]+[d for d in fam if d<k]
    found=set().union(*(primes(k-d) for d in small))-{2}
    assert found==stab and not {p,r}&found
    # groups of Lie type in characteristic l: which e have all primes of Phi_e(l) allowed?
    Pi=stab|others; both=[]
    assert primes(n)<=Pi
    for l in sorted(Pi):
        good=[e for e in {1,2,6}|{order(l,c) for c in Pi-{l}} if allowed(phi(e,l),Pi)]
        fit={c:None if c==l else [e for e in good if e%order(l,c)==0] for c in (p,r)}
        if all(v is None or v for v in fit.values()): both.append((l,fit))
    assert both==([(2,{17:[8],41:[20]})] if k==112 else [])
assert primes(phi(5,16))=={5,11,31,41} and phi(6,4)==phi(12,2)==13 and phi(10,4)==phi(20,2)==205
# the two other strongly regular parameter sets
for n,k,l,m,s,t,p,r in ((329,40,3,5,5,-7,7,47),(1189,132,11,15,9,-13,41,29)):
    assert s+t==l-m and s*t==m-k and n==p*r and rule(k,s,t,p,r) and min(p,r)>max(l,m)
    for q in (p,r):
        for d in range(k%q,k,q):
            if d*(d-l-1)%m: continue
            N=1+d+d*(d-l-1)//m
            assert d*N%2 or N*(k-d)>n-N or (n-N)%q
# mixed Moore graphs: b undirected and z directed edges at each vertex
def smaller(b,z):
    yield from ((0,0),(0,1),(1,0),(2,0))
    for u in range(b):
        for y in range(z+1):
            x=u*u+u+1
            if x<=b and (x,y)!=(b,z) and (4*y-3)*(4*y+5)%(2*u+1)==0: yield x,y
for n,b,z,u,p,r in ((154,3,9,1,11,7),(238,3,12,1,7,17),(374,7,12,2,17,11),(598,3,21,1,23,13),(754,3,24,1,13,29),(1102,21,12,4,29,19)):
    k=b+z
    assert n==k*k+z+1==2*p*r and b==u*u+u+1 and (4*z-3)*(4*z+5)%(2*u+1)==0 and rule(k,u,-u-1,p,r)
    for q in (p,r):
        assert not any((n-(x+y)**2-y-1)%q==(b-x)%q==(z-y)%q==0 for x,y in smaller(b,z))
# The infinite family without triangles: the count up to t = 20000, and the two small cases.
def largest(n):
    b=1;d=2
    while d*d<=n:
        while n%d==0: b=d;n//=d
        d+=1
    return max(b,n)
L=[0]*3+[largest(t*t-t+2) for t in range(3,20002)]
good=[t for t in range(3,20001) if t%4 and L[t]>2*t and L[t+1]>2*t]
assert len(good)==6762 and sum(1 for t in range(3,20001) if t%4)==14998
for t in good:
    p,r,n=L[t],L[t+1],(t*t-t+2)*(t*t+t+2)//2
    assert n%(p*r)==0 and n%p**2 and n%r**2 and (p-1)%r and (r-1)%p
for t,n,p,r in ((7,1276,11,29),(9,3404,37,23)):
    assert n==(t*t-t+2)*(t*t+t+2)//2 and (t*t-t+2)%p==0==(t*t+t+2)%r and n%p**2 and n%r**2
    assert all(N%p and N%r for N in (1,2)+tuple((s**4+3*s*s+4)//2 for s in range(1,t) if s*s+1<=t))

# Involutions of the graph on 6273 vertices: possible numbers of fixed vertices.
def involution(N):
    F=[(f,57+f*(f-1)//2-N) for f in range(0,112,2)]
    F=[(f,i) for f,i in F if 0<=i<=56-f//2 and 1+f*f//2<=N]
    reach={(0,0,0)}                      # vertices used, edges to moved vertices, twice the sum of i modulo 21
    for f,i in F:
        new=set()
        for used,cost,a in reach:
            for m in [0]+list(range(max(1,1+f*f//2),N-used+1)):
                c=cost+m*(56-f//2+i)
                if c>6273-N: break
                if m*f//2%3==0: new.add((used+m,c,(a+2*m*i)%21))
        reach=new
    return any(u==N and (a+11*N-123)%21==0 for u,c,a in reach)
Ns=[N for N in range(1,90,2) if involution(N)]
assert Ns==[1,9,13,15,19,21,25,27,31,33,37,39,43,45,49,51,55,57,61,63,67,69,87],Ns
assert [N for N in Ns if N%17==0]==[51] and not [N for N in Ns if N%41==0]
assert not [N for N in Ns if N%11==3 and N%5==3] and [N for N in Ns if N%5==3 and N%7==1]==[43]

# Possible sizes of the common fixed set of an element of order 3 and a 2-group that it normalises.
from itertools import combinations
grid=[(x,y) for x in range(3) for y in range(3)]; sizes=set()
def closed(S):
    for a,b in combinations(S,2):
        if a[0]==b[0] or a[1]==b[1]:
            if (-a[0]-b[0])%3*3+(-a[1]-b[1])%3 not in {3*x+y for x,y in S}: return False
        elif ((a[0],b[1]) in S)!=((b[0],a[1]) in S): return False
    return True
for m in range(512):
    S={g for i,g in enumerate(grid) if m>>i&1}
    if closed(S): sizes.add(len(S))
assert sizes=={0,1,2,3,9},sizes

# No set of at most 87 fixed vertices can carry A7 when the 7-elements fix nothing (Section 8, p = 7).
# (length, points fixed by a 3-cycle, by a 5-cycle); each point stands for an orbit of 2^j vertices.
T=[(7,4,2),(21,6,1),(35,5,0),(42,12,2),(42,0,2),(70,4,0),(70,10,0)]
items=[(m*w,a*b3,c*(w%5),a if w>2 else 0) for m,a,c in T for w,b3 in ((1,1),(2,2),(4,1),(8,2)) if m*w<=87]
def cover(j,n,x,y,slack):
    if n>87 or x>9 or y>3: return False
    if j==len(items): return n%2==1 and (x in (1,3,9) or slack and any(z>=x and (z-x)%3==0 for z in (1,3,9)))
    return any(cover(j+1,n+c*items[j][0],x+c*items[j][1],y+c*items[j][2],slack or c and items[j][3]) for c in range(87//items[j][0]+1))
assert not cover(0,0,0,0,False)
print("The family without triangles: 6762 of 14998 values of t; involutions and the A7 check as stated.")
print("Conway's family: five sizes, stabiliser primes and groups of Lie type as stated; the eight further cases pass.")

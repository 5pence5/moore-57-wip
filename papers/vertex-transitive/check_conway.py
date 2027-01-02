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
print("Conway's family: five sizes, stabiliser primes and groups of Lie type as stated; the eight further cases pass.")

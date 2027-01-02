#!/usr/bin/env python3
"""Checks for 'Graphs that take turns at the Moore condition'. Needs numpy and sympy."""
import itertools, numpy as np, sympy as sp
def theta(A,k):
    return (k-1)*np.eye(len(A),dtype=int)+1-A@A.T
def tri(A): return int(np.trace(A@A@A))//6
def ok(A,k): return set(np.unique(A))=={0,1} and (A==A.T).all() and not A.diagonal().any() and (A.sum(0)==k).all()
# degree 4: the grid
pts=list(itertools.product(range(3),repeat=2)); V=pts+[('p',i) for i in range(3)]+[('m',i) for i in range(3)]+['u','v']
ix={x:i for i,x in enumerate(V)}
def graph(f):
    A=np.zeros((17,17),int)
    def e(x,y): A[ix[x],ix[y]]=A[ix[y],ix[x]]=1
    for r,c in pts: e((r,c),('p',(r+c)%3)); e((r,c),('m',(r-c)%3))
    for i in range(3): e('u',('p',i)); e('v',('m',i))
    e('u','v')
    for x,y in itertools.combinations(pts,2):
        if x[f]==y[f]: e(x,y)
    return A
N,M=graph(0),graph(1); k=4
assert ok(N,k) and ok(M,k) and (theta(N,k)==M).all() and (theta(M,k)==N).all()
assert tri(N)==tri(M)==k*(k-2)*(4*k-7)//24==3 and (N*M).sum()//2==5*k*(3*k-2)//8==25
x=sp.Symbol('x')
want=sp.expand((x-k)*(x**2+x-k+1)**(k*(k+2)//4)*(x**2-x-k+2)**(k*(k-2)//4))
for A in (N,M): assert sp.expand(sp.Matrix(A).charpoly(x).as_expr()-want)==0
# degree 3: three graphs in turn
DEG3=[(0, 1), (0, 2), (0, 3), (1, 2), (1, 4), (2, 5), (3, 6), (3, 7), (4, 6), (4, 8), (5, 7), (5, 9), (6, 8), (7, 9), (8, 9)]
T=np.zeros((10,10),int)
for a,b in DEG3: T[a,b]=T[b,a]=1
k=3; T1=theta(T,k); T2=theta(T1,k)
assert all(ok(A,k) for A in (T,T1,T2)) and (theta(T2,k)==T).all() and not (T==T1).all()
want=sp.expand((x-3)*(x-1)*(x+2)**2*(x**3-3*x-1)**2)
assert sp.expand(sp.Matrix(T).charpoly(x).as_expr()-want)==0
# algebra for three graphs
t=sp.Symbol('t'); xz,xy,yz=-t,(1+t)/t,1/(1+t); s=(xz+xy+yz)/2; X,Y,Z=s-yz,s-xz,s-xy; c=X+Z**2
assert all(sp.simplify(q)==0 for q in (Y+X**2-c, Z+Y**2-c, s**2-s-(c-2), (X-Y)/(Z-X)-t))
# row sums: small ranges
for n in range(-30,200):
    for k0 in range(-12,15):
        y=k0
        for m in range(1,9):
            y=n-1-y*(y-1)
            if abs(y)>10**6: break
            assert (y==k0)==(n==k0*k0+1 or (n==(k0-1)**2+2 and m%2==0))
# the degree 4 graph N inside the Hermitian polarity graph of PG(2,4)
MUL=[[0,0,0,0],[0,1,2,3],[0,2,3,1],[0,3,1,2]]
PP=[(1,a,b) for a in range(4) for b in range(4)]+[(0,1,a) for a in range(4)]+[(0,0,1)]
def form(p,q):
    s=0
    for a,b in zip(p,q): s^=MUL[a][MUL[b][b]]
    return s
H=np.array([[int(form(p,q)==0) for q in PP] for p in PP]); absolute=[i for i in range(21) if H[i,i]]; assert len(absolute)==9
d=next(i for i in range(21) if not H[i,i]); keep=[i for i in range(21) if i!=d and not (H[i,i] and H[d,i])]
K=H[np.ix_(keep,keep)].copy(); np.fill_diagonal(K,0); L=theta(K,4)
assert len(keep)==17 and ok(K,4) and ok(L,4) and (theta(L,4)==K).all() and not (K==L).all()
# the same number c of triangles at every vertex: which degrees survive the integer conditions
found=[]
for k in [q for q in range(2,1000)]+[j*j+j+1 for j in range(32,2400)]:
    n=k*k+1; D=int(round((4*k-3)**.5)); square=D*D==4*k-3
    # 4k-7 divides 2nc for a multiplicity w, so it divides 65c
    for i in range(20):
        if (4*k-7)*i%65: continue
        c=(4*k-7)*i//65; w=2*n*c//(4*k-7)
        if 2*c>k or 2*n*c%(4*k-7): continue
        y=k*k-2*k-4*w
        if (y%D==0 if square else y==0): found.append((k,c))
assert found==[(2,0),(3,0),(7,0),(57,0),(993,183)]
k,c,a,b,w=993,183,406925,397084,91020; n=k*k+1
assert 1+a+b+2*w==n and k+31*a-32*b+w==0 and k**2+961*a+1024*b+w*(1+2*(k-2))==n*k
assert k**3+31**3*a-32**3*b+w*(1+3*(k-2))==2*n*c
print("all checks passed")

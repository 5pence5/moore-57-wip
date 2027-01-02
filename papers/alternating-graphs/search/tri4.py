# DL_k graphs rooted at a vertex in exactly r triangles; every vertex in >=lo and <=hi triangles; N..Omega^{d-1}N C4-free (d graphs) or period per
import sys,itertools,time
from pysat.solvers import Cadical153,Solver
from pysat.card import CardEnc
from pysat.formula import IDPool
k,d,r,lo,hi=map(int,sys.argv[1:6]);per=int(sys.argv[6]) if len(sys.argv)>6 else 0
v=k*k+1;pool=IDPool();cl=[];G=per or d
e=lambda g,x,y: pool.id((g%G if per else g,min(x,y),max(x,y)))
leaves={};n=k+1
for i in range(1,k+1):
    s=k-2 if i<=2*r else k-1; leaves[i]=list(range(n,n+s)); n+=s
far=list(range(n,v)); assert len(far)==2*r
own={l:i for i in leaves for l in leaves[i]}
def fix(g,x,y,b): cl.append([e(g,x,y) if b else -e(g,x,y)])
for y in range(1,v): fix(0,0,y,y<=k)
for i,j in itertools.combinations(range(1,k+1),2): fix(0,i,j,j==i+1 and i%2==1 and j<=2*r)
for i in leaves:
    for y in range(k+1,v): fix(0,i,y,own.get(y)==i)
if G>1:
    for y in range(1,v): fix(1,0,y,(2*r<y<=k) or y in far)
    for a,b in (itertools.combinations(far,2) if per==2 else []): fix(1,a,b,b==a+1 and (a-far[0])%2==0)
for i in leaves:
    for q,f in enumerate(far):
        for p_,l in enumerate(leaves[i]):
            if p_>q: fix(0,f,l,0)
            elif p_>0: cl.append([-e(0,f,l)]+[e(0,far[h],leaves[i][p_-1]) for h in range(q)])
for g in range(G):
    c={}
    for x,y in itertools.combinations(range(v),2):
        cs=[]
        for z in range(v):
            if z in(x,y): continue
            q=c[x,y,z]=pool.id(('c',g,x,y,z));a,b=e(g,x,z),e(g,y,z)
            cl+=[[-q,a],[-q,b],[q,-a,-b]];cs.append(q)
        if per or g+1<G:
            m=e(g+1,x,y);cl.append([m]+cs);cl+=[[-m,-q] for q in cs]
        cl+=CardEnc.atmost(cs,1,vpool=pool,encoding=1).clauses
    for x in range(v):
        cl+=CardEnc.equals([e(g,x,y) for y in range(v) if y!=x],k,vpool=pool,encoding=1).clauses
        # t_xy : edge xy in a triangle ; number of triangle edges at x = 2 r(x)
    t={}
    for x,y in itertools.combinations(range(v),2):
        q=t[x,y]=pool.id(('t',g,x,y)); cs=[c[x,y,z] for z in range(v) if z not in(x,y)]
        cl.append([-q,e(g,x,y)]);cl.append([-q]+cs);cl+=[[q,-e(g,x,y),-w] for w in cs]
        if G>1 and (per or g+1<G): cl+= [[-q,-e(g+1,x,y)],[q,-e(g,x,y),e(g+1,x,y)]]
    for x in range(v):
        ts=[t[min(x,y),max(x,y)] for y in range(v) if y!=x]
        if lo: cl+=CardEnc.atleast(ts,2*lo,vpool=pool,encoding=1).clauses
        if 2*hi<k-1: cl+=CardEnc.atmost(ts,2*hi,vpool=pool,encoding=1).clauses
import os
if os.environ.get('CUBE'):
    cnt,fg=eval(os.environ['CUBE'])   # own-edge count in each branch ; edges among the far vertices
    for i in leaves:
        cl+=CardEnc.equals([e(0,*p) for p in itertools.combinations(leaves[i],2)],cnt[i-1],vpool=pool,encoding=1).clauses
    for a,b in itertools.combinations(range(2*r),2): fix(0,far[a],far[b],(a,b) in fg)
t0=time.time();S=Solver(name=os.environ.get('SOLVER','cadical153'),bootstrap_with=cl);R=S.solve();print('tri',sys.argv[1:],'SAT' if R else 'UNSAT',round(time.time()-t0,1),flush=True)
if R:
    M=set(l for l in S.get_model() if l>0);print([[(x,y) for x,y in itertools.combinations(range(v),2) if e(g,x,y) in M] for g in range(G)])

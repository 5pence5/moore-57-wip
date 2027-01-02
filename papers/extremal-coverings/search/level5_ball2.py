# Level 5, degrees (3,l), 2-fold: local model, any l. No case split on patterns, rules for
# undetermined lines added lazily. usage: gen.py l [all]
import itertools,sys,time,pickle,numpy as np
from pysat.solvers import Cadical153, Glucose4
l=int(sys.argv[1]); n=l-1; ALL=len(sys.argv)>2
V=0
def nv():
    global V; V+=1; return V
S=Cadical153(); add=S.add_clause
T=nv(); add([T]); F=-T
vals=(-2,-1,0,1,2)
U=[('u',i,s) for i in range(l) for s in range(2)]
W=[('w',i,s,p,d) for i in range(l) for s in range(2) for p in range(n) for d in range(2)]
Z=[('z',p,d,j) for p in range(n) for d in range(2) for j in range(1,l)]
P=['v']+U+W+Z; g={}
def setd(a,b,dom):
    if len(dom)==1: d={y:(T if y==dom[0] else F) for y in vals}
    else:
        d={x:(nv() if x in dom else F) for x in vals}
        add([d[x] for x in dom])
        for x,y in itertools.combinations(dom,2): add([-d[x],-d[y]])
    g[a,b]=g[b,a]=d
for a,b in itertools.combinations(P,2):
    ta,tb=a[0],b[0]
    if a=='v': D={'u':(-2,),'w':(1,),'z':(0,)}[tb]
    elif tb=='u': D=(-2,) if a[1]==b[1] else (1,)
    elif ta=='u' and tb=='w': D=((-2,) if a[2]==b[2] else (1,)) if a[1]==b[1] else (-1,0)
    elif ta=='u': D=(-1,0,1)
    elif tb=='w':
        if a[1:3]==b[1:3]: D=(-2,) if a[3]==b[3] else (1,)
        else: D=(-1,0,1) if a[1]==b[1] else (-1,0,1,2)
    else: D=vals
    setd(a,b,D)
LR={(x,y) for x in vals for y in vals if sorted((abs(x),abs(y),abs(x+y))) in([0,0,0],[0,1,1],[1,1,2])}
def rule(c,a,b,k,sb,sk,neg):
    A,B,K=g[c,a],g[c,b],g[c,k]
    for x in vals:
        add(neg+[-A[x]]+[B[sb*y] for y in vals if (x,y) in LR])
        add(neg+[-A[x]]+[K[sk*y] for y in vals if (x,y) in LR])
        add(neg+[-B[sb*x]]+[K[sk*y] for y in vals if (x,y) in LR])
        for y in vals:
            if (x,y) in LR: add(neg+[-A[x],-B[sb*y],K[-sk*(x+y)]])
def line(a,b,k,sb=1,sk=1):
    add([g[a,b][-2*sb]]);add([g[a,k][-2*sk]]);add([g[b,k][-2*sb*sk]])
    for c in P:
        if c not in(a,b,k): rule(c,a,b,k,sb,sk,[])
for i in range(l): line('v',('u',i,0),('u',i,1))
for i in range(l):
    for s in range(2):
        for p in range(n): line(('u',i,s),('w',i,s,p,0),('w',i,s,p,1))
B=[[w for w in W if w[1]==i] for i in range(l)]
for w in W:
    for j in range(l):
        if j!=w[1]:
            L=[g[w,a][2] for a in B[j]]; add(L)
            for x,y in itertools.combinations(L,2): add([-x,-y])
# children of u_00 : label so that child (p,d) is matched to (j, t, p, 0), t=eps_j
for p in range(n):
    add([g[('u',1,1),('w',0,0,p,0)][-1]])
# lines w - a - z = 0 with a one of two explicit candidates (t=0,1), both handled by literal
Cand=[]  # (lit,a,b,k,sb,sk)
for p in range(n):
    for d in range(2):
        for j in range(1,l):
            w=('w',0,0,p,d)
            add([g[w,('w',j,t,p,0)][2] for t in range(2)])
            for t in range(2): Cand.append((g[w,('w',j,t,p,0)][2],w,('w',j,t,p,0),('z',p,d,j),-1,-1))
# children b of u_01: every edge (b,b') gives z=b'-b, one of Z; each z exactly once
bz={z:[] for z in Z}
for b in B[0]:
    if b[2]==0: continue
    for j in range(1,l):
        opts=[]
        for a in B[j]:
            m=g[b,a][2];L=[]
            for z in Z:
                q=nv();L.append(q);add([-q,m]);bz[z].append(q);Cand.append((q,a,b,z,-1,-1))
            add([-m]+L);opts+=L
        add(opts)
        for x,y in itertools.combinations(opts,2): add([-x,-y])
for z in Z: add(bz[z])
for lit,a,b,k,sb,sk in Cand:
    neg=[-lit]
    add(neg+[g[a,b][-2*sb]]);add(neg+[g[a,k][-2*sk]]);add(neg+[g[b,k][-2*sb*sk]])

pats=sorted({tuple(sorted(tuple((-1)**0 if False else (x[m]^y[m]) for m in range(l-2)) for x in rows)) for rows in itertools.combinations_with_replacement(list(itertools.product((0,1),repeat=l-2)),n) for y in rows})
# eps_1 of child (p,0) is 1; rows give eps_2..; canonical up to flips (done above), line order, and S_(l-1) on j
def canon(rows):
    best=None
    full=[(1,)+r for r in rows]
    for pi in itertools.permutations(range(l-1)):
        R=[tuple(r[x] for x in pi) for r in full]
        for f in itertools.product((0,1),repeat=l-1):
            Q=[tuple(a^b for a,b in zip(r,f)) for r in R]
            Q=[q if q[0] else tuple(1-a for a in q) for q in Q]
            t=tuple(sorted(q[1:] for q in Q))
            if best is None or t<best: best=t
    return best
cls=sorted({canon(p) for p in pats})
print('classes',len(cls))
for (lit,a,b,k,sb,sk) in Cand:
    for c in P:
        if c not in(a,b,k): rule(c,a,b,k,sb,sk,[-lit])
k0=int(sys.argv[3]) if len(sys.argv)>3 else 0
for idx,p in enumerate(cls):
    if idx%4!=k0: continue
    A=[]
    for q,r in enumerate(p):
        for j in range(2,l): A.append(g[('u',j,1),('w',0,0,q,0)][-1 if r[j-2] else 0])
    c0=S.accum_stats()['conflicts'];t=time.time()
    print(p,S.solve(assumptions=A),S.accum_stats()['conflicts']-c0,round(time.time()-t,2),flush=True)

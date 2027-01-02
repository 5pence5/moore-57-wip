#!/usr/bin/env python3
"""Separately written search for two graphs N, M of degree k on k^2+1 vertices, each joining exactly
the pairs with no common neighbour in the other. Shares no code with cen.py or tri4.py.
usage: second_program.py k r inner [lo hi [miss_u miss_w]]   r = triangles at the root, inner = edges inside each branch.
Every vertex is in lo..hi triangles."""
import sys,itertools as it,time,ast
from pysat.solvers import Solver
from pysat.card import CardEnc
k,r=int(sys.argv[1]),int(sys.argv[2]);c=ast.literal_eval(sys.argv[3])
lo,hi=(int(sys.argv[4]),int(sys.argv[5])) if len(sys.argv)>4 else (0,k//2)
miss=[int(x) for x in sys.argv[6:8]]   # r=0, c[0]>0: the branches in which the joined leaves u, w have no neighbour
V=range(k*k+1);S=Solver(name='cadical195');top=0
def new():
    global top;top+=1;return top
def pair(): 
    d={}
    for a,b in it.combinations(V,2): d[a,b]=d[b,a]=new()
    return d
n,m=pair(),pair()
def one(L):  # exactly one, all pairs written out
    S.add_clause(L)
    for p,q in it.combinations(L,2): S.add_clause([-p,-q])
for g,h in((n,m),(m,n)):
    for a,b in it.combinations(V,2):
        L=[h[a,b]]
        for z in V:
            if z!=a and z!=b:
                w=new();S.add_clause([-w,g[a,z]]);S.add_clause([-w,g[b,z]]);S.add_clause([w,-g[a,z],-g[b,z]]);L.append(w)
        one(L)
def card(f,L,b):
    global top
    e=f(lits=L,bound=b,top_id=top,encoding=6);top=max(top,e.nv)
    for cl in e.clauses:S.add_clause(cl)
for g in(n,m):
    for x in V: card(CardEnc.equals,[g[x,y] for y in V if y!=x],k)
# shared edges at x number k - 2*(triangles at x)
for x in V:
    L=[]
    for y in V:
        if y!=x:
            b=new();S.add_clause([-b,n[x,y]]);S.add_clause([-b,m[x,y]]);S.add_clause([b,-n[x,y],-m[x,y]]);L.append(b)
    if k-2*hi>0: card(CardEnc.atleast,L,k-2*hi)
    if lo>0: card(CardEnc.atmost,L,k-2*lo)
# root 0, its neighbours 1..k (1-2, 3-4, ... joined for the r triangles), leaves, far vertices
fix=lambda a,b,v:S.add_clause([n[a,b] if v else -n[a,b]])
B={};p=k+1
for i in range(1,k+1):
    s=k-2 if i<=2*r else k-1;B[i]=list(range(p,p+s));p+=s
F=list(range(p,len(V)));assert len(F)==2*r
for y in V:
    if y: fix(0,y,y<=k)
for i in B:
    for j in range(i+1,k+1): fix(i,j,i%2==1 and j==i+1 and j<=2*r)
    for y in range(k+1,len(V)): fix(i,y,y in B[i])
    for s,t in it.combinations(range(len(B[i])),2): fix(B[i][s],B[i][t],s%2==0 and t==s+1 and s<2*c[i-1])
# far vertices: no edges among them, and M pairs them up
for a,b in it.combinations(F,2):
    fix(a,b,0);S.add_clause([m[a,b] if (b==a+1 and (a-F[0])%2==0) else -m[a,b]])
# leaf labels: two vertices u, w choose theirs first. Within a branch, the pairs and the single leaves are interchangeable
if r: u,w=F[0],F[1];br=list(B)
else:
    u,w=B[1][0],B[1][1];br=[i for i in B if i>1]
for i in br:
    e=c[i-1];s=len(B[i])
    A={2*e}|({0} if e else set());C=A|{2*e+1}|({0,1,2} if e>1 else {0,1} if e else set())
    for t in range(s):
        if t not in A: fix(u,B[i][t],0)
        if t not in C: fix(w,B[i][t],0)
for x,i in zip((u,w),miss):
    for y in B[i]: fix(x,y,0)
t0=time.time();R=S.solve()
print(k,r,list(c),lo,hi,*miss,'SAT' if R else 'UNSAT',round(time.time()-t0,1),flush=True)

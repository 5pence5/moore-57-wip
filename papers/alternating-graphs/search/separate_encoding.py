# independent encoding, k=5: N,M=Theta(N) 4-cycle-free, no cube, only weak symmetry breaking
import sys,itertools as it,time
from pysat.solvers import Solver
from pysat.card import CardEnc
mode=sys.argv[1];k=int(sys.argv[2]);sol=sys.argv[3];v=k*k+1;top=0;cl=[]
def new():
    global top;top+=1;return top
n={};m={}
for a,b in it.combinations(range(v),2): n[a,b]=n[b,a]=new();m[a,b]=m[b,a]=new()
for D in (n,m):
    for a,b in it.combinations(range(v),2):
        for c,d in it.combinations([z for z in range(v) if z not in(a,b)],2):
            if a<c: cl.append([-D[a,c],-D[c,b],-D[b,d],-D[d,a]])
for a,b in it.combinations(range(v),2):
    w=[]
    for z in range(v):
        if z in(a,b): continue
        cl.append([-n[a,z],-n[z,b],-m[a,b]]);q=new();cl+=[[-q,n[a,z]],[-q,n[z,b]]];w.append(q)
    cl.append([m[a,b]]+w)
def eq(L,K):
    global top;c=CardEnc.equals(L,K,top_id=top,encoding=6);top=max(top,c.nv);cl.extend(c.clauses)
for D in(n,m):
    for x in range(v): eq([D[x,y] for y in range(v) if y!=x],k)
r={'cen':0,'tri':2}[mode[:3]]
if mode=='tri1': r=1
own={};p=k+1;B={}
for i in range(1,k+1):
    s=k-2 if i<=2*r else k-1;B[i]=list(range(p,p+s));p+=s
far=list(range(p,v))
E={(0,i) for i in B}|{(2*j+1,2*j+2) for j in range(r)}|{(i,l) for i in B for l in B[i]}
for a in range(k+1):
    for b in range(a+1,v): cl.append([n[a,b] if (a,b) in E else -n[a,b]])
if r: # no vertex is triangle-free: some N-edge at x is not an M-edge
    for x in range(v):
        w=[]
        for y in range(v):
            if y!=x: q=new();cl+=[[-q,n[x,y]],[-q,-m[x,y]]];w.append(q)
        if mode!='tri1' : cl.append(w)
    for i in B:
        for q in range(len(far)):
            for p_ in range(q+1,len(B[i])): cl.append([-n[far[q],B[i][p_]]])
else:
    # leaf 0 of branch 1: its neighbours outside branch 1 are first leaves (weak labelling)
    f=B[1][0]
    for j in range(2,k+1):
        for l in B[j][1:]: cl.append([-n[f,l]])

ex=sys.argv[4] if len(sys.argv)>4 else ''
L=lambda i,a:B[i][a]
def on(a,b): cl.append([n[a,b]])
if ex in('A1','A2'):
    on(L(1,0),L(1,1))
    for j in range(2,k): on(L(1,0),L(j,0))
    for j in range(2,k if ex=='A1' else k-1): on(L(1,1),L(j,1))
    if ex=='A2': on(L(1,1),L(k,0))
if ex=='B':
    for i in B:
        for a,b in it.combinations(B[i],2): cl.append([-n[a,b]])
    for j in range(2,k+1):
        for a in range(k-1): on(L(1,a),L(j,a))
if ex.startswith('F'):
    g=[[],[(0,1)],[(0,1),(2,3)],[(0,1),(1,2)]][int(ex[1])]
    for a,b in it.combinations(range(4),2): cl.append([n[far[a],far[b]]*(1 if (a,b) in g else -1)])
    for i in B:
        for q in range(4):
            for p_ in range(1,min(q+1,len(B[i]))): cl.append([-n[far[q],B[i][p_]]]+[n[far[h],B[i][p_-1]] for h in range(q)])
t=time.time();S=Solver(name=sol,bootstrap_with=cl);R=S.solve();print(mode,k,sol,ex,'SAT' if R else 'UNSAT',round(time.time()-t,1))

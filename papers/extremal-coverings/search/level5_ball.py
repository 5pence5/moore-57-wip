import itertools,sys,time,pickle,numpy as np
from pysat.solvers import Cadical153
V=0
def nv():
    global V; V+=1; return V
S=Cadical153(); add=S.add_clause
T=nv(); add([T]); F=-T
vals=(-2,-1,0,1,2)
U=[('u',i,s) for i in range(4) for s in range(2)]
W=[('w',i,s,p,d) for i in range(4) for s in range(2) for p in range(3) for d in range(2)]
Z=[('z',p,d,j) for p in range(3) for d in range(2) for j in (1,2,3)]
P=['v']+U+W+Z
pat={'A':[(1,1)]*3,'B':[(1,1),(1,1),(0,1)],'C':[(1,1),(1,1),(0,0)],'D':[(1,1),(0,1),(1,0)]}[sys.argv[1]]
g={}
def setc(a,b,x): g[a,b]=g[b,a]={y:(T if y==x else F) for y in vals}
def setd(a,b,dom):
    d={x:(nv() if x in dom else F) for x in vals}
    L=[d[x] for x in dom]; add(L)
    for x,y in itertools.combinations(L,2): add([-x,-y])
    g[a,b]=g[b,a]=d
for a,b in itertools.combinations(P,2):
    ta,tb=a[0],b[0]
    if a=='v': setc(a,b,{'u':-2,'w':1,'z':0}[tb])
    elif ta==tb=='u': setc(a,b,-2 if a[1]==b[1] else 1)
    elif ta=='u' and tb=='w':
        if a[1]==b[1]: setc(a,b,-2 if a[2]==b[2] else 1)
        else: setd(a,b,(-1,0))
    elif ta=='u': setd(a,b,(-1,0,1))
    elif ta==tb=='w':
        if a[1:3]==b[1:3]: setc(a,b,-2 if a[3]==b[3] else 1)
        elif a[1]==b[1]: setd(a,b,(-1,0,1))
        else: setd(a,b,(-1,0,1,2))
    else: setd(a,b,vals)
# (x,y)=(ip(c,a),ip(c,b)) for line a+b+k=0 , third = -(x+y)
LR={(x,y) for x in vals for y in vals if abs(x+y)<=2 and sorted((abs(x),abs(y),abs(x+y))) in([0,0,0],[0,1,1],[1,1,2])}
def line(a,b,k,cond=(),sb=1,sk=1):
    """a + sb*b + sk*k = 0 under cond (list of lits assumed true)"""
    neg=[-c for c in cond]
    for (p,q,s) in ((a,b,sb),(a,k,sk),(b,k,sb*sk)): add(neg+[g[p,q][-2*s]])
    for c in P:
        if c in(a,b,k): continue
        A,B,K=g[c,a],g[c,b],g[c,k]
        for x in vals:
            add(neg+[-A[x]]+[B[sb*y] for y in vals if (x,y) in LR])
            add(neg+[-A[x]]+[K[sk*y] for y in vals if (x,y) in LR])
            add(neg+[-B[sb*x]]+[K[sk*y] for y in vals if (x,y) in LR])
            for y in vals:
                if (x,y) in LR: add(neg+[-A[x],-B[sb*y],K[-sk*(x+y)]])
for i in range(4): line('v',('u',i,0),('u',i,1))
for i in range(4):
    for s in range(2):
        for p in range(3): line(('u',i,s),('w',i,s,p,0),('w',i,s,p,1))
for p in range(3):
    for d in range(2):
        for j in (1,2,3):
            e=(1,)+pat[p]; t=e[j-1]^d
            line(('w',0,0,p,d),('w',j,t,p,0),('z',p,d,j),sb=-1,sk=-1)
            add([g[('u',0,0),('w',j,t,p,0)][-1]])
B=[[w for w in W if w[1]==i] for i in range(4)]
used={}
for w in W:
    for j in range(4):
        if j!=w[1]:
            L=[g[w,a][2] for a in B[j]]; add(L)
            for x,y in itertools.combinations(L,2): add([-x,-y])
E=[(a,b) for a,b in itertools.combinations(W,2) if a[1]!=b[1] and not(a[1]==0 and a[2]==0)]
tz={z:[] for z in Z}
LRm={(x,-y) for (x,y) in LR}
for a,b in E:
    m=g[a,b][2]; tt=[]
    for z in Z:
        for s in(1,-1):
            q=nv(); tt.append(q); tz[z].append((q,a[1]==0))
            add([-q,m]); line(a,b,z,(q,),-1,s)
    if a[1]==0: add([-m]+tt)
    for x,y in itertools.combinations(tt,2): add([-x,-y])
    for c in P:
        if c in(a,b):continue
        for x in vals: add([-m,-g[c,a][x]]+[g[c,b][y] for y in vals if (x,y) in LRm])
for z in Z:
    L=[q for q,f in tz[z] if f]; add(L)
    for x,y in itertools.combinations(L,2): add([-x,-y])
print('vars',V,'cl',S.nof_clauses(),flush=True)
def gram(M):
    n=len(P);G=4*np.eye(n,dtype=int)
    for a,b in itertools.combinations(range(n),2):
        G[a,b]=G[b,a]=[x for x in vals if g[P[a],P[b]][x] in M][0]
    return G
t=time.time()
it=0
while True:
    r=S.solve()
    if not r: print('UNSAT after cuts',it,time.time()-t);break
    M=set(x for x in S.get_model() if x>0);G=gram(M)
    ev=np.linalg.eigvalsh(G.astype(float))
    if it%50==0: print(it,round(time.time()-t,1),'min eig',ev[0].round(3),'rank',(abs(ev)>1e-6).sum(),flush=True)
    if ev[0]>-1e-6:
        print('PSD',np.round(ev,2)); pickle.dump((P,G),open('N.%s'%sys.argv[1],'wb')); break
    # several disjoint-ish small nonPSD sets
    rng=np.random.default_rng(it)
    for rep in range(12):
        K=[];
        for i in rng.permutation(len(P)):
            K.append(i)
            if np.linalg.eigvalsh(G[np.ix_(K,K)].astype(float))[0]<-1e-6: break
        for i in list(K):
            K2=[k for k in K if k!=i]
            if np.linalg.eigvalsh(G[np.ix_(K2,K2)].astype(float))[0]<-1e-6: K=K2
        add([-g[P[a],P[b]][G[a,b]] for a,b in itertools.combinations(K,2)])
    it+=1

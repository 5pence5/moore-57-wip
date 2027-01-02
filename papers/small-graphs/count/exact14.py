"""Theorem 1.1, part 4, counting step, in exact rationals: which 2-degenerate graphs on <= 14 vertices have a count that
is positive once those known from the first 13 vertices and from cases14.json are. The linear program only suggests the
combination; the identity and signs are checked with Fractions. Usage: exact14.py c14.pkl (from counts.py 14 57)"""
import pickle,json,os,sys,time,collections,numpy as np
from fractions import Fraction as Fr
from multiprocessing import Pool
from scipy.optimize import linprog
from scipy.sparse import csr_matrix
here=os.path.join(os.path.dirname(os.path.abspath(__file__)),'..')
k,free,out=pickle.load(open(sys.argv[1],'rb'));n=k*k+1;c=n*k*(k-1)**2*(k-2);nf=len(free)
E=lambda a:sum(bin(x).count('1') for x in a)//2
def core(a):
    al=(1<<len(a))-1;ch=True
    while ch:
        ch=False
        for v in range(len(a)):
            if al>>v&1 and bin(a[v]&al).count('1')<3: al^=1<<v;ch=True
    return al
row=lambda z:(z.get(0,0),)+tuple(z.get(i+1,0)*c for i in range(nf))   # variables are the core counts divided by c
def ints(r): # primitive integer row
    g=0
    for x in r:g=__import__('math').gcd(g,x)
    return tuple(x//g for x in r)
ROW={};tgt=collections.Counter();per=collections.Counter();N14=0
for a,z in out:
    if len(a)<10: continue
    r=ints(row(z));ROW[r]=1
    if core(a)==0: tgt[r]+=1;per[r]+=len(a)==14
u=lambda d:ints(tuple(c*d.get(i,0) for i in range(nf+1)))
S=[u({0:1,1:-1}),u({0:k-4,1:1,2:-1}),u({0:k-3,3:-1}),u({0:1,1:-1,4:-1}),u({0:k-4,1:1,3:-1,4:1}),u({0:k-4,1:1,7:-1}),u({0:k-3,3:-1,6:-1}),u({0:k-5,1:2,6:-1}),u({0:k-5,1:2,4:1,7:-1})]
assert all(s in ROW for s in S)
def emb(H,a): # is the edge list H isomorphic to a: compare by networkx
    import networkx as nx
    g=nx.Graph(H);h=nx.Graph([(i,j) for i in range(len(a)) for j in range(i) if a[i]>>j&1]);return nx.is_isomorphic(g,h)
sig=lambda D:tuple(sorted(D))
def find(C):
    idx=collections.defaultdict(list)
    for a,z in out:
        if len(a)>=13 and E(a)>=18: idx[len(a),E(a),sig(bin(x).count('1') for x in a)].append((a,z))
    R=[]
    for r in C:
        rs=set()
        for H in r['targets']:
            d=collections.Counter(x for e in H for x in e);m=1+max(map(max,H))
            z=[z for a,z in idx[m,len(H),sig(d[v] for v in range(m))] if emb(H,a)];assert len(z)==1;rs.add(ints(row(z[0])))
        assert len(rs)==1;R.append(rs.pop())
    return R
if os.path.exists(os.path.join(here,'cases14.json')): S+=[r for r in find(json.load(open(os.path.join(here,'cases14.json')))) if r not in S]
ns=len(S);SET=set(S);W=S+[tuple(int(i==j) for j in range(nf+1)) for i in range(1,nf+1)]+[r for r in ROW if min(r[1:])<0 and r not in SET]
sc=np.array([float(k)**(len(f)*2-E(f)+1)/c for f in free]) # only for conditioning
A=np.array([[float(x) for x in r] for r in W]);A[:,1:]*=sc;nrm=np.abs(A).max(1);A/=nrm[:,None]
d=np.zeros(len(W));d[:ns]=1e-3
def lp(v,I):
    I=set(I)
    while 1:
        L=sorted(I);r=linprog(v,A_ub=csr_matrix(-A[L][:,1:]),b_ub=A[L][:,0]-d[L],bounds=[(None,None)]*nf,method='highs-ds')
        if r.status==3 or r.x is None: I|=set(np.random.default_rng(len(I)).choice(len(A),2000).tolist());continue
        sl=A[:,0]+A[:,1:]@r.x-d;b=[int(i) for i in np.argsort(sl)[:60] if sl[i]<-1e-9]
        if not b:return r.fun,L,-r.ineqlin.marginals
        I|=set(b)
def exact(h,L,lam,th=1e-11):
    B=[i for i,l in zip(L,lam) if l>th]
    M=[[Fr(W[i][j]) for i in B]+[Fr(h[j])] for j in range(1,nf+1)];rr=0;PV=[]
    for col in range(len(B)):
        p=next((i for i in range(rr,nf) if M[i][col]),None)
        if p is None:continue      # dependent: weight 0
        PV.append(col);M[rr],M[p]=M[p],M[rr];q=M[rr][col];M[rr]=[x/q for x in M[rr]]
        for i in range(nf):
            if i!=rr and M[i][col]: q=M[i][col];M[i]=[x-q*y if y else x for x,y in zip(M[i],M[rr])]
        rr+=1
    if any(M[i][-1] for i in range(rr,nf)):return None
    l=[Fr(0)]*len(B)
    for i,col in enumerate(PV):l[col]=M[i][-1]
    mu=h[0]-sum(a*W[i][0] for a,i in zip(l,B))
    if min(l+[0])<0 or mu<0:return None
    assert all(h[j]==sum(a*W[i][j] for a,i in zip(l,B)) for j in range(1,nf+1))
    return mu,(mu>0 or any(a>0 and i<ns for a,i in zip(l,B)))
I0=list(range(ns+nf))+[i for i in range(ns+nf,len(W)) if sum(1 for x in W[i] if x)<=3][:3000]
def cert(h):
    v=np.array([float(x) for x in h[1:]])*sc;m=max(abs(v).max(),1e-300);f,L,lam=lp(v/m,I0)
    for th in (1e-11,1e-9,1e-13,1e-7):
        x=exact(h,L,lam,th)
        if x and x[1]:return x
def upper(i): # exact upper bound for variable i
    v=np.zeros(nf);v[i]=-1;f,L,lam=lp(v,I0)
    b=-f*sc[i]*1.02+1e-9;h=[Fr(b).limit_denominator(10**9)]+[0]*nf;h[i+1]=-1
    return h[0] if exact(h,L,lam) else None
if __name__=='__main__':
    t=time.time()
    with Pool(4) as p:
        UB=p.map(upper,range(nf));print('exact upper bounds',[None if x is None else round(float(x),3) for x in UB],round(time.time()-t),flush=True);assert None not in UB
        H=list(tgt);rest=[h for h in H if not h[0]+sum(x*b for x,b in zip(h[1:],UB) if x<0)>0]
        print('formulas',len(H),'graphs',sum(tgt.values()),'on 14 vertices',sum(per.values()),'left after the box',len(rest),flush=True)
        r=p.map(cert,rest,chunksize=8)
    bad=[h for h,x in zip(rest,r) if not(x and x[1])]
    print('settled on <= 14:',sum(tgt.values())-sum(tgt[h] for h in bad),'on 14:',sum(per.values())-sum(per[h] for h in bad),'| left',sum(tgt[h] for h in bad),'on 14:',sum(per[h] for h in bad),'with',len(bad),'counts',round(time.time()-t))
    if len(sys.argv)>2: 
        B={h:[] for h in bad}
        for a,z in out:
            if len(a)>=13 and ints(row(z)) in B: B[ints(row(z))].append(a)
        pickle.dump(list(B.items()),open(sys.argv[2],'wb'))

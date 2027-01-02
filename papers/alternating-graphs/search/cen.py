# DL_k graphs with a centre: N, Omega N, ..., Omega^{d-1}N all C4-free k-regular. case A: some leaf has neighbour in own branch; case B: none.
import sys,itertools,time
from pysat.solvers import Solver
import os
from pysat.card import CardEnc
from pysat.formula import IDPool
def build(k,d,case,per=0,extra=()):
    v=k*k+1;pool=IDPool();cl=[]
    L=lambda i,a:1+k+(i-1)*(k-1)+a   # branch i 1..k, a 0..k-2
    br={L(i,a):i for i in range(1,k+1) for a in range(k-1)}
    G=per if per else d
    e=lambda g,x,y: pool.id((g%G if per else g,min(x,y),max(x,y)))
    for g in range(G):
        for y in range(1,v): cl.append([e(g,0,y) if y<=k else -e(g,0,y)])
        for i in range(1,k+1):
            for j in range(i+1,k+1): cl.append([-e(g,i,j)])
        for x in range(v):
            cl+=CardEnc.equals([e(g,x,y) for y in range(v) if y!=x],k,vpool=pool,encoding=1).clauses
        for x,y in itertools.combinations(range(v),2):
            cs=[]
            for z in range(v):
                if z in(x,y): continue
                c=pool.id(('c',g,x,y,z));a,b=e(g,x,z),e(g,y,z)
                cl+=[[-c,a],[-c,b],[c,-a,-b]];cs.append(c)
            if per or g+1<G:
                m=e(g+1,x,y);cl.append([m]+cs);cl+=[[-m,-c] for c in cs]
            cl+=CardEnc.atmost(cs,1,vpool=pool,encoding=1).clauses
    for i in range(1,k+1):
        for l,b in br.items(): cl.append([e(0,i,l) if b==i else -e(0,i,l)])
    f=L(1,0)
    sub=case[1:]; case=case[0]
    if case=='A':
        cl.append([e(0,f,L(1,1))]); 
        for j in range(2,k): cl.append([e(0,f,L(j,0))])
        for a in range(k-1): cl.append([-e(0,f,L(k,a))])
        # second leaf: misses the same branch k (A1) or, by symmetry, branch k-1 (A2)
        if sub=='1':
            for j in range(2,k): cl.append([e(0,L(1,1),L(j,1))])
        if sub=='2':
            for j in range(2,k-1): cl.append([e(0,L(1,1),L(j,1))])
            cl.append([e(0,L(1,1),L(k,0))])
    else:
        for i in range(1,k+1):
            for a,b in itertools.combinations(range(k-1),2): cl.append([-e(0,L(i,a),L(i,b))])
        for j in range(2,k+1):
            for a in range(k-1): cl.append([e(0,L(1,a),L(j,a))])
    if os.environ.get('CUBE'):
        cnt=eval(os.environ['CUBE'])
        for i in range(1,k+1): cl+=CardEnc.equals([e(0,L(i,a),L(i,b)) for a,b in itertools.combinations(range(k-1),2)],cnt[i-1],vpool=pool,encoding=1).clauses
    return v,pool,cl,e
if __name__=="__main__":
    k,d,case=int(sys.argv[1]),int(sys.argv[2]),sys.argv[3];per=int(sys.argv[4]) if len(sys.argv)>4 else 0
    v,pool,cl,e=build(k,d,case,per);t=time.time();S=Solver(name=os.environ.get("SOLVER","cadical153"),bootstrap_with=cl);r=S.solve()
    print(k,d,case,per,'SAT' if r else 'UNSAT',round(time.time()-t,1),flush=True)
    if r:
        M=set(l for l in S.get_model() if l>0);print([(x,y) for x,y in itertools.combinations(range(v),2) if e(0,x,y) in M])

import subprocess,concurrent.futures as c,os,sys,itertools as it,collections
k,d,r,hi,T,W=map(int,sys.argv[1:7]);X=sys.argv[7:] # optional period
# 4-cycle-free graphs with 0..3 edges on the 2r far vertices, up to relabelling; at most k/2 edges, none when the period is 2
ALL=[[],[(0,1)],[(0,1),(2,3)],[(0,1),(1,2)],[(0,1),(2,3),(4,5)],[(0,1),(1,2),(3,4)],[(0,1),(1,2),(2,3)],[(0,1),(0,2),(0,3)],[(0,1),(1,2),(0,2)]]
assert k<8
FG=[[]] if X==['2'] else [g for g in ALL if len(g)<=k//2 and all(b<2*r for e in g for b in e)]
LO=int(os.environ.get('LO','1'))
P=list(it.combinations_with_replacement(range((k-2)//2+1),2));Q=list(it.combinations_with_replacement(range(LO,(k-1)//2+1),k-2*r))
J=[(sum(a,())+b,f) for a in it.combinations_with_replacement(P,r) for b in Q for f in FG]
def f(j):
    o=subprocess.run(['timeout',str(T),'python3','tri4.py',str(k),str(d),str(r),str(LO),str(hi)]+X,capture_output=True,text=True,env={**os.environ,'CUBE':repr(j)})
    return j,(o.stdout.strip() or ('TO' if o.returncode==124 else 'ERR '+o.stderr[-300:]))
C=collections.Counter()
with c.ThreadPoolExecutor(W) as ex:
    for j,o in ex.map(f,J):
        s='UNSAT' if 'UNSAT' in o else 'SAT' if 'SAT' in o else o[:3]; C[s]+=1
        print(j,'|',o[:6000],flush=True)
print(len(J),'cubes',dict(C))

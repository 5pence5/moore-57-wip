import subprocess,concurrent.futures as c,os,sys,itertools as it,collections
k,d,T,W=map(int,sys.argv[1:5]);mx=(k-1)//2;J=[];X=sys.argv[5:] # optional period
for c1 in range(1,mx+1):
    R=range(c1+1)
    J+=[('A1',(c1,)+a+(b,)) for a in it.combinations_with_replacement(R,k-2) for b in R]
    J+=[('A2',(c1,)+a+(b,e)) for a in it.combinations_with_replacement(R,k-3) for b in R for e in R]
def f(j):
    o=subprocess.run(['timeout',str(T),'python3','cen.py',str(k),str(d),j[0]]+X,capture_output=True,text=True,env={**os.environ,'CUBE':repr(j[1])})
    return j,(o.stdout.strip() or ('TO' if o.returncode==124 else 'ERR '+o.stderr[-300:]))
C=collections.Counter()
with c.ThreadPoolExecutor(W) as ex:
    for j,o in ex.map(f,J):
        s='UNSAT' if 'UNSAT' in o else 'SAT' if 'SAT' in o else o[:3]; C[s]+=1
        print(j,'|',o[:6000],flush=True)
print(len(J),'cubes',dict(C))

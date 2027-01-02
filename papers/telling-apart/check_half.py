"""Half of a polarity graph: no 4-cycles, large degree, diameter three, located by a few probes."""
import numpy as np
def run(q,seed):
    rng=np.random.default_rng(seed)
    P=np.array([(1,a,b) for a in range(q) for b in range(q)]+[(0,1,a) for a in range(q)]+[(0,0,1)])
    n=len(P); keep=rng.random(n)<.5
    conic=[t*q+(t*t%q) for t in range(q)]   # points (1,t,t^2)
    rng.shuffle(conic); keep[conic[:60]]=True
    V=np.flatnonzero(keep); A=(P[V]@P[V].T%q==0); np.fill_diagonal(A,False)
    F=A.astype(np.float32); C=F@F
    assert (C-np.diag(np.diag(C))).max()<=1          # no 4-cycles
    two=(C>0)|A; T=(two.astype(np.float32)@F)>0
    diam3=(T|two|np.eye(len(V),dtype=bool)).all()
    pos={v:i for i,v in enumerate(V)}
    L=[pos[c] for c in conic[:60]]
    D=np.where(A,1,np.where(C>0,2,3)); np.fill_diagonal(D,0)
    m=next(m for m in range(1,61) if len(np.unique(D[:,L[:m]],axis=0))==len(V))
    print(f"q={q} n={len(V)} degrees {A.sum(0).min()}..{A.sum(0).max()} diameter<=3:{diam3} located by {m} fixed probes")
for q in (13,31,61,101,127): run(q,1)

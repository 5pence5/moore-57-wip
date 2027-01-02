"""Small checks for Section 5: the flag relation for D=4, q=2 and the bipartite product of two quadrangles."""
import itertools, numpy as np
def full(A,k):
    P=A.copy()
    for _ in range(k-1): P=((P.astype(np.float32)@A.astype(np.float32))>0)
    return bool(P.all())
# D=4, t=5, q=2: even parts (F2<F4) as sets of bitmask vectors
V=range(1,32); dot=lambda a,b: bin(a&b).count('1')&1
hyp={h:frozenset(v for v in V if not dot(h,v)) for h in V}
planes=sorted({frozenset((a,b,a^b)) for a in V for b in V if a!=b},key=sorted)
E=[(P,H) for P in planes for H in hyp.values() if P<=H]
perp=lambda S: frozenset(v for v in V if all(not dot(v,s) for s in S))
pp={S:perp(S) for S in {x for e in E for x in e}}
# E'^perp = (H'^perp of rank 1, P'^perp of rank 3); compatible: F1<F2<F3<F4
A=np.array([[pp[H2]<=P and P<=pp[P2] and pp[P2]<=H for (P2,H2) in E] for (P,H) in E])
print("D=4 q=2: order",len(E),"degree",set(A.sum(1)),"symmetric",(A==A.T).all(),"4-full",full(A,4))
# W(2): points of F_2^4, totally isotropic lines
pts=range(1,16); f=lambda a,b: dot(a&3,((b>>2)&3))^dot((a>>2)&3,b&3)
L=sorted({tuple(sorted((a,b,a^b))) for a in pts for b in pts if a!=b and not f(a,b)})
I=np.array([[p in l for l in L] for p in pts]); K=np.kron(I,I)
n=len(K); B=np.zeros((2*n,2*n),bool); B[:n,n:]=K; B[n:,:n]=K.T
C=B|np.eye(2*n,dtype=bool)
print("bipartite D=4: order",2*n,"degree",set(B.sum(1)),"diameter<=4",full(C,4),"diameter<=3",full(C,3))

"""The quadrangle W(q). Used by check_resolving.py."""
import numpy as np, galois, itertools, random, sys
def W(q):
    F=galois.GF(q); V=[]
    for v in itertools.product(range(q),repeat=4):
        nz=[x for x in v if x]
        if nz and nz[0]==1: V.append(v)
    M=F(np.array(V)); n=len(V)
    J=F(np.array([[0,1,0,0],[int(-F(1)),0,0,0],[0,0,0,1],[0,0,int(-F(1)),0]]))
    col=np.array(M@J@M.T)==0        # includes self
    lines=[];seen=np.zeros((n,n),bool)
    for i in range(n):
        for j in np.nonzero(col[i])[0]:
            if j>i and not seen[i,j]:
                l=np.nonzero(col[i]&col[j])[0]
                lines.append(tuple(int(x) for x in l))
                for a in l: seen[a,l]=True
    inc=np.zeros((n,len(lines)),bool)
    for k,l in enumerate(lines): inc[list(l),k]=True
    lc=(inc.T.astype(int)@inc.astype(int))>0
    return col,inc,lc,lines

"""The candidates left by all_groups.cpp, against the list of families of simple groups of Lie type.
For a group over q = q0^f: every prime divisor other than q0 divides some q^i - 1 with i in I, and every proper subgroup
has index greater than q^d (Kleidman and Liebeck, Table 5.2.A for classical groups; Cooperstein and Vasil'ev for the others)."""
from math import log
def families(L):                                   # L bounds f*d
    M=int(L)+6
    for m in range(2,M): yield f"L{m}",m-1,range(1,m+1)
    for m in range(3,M): yield f"U{m}",(3 if m==3 else 4 if m==4 else 2*m-4),[2*i for i in range(1,m+1)]
    for m in range(2,M): yield f"S{2*m}",2*m-2,[2*i for i in range(1,m+1)]
    for m in range(3,M): yield f"O{2*m+1}",2*m-2,[2*i for i in range(1,m+1)]
    for m in range(4,M): yield f"O{2*m}",2*m-3,[2*i for i in range(1,m+1)]
    yield "Sz",2,[1,4]; yield "2G2",3,[1,6]; yield "G2",4,[2,6]; yield "3D4",8,[2,6,12]; yield "2F4",9,[1,4,6,12]
    yield "F4",14,[2,6,8,12]; yield "E6",15,[2,5,6,8,9,12]; yield "2E6",20,[2,8,10,12,18]
    yield "E7",26,[2,6,8,10,12,14,18]; yield "E8",56,[2,8,12,14,18,20,24,30]
def possible(n,q0,e1,e2):
    L=log(n)/log(q0); out=[]
    for nm,d,I in families(L):
        f=1
        while f*d<=L:
            if all(any(f*i%e==0 for i in I) for e in (e1,e2)): out.append((nm,f))
            f+=1
    return out
if __name__=="__main__":
    for t,q0,e1,e2 in ((19,7,6,10),(30,2,36,29),(31,2,29,35),(42,2,43,28),(87,3,17,14)):
        n=(t*t-t+2)*(t*t+t+2)//2
        print(t,n,possible(n,q0,e1,e2))

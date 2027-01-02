"""Tests for growing k. Python 3.10+, standard library, run with assertions."""
from itertools import combinations, product
from math import comb
from random import Random
from verify import lin, sigma, insert, profiles

def field_array(r,k):
    if r==4:
        # GF(4) with z^2=z+1
        table=[[0,0,0,0],[0,1,2,3],[0,2,3,1],[0,3,1,2]]
        return [tuple([x^table[a][y] for a in range(k-1)]+[y])
                for x,y in product(range(4),repeat=2)]
    assert all(r%d for d in range(2,int(r**.5)+1)) and k<=r+1
    return lin(r,k)

def expand(L,M,r):
    return [tuple(a*r+b for a,b in zip(w,v)) for w in L for v in M]

def difference(q,k,i,j):
    # Isolate one pair by using an odd field factor inside one outer word.
    p=7 if q==28 else q
    assert p>=2*k-1
    qr={u*u%p for u in range(1,p)}
    good=[z for z in range(2,p) if (z in qr)==(z-1 in qr)]
    bad=[z for z in range(2,p) if z not in good]
    s=[0 if r==i else bad[0] if r==j else good.pop() for r in range(k)]
    X=lin(p,k,s)
    s[i]=1
    Y=lin(p,k,s)
    if p<q:
        M=expand(field_array(q//p,k),X,p)
        X,Y=M,Y+M[p*p:]
    e=list(combinations(range(k),2)).index((i,j))
    assert sigma(X,q)^sigma(Y,q)==1<<e
    return X,Y

def assemble(k,q,t,u):
    # The master array, truncated classes and all-exception array.
    T=field_array(t,k+1)
    D=expand(field_array(4,k),field_array(11,k),11) if q==43 else field_array(q+1,k)
    assert D[0]==(0,)*k  # zero denotes infinity on the punctured array
    H=field_array(u,k)
    n=q*t+u
    pairs=[difference(q,k,i,j) for i,j in combinations(range(k),2)]
    assert t*(t-u)>=len(pairs)
    def build(mask):
        W=[]
        a=0
        for row in T:
            w=row[-1]
            if w<u:
                W.extend(tuple(q*t+w if v==0 else row[i]*q+v-1 for i,v in enumerate(z)) for z in D[1:])
            else:
                R=pairs[a][(mask>>a)&1] if a<len(pairs) else pairs[0][0]
                W.extend(tuple(row[i]*q+v for i,v in enumerate(z)) for z in R)
                a+=1
        W.extend(tuple(q*t+v for v in z) for z in H)
        return W
    start=sigma(build(0),n)
    e=comb(k,2)
    targets=[0]+[1<<i for i in range(e)]+[(1<<e)-1]
    for b in targets:assert sigma(build(start^b),n)==b
    print(f"Aggregate: q={q}, t={t}, u={u}, n={n}. Tested {len(targets)} full {k}-column arrays. Rank {e}/{e}.")

def punctured_pair(k,i,j,a=None):
    # q=11, q+1=4*3. Infinity is the label zero in every part.
    q=11
    D=expand(field_array(4,k),field_array(3,k),3)
    assert D[0]==(0,)*k
    group=0 if a is None else 1
    block=next(w for w in field_array(4,k)[1:] if w[i]==group)
    def modify(r):
        if tuple(x//3 for x in r)!=block:return r
        x=r[j]
        b=3*block[j]
        y=2*b+3-x if x in (b+1,b+2) else x
        return r[:j]+(y,)+r[j+1:]
    M=list(map(modify,D))
    if a is None:
        X,Y=D,M
    else:
        def change(p):
            return [r[:i]+(p[r[i]],)+r[i+1:] for r in M]
        # Within regular labels the lines 3 and 6 differ only at j, and 6,7 agree.
        rest=[x for x in range(1,q+1) if x not in (a,a+1)]
        p=[0]+rest[:2]+[a]+rest[2:4]+[a+1]+rest[4:]
        X=change(p)
        p[3],p[6],p[7]=p[6],p[7],p[3]
        Y=change(p)
    assert X[0]==Y[0]==(0,)*k
    sigma(X,q+1);sigma(Y,q+1)
    v=profiles(X,q+1,k)^profiles(Y,q+1,k)
    types=[(b,c) for b in range(k) for c in [l for l in range(k) if l!=b][1:]]
    if a is None:
        mask=sum(1<<(l*(q+1)) for l in range(len(types)))
        assert v&mask==1<<(types.index((i,j))*(q+1))
    else:
        assert v==3<<(types.index((i,j))*(q+1)+a)
    return v

def line_rank(k,t,u):
    # Verify incidence, slot disjointness and rank of all actual local differences
    # embedded in the global labelled line space. No n^2-word matrix needed.
    q=11
    n=t*q+u
    T=field_array(t,k+1)
    E=list(combinations(range(k),2))
    types=[(i,j) for i in range(k) for j in [a for a in range(k) if a!=i][1:]]
    B=len(types)
    assert u>=2*(q-1)*B and t>=2*B and t>=u+2*len(E) and u<t
    db={}; busy=set()
    exc={(i,j):punctured_pair(k,i,j) for i,j in types}
    def book(row,vec):
        assert row not in busy and vec
        busy.add(row)
        insert(db,vec)
    def embed(row,local,h):
        # local label 0 is infinity for h=q+1, and ordinary for h=q
        z=0
        while local:
            bit=local&-local; local^=bit
            l,a=divmod(bit.bit_length()-1,h)
            x= q*t+row[-1] if h>q and a==0 else q*row[types[l][0]]+a-int(h>q)
            z|=1<<(l*n+x)
        return z
    Tidx={(w[-1],i,w[i]):w for w in T for i in range(k)}
    assert len(Tidx)==k*t*t
    for w in range(u):
        wave=w//2
        i=types[wave//(q-1)][0] if wave<B*(q-1) else 0
        for b,(ii,j) in enumerate(types):
            row=Tidx[w,i,b+(w%2)*B]
            v=exc[ii,j]
            book(row,embed(row,v,q+1))
    assert len(db)==u*B
    for b,(i,j) in enumerate(types):
        for a in range(1,q):
            w=2*(b*(q-1)+a-1)
            v=punctured_pair(k,i,j,a)
            for c in range(t):
                row=Tidx[w,i,c]
                if row in busy:row=Tidx[w+1,i,c]
                book(row,embed(row,v,q+1))
    assert len(db)==B*(u+(q-1)*t)
    # For the prime master, any two unused parallel classes induce a Hamilton
    # cycle in the (i,j) bipartite graph. Use two different classes per edge.
    for b,(i,j) in enumerate(E):
        X,Y=difference(q,k,i,j)
        v=profiles(X,q,k)^profiles(Y,q,k)
        edge_db={}
        for w in (u+2*b,u+2*b+1):
            for c in range(t):
                row=Tidx[w,i,c]
                book(row,embed(row,v,q))
                insert(edge_db,(1<<row[i])|(1<<(t+row[j])))
        assert len(edge_db)==2*t-1
    d=B*(n-1)+len(E)-1
    assert len(db)==d
    print(f"Labelled: k={k}, n={n}, t={t}, u={u}. Used {len(busy)} distinct slots. Rank {len(db)}/{d}.")

def arithmetic():
    # Exact tests of the two residue filters at sample orders.
    # Use the exponent 4.2666=21333/5000 via an integer ceiling found by powers.
    rng=Random(14)
    for k in (4,12,40,100,250,500):
        z=2*k
        A=1<<(z-1).bit_length()
        H=int(z**4.2666)+1
        assert (H-1)**5000<z**21333<=H**5000
        P=[p for p in range(3,z) if all(p%d for d in range(2,int(p**0.5)+1))]
        def good(v):return v%2==1 and all(v%p for p in P)
        def start(n):return n|1
        data=[]
        for even_q in (True,False):
            x=next(l for l in range(start(H),2*H,2) if good(l) and good(A*l+(1 if even_q else -1)))
            q=A*x-int(not even_q)
            total=0
            for l in range(30):
                # q even applies to odd N. q odd covers both parities.
                N=160*A*A*H**3+2*rng.randrange(1,10**18)+int(even_q or l%2)
                step=A if N%2 and not even_q else 1
                N*=step
                if step>1:N+=1
                t0=4*N//(4*q+1)+1
                stop=5*N//(5*q+1)
                assert stop//step-((t0-1)//step)>=H
                t=next(h*step for h in range(start((t0+step-1)//step),stop//step+1,2)
                       if good(h) and good(N-q*h*step))
                u=N-q*t
                assert t<=5*u and 4*u<t and u>=2*k*(k-2)*(q-1) and t>=u+2*comb(k,2)
                assert good(t//step) and good(u) and N==q*t+u
                total+=1
            data.append(total)
        print(f"k={k}: {sum(data)} integer parameter choices verified, including both parities of N and q.")
if __name__=='__main__':
    assemble(4,28,7,5)
    assemble(4,43,7,5)
    for K,t,u in ((3,137,61),(4,353,163)):
        line_rank(K,t,u)
    arithmetic()
    print('Passed.')

"""Independent, standard-library checks of the arguments in the accompanying note.
Python 3.10 or later. Assertions must be enabled. No network or input files.
"""
from itertools import combinations as C, permutations, product
from collections import Counter
from math import comb, factorial
from random import Random
import sys
if not __debug__:
    raise RuntimeError("Run without -O so that every check is active.")
rng=Random(20270101)

def parity(p):
    # Number of elements minus number of cycles. Check the bijection as we go.
    n=len(p)
    seen=bytearray(n)
    z=0
    for i in range(n):
        if seen[i]: continue
        j=i
        z^=1
        while not seen[j]:
            seen[j]=1
            j=p[j]
            z^=1
        assert j==i
    return z

def insert(db, v, tag=0):
    while v:
        b=v.bit_length()
        if b not in db:
            db[b]=(v,tag)
            return True
        a,t=db[b]
        v^=a; tag^=t
    return False

def solve(db,v):
    tag=0
    while v:
        a,t=db[v.bit_length()]
        v^=a; tag^=t
    return tag

def rank(seq):
    b={}
    for u in seq: insert(b,u)
    return len(b)

def fieldsquare(q): # prime q or F9 with a+bi encoded as a+3b and i^2=-1
    if q==9:
        return (lambda x,y:(x%3+y%3)%3+3*((x//3+y//3)%3),
            lambda x,y:(x*y-(x//3)*(y//3))%3+3*((x*(y//3)+y*(x//3))%3))
    return (lambda x,y:(x+y)%q,lambda x,y:(x*y)%q)

def lin(q,k,slopes=None):
    plus,times=fieldsquare(q)
    if slopes is None: slopes=list(range(k-1))+[None]
    return [tuple(y if a is None else plus(x,times(a,y)) for a in slopes)
            for x,y in product(range(q),repeat=2)]

def sigma(A,n):
    assert len(A)==n*n
    return sum(parity([r[i]*n+r[j] for r in A])<<b
               for b,(i,j) in enumerate(C(range(len(A[0])),2)))

def edge_experiments():
    # k=q, all cuts and all label transpositions with varied slope assignments.
    # Compute differences by constructing the actual linear arrays.
    for q in (3,5,7,9,11,13):
        E=list(C(range(q),2)); B={}
        for i in range(q):
            insert(B,sum(1<<b for b,e in enumerate(E) if i in e))
        for _ in range(6*len(E)):
            a=rng.sample(range(q),q)
            i,j=rng.sample(range(q),2)
            b=a.copy(); b[i],b[j]=b[j],b[i]
            insert(B,sigma(lin(q,q,a),q)^sigma(lin(q,q,b),q))
            if len(B)==len(E)-(q%4==1): break
        assert len(B)==len(E)-(q%4==1)
        print(f"All {q} slopes + symbol switches: rank {len(B)}/{len(E)}")
    # How many switching orbits occur for the complete linear plane?
    for q in (3,5,7,9):
        # Normalise the first three projective points to infinity,0,1.
        # Quotient by all stars and global complement by reducing modulo a basis.
        k=q+1; E=list(C(range(k),2))
        db={}; insert(db,(1<<len(E))-1)
        for i in range(k):
            insert(db,sum(1<<b for b,e in enumerate(E) if i in e))
        def rem(x):
            for b in sorted(db,reverse=True):
                if x>>(b-1)&1:x^=db[b][0]
            return x
        out=set()
        plus,times=fieldsquare(q)
        neg=[next(y for y in range(q) if plus(x,y)==0) for x in range(q)]
        sq={times(x,x) for x in range(1,q)}
        for rest in permutations(range(2,q)):
            a=[None,0,1,*rest]
            val=sum(1<<b for b,(i,j) in enumerate(E) if
                    (neg[1] if i==0 else plus(a[j],neg[a[i]])) not in sq)
            if not out: assert val==sigma(lin(q,k,a),q)
            out.add(rem(val))
        assert len(out)==factorial(q-2)//(2 if q==9 else 1)
        print(f"Linear plane q={q}: {len(out)} cut/complement classes, {len(out)*2**q} labelled tau profiles")
    # At order 10, enumerate all five-column tau candidates, projecting
    # to four-column candidates modulo simultaneous complementation.
    E=list(C(range(5),2))
    def canon(x,d):
        return min(x,x^((1<<d)-1))
    candidates={canon(v,10) for v in range(1024)}
    assert len(candidates)==512
    for omitted in range(5):
        ids=[r for r,e in enumerate(E) if omitted not in e]
        c=Counter(canon(sum(((x>>i)&1)<<j for j,i in enumerate(ids)),6) for x in candidates)
        assert len(c)==32 and set(c.values())=={16}
    print('Order 10: each four-column restriction has 32 values with 16 lifts each')

def sign_lines(L):
    n=len(L)
    return tuple(tuple(parity(list(p)) for p in P) for P in
        (L,zip(*L),([r.index(s) for r in L] for s in range(n))))

def align(L,target):
    # Find relabellings with exactly the prescribed labelled signs.
    lines=sign_lines(L)
    n=len(L)
    for e in product((0,1),repeat=3):
        ps=[]
        for i in range(3):
            flip=e[(i+1)%3]^e[(i+2)%3]
            p=next((p for p in permutations(range(n)) if
                all(lines[i][j]^flip==target[i][p[j]] for j in range(n)) and parity(p)==e[i]),None)
            if p is None: break
            ps.append(p)
        if len(ps)==3:
            A=[[0]*n for _ in range(n)]
            for i,r in enumerate(L):
                for j,x in enumerate(r): A[ps[0][i]][ps[1][j]]=ps[2][x]
            assert sign_lines(A)==target
            return A
    raise AssertionError('unmatched signs')

def transversal_data(L):
    n=len(L)
    T=[p for p in permutations(range(n)) if len({L[i][v] for i,v in enumerate(p)})==n]
    def search(t,prefix):
        if len(prefix)==n:return prefix
        for p in t:
            if p[0]==len(prefix):
                a=search([q for q in t if all(i!=j for i,j in zip(p,q))],prefix+[p])
                if a: return a
    m=search(T,[])
    if not m: return len(T),None
    M=[[0]*n for _ in range(n)]
    for a,p in enumerate(m):
        for i,j in enumerate(p): M[i][j]=a
    sigma([(i,j,L[i][j],M[i][j]) for i,j in product(range(n),repeat=2)],n)
    return len(T),M

def cols(A):
    return ' '.join(''.join(map(str,r)) for r in A)

def examples():
    def read(s):return [list(map(int,t)) for t in s.split()]
    A=read('0241356 1362504 3526140 2453061 5610423 6034215 4105632')
    B=read('2431506 4310625 6025413 0546231 5203164 1652340 3164052')
    Z=[[(i+j)%8 for j in range(8)] for i in range(8)]
    X=[[i^j for j in range(8)] for i in range(8)]
    for r,c in [(0,0),(2,4)]:
        for i in [r,r+1]:
            for j in [c,c+1]:X[i][j]^=1
    for L,R,expected in [(B,A,(37,23)),(Z,X,(0,256))]:
        R=align(R,sign_lines(L))
        n=len(L)
        for Q in (L,R): sigma([(i,j,Q[i][j]) for i,j in product(range(n),repeat=2)],n)
        assert sign_lines(L)==sign_lines(R)
        count1,M1=transversal_data(L); count2,M2=transversal_data(R)
        assert (count1,count2)==expected and M1 is None and M2
        print(f"Order {n}, common line signs {cols(sign_lines(L))}")
        print(f"  {count1} transversals and no mate: {cols(L)}")
        print(f"  {count2} transversals and a mate: {cols(R)}")
        print("  verified mate:",cols(M2))

def profiles(A,n,k):
    # k(k-2)n bits. At each i,x, map the first other coordinate to each remaining one.
    p=0
    for i in range(k):
        b,*js=[j for j in range(k) if j!=i]
        for a,j in enumerate(js):
            lines=[[-1]*n for _ in range(n)]
            for r in A: lines[r[i]][r[b]]=r[j]
            for x,v in enumerate(lines):
                assert -1 not in v
                p|=parity(v) << ((i*(k-2)+a)*n+x)
    return p

def direct(k,u,v):
    return [tuple(a*u+b for a,b in zip(w,z)) for w in lin(v,k) for z in lin(u,k)]

def local_pair(k,i,j,x,y):
    # k=3: order 6, k=4: order 9. The first inner block has all coarse labels zero.
    u=3; v=k-1; h=u*v
    L=direct(k,u,v)
    L=[tuple(1-b if k==4 and a<u*u and c==j and b<2 else b for c,b in enumerate(row)) for a,row in enumerate(L)]
    p=list(range(h))
    p.remove(x);p.remove(y)
    p=[x,*p[:u-1],y,*p[u-1:]]
    # old 0 maps to x; old u maps to y. Old u+1 has same colour as u.
    r=p.copy(); r[0],r[u],r[u+1]=p[u],p[u+1],p[0]
    def relabel(perm):return [z[:i]+(perm[z[i]],)+z[i+1:] for z in L]
    A,B=relabel(p),relabel(r)
    assert sigma(A,h)==sigma(B,h)
    a=[b for b in range(k) if b!=i][1:].index(j)
    assert profiles(A,h,k)^profiles(B,h,k)==((1<<x)|(1<<y))<<((i*(k-2)+a)*h)
    return A,B

def local_global(k,i,j):
    E=list(C(range(k),2))
    if k==3:
        A=direct(3,3,2); h=6
        c=3-i-j
        B=[tuple(1-x if a<9 and d==c and x<2 else x for d,x in enumerate(row)) for a,row in enumerate(A)]
    else:
        h=9
        plus,times=fieldsquare(h)
        sq={times(x,x) for x in range(1,h)}
        neg1=next(x for x in range(h) if plus(x,1)==0)
        pos=[x for x in range(2,h) if (x in sq)==(plus(x,neg1) in sq)]
        neg=[x for x in range(2,h) if x not in pos]
        a=[0 if c==i else neg[0] if c==j else pos.pop() for c in range(k)]
        A=lin(h,k,a);a[i]=1;B=lin(h,k,a)
    assert (sigma(A,h)^sigma(B,h)) in (1<<E.index((i,j)),((1<<len(E))-1)^(1<<E.index((i,j))))
    return A,B

def finite_test(k,m):
    h=3*(k-1); n=h*m; E=list(C(range(k),2)); D=k*(k-2)*(n-1)+len(E)-1
    # One spare coordinate is y. Each y indexes a parallel class of m blocks.
    jobs=[]
    for i in range(k):
        for j in [j for j in range(k) if j!=i][1:]:
            for a in range(h-1):jobs.append(local_pair(k,i,j,a,a+1))
    for e in E: jobs.extend([local_global(k,*e)]*2)
    free=m-len(jobs)
    assert free>0
    fixed=direct(k,3,k-1)
    jobs.extend([(fixed,fixed)]*free)
    blocks=[];db={}
    for y,(A,B) in enumerate(jobs):
        delta=profiles(A,h,k)^profiles(B,h,k)
        for x in range(m):
            w=tuple((x+i*y)%m for i in range(k))
            vec=0
            for bit in range(k*(k-2)*h):
                if (delta>>bit)&1:
                    r,z=divmod(bit,h)
                    vec|=1<<(r*n+w[r//(k-2)]*h+z)
            insert(db,vec,1<<len(blocks))
            blocks.append((w,A,B))
    assert len(db)==D
    def build(mask):
        out=[]
        for b,(w,A,B) in enumerate(blocks):
            L=B if mask>>b&1 else A
            out.extend(tuple(a*h+c for a,c in zip(w,z)) for z in L)
        assert len(out)==n*n
        return out
    Q=build(0)
    sigma(Q,n)
    base=profiles(Q,n,k)
    frozen=Q[-free*m*h*h:]
    del Q
    # Construct targets independently. With the reference convention,
    # aggregate(i;j) equals s(i,j) XOR s(i,base_i).
    for rep in range(3):
        s={e:rng.randrange(2) for e in E}
        s.update({(j,i):s[i,j]^(comb(n,2)%2) for i,j in E})
        goal=0
        for i in range(k):
            b,*js=[j for j in range(k) if j!=i]
            for a,j in enumerate(js):
                v=rng.getrandbits(n-1) if rep else 0
                v|=((v.bit_count()%2)^s[i,b]^s[i,j])<<(n-1)
                goal|=v<<((i*(k-2)+a)*n)
        mask=solve(db,goal^base)
        Q=build(mask)
        assert Q[-len(frozen):]==frozen
        sigma(Q,n)
        assert profiles(Q,n,k)==goal
        del Q
    print(f"k={k}, n={n}, {len(db)}/{D} independent switches, {free*h} fixed entries per line, three targets verified")

if __name__=='__main__':
    edge_experiments()
    examples()
    finite_test(3,23)
    if '--quick' not in sys.argv: finite_test(4,79)
    print('Passed.')

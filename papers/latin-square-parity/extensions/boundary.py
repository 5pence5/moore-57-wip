"""Two tests at and beyond the square-root scale. Python 3.10+."""
from itertools import combinations, product
from random import Random
from verify import insert, lin, sigma, solve

def square_boundary(q=7):
    # Choose actual pairs of local arrays, one per independent difference.
    rng=Random(20270102)
    E=list(combinations(range(q),2))
    db={}; pairs=[]
    def offer(A,B):
        if insert(db,sigma(A,q)^sigma(B,q),1<<len(pairs)):
            pairs.append((A,B))
    A=lin(q,q,list(range(q)))
    for i in range(q):
        B=[r[:i]+(1-r[i] if r[i]<2 else r[i],)+r[i+1:] for r in A]
        offer(A,B)
    for _ in range(1000):
        a=rng.sample(range(q),q)
        i,j=rng.sample(range(q),2)
        b=a[:];b[i],b[j]=b[j],b[i]
        offer(lin(q,q,a),lin(q,q,b))
        if len(db)==len(E):break
    assert len(db)==len(E)
    print(f"Order {q*q}, {q} columns, {len(db)} independent local changes.")
    pairs.extend([(A,A)]*(q*q-len(pairs)))
    def build(mask):
        return [tuple(w[i]*q+r[i] for i in range(q)) for j,w in enumerate(A)
                for r in pairs[j][(mask>>j)&1]]
    n=q*q
    base=sigma(build(0),n)
    goals=[0]+[1<<i for i in range(len(E))]+[(1<<len(E))-1]
    for goal in goals:
        mask=solve(db,goal^base)
        assert sigma(build(mask),n)==goal
    print(f"  Built and tested {len(goals)} full arrays of {n*n} words. Rank covers {2**(len(E)-1)} profiles up to complement.")

def one_edge():
    # GF(81)=GF(3)[z]/(z^4+z+2). Check it is a field. ell = constant term.
    n=81
    def code(v):return sum((x%3)*3**i for i,x in enumerate(v))
    def digits(x):return [(x//(3**i))%3 for i in range(4)]
    def mul(a,b):
        c=[0]*7
        for i,x in enumerate(digits(a)):
            for j,y in enumerate(digits(b)):
                c[i+j]+=x*y
        for i in (6,5,4):
            c[i-4]-=2*c[i]
            c[i-3]-=c[i]
        return code(c[:4])
    times=[[mul(i,j) for j in range(n)] for i in range(n)]
    assert all(len(set(line))==n for line in times[1:])
    plus=[[code([u+v for u,v in zip(digits(i),digits(j))]) for j in range(n)] for i in range(n)]
    a=list(range(0,n,3))+[1]
    k=len(a)+1
    L=[];R=[]
    for x,y in product(range(n),repeat=2):
        rest=tuple(plus[y][times[x][s]] for s in a)
        xx=(x+2*y)%3 if x<3 else x
        L.append((x,*rest))
        R.append((xx,*rest))
    bits=sigma(L,n)^sigma(R,n)
    assert bits==1<<(k-2)
    assert len(set(L)-set(R))==2*n
    print(f"Order {n}, {k} columns, {n*n} words. A change of {2*n} words flips just edge (1,{k}).")
    print(f"  Disjoint binary trades would need at least {3*(k-1)*(k*(k-1)//2-k)} words to span modulo cuts and complement.")

if __name__=='__main__':
    square_boundary()
    one_edge()
    print('Passed.')

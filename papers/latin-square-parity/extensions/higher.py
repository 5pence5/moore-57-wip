"""Check the higher-strength lifting argument. Use Python 3.10+ without -O."""
from itertools import combinations as C, product
from collections import defaultdict
from math import comb
from verify import rank, parity

def dimension(k,t,n):
    return sum(comb(k,s)*(n-1)**s*(comb(k-s,t-s)-1) for s in range(t))

def face_test(k,t,n):
    # One variable for each line from the first available direction to another.
    variables={}
    for S in C(range(k),t-1):
        others=[i for i in range(k) if i not in S]
        for x in product(range(n),repeat=t-1):
            for i in others[1:]:variables[S,x,i]=1<<len(variables)
    def equations():
        for R in C(range(k),t-2):
            for y in product(range(n),repeat=t-2):
                for T in C([a for a in range(k) if a not in R],3):
                    v=0
                    for i in T:
                        j,h=[a for a in T if a!=i]
                        S=tuple(sorted((*R,i)))
                        for a in range(n):
                            d=dict(zip(R,y)); d[i]=a
                            x=tuple(d[b] for b in S)
                            v^=variables.get((S,x,j),0)^variables.get((S,x,h),0)
                    yield v
    found=len(variables)-rank(equations())
    assert found==dimension(k,t,n)
    print(f"k={k} t={t} n={n}: {len(variables)} line bits, {found} free after all face equations")

def det3(u,v,w):
    a,b,c=u; d,e,f=v; g,h,i=w
    return a*(e*i-f*h)-b*(d*i-f*g)+c*(d*h-e*g)

def array(q,columns):
    return [tuple((a*x+b*y+c*z)%q for a,b,c in columns)
            for x,y,z in product(range(q),repeat=3)]

def find_pair():
    # Four fixed points of a conic. Change just the fifth vector.
    for q in (5,7,11,13,17,19):
        uv=[(1,i,i*i%q) for i in range(4)]
        sq={x*x%q for x in range(q)}
        seen={}
        for v in product(range(q),repeat=3):
            minors=[det3(a,b,v)%q for a,b in C(uv,2)]
            if not all(minors): continue
            z=sum((a not in sq)<<i for i,a in enumerate(minors))
            if z^1 in seen:
                return q,uv+[seen[z^1]],uv+[v]
            seen[z]=v
    raise AssertionError('no pair')

def restrict(A,n,S):
    # For all assignments to S, extract actual permutations, fixed row order.
    parts=defaultdict(list)
    for row in A:parts[tuple(row[i] for i in S)].append(row)
    assert len(parts)==n**len(S)
    D=[J for J in C(range(5),3) if set(S)<=set(J)]
    result={}
    for x,rows in parts.items():
        assert len(rows)==n**(3-len(S))
        bits=[]
        for J in D:
            indices=[i for i in J if i not in S]
            p=[0]*len(rows)
            for i in indices:
                p=[n*u+r[i] for u,r in zip(p,rows)]
            bits.append(parity(p))
        result[x]=tuple(b^bits[0] for b in bits)
    return D,result

def verify_switches():
    q,U,V=find_pair()
    A=array(q,U); B=array(q,V)
    I=(0,1,4)
    print(f"Two strength-3 arrays over F_{q}: {U} and {V}")
    m=5
    W=array(m,[(1,a,a*a%m) for a in range(5)])
    n=m*q
    def lift(S):
        L=[]
        for w in W:
            X=B if S is not None and all(w[i]<2 for i in S) else A
            L.extend(tuple(b*q+a for a,b in zip(x,w)) for x in X)
        return L
    init=lift(None)
    base={R:restrict(init,n,R) for r in range(3) for R in C(range(5),r)}
    for s in range(3):
        S=I[:s]; L=lift(S)
        active=[0]*3
        for R,(J,P) in base.items():
            JJ,Q=restrict(L,n,R)
            assert J==JJ and P.keys()==Q.keys()
            unit=tuple(int(a==I)^int(J[0]==I) for a in J)
            for x in P:
                diff=tuple(a^b for a,b in zip(P[x],Q[x]))
                on=set(S)<=set(R)<=set(I) and all(x[R.index(i)]<2*q for i in S)
                expect=unit if on else (0,)*len(J)
                assert diff==expect
                active[len(R)]+=any(diff)
        print(f"Order {n}, {n**3} words, S={S}: changed conditional profiles by level {active}")
    # Tensor basis after taking differences of sets of size 2q.
    basis=[]
    for i in range(n-1):
        pad=[j for j in range(n) if j not in (i,i+1)][:2*q-1]
        a=sum(1<<j for j in pad+[i])
        b=sum(1<<j for j in pad+[i+1])
        assert a.bit_count()==b.bit_count()==2*q
        basis.append(a^b)
    assert rank(basis)==n-1
    assert rank(sum(v<<(j*n) for j in range(n) if u>>j&1) for u,v in product(basis,repeat=2))==(n-1)**2
    print(f"Tensor rank {(n-1)**2} for zero line sums on a {n} by {n} grid")

if __name__=='__main__':
    for k,t,n in [(3,2,6),(4,2,7),(5,2,5),(4,3,3),(4,3,5),(5,3,4),(6,3,5),(5,4,3),(6,4,3),(7,5,3)]:
        face_test(k,t,n)
    verify_switches()
    print('Passed.')

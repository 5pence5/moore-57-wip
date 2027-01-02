# Checks for "Independent sets just below the Hoffman bound". Python standard library only.
import itertools,random
from fractions import Fraction as F
def theorem(v,k,lam,mu,r,m,c):
    a=F(v*m,k+m)-c;Q=a*(m*(m-1)-(1-a)*mu)/2
    return a>0 and a*m<2 and 0<Q<r-a*mu+1
def simple(v,k,lam,mu,r,m,c):
    a=F(v*m,k+m)-c
    return a>0 and a*m<2 and r>=m-2+a*mu and (1-a)*mu!=m*(m-1)
def sets(V):
    for m in range(2,V):
        for r in range(1,V//m+1):
            for mu in range(1,V-r*m):
                k=mu+r*m;lam=mu+r-m
                if lam<0 or (k-r)*(k+m)%mu:continue
                v=(k-r)*(k+m)//mu
                if v>V or k>=v-1 or v-2*k+lam<0 or v-2*k+mu-2<0:continue
                n=(v-1)*m-k
                if n%(r+m):continue
                f=n//(r+m);g=v-1-f;s=-m
                if f<=0 or g<=0 or 2*v>f*(f+3) or 2*v>g*(g+3):continue
                if (r+1)*(k+r+2*r*s)>(k+r)*(s+1)**2 or (s+1)*(k+s+2*r*s)>(k+s)*(r+1)**2:continue
                yield v,k,lam,mu,r,m
def quadratic(v,k,mu,c):
    S=k*c;n=v-c;t=S//n
    return S+mu*c*(c-1)-(2*t+1)*S+t*(t+1)*n>=0
L=sorted(sets(1300));hit=[]
for p in L:
    v,k,lam,mu,r,m=p;c=v*m//(k+m)
    if theorem(*p,c):assert quadratic(v,k,mu,c);hit.append((p[:4],c-1))
    if simple(*p,c) and quadratic(v,k,mu,c):assert theorem(*p,c)
print(len(L),"parameter sets;",hit)
assert hit==[((126,25,8,4),12),((209,52,15,12),17),((540,147,42,39),30),((649,72,15,7),41),((826,132,26,20),46),((1296,185,40,24),46)]
V=[frozenset(x) for x in itertools.combinations(range(9),4)]
J=[[j for j in range(126) if len(V[i]&V[j]) in(0,3)] for i in range(126)]
S=[frozenset(map(int,x)) for x in "0123 0146 0248 0257 0345 0678 1247 1256 1378 1458 2368 3467".split()]
assert len(set(S))==12 and all(len(x&y) not in(0,3) for x,y in itertools.combinations(S,2));print("independent set of size 12: ok")
def params(A):
    B=[set(x) for x in A];v=len(A);e={len(B[x]&B[y]) for x in range(v) for y in A[x]};n={len(B[x]&B[y]) for x in range(v) for y in range(x) if y not in B[x]}
    assert len(e)==len(n)==1;return v,len(A[0]),e.pop(),n.pop()
def cyc5(): # Hoffman-Singleton
    I=lambda t,i,j:25*t+5*i+j;A=[set() for _ in range(50)]
    for i in range(5):
        for j in range(5):
            A[I(0,i,j)]|={I(0,i,(j+1)%5),I(0,i,(j-1)%5)};A[I(1,i,j)]|={I(1,i,(j+2)%5),I(1,i,(j-2)%5)}
            for h in range(5):x,y=I(0,i,j),I(1,h,(i*h+j)%5);A[x].add(y);A[y].add(x)
    return [sorted(x) for x in A]
R=[[j for j in range(36) if j!=i and (i//6==j//6 or i%6==j%6)] for i in range(36)]
random.seed(1);tests=0
for A,r,m in((J,7,3),(cyc5(),2,3),(R,4,2)):
    v,k,lam,mu=params(A);assert k-mu==r*m and lam-mu==r-m
    for _ in range(200):
        o=list(range(v));random.shuffle(o);C=set()
        for x in o[:random.randint(1,v)]:
            if not C&set(A[x]):C.add(x)
        c=len(C);a=F(v*m,k+m)-c;g=[0 if x in C else m-len(C&set(A[x])) for x in range(v)]
        assert sum(g)==a*(k+m) and sum(x*(x-1) for x in g)==a*(m*(m-1)-(1-a)*mu)
        assert all(sum(g[y] for y in A[x])==r*g[x]+a*mu for x in range(v));tests+=1
    for _ in range(100):
        C=set(random.sample(range(v),random.randint(1,v)));c=len(C);a=F(v*m,k+m)-c;e=sum(len(C&set(A[x])) for x in C)//2
        g=[m-len(C&set(A[x]))-(m if x in C else 0) for x in range(v)];T=a*(m*(m-1)-(1-a)*mu)/2+(r+m)*e
        assert sum(g)==a*(k+m) and sum(x*(x-1) for x in g)==2*T and all(sum(g[y] for y in A[x])==r*g[x]+a*mu for x in range(v))
        assert not(a>=0 and a*m<2 and 0<T<r-a*mu+1)
print("lemma holds on",tests,"independent sets, and the version with edges on 300 random sets, in graphs on 126, 50 and 36 vertices")

# Brute-force test of Lemma 4.2 and of inequality (4), on random graphs whose longest cycle misses a vertex
import random
from itertools import combinations
from multiprocessing import Pool
src=open('test_switch.py').read();exec(src[src.index('def longest'):src.index('def work')])
def work(seed):
    R=random.Random(seed);c=[0]*4                        # breaks, pairs of breaks, joined pairs, failures of (3)
    for _ in range(60):
        b=R.choice([3,3,4]);m=R.randint(5,8);n=b+1+m        # h, its neighbours 1..b, others; few edges outside
        N=[0]*n
        def e(x,y):N[x]|=1<<y;N[y]|=1<<x
        for a in range(1,b+1):e(0,a)
        for x in range(1,n):
            for y in range(max(x+1,b+1),n):
                if R.random()<(.45 if x<=b else .3):e(x,y)
        C=longest(n,N);L=len(C)
        if L<5 or L==n:continue
        for h in set(range(n))-set(C):
            P=[j for j in range(L) if N[h]>>C[j]&1]
            for r in range(2,len(P)+1):
                for Q in combinations(P,r):
                    S=[(a+1)%L for a in Q];A=[{j for j,s in enumerate(S) if N[C[s]]>>C[y]&1} for y in range(L)]
                    rank=lambda y,j:(S[j]-y-1)%L
                    Z=[];tot=0;cap=0
                    for t in range(r):
                        arc=[(S[t]+1+x)%L for x in range((S[(t+1)%r]-S[t]-1)%L)]
                        cap+=r-1;x=0
                        for y in arc:
                            o=sorted((j-t-1)%r for j in A[y])
                            if o:tot+=o[-1]-o[0]
                        while x<len(arc):
                            if A[arc[x]]:x+=1;continue
                            x0=x
                            while not A[arc[x]]:x+=1
                            lo=min((j-t-1)%r for j in A[arc[x0-1]]);hi=max((j-t-1)%r for j in A[arc[x]]);J=hi-lo
                            if J>0:cap+=J
                            if J>0 and x-x0==1:Z.append(arc[x0])
                    c[0]+=len(Z);c[3]+=tot>cap
                    for z,w in combinations(Z,2):c[1]+=1;c[2]+=N[C[z]]>>C[w]&1
    return c
with Pool() as p:r=p.map(work,range(200))
print('breaks %d, pairs of breaks %d, joined pairs %d, failures of the span count %d'%tuple(map(sum,zip(*r))))

# Brute-force test of Lemma 2.1(c) on random graphs whose longest cycle misses a vertex
import random,sys
from multiprocessing import Pool
def longest(n,N):
    best=[]
    def dfs(s,u,used,p):
        nonlocal best
        if len(p)>max(2,len(best)) and N[u]>>s&1: best=p[:]
        for w in range(s+1,n):
            if N[u]>>w&1 and not used>>w&1: p.append(w);dfs(s,w,used|1<<w,p);p.pop()
    for s in range(n):
        if n-s<=len(best):break
        dfs(s,s,1<<s,[s])
    return best
def work(seed):
    R=random.Random(seed);c=[0]*5;bad=[0]*5
    for _ in range(150):
        n=R.choice([8,9,10,11]);N=[0]*n;h=R.randint(n//2,n//2+1)  # dense between, sparse inside big part
        for i in range(n):
            for j in range(i):
                pr=.75 if (i<h)!=(j<h) else (.12 if i<h else .5)
                if R.random()<pr:N[i]|=1<<j;N[j]|=1<<i
        C=longest(n,N);L=len(C)
        if L<3 or L==n:continue
        adj=lambda a,b:N[a]>>b&1
        for x in set(range(n))-set(C):
            pos=[i for i in range(L) if adj(x,C[i])]
            if len(pos)<2:continue
            A=[{(a+1)%L for a in pos if adj(C[(a+1)%L],C[y])} for y in range(L)]
            for y in range(L):
                y1=(y+1)%L
                for q in A[y]:
                    for p in A[y1]:
                        if p!=q:
                            c[0]+=1
                            if (p-y1)%L>(q-y1)%L: bad[0]+=1   # need p before q from y+
    return c,bad
with Pool() as p:r=p.map(work,range(64))
print('comparisons',sum(a[0][0] for a in r),'failures',sum(a[1][0] for a in r))

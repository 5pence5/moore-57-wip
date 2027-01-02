import itertools as I
def w(name,V,adj):
    V=list(V);A=[[int(x!=y and adj(x,y)) for y in V] for x in V];n=len(V);k=sum(A[0]);ab={0:set(),1:set()}
    for i in range(n):
        for j in range(i): ab[A[i][j]].add(sum(a&b for a,b in zip(A[i],A[j])))
    assert all(len(s)<=1 for s in ab.values()),(name,ab)
    for nm,B in((name,A),(name+'c',[[int(i!=j and not A[i][j]) for j in range(n)] for i in range(n)])):
        open(nm+'.g','w').write(f'{n}\n'+'\n'.join(' '.join(map(str,r)) for r in B))
for q in(13,17): 
    sq={x*x%q for x in range(1,q)}; w(f'paley{q}',range(q),lambda x,y:(x-y)%q in sq)
for n in(3,4,5): w(f'lat{n}',I.product(range(n),repeat=2),lambda x,y:(x[0]==y[0])!=(x[1]==y[1]))
for n in(5,6,7): w(f'tri{n}',I.combinations(range(n),2),lambda x,y:len(set(x)&set(y))==1)
w('clebsch',range(16),lambda x,y:bin(x^y).count('1') in(1,4))
sh={(0,1),(0,3),(1,0),(3,0),(1,1),(3,3)};w('shrik',I.product(range(4),repeat=2),lambda x,y:((x[0]-y[0])%4,(x[1]-y[1])%4) in sh)
# Schlaefli: 27 lines
L=[('a',i) for i in range(6)]+[('b',i) for i in range(6)]+[('c',)+p for p in I.combinations(range(6),2)]
def meet(x,y):
    if x[0]>y[0]: x,y=y,x
    if x[0]==y[0]: return x[0]=='c' and not set(x[1:])&set(y[1:])
    if x[0]=='a' and y[0]=='b': return x[1]!=y[1]
    return x[1] in y[1:]
w('schl',L,meet)

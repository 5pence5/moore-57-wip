#!/usr/bin/env python3
"""Runs all degree 6 pieces of second_program.py. usage: second6.py workers seconds"""
import itertools as it,subprocess,sys,concurrent.futures as c
W,T=int(sys.argv[1]),sys.argv[2];cw=it.combinations_with_replacement;J=[]
# with a centre: branch 1 has the most inner edges. If it has one, its first two leaves are joined, and each misses one other branch
for a in range(3):
    for b in cw(range(a+1),5):
        if a<2: J.append((0,(a,)+b,0,3));continue
        rep=lambda S:[i for i in S if not any(j<i and b[j-2]==b[i-2] for j in S)]
        for i in rep(range(2,7)):
            for j in [i]+rep([x for x in range(2,7) if x!=i]): J.append((0,(a,)+b,0,3,i,j))
P=list(cw(range(3),2))
# no centre: root in three triangles, or in two if no vertex is in three
J+=[(3,sum(x,()),1,3) for x in cw(P,3)]+[(2,sum(x,())+y,1,2) for x in cw(P,2) for y in cw((1,2),2)]
def f(j):
    o=subprocess.run(['timeout',T,sys.executable,'second_program.py','6',*map(str,j)],capture_output=True,text=True)
    return o.stdout.strip() or f'{j} '+('TIMEOUT' if o.returncode==124 else 'ERROR '+o.stderr[-200:])
n=0
with c.ThreadPoolExecutor(W) as ex:
    for o in ex.map(f,J): n+='UNSAT' in o;print(o,flush=True)
print(n,'of',len(J),'impossible')

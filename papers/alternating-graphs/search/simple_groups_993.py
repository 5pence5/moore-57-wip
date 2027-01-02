# Degree 993, groups that are not solvable: the finite checks behind the proof.
from math import comb, prod, gcd
from sympy import factorint, n_order, divisors, perfect_power, isprime, primerange
n=993**2+1; BAD={2,5,13,37,41}
assert factorint(n)=={2:1,5:2,13:1,37:1,41:1}
assert n%3250 and n%3
# alternating groups A_t, t >= 41: no C(t,s) with 2 <= s <= 5 divides n; subgroups of index <= n fix an s-set, s <= 5
assert comb(41,6)>n
assert [(t,s) for t in range(41,1500) for s in range(2,6) if n%comb(t,s)==0]==[] and comb(1500,2)>n
# characteristics dividing n: multiplicative orders modulo 13, 37, 41
for p in sorted(BAD): print('char',p,{r:n_order(p,r) for r in (13,37,41) if r!=p})
# lower bounds for the index of a proper subgroup, from the published table of smallest degrees
bad=[]; tested=0
for p in sorted(BAD):
    a=1
    while p**a<=n:
        q=p**a; fam=[]
        fam.append(('L2',q if q>11 else 1,q*(q*q-1)))
        fam.append(('Sz',q*q,(q*q+1)*(q-1)*q)); fam.append(('G2',q**4,q*(q**6-1)*(q*q-1)))
        fam.append(('3D4',q**9,q*(q**8+q**4+1)*(q**6-1)*(q*q-1)))
        fam.append(('2F4',q**10,q*(q**6+1)*(q**4-1)*(q**3+1)*(q-1)))
        fam.append(('F4',q**15,q*prod(q**i-1 for i in (2,6,8,12)))); fam.append(('E6',q**16,q*prod(q**i-1 for i in (2,5,6,8,9,12))))
        assert q**21>n  # the other exceptional types
        for d in range(3,40):
            fam.append((f'L{d}',q**(d-1)//2,q*prod(q**i-1 for i in range(2,d+1))))
            fam.append((f'U{d}',q**max(2*d-4,1)//3 if d>3 else q*q,q*prod(q**i-(-1)**i for i in range(2,d+1))))
        for m in range(2,20):
            o=q*prod(q**(2*i)-1 for i in range(1,m)); low=q**(2*m-1)//4
            fam.append((f'Sp{2*m}/O{2*m+1}',low,o*(q**(2*m)-1)))
            if m>=4: fam.append((f'O+-{2*m}',q**(2*m-2)//4,o*(q**(2*m)-1)))
        for name,low,o in fam:
            if low<=n:
                tested+=1
                if all(o%r==0 for r in (13,37,41)): bad.append((name,q,low))
        a+=1
print(tested,'groups in characteristics 2, 5, 13, 37, 41 tested; left:',bad)
assert bad==[]
# other characteristics: maximal parabolic subgroups with index dividing n
def powers(limit):
    for p in primerange(3,limit+1):
        if p in BAD: continue
        q=p
        while q<=limit: yield p,q; q*=p
gauss=lambda q,d,k: prod(q**(d-i)-1 for i in range(k))//prod(q**(i+1)-1 for i in range(k))
hits=[]; seen=0
def test(name,q,ind,order):
    global seen; seen+=1
    if n%ind==0: hits.append((name,q,ind,[r for r in (13,37,41) if order%r==0]))
for p,q in powers(n-1):              # L_2
    test('L2',q,q+1,q*(q*q-1))
for p,q in powers(1000):             # index at least q^2
    for d in range(3,16):
        if q**(d-1)>n: break
        o=prod(q**i-1 for i in range(2,d+1)); u=prod(q**i-(-1)**i for i in range(2,d+1))
        for k in range(1,d//2+1): test(f'L{d} k={k}',q,gauss(q,d,k),o)
        for k in range(1,d//2+1):
            test(f'U{d} k={k}',q,prod(q**i-(-1)**i for i in range(d+1-2*k,d+1))//prod(q**(2*j)-1 for j in range(1,k+1)),u)
    for m in range(2,9):
        if q**(2*m-2)>n: break
        o=prod(q**(2*i)-1 for i in range(1,m+1))
        for k in range(1,m+1):
            test(f'Sp{2*m}/O{2*m+1} k={k}',q,prod(q**(2*i)-1 for i in range(m-k+1,m+1))//prod(q**i-1 for i in range(1,k+1)),o)
        if m>=4:
            o=prod(q**(2*i)-1 for i in range(1,m))
            for k in range(1,m+1):
                v=prod((q**(m-i)-1)*(q**(m-i-1)+1) for i in range(k))//prod(q**(i+1)-1 for i in range(k))
                test(f'O+{2*m} k={k}',q,v//2 if k==m else v,o*(q**m-1))
                if k<m: test(f'O-{2*m} k={k}',q,prod((q**(m-i)+1)*(q**(m-i-1)-1) for i in range(k))//prod(q**(i+1)-1 for i in range(k)),o*(q**m+1))
    if q**5<=n: test('G2',q,(q**6-1)//(q-1),q**6*(q**6-1)*(q*q-1))
    if q**9<=n:
        test('3D4 a',q,(q**8+q**4+1)*(q+1),1); test('3D4 b',q,(q**8+q**4+1)*(q**3+1),1)
    if p==3 and q>3 and q**3+1<=n: test('Ree',q,q**3+1,1)
print(seen,'parabolic subgroups tested')
for h in hits: print(*h)
assert [h[:3] for h in hits if h[3]==[13,37,41]]==[('L2',73**2,5330)]
# L_2(2^13) is the only group with an outer automorphism of order 13, 37 or 41 of small enough index
assert n%(2**13+1) and 2**26>n and 3**13>n
print('all checks passed')

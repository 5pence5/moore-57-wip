"""Compare the count formulas at k = 7 with direct counts in the Hoffman-Singleton graph. Usage: hs_check.py c12_7.pkl (from counts.py 12 7)"""
import sys, pickle, random
k, free, out = pickle.load(open(sys.argv[1], 'rb')); assert k == 7
ix = lambda t, i, j: 25*t+5*i+j; A = [0]*50
def ad(a, b): A[a] |= 1 << b; A[b] |= 1 << a
for i in range(5):
    for j in range(5):
        ad(ix(0,i,j), ix(0,i,(j+1)%5)); ad(ix(1,i,j), ix(1,i,(j+2)%5))
        for m in range(5): ad(ix(0,i,j), ix(1,m,(i*m+j)%5))
def count(F):
    o = [0]
    while len(o) < len(F): o.append(max((v for v in range(len(F)) if v not in o), key=lambda v: sum(F[v] >> u & 1 for u in o)))
    def rec(i, m, c):
        if i == len(F): return 1
        for j in range(i): c &= A[m[j]] if F[o[i]] >> o[j] & 1 else ~A[m[j]] & ~(1 << m[j])
        t = 0
        while c: b = c & -c; c ^= b; t += rec(i+1, m+[b.bit_length()-1], (1 << 50)-1)
        return t
    return 50*rec(1, [0], (1 << 50)-1)
f = [1]+[count(x) for x in free]; print('Petersen, F1, F2 labelled counts:', f[1:])
random.seed(1); S = [(a, z) for a, z in out if len(a) >= 10 and sum(bin(x).count('1') for x in a)//2 >= len(a)+1]
S = [s for s in S if len(s[0]) == 12 and sum(bin(x).count('1') for x in s[0]) == 34]+random.sample(S, 60)
bad = sum(count(a) != sum(c*f[i] for i, c in z.items()) for a, z in S); print(len(S), 'graphs compared,', bad, 'differ')

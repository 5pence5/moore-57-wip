"""Tests the facts behind check_forty_eight.py on the 50-vertex graph with 3 kept branches, which has a real second completion.
Exact integers.  Also tests the two quadratic inequalities with b a genuine set, and for random weights."""
import itertools, random
from fractions import Fraction as Fr
from check_branches import N, P, kept, erased, symmetries
K, t, m = 7, 3, 4; n = K - 1; v = m * n
L = sorted(set(kept(3)) - {0} - set(P)); br = erased(3)
true = [[frozenset(N[x] & set(L)) for x in c] for c in br]
T = frozenset(sum(true, [])); comps = {}
for g in symmetries(kept(3)): comps[frozenset(frozenset(g[p] for p in c) for c in T)] = g
other = [g for s, g in comps.items() if s != T][0]
second = [[frozenset(other[p] for p in c) for c in b] for b in true]
R = random.Random(5); cnt = 0
for b in sum(second, []):
    size = {x: len(x & b) for x in sum(true, [])}; h = {p: sum(size[x] for x in size if p in x) for p in L if p not in b}
    assert sum(size.values()) == m * t and sum(a * a for a in size.values()) == t * (t + m - 1) and max(h.values()) <= m - 1
    assert sum((m - 1 - a) * (m - 2 - a) for a in h.values()) <= (m - 1) * (m - 2) * ((m - 1) ** 2 - m)
    for p in b: assert sum(size[x] - 1 for x in size if p in x) == t - 1
    o2 = t * (t + m - 1); al = Fr(t, n); N2 = o2 - m * t * al
    for _ in range(200):
        f = [R.randint(-9, 9) for _ in range(t + 1)]
        z = {x: f[a] for x, a in size.items()}; s = [sum(z[x] for x in c) for c in true]; tot = sum(s); sq = sum(a * a for a in z.values())
        F = {p: sum(z[x] for x in z if p in x) for p in L}
        TH = Fr((2 * m - 3) ** 2, 4)
        assert sum(a * a for a in F.values()) <= TH * sq + Fr(t * m, v) * tot ** 2 - TH / n * sum(a * a for a in s)
        q = sum((a - al) * f[a] for a in size.values()); w = sum(a * f[a] for a in size.values())
        assert sum(F[p] ** 2 for p in b) <= Fr(w * w, t) + (m - 1) * (sq - Fr(sum(a * a for a in s), n) - q * q / N2); cnt += 1
    for a in range(1, t + 1):
        for c in range(a, t + 1):
            pairs = [(x, y) for i, A in enumerate(true) for j, B in enumerate(true) if i != j for x in A for y in B if size[x] == a and size[y] == c]
            meet = sum(len(x & y) for x, y in pairs); assert meet <= len(pairs)
print('facts hold for all', v, 'false sets;', cnt, 'random weights')

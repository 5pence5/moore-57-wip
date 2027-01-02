"""Checks the 729-vertex graph, the 56 Hamilton cycles for paper 20 (Section 3). Under a second."""
import gzip, itertools, os
here = os.path.dirname(os.path.abspath(__file__))
cap = [tuple(map(int, l.split())) for l in open(os.path.join(here, 'cap.txt'))]
V = list(itertools.product(range(3), repeat=6))          # V[i] has first coordinate most significant
num = lambda p: sum(x * 3**i for i, x in enumerate(p))    # cycles.txt: first coordinate least significant
S = [p for q in cap for p in (q, tuple(2*x % 3 for x in q))]
N = {num(p): {num(tuple((a+b) % 3 for a, b in zip(p, s))) for s in S} for p in V}
# strongly regular (the graph is a Cayley graph, so one vertex is enough)
assert len(N[0]) == 112
assert all(len(N[0] & N[x]) == (1 if x in N[0] else 20) for x in range(1, 729))
# 56 cycles, each through all vertices, using every edge exactly once
used = set()
C = [list(map(int, l.split())) for l in gzip.open(os.path.join(here, 'cycles.txt.gz'), 'rt')]
assert len(C) == 56
for c in C:
    assert sorted(c) == list(range(729))
    for a, b in zip(c, c[1:] + c[:1]):
        assert b in N[a] and frozenset((a, b)) not in used
        used.add(frozenset((a, b)))
assert len(used) == 729*112//2
# Theorem 1.1
fits = lambda n, d: 43*(n-1) <= 3*d*d
print('least degree that suffices:', min(d for d in range(1, 113) if fits(729, d)))
print('all checks passed')

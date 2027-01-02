"""Checks for paper 71: the example of degree 4, and the numbers in the text. Standard library only."""
from itertools import combinations
from math import isqrt

# Degree 4: root 0, its neighbours 1..4, and leaves (b, i) with b = 1..4, i = 0..2.
leaf = lambda b, i: 5 + 3 * (b - 1) + i
adj = [set() for _ in range(17)]
def join(x, y):
    adj[x].add(y); adj[y].add(x)
for b in range(1, 5):
    join(0, b)
    for i in range(3):
        join(b, leaf(b, i))
for i in range(3):
    join(leaf(1, i), leaf(2, i))
    join(leaf(1, i), leaf(3, i)); join(leaf(1, i), leaf(4, i))
    join(leaf(2, i), leaf(3, (i + 1) % 3)); join(leaf(2, i), leaf(4, (i + 2) % 3))
faulty = {leaf(b, i) for b in (3, 4) for i in range(3)}
kept = [v for v in range(17) if v not in faulty]
assert len(faulty) == 6 and all(len(adj[v]) == 4 for v in kept)
assert all(len(adj[x] & adj[y]) + (y in adj[x]) == 1 for x, y in combinations(kept, 2))
print("degree 4: right outside 6 vertices")

def works(k, E):
    return all((k + 1 + j) * j < (k - j) * E * (E + 1) and
               all(y <= k and (k + 1 + j) * j < y * (k + 1 - y) * (k - y) for y in range(1, 4 * E + 3))
               for j in range((k - 4) // 3 + 1))
assert all(any(works(k, E) for E in range(1, 9)) for k in range(17, 80)) and works(57, 6)
assert all(works(k, isqrt(2 * k // 3) + 1) for k in range(80, 400))
print("the number E exists for 17 <= k < 400, and E = 6 works for k = 57")

assert min(4 * 57 * s - 3 * s * s for s in range(5, 72)) > 4 * 266
assert (4 * 57 - 1) // 3 == 75
assert max(q for q in range(58, 120) if (q - 58) * q < 57 * 56) == 92
print("numbers at degree 57: 75, 267 and 92")

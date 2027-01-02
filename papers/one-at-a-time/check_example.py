"""Checks for paper 67: the example with 25 erased vertices, and the numbers in the text.

1. The graph of degree 7 after erasing three branches and one leaf of each other branch (Figure 1).
   The kept graph alone gives back the four leaves, and then the sharing pairs split into the
   18 remaining neighbourhoods in exactly one way.
2. An order in which 21 vertices of the graph of degree 7 come back one at a time.
3. The 262 steps, the average for a random order, and the bounds 750, 800 and 25.
"""
from fractions import Fraction
from itertools import combinations


def hoffman_singleton():
    a = [set() for _ in range(50)]

    def join(u, v):
        a[u].add(v)
        a[v].add(u)

    for h in range(5):
        for j in range(5):
            join(5 * h + j, 5 * h + (j + 1) % 5)
            join(25 + 5 * h + j, 25 + 5 * h + (j + 2) % 5)
            for i in range(5):
                join(5 * h + j, 25 + 5 * i + (h * i + j) % 5)
    return a


def sharing(adj):
    """Pairs of present vertices that are not joined and have no present common neighbour."""
    return {frozenset(p) for p in combinations(adj, 2) if p[1] not in adj[p[0]] and not adj[p[0]] & adj[p[1]]}


a = hoffman_singleton()
assert all(len(s) == 7 for s in a)
assert all(len(a[u] & a[v]) == (v not in a[u]) for u, v in combinations(range(50), 2))

# 1. the example
root = 0
parents = sorted(a[root])
erased_parents, kept_parents = parents[:3], parents[3:]
y = min(a[erased_parents[0]] - {root})
leaves = [next(iter(a[p] & a[y])) for p in kept_parents]
erased = set(erased_parents) | {v for e in erased_parents for v in a[e] - {root}} | set(leaves)
assert len(erased) == 25
now = {v: a[v] - erased for v in range(50) if v not in erased}
pairs = sharing(now)
print("kept edges", sum(map(len, now.values())) // 2, "sharing pairs", len(pairs))
for p, x in zip(kept_parents, leaves):
    assert 7 - len(now[p]) == 1
    nbrs = {w for w in now if frozenset((p, w)) in sharing(now)} | {p}
    assert nbrs == a[x] & set(now)
    for w in nbrs:
        now[w].add(x)
    now[x] = set(nbrs)
print("four leaves are back:", len(now), "vertices")
pairs = {p for p in sharing(now) if root not in p}
pool = sorted(set().union(*pairs))
parent = {v: next(iter(now[v] & set(kept_parents))) for v in pool}
blocks = [
    frozenset(c)
    for c in combinations(pool, 4)
    if len({parent[v] for v in c}) == 4 and all(frozenset(p) in pairs for p in combinations(c, 2))
]
truth = {frozenset(a[v] & set(now)) for v in erased - set(leaves) - set(erased_parents)}
covers = []


def split(left, chosen):
    if not left:
        covers.append(frozenset(chosen))
        return
    p = min(left, key=sorted)
    for b in blocks:
        if p <= b:
            inside = {frozenset(q) for q in combinations(b, 2)}
            if inside <= left:
                split(left - inside, [*chosen, b])


split(pairs, [])
assert set(covers) == {frozenset(truth)} and len(truth) == 18
print("the sharing pairs split into 18 neighbourhoods in exactly one way")

# 2. twenty-one vertices, one at a time
back = [35, 27, 26, 44, 49, 21, 23, 3, 0, 15, 32, 38, 46, 1, 6, 22, 31, 30, 17, 47, 8]
by = [37, 12, 29, 42, 11, 39, 24, 43, 4, 25, 10, 3, 19, 46, 26, 44, 22, 13, 38, 2, 41]
missing = set(back)
for x, u in zip(back, by):
    assert u not in missing and a[u] & missing == {x}
    missing.remove(x)
assert not missing and len(set(back)) == 21
print("degree 7: 21 vertices come back one at a time")

# 3. numbers at degree 57
inner, steps = 3250, 0
while inner > 0:
    inner -= 1 + (inner - 1) // 57
    steps += 1
product = Fraction(1)
for j in range(1, 58):
    product *= Fraction(57 * j, 57 * j + 1)
average = 3250 * (1 - product)
print("degree 57:", steps, "steps; random order", round(float(average), 1))
assert steps == 262 and Fraction(2527, 10) < average < Fraction(2529, 10)


def most(r):
    """Largest m allowed by the two halves, for eigenvalues r and -r-1."""
    k = r * r + r + 1
    n = k * k + 1
    top = Fraction(k + r + 1, 2 * r + 1)  # coefficient in the eigenspace of r
    low = Fraction(k - r, 2 * r + 1)  # coefficient in the eigenspace of -r-1
    c = 1 / (top + low)
    half = n * c / (1 + c)
    return 2 * half


assert most(7) == 750 and most(2) == 25
assert all(most(r) == (2 * r + 1) * (r * r + 1) for r in range(1, 30))
print("at most", most(7), "at degree 57, and", most(2), "at degree 7 by the same bound")
assert 9 * 57 + 48 * 3 == 657 and 3250 - 657 == 2593
print("all checks passed")

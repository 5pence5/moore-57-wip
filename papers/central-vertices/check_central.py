"""Checks for paper 58. Standard library only, a few seconds.

1. Every edge swap with no edge between the two edges leaves 22 vertices of the Hoffman-Singleton
   graph that are not central (300 random swaps).
2. Among the cubic graphs on 10 vertices, met by random swaps, the least nonzero number is 6.
3. A search by random swaps finds a graph of degree 4 on 17 vertices with 9 such vertices.
4. The finite check in the proof of Theorem 1.5, for degrees 21, 31, 43 and 57.
"""
import math
import random


def hoffman_singleton():
    A = [set() for _ in range(50)]
    def e(a, b): A[a].add(b); A[b].add(a)
    for h in range(5):
        for i in range(5):
            e(5*h+i, 5*h+(i+1) % 5)
            e(25+5*h+i, 25+5*h+(i+2) % 5)
            for j in range(5):
                e(5*h+i, 25+5*j+(h*j+i) % 5)
    return A


def not_central(A):
    n = len(A)
    return sum(len(set().union({v}, A[v], *(A[u] for u in A[v]))) < n for v in range(n))


def swap(A, a, b, c, d):
    A[a].remove(b); A[b].remove(a); A[c].remove(d); A[d].remove(c)
    A[a].add(c); A[c].add(a); A[b].add(d); A[d].add(b)


def random_swap(A):
    while True:
        a, c = random.randrange(len(A)), random.randrange(len(A))
        b, d = random.choice(sorted(A[a])), random.choice(sorted(A[c]))
        if len({a, b, c, d}) == 4 and c not in A[a] and d not in A[b]:
            return a, b, c, d


random.seed(1)
A = hoffman_singleton()
assert all(len(x) == 7 for x in A) and not_central(A) == 0
done = 0
while done < 300:
    a, b, c, d = random_swap(A)
    if d in A[a] or c in A[b]:
        continue
    swap(A, a, b, c, d)
    assert not_central(A) == 22
    swap(A, a, c, b, d)
    done += 1
print("degree 7: 300 swaps, 22 vertices not central each time")

A = [{(i+1) % 10, (i-1) % 10, (i+5) % 10} for i in range(10)]
values = set()
for _ in range(20000):
    swap(A, *random_swap(A))
    values.add(not_central(A))
assert min(values - {0}) == 6
print("degree 3: numbers met", sorted(values))

best = 17
for _ in range(20):
    A = [{(i+s) % 17 for s in (1, -1, 2, -2)} for i in range(17)]
    for _ in range(200):
        swap(A, *random_swap(A))
    cur, T = not_central(A), 1.2
    for _ in range(8000):
        a, b, c, d = random_swap(A)
        swap(A, a, b, c, d)
        x = not_central(A)
        if x <= cur or random.random() < math.exp((cur-x)/T):
            cur = x
        else:
            swap(A, a, c, b, d)
        T = max(.2, T*.9993)
        best = min(best, cur)
        if best == 9:
            break
    if best == 9:
        break
assert best == 9
print("degree 4: a graph with 9 vertices not central")

def F(m):
    return (m-2)**2 if m >= 2 else 0


def possible(k, b0, D):
    """Is there a case that the inequality at the end of the proof of Theorem 1.5 allows?"""
    s0 = b0*b0 - (4*k+3)*b0 + 6*(k*k+1)
    assert 4*F(D) > s0
    for q in range(4):
        for m1 in range(D):
            for m2 in range(D):
                base = q*F(D) + (k-m2-q)*F(m1) + (k-m1-q)*F(m2)
                if base > s0:
                    continue
                for e in range(min(m1, m2)+1):
                    N = max(4*k-m1-m2-2*e-b0-q, 0)
                    r = max(e, min(D, 4*k-m1-m2-e-b0))
                    if s0 >= base + N*F(r) + max(k-e-q-N, 0)*F(e):
                        return True
    return False


for k, b0, D in (21, 55, 18), (31, 89, 28), (43, 131, 40), (57, 180, 54):
    assert not possible(k, b0, D) and possible(k, b0+1, D)
    print("degree", k, ": finite check gives at least", b0+1)
print("all checks passed")

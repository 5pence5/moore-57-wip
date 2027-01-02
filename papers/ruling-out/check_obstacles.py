"""Checks for "Why it is hard to rule out the missing Moore graph". Standard library only."""
import itertools
import operator
import random
from fractions import Fraction as Q
from math import comb


def mul(X, Y):
    cols = list(zip(*Y))
    return [[sum(a * b for a, b in zip(r, c)) for c in cols] for r in X]


def petersen():
    V = list(itertools.combinations(range(5), 2))
    return [[int(not set(a) & set(b)) for b in V] for a in V]


def hoffman_singleton():
    A = [[0] * 50 for _ in range(50)]

    def join(u, v):
        A[u][v] = A[v][u] = 1

    for h in range(5):
        for j in range(5):
            join(5 * h + j, 5 * h + (j + 1) % 5)
            join(25 + 5 * h + j, 25 + 5 * h + (j + 2) % 5)
            for i in range(5):
                join(5 * h + j, 25 + 5 * i + (h * i + j) % 5)
    return A


def is_moore(A):
    k, n = sum(A[0]), len(A)
    S = mul(A, A)
    return n == k * k + 1 and all(
        S[i][j] + A[i][j] == (k - 1) * (i == j) + 1 for i in range(n) for j in range(n))


# --- Theorem 2.1: the two explicit matrices ----------------------------------------------

def check_matrices():
    """N1 / 325 and N2 / 56: symmetric, zero diagonal, row sums 57, and M^2 + M = 56 I + J,
    the last by applying both sides to random integer vectors. Trace 0 then gives the multiplicities."""
    U = lambda d, a, b: d * (a == b) - 1
    c5 = [(a, b, c) for a in range(5) for b in range(5) for c in range(5)]
    P = [[U(5, a, x) * U(5, b, y) * U(5, c, z) + U(5, a, x) + U(5, b, y) for x, y, z in c5] for a, b, c in c5]
    def n1():
        for s in range(2):
            for p in range(125):
                for t in range(13):
                    row = []
                    for s2 in range(2):
                        q = 3 * (s == s2) + 5
                        for w in P[p]:
                            e = [q - 3 * w * (s == s2)] * 13
                            e[t] += 39 * w * (s == s2)
                            row += e
                    row[(s * 125 + p) * 13 + t] -= 2600
                    yield row
    def n2():
        yield [0] + [56] * 57 + [0] * 3192
        for f in range(57):
            yield [56] + [0] * 57 + [56 * (i // 56 == f) for i in range(3192)]
        for f in range(57):
            for a in range(56):
                row = [0] + [56 * (g == f) for g in range(57)]
                for g in range(57):
                    last = [5 * U(2, a // 7 % 2, b // 7 % 2) * (f % 19 == g % 19) for b in range(56)]
                    if f != g:
                        row += [1 + x for x in last]
                    else:
                        row += [8 + last[b] + 420 * U(2, a // 28, b // 28) * (a % 28 == b % 28)
                                + 15 * U(2, a // 14 % 2, b // 14 % 2) - 448 * (a == b) for b in range(56)]
                yield row
    rng = random.Random(1)
    for N, d in ((list(n1()), 325), (list(n2()), 56)):
        n = len(N)
        assert n == 3250 and all(N[i][i] == 0 and sum(N[i]) == 57 * d for i in range(n))
        assert all(list(c) == r for c, r in zip(zip(*N), N))
        for _ in range(3):
            x = [rng.randrange(-10 ** 6, 10 ** 6) for _ in range(n)]
            y = [sum(map(operator.mul, r, x)) for r in N]
            z = [sum(map(operator.mul, r, y)) for r in N]
            t = sum(x)
            assert all(z[i] + d * y[i] == d * d * (56 * x[i] + t) for i in range(n))
    assert 57 + 7 * 1729 - 8 * 1520 == 0 and 1 + 1729 + 1520 == 3250
    print("Theorem 2.1: both matrices have zero diagonal and satisfy the matrix equation.")


# --- Theorem 3.1: coherent closures and Krein parameters ---------------------------------

def closure(A, fixed):
    """Coarsest coherent configuration refining adjacency and the fixed vertices."""
    n = len(A)
    col = [[(i == j, A[i][j], fixed.index(i) if i in fixed else -1,
             fixed.index(j) if j in fixed else -1) for j in range(n)] for i in range(n)]
    count = 0
    while True:
        names = {c: t for t, c in enumerate(sorted({c for r in col for c in r}))}
        col = [[names[c] for c in r] for r in col]
        if len(names) == count:
            return count
        count = len(names)
        columns = list(zip(*col))
        col = [[(col[i][j], tuple(sorted(x * count + y for x, y in zip(col[i], columns[j]))))
                for j in range(n)] for i in range(n)]


def check_products(A, s):
    """The displayed products in the proof, with root 0 and edge (0, s)."""
    n, k = len(A), sum(A[0])

    def table(pts, rule):
        return [[int(rule(x, y)) for y in pts] for x in pts]

    def combine(*terms):
        size = range(len(terms[0][1]))
        return [[sum(c * T[i][j] for c, T in terms) for j in size] for i in size]

    # One vertex fixed.
    far = [v for v in range(1, n) if not A[0][v]]
    up = {v: next(a for a in range(n) if A[0][a] and A[a][v]) for v in far}
    I, J = table(far, lambda x, y: x == y), table(far, lambda x, y: True)
    F, B = table(far, lambda x, y: up[x] == up[y]), table(far, lambda x, y: A[x][y])
    other = combine((1, J), (-1, F), (-1, B))
    assert mul(F, F) == combine((k - 1, F))
    assert mul(F, B) == mul(B, F) == combine((1, J), (-1, F))
    assert mul(B, B) == combine((k - 1, I), (1, other))

    # An edge fixed: cells (row, column).
    cells = [v for v in far if not A[s][v] and v != s]
    col = {v: next(b for b in range(n) if A[s][b] and A[b][v]) for v in cells}
    assert len({(up[v], col[v]) for v in cells}) == len(cells) == (k - 1) ** 2
    I, J = table(cells, lambda x, y: x == y), table(cells, lambda x, y: True)
    B = table(cells, lambda x, y: A[x][y])
    R = table(cells, lambda x, y: x != y and up[x] == up[y])
    S = table(cells, lambda x, y: x != y and col[x] == col[y])
    other = combine((1, J), (-1, I), (-1, B), (-1, R), (-1, S))
    for U, V in ((R, S), (S, R)):
        assert mul(U, U) == combine((k - 2, I), (k - 3, U))
        assert mul(U, V) == combine((1, B), (1, other))
        assert mul(U, B) == combine((1, V), (1, other))
    assert mul(B, B) == combine((k - 2, I), (1, other))
    print("Theorem 3.1: the displayed products hold on the Hoffman-Singleton graph.")


def check_tables(HS):
    s = next(j for j in range(50) if HS[0][j])
    ranks = [closure(HS, f) for f in ([], [0], [0, s])]
    assert ranks == [3, 15, 35]
    print("Theorem 3.1: numbers of relations on the Hoffman-Singleton graph:", ranks)
    check_products(HS, s)
    n, mult = 3250, (1, 1729, 1520)
    eig = ((1, 57, 3192), (1, 7, -8), (1, -8, 7))
    val = eig[0]
    krein = {(a, b, c): Q(mult[a] * mult[b], n) * sum(
        Q(eig[a][r] * eig[b][r] * eig[c][r], val[r] ** 2) for r in range(3))
        for a in range(3) for b in range(3) for c in range(3)}
    # Parameters with an index 0 are 0 or a multiplicity for every graph.
    assert all(q > 0 for t, q in krein.items() if 0 not in t)
    assert all(q >= 0 for q in krein.values())
    print("Krein parameters at degree 57 with nonzero indices: smallest is",
          min(q for t, q in krein.items() if 0 not in t))


# --- Section 5: the counting rules -------------------------------------------------------
# A pattern is (labelled vertices, all vertices, edges); labelled vertices are never removed.

def canonical(lab, V, E):
    """Small canonical form: refine colours, then minimise over remaining orders."""
    V = sorted(V)
    nb = {v: set() for v in V}
    for a, b in E:
        nb[a].add(b)
        nb[b].add(a)
    col = {v: (0, lab.get(v, ())) for v in V}
    for _ in V:
        new = {v: (col[v], tuple(sorted(col[w] for w in nb[v]))) for v in V}
        names = {c: i for i, c in enumerate(sorted(set(new.values()), key=repr))}
        col = {v: (names[new[v]], lab.get(v, ())) for v in V}
    groups = {}
    for v in V:
        groups.setdefault(repr(col[v]), []).append(v)
    best = None
    for perm in itertools.product(*(itertools.permutations(groups[g]) for g in sorted(groups))):
        order = {v: i for i, v in enumerate(itertools.chain(*perm))}
        key = (tuple(sorted((order[v], l) for v, l in lab.items())), len(V),
               tuple(sorted(tuple(sorted((order[a], order[b]))) for a, b in E)))
        if best is None or key < best:
            best = key
    return best


def merge(lab, V, E, a, b):
    """Merge b into a. Returns None if a loop appears."""
    if a == b:
        return lab, V, E
    E2 = {frozenset(a if x == b else x for x in e) for e in map(tuple, E)}
    if any(len(e) == 1 for e in E2):
        return None
    lab = dict(lab)
    if b in lab:
        lab[a] = tuple(sorted(lab.get(a, ()) + lab.pop(b)))
    return lab, V - {b}, frozenset(E2)


def moves(lab, V, E):
    nb = {v: set() for v in V}
    for a, b in E:
        nb[a].add(b)
        nb[b].add(a)
    out = []
    for a, b in map(tuple, E):
        if nb[a] & nb[b]:
            out.append(("zero",))
            break
    for a, c in itertools.combinations(sorted(V), 2):
        for b, d in itertools.combinations(sorted(nb[a] & nb[c]), 2):
            out.append(("cycle", a, b, c, d))
    for v in V:
        if v not in lab and len(nb[v]) <= 2:
            out.append(("vertex", v, tuple(sorted(nb[v]))))
    return out


def reduce_pattern(F, k, rng):
    """Apply the rules in a random order. Returns {irreducible pattern: coefficient}."""
    todo, done = [(Q(1), F)], {}
    while todo:
        c, (lab, V, E) = todo.pop(rng.randrange(len(todo)))
        options = moves(lab, V, E)
        if not options:
            key = canonical(lab, V, E)
            done[key] = done.get(key, 0) + c
            continue
        m = rng.choice(options)
        if m[0] == "zero":
            continue
        if m[0] == "cycle":
            _, a, b, d, e = m        # cycle a, b, d, e with opposite pairs (a,d) and (b,e)
            first = merge(lab, V, E, a, d)
            terms = [(1, first), (1, merge(lab, V, E, b, e)),
                     (-1, first and merge(*first, b, e))]
        else:
            _, v, near = m
            V2, E2 = V - {v}, frozenset(x for x in E if v not in x)
            if len(near) == 0:
                terms = [(k * k + 1, (lab, V2, E2))]
            elif len(near) == 1:
                terms = [(k, (lab, V2, E2))]
            else:
                terms = [(k - 1, merge(lab, V2, E2, *near)), (1, (lab, V2, E2)),
                         (-1, (lab, V2, E2 | {frozenset(near)}))]
        todo += [(c * x, T) for x, T in terms if T is not None]
    return {p: c for p, c in done.items() if c}


def homs(F, A, image):
    """Number of maps to the graph A that extend the given images of the labels."""
    lab, V, E = F
    place = {}
    for v, labels in lab.items():
        if len({image[l] for l in labels}) > 1:
            return 0
        place[v] = image[labels[0]]
    free = sorted(V - set(place))

    def extend(i):
        if i == len(free):
            return all(A[place[a]][place[b]] for a, b in map(tuple, E))
        total = 0
        for x in range(len(A)):
            place[free[i]] = x
            if all(A[x][place[w]] for e in E if free[i] in e for w in e - {free[i]}
                   if w in place):
                total += extend(i + 1)
        del place[free[i]]
        return total

    return extend(0)


def check_rules(P):
    rng = random.Random(57)
    tried = nontrivial = 0
    for _ in range(1000):
        size, labels = rng.randint(4, 8), rng.randint(0, 3)
        pairs = list(itertools.combinations(range(size), 2))
        E = frozenset(map(frozenset, rng.sample(pairs, rng.randint(size - 1, size + 2))))
        F = ({i: (i,) for i in range(labels)}, frozenset(range(size)), E)
        for k in (4, 57, Q(5, 2)):
            results = [reduce_pattern(F, k, rng) for _ in range(4)]
            assert all(r == results[0] for r in results)
        tried += 1
        nontrivial += bool(results[0])
        if size <= 6:
            image = [rng.randrange(10) for _ in range(labels)]
            total = 0
            for (lab, n, edges), c in reduce_pattern(F, 3, rng).items():
                back = {}
                for v, l in lab:
                    back[v] = l
                total += c * homs((back, frozenset(range(n)), frozenset(map(frozenset, edges))),
                                  P, image)
            assert total == homs(F, P, image)
    print(f"Theorem 5.1: {tried} random patterns ({nontrivial} with nonzero result) reduce to one"
          " result in four random orders; values agree on the Petersen graph.")


# --- Theorem 7.1: signs ------------------------------------------------------------------

def check_signs(A):
    n, rng = len(A), random.Random(1)
    N = [[j for j in range(n) if A[i][j]] for i in range(n)]
    edges = [(u, v) for u in range(n) for v in N[u] if u < v]
    for _ in range(3):
        x = [rng.randrange(2) for _ in range(n)]
        x[0] ^= 1 - sum(x) % 2
        C = [[A[u][v] * (1 + x[u] + x[v]) % 2 for v in range(n)] for u in range(n)]
        assert sum(C[u][v] for u, v in edges) % 2 == 0
        T = [[0] * n for _ in range(n)]
        for u, v in edges:
            T[u][v] = C[u][v]
        parent, order = {0: None}, [0]
        for u in order:
            for v in N[u]:
                if v not in parent:
                    parent[v] = u
                    order.append(v)
        for u in reversed(order[1:]):
            if sum(T[u]) % 2:
                T[u][parent[u]] ^= 1
                T[parent[u]][u] ^= 1
        assert not any(sum(r) % 2 for r in T)
        AT = mul(A, T)
        X = [[(AT[p][q] + AT[q][p]) % 2 for q in range(n)] for p in range(n)]
        AX = mul(A, X)
        for p in range(n):
            for q in range(n):
                left = (AX[p][q] + AX[q][p] + X[p][q]) % 2
                assert left == (A[p][q] + x[p] + x[q]) % 2
                if p == q or A[p][q]:
                    assert X[p][q] == 0
                else:
                    w = next(w for w in N[p] if A[w][q])
                    assert left == (C[w][p] + C[w][q]) % 2
        for v in range(n):  # (S2): pentagons a, u, v, w, b
            for u in N[v]:
                for w in N[v]:
                    if u < w:
                        for a in N[u]:
                            for b in N[w]:
                                if v not in (a, b) and A[a][b]:
                                    five = ((v, u), (v, w), (u, a), (w, b), (a, b))
                                    assert sum(AX[i][j] + AX[j][i] for i, j in five) % 2 == 1
    print(f"Theorem 7.1: the constructed signs satisfy equation (3), (S1), (S2) on {n} vertices.")


def check_arithmetic():
    for t in range(1, 27):
        s = 57 - t
        assert 1463 - 55 * t > 0 and (1672 - 55 * t) + (1463 - 55 * t) == 55 * s - 55 * t
    assert 1463 - 55 * 27 < 0 and 1672 + 1463 == 55 * 57 and 7 * 1672 == 8 * 1463
    claws = 3250 * comb(57, 3)
    assert claws == 95095000 and 28 * claws // 10 == 266266000
    gap = Q(10 * (266266000 - 266178412), claws)
    assert gap < Q(922, 100000)
    assert [t for t in range(3, 20) if Q(2, comb(t, 3)) > gap][-1] == 11
    assert 3250 * 3192 // 2 == 5187000
    print("Theorem 6.3 and Proposition 8.1: arithmetic agrees.")


if __name__ == "__main__":
    P, HS = petersen(), hoffman_singleton()
    assert is_moore(P) and is_moore(HS)
    check_matrices()
    check_tables(HS)
    check_rules(P)
    check_signs(P)
    check_signs(HS)
    check_arithmetic()
    print("All checks passed.")

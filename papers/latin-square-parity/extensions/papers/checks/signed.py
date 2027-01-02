"""Direct checks on complete labelled OAs, independent of the weighted design code.
Python 3.10+, standard library. Signs are computed by counting permutation cycles.
"""

from itertools import combinations, product
from math import comb

if not __debug__:
    raise RuntimeError("Please enable assertions.")


def sign(p):
    n = len(p)
    assert sorted(p) == list(range(n))
    seen = set()
    cycles = 0
    for i in range(n):
        if i not in seen:
            cycles += 1
            while i not in seen:
                seen.add(i)
                i = p[i]
    return (n - cycles) % 2


def field(k, q):
    return [
        tuple((x + i * y) % q for i in range(k)) for x, y in product(range(q), repeat=2)
    ]


def types(k):
    return [(i, j) for i in range(k) for j in range(k) if j not in (i, int(i == 0))]


def verify(W, k, n):
    assert len(W) == n * n
    edges = {}
    for i, j in combinations(range(k), 2):
        edges[i, j] = sign([w[i] * n + w[j] for w in W])
        edges[j, i] = edges[i, j] ^ (comb(n, 2) % 2)
    lines = {}
    for i, j in types(k):
        b = int(i == 0)
        by_label = [[-1] * n for _ in range(n)]
        for w in W:
            by_label[w[i]][w[b]] = w[j]
        v = [sign(row) for row in by_label]
        assert (sum(v) % 2) == (edges[i, b] ^ edges[i, j])
        lines[i, j] = v
    return lines


def pair_block(k, p, i, j):
    if k == 3:
        n = 4
        X = [(x, y, (x + y) % 4) for x, y in product(range(4), repeat=2)]
        old = verify(X, k, n)
        x = 0
        y, z = [a for a in range(n) if old[i, j][a] != old[i, j][0]]
    else:
        n = p * p
        H = field(k, p)
        X = []
        for coarse, fine in product(H, repeat=2):
            w = [p * a + b for a, b in zip(coarse, fine)]
            if coarse == (0,) * k and w[j] in (0, 1):
                w[j] ^= 1
            X.append(tuple(w))
        old = verify(X, k, n)
        x, y, z = 0, p, p + 1
    shift = {x: y, y: z, z: x}
    Y = [w[:i] + (shift.get(w[i], w[i]),) + w[i + 1 :] for w in X]
    new = verify(Y, k, n)
    assert {
        (u, v, a) for u, v in old for a in range(n) if old[u, v][a] != new[u, v][a]
    } == {(i, j, x), (i, j, y)}


def add(basis, v):
    while v and v.bit_length() in basis:
        v ^= basis[v.bit_length()]
    if v:
        basis[v.bit_length()] = v


def sums(k, q):
    span = {}
    for i, j in list(combinations(range(k), 2))[:-1]:
        if k == 3:
            X = field(3, 3)
            r = 3 - i - j
            Y = [w[:r] + ((1 - w[r]) % 3,) + w[r + 1 :] for w in X]
        else:
            sq = {x * x % q for x in range(1, q)}
            same = [x for x in range(2, q) if (x * (x - 1)) % q in sq]
            diff = [x for x in range(2, q) if (x * (x - 1)) % q not in sq]
            c = [0 if u == i else diff[0] if u == j else same.pop() for u in range(k)]

            def make(c):
                return [
                    tuple((x + l * y) % q for l in c)
                    for x, y in product(range(q), repeat=2)
                ]

            X = make(c)
            c[i] = 1
            Y = make(c)
        P, Q = verify(X, k, q), verify(Y, k, q)
        mask = sum(((sum(P[e]) + sum(Q[e])) % 2) << r for r, e in enumerate(types(k)))
        add(span, mask)
    assert len(span) == comb(k, 2) - 1
    return len(span)


def actual_completion():
    # An affine order-41 master over the
    # prime 41. Each coarse word receives a copy of Z4, with line-pair
    # corrections on distinct coarse parallel classes. The unselected words
    # form a fixed partial square.
    M = 41
    q = 4
    N = M * q
    base = [(x, y, (x + y) % q) for x, y in product(range(q), repeat=2)]
    pars = verify(base, 3, q)
    choices = []
    for i, j in types(3):
        for a in range(3):
            # Put the exceptional value at a, the opposite at a+1 and z.
            z = (a + 2) % q
            same = [u for u in range(q) if pars[i, j][u] == pars[i, j][0]]
            other = [u for u in range(q) if u not in same]
            rename = {same[0]: a, same[1]: (a + 3) % q, other[0]: a + 1, other[1]: z}
            cycle = {a: a + 1, a + 1: z, z: a}
            X = [w[:i] + (rename[w[i]],) + w[i + 1 :] for w in base]
            Y = [w[:i] + (cycle.get(w[i], w[i]),) + w[i + 1 :] for w in X]
            choices.append((i, j, a, X, Y))

    def build(flip):
        W = []
        clues = set()
        for y, x in product(range(M), repeat=2):
            coarse = [(x + i * y) % M for i in range(3)]
            F = base
            if y < len(choices):
                i, j, a, X, Y = choices[y]
                F = Y if (i, j, coarse[i], a) in flip else X
            for w in F:
                row = tuple(q * r + f for r, f in zip(coarse, w))
                W.append(row)
                if y >= len(choices):
                    clues.add(row)
        return W, clues

    W, clues = build(set())
    P = verify(W, 3, N)
    flip = set()
    want = {e: r.copy() for e, r in P.items()}
    for i, j in types(3):
        for g in range(M):
            # Independent, deterministic even errors on each group.
            err = [(7 * g + 3 * i + a * g + a // 2) % 2 for a in range(q - 1)]
            err.append(sum(err) % 2)
            for a, bit in enumerate(err):
                want[i, j][q * g + a] ^= bit
                if a < q - 1 and sum(err[: a + 1]) % 2:
                    flip.add((i, j, g, a))
    Y, same = build(flip)
    assert same == clues and clues <= set(Y)
    assert verify(Y, 3, N) == want
    print(
        f"Order {N}. Kept {len(clues)} cells fixed across {len(flip)} simultaneous pair switches. All {3 * N} final line signs checked."
    )


if __name__ == "__main__":
    for k, p, q in [(3, 0, 3), (4, 5, 11), (5, 5, 11), (6, 7, 13), (7, 7, 17)]:
        for i, j in types(k):
            pair_block(k, p, i, j)
        rank = sums(k, q)
        print(
            f"Width {k}. Checked {k * (k - 2)} pair switches and aggregate rank {rank}."
        )
    for n in range(2, 18):
        H = 4
        assert 2 * 3 + 3 * H * (n - 1) - 2 * (n - 1) == 10 * n - 4
        seen = set()
        for c in range(1 << (n - 1)):
            d = c ^ (c << 1)
            assert d.bit_count() % 2 == 0 and d not in seen
            seen.add(d)
        assert len(seen) == (1 << (n - 1))
    print("Exhausted path coefficients for lengths 2 to 17.")
    actual_completion()
    print("Passed.")

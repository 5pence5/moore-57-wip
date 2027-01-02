"""Independent, standard-library checks of the arguments in the accompanying note.
Python 3.10 or later. Assertions must be enabled. No network or input files.
"""

import sys
from itertools import combinations as C
from itertools import product
from math import comb
from random import Random

if not __debug__:
    raise RuntimeError("Run without -O so that every check is active.")
rng = Random(20270101)


def parity(p):
    # Number of elements minus number of cycles. Check the bijection as we go.
    n = len(p)
    seen = bytearray(n)
    z = 0
    for i in range(n):
        if seen[i]:
            continue
        j = i
        z ^= 1
        while not seen[j]:
            seen[j] = 1
            j = p[j]
            z ^= 1
        assert j == i
    return z


def insert(db, v, tag=0):
    while v:
        b = v.bit_length()
        if b not in db:
            db[b] = (v, tag)
            return True
        a, t = db[b]
        v ^= a
        tag ^= t
    return False


def solve(db, v):
    tag = 0
    while v:
        a, t = db[v.bit_length()]
        v ^= a
        tag ^= t
    return tag


def fieldsquare(q):  # prime q or F9 with a+bi encoded as a+3b and i^2=-1
    if q == 9:
        return (
            lambda x, y: (x % 3 + y % 3) % 3 + 3 * ((x // 3 + y // 3) % 3),
            lambda x, y: (
                (x * y - (x // 3) * (y // 3)) % 3
                + 3 * ((x * (y // 3) + y * (x // 3)) % 3)
            ),
        )
    return (lambda x, y: (x + y) % q, lambda x, y: (x * y) % q)


def lin(q, k, slopes=None):
    plus, times = fieldsquare(q)
    if slopes is None:
        slopes = list(range(k - 1)) + [None]
    return [
        tuple(y if a is None else plus(x, times(a, y)) for a in slopes)
        for x, y in product(range(q), repeat=2)
    ]


def sigma(A, n):
    assert len(A) == n * n
    return sum(
        parity([r[i] * n + r[j] for r in A]) << b
        for b, (i, j) in enumerate(C(range(len(A[0])), 2))
    )


def profiles(A, n, k):
    # k(k-2)n bits. At each i,x, map the first other coordinate to each remaining one.
    p = 0
    for i in range(k):
        b, *js = [j for j in range(k) if j != i]
        for a, j in enumerate(js):
            lines = [[-1] * n for _ in range(n)]
            for r in A:
                lines[r[i]][r[b]] = r[j]
            for x, v in enumerate(lines):
                assert -1 not in v
                p |= parity(v) << ((i * (k - 2) + a) * n + x)
    return p


def direct(k, u, v):
    return [
        tuple(a * u + b for a, b in zip(w, z)) for w in lin(v, k) for z in lin(u, k)
    ]


def local_pair(k, i, j, x, y):
    # k=3: order 6, k=4: order 9. The first inner block has all coarse labels zero.
    u = 3
    v = k - 1
    h = u * v
    L = direct(k, u, v)
    L = [
        tuple(
            1 - b if k == 4 and a < u * u and c == j and b < 2 else b
            for c, b in enumerate(row)
        )
        for a, row in enumerate(L)
    ]
    p = list(range(h))
    p.remove(x)
    p.remove(y)
    p = [x, *p[: u - 1], y, *p[u - 1 :]]
    # old 0 maps to x; old u maps to y. Old u+1 has same colour as u.
    r = p.copy()
    r[0], r[u], r[u + 1] = p[u], p[u + 1], p[0]

    def relabel(perm):
        return [z[:i] + (perm[z[i]],) + z[i + 1 :] for z in L]

    A, B = relabel(p), relabel(r)
    assert sigma(A, h) == sigma(B, h)
    a = [b for b in range(k) if b != i][1:].index(j)
    assert profiles(A, h, k) ^ profiles(B, h, k) == ((1 << x) | (1 << y)) << (
        (i * (k - 2) + a) * h
    )
    return A, B


def local_global(k, i, j):
    E = list(C(range(k), 2))
    if k == 3:
        A = direct(3, 3, 2)
        h = 6
        c = 3 - i - j
        B = [
            tuple(1 - x if a < 9 and d == c and x < 2 else x for d, x in enumerate(row))
            for a, row in enumerate(A)
        ]
    else:
        h = 9
        plus, times = fieldsquare(h)
        sq = {times(x, x) for x in range(1, h)}
        neg1 = next(x for x in range(h) if plus(x, 1) == 0)
        pos = [x for x in range(2, h) if (x in sq) == (plus(x, neg1) in sq)]
        neg = [x for x in range(2, h) if x not in pos]
        a = [0 if c == i else neg[0] if c == j else pos.pop() for c in range(k)]
        A = lin(h, k, a)
        a[i] = 1
        B = lin(h, k, a)
    assert (sigma(A, h) ^ sigma(B, h)) in (
        1 << E.index((i, j)),
        ((1 << len(E)) - 1) ^ (1 << E.index((i, j))),
    )
    return A, B


def finite_test(k, m):
    h = 3 * (k - 1)
    n = h * m
    E = list(C(range(k), 2))
    D = k * (k - 2) * (n - 1) + len(E) - 1
    # One spare coordinate is y. Each y indexes a parallel class of m blocks.
    jobs = []
    for i in range(k):
        for j in [j for j in range(k) if j != i][1:]:
            for a in range(h - 1):
                jobs.append(local_pair(k, i, j, a, a + 1))
    for e in E:
        jobs.extend([local_global(k, *e)] * 2)
    free = m - len(jobs)
    assert free > 0
    fixed = direct(k, 3, k - 1)
    jobs.extend([(fixed, fixed)] * free)
    blocks = []
    db = {}
    for y, (A, B) in enumerate(jobs):
        delta = profiles(A, h, k) ^ profiles(B, h, k)
        for x in range(m):
            w = tuple((x + i * y) % m for i in range(k))
            vec = 0
            for bit in range(k * (k - 2) * h):
                if (delta >> bit) & 1:
                    r, z = divmod(bit, h)
                    vec |= 1 << (r * n + w[r // (k - 2)] * h + z)
            insert(db, vec, 1 << len(blocks))
            blocks.append((w, A, B))
    assert len(db) == D

    def build(mask):
        out = []
        for b, (w, A, B) in enumerate(blocks):
            L = B if mask >> b & 1 else A
            out.extend(tuple(a * h + c for a, c in zip(w, z)) for z in L)
        assert len(out) == n * n
        return out

    Q = build(0)
    sigma(Q, n)
    base = profiles(Q, n, k)
    frozen = Q[-free * m * h * h :]
    del Q
    # Construct targets independently. With the reference convention,
    # aggregate(i;j) equals s(i,j) XOR s(i,base_i).
    for rep in range(3):
        s = {e: rng.randrange(2) for e in E}
        s.update({(j, i): s[i, j] ^ (comb(n, 2) % 2) for i, j in E})
        goal = 0
        for i in range(k):
            b, *js = [j for j in range(k) if j != i]
            for a, j in enumerate(js):
                v = rng.getrandbits(n - 1) if rep else 0
                v |= ((v.bit_count() % 2) ^ s[i, b] ^ s[i, j]) << (n - 1)
                goal |= v << ((i * (k - 2) + a) * n)
        mask = solve(db, goal ^ base)
        Q = build(mask)
        assert Q[-len(frozen) :] == frozen
        sigma(Q, n)
        assert profiles(Q, n, k) == goal
        del Q
    print(
        f"k={k}, n={n}, {len(db)}/{D} independent switches, {free * h} fixed entries per line, three targets verified"
    )


if __name__ == "__main__":
    finite_test(3, 23)
    if "--quick" not in sys.argv:
        finite_test(4, 79)
    print("Passed.")

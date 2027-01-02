"""Finite tests for weighted designs and switches. Python 3.10+ and NumPy.
The array entries are labels, never numerical approximations.
"""

import operator
from functools import lru_cache, reduce
from itertools import combinations, product

import numpy as np

if not __debug__:
    raise RuntimeError("Enable Python assertions.")

K = 4
pairs = list(combinations(range(K), 2))


def check(W, n, holes=()):
    """Sort every two-coordinate projection by counting its multiplicities."""
    assert W.shape == (n * n - sum(len(h) ** 2 for h in holes), K)
    assert W.min() >= 0 and W.max() < n
    expect = np.ones(n * n, dtype=np.int8)
    for h in holes:
        a = np.array(h)
        expect[(a[:, None] * n + a).ravel()] = 0
    for i, j in pairs:
        assert np.array_equal(
            np.bincount(W[:, i].astype(np.int64) * n + W[:, j], minlength=n * n), expect
        )


def sign(perm):
    p = perm.tolist()
    seen = bytearray(len(p))
    ans = len(p) % 2
    for i in range(len(p)):
        if seen[i]:
            continue
        ans ^= 1
        j = i
        while not seen[j]:
            seen[j] = 1
            j = p[j]
        assert i == j
    return ans


def profile(W, n):
    return sum(
        sign(W[:, i].astype(np.int64) * n + W[:, j]) << b
        for b, (i, j) in enumerate(pairs)
    )


def prime(n):
    return n >= 2 and all(n % p for p in range(2, int(n**0.5) + 1))


def field(n, k=K, slopes=None):
    assert prime(n) and n >= k
    if slopes is None:
        slopes = list(range(k))
    x, y = np.indices((n, n))
    return np.stack([(x + a * y).ravel() % n for a in slopes], axis=1).astype(np.int32)


def alt(n, i, j):
    sq = {x * x % n for x in range(1, n)}
    good = [x for x in range(2, n) if (x in sq) == ((x - 1) in sq)]
    bad = [x for x in range(2, n) if x not in good]
    v = [0 if c == i else bad[0] if c == j else good.pop() for c in range(K)]
    R = field(n, slopes=v)
    v[i] = 1
    S = field(n, slopes=v)
    assert (R[0] == 0).all() and (S[0] == 0).all()
    assert profile(R, n) ^ profile(S, n) == 1 << pairs.index((i, j))
    return R, S


def mul(x, y, n):
    # F4 and F8 in polynomial bases with X^2+X+1 and X^3+X+1.
    val = 0
    while y:
        if y & 1:
            val ^= x
        x <<= 1
        if x >= n:
            x ^= n + 3
        y >>= 1
    return val


def tr(z):
    square = mul(z, z, 8)
    a = z ^ square ^ mul(square, square, 8)
    assert a in (0, 1)
    return a


def idem(n):
    return [
        tuple(x ^ mul(b, x ^ y, n) for b in range(K))
        for x, y in product(range(n), repeat=2)
    ]


def trace_design(delta, remove):
    P = [(x, y) for x, y in product(range(8), repeat=2) if tr(mul(x, y, 8)) == delta]
    lines = []
    for c in range(8):
        lines.append([p for p in P if p[0] == c])
        for e in range(8):
            lines.append([p for p in P if p[1] == mul(c, p[0], 8) ^ e])
    H = [[p for p in P if p[0] == c] for c in range(1, 1 + remove)]
    R = [p for p in P if all(p not in h for h in H)]
    index = {p: a for a, p in enumerate(R + reduce(operator.iadd, H, []))}
    rows = [(i,) * K for i in range(len(R))]
    for line in lines:
        if not line or line in H:
            continue
        assert len(line) in (4, 8)
        rows.extend(
            tuple(index[line[a]] for a in w) for w in idem(len(line)) if w[0] != w[1]
        )
    return np.array(rows, dtype=np.int32)


def local():
    zero = trace_design(1, 0)
    one = np.array(
        [
            tuple(4 * b + a for a, b in zip(w, z))
            for w in idem(4)
            for z in idem(8)
            if z != (7,) * 4
        ],
        dtype=np.int32,
    )
    two = trace_design(0, 2)
    for d, W in enumerate((zero, one, two)):
        check(W, 28 + d * 4, [list(range(28 + 4 * i, 32 + 4 * i)) for i in range(d)])
    return zero, one, two


@lru_cache(None)
def ingredient(s, j, p=11):
    # k=4, h=4, a=28. Order 28p+4s+4j with a hole of size 4j.
    assert prime(p) and p >= 11
    parts = local()
    sq = sorted({x * x % p for x in range(1, p)})
    ordinary = [x for x in range(1, p) if x not in sq][:K]
    marked = sq[:s]
    intercepts = [x for x in range(1, p) if -x % p not in sq][:j]
    assert 0 <= s <= (p - 1) // 2 and 0 <= j <= (p - 1) // 2
    A = 28 * p + 4 * s
    out = []
    for u, v in product(range(p), repeat=2):
        bases = np.array([(u * x + v) % p for x in ordinary]) * 28
        starts = [
            28 * p + 4 * b for b, x in enumerate(marked) if (u * x + v - x * x) % p == 0
        ]
        if v in intercepts:
            starts.append(A + 4 * intercepts.index(v))
        assert len(starts) <= 2
        W = parts[len(starts)]
        R = W + bases
        for a, base in enumerate(starts):
            mask = (W >= 28 + 4 * a) & (W < 32 + 4 * a)
            R[mask] = base + W[mask] - 28 - 4 * a
        out.append(R)
    for b in range(s):
        out.append(28 * p + 4 * b + np.array(idem(4)))
    T = np.concatenate(out).astype(np.int32)
    check(T, A + 4 * j, [list(range(A, A + 4 * j))] if j else [])
    return T


def puncture(W, n):
    assert (W[0] == 0).all()
    return (W[1:] + n - 1) % n


def assemble(A, t, weights, table, fill, flex_weight, flip):
    # For a large instance use verify_outer() instead. No need to hold N^2 words.
    H = field(t, K + 1)
    W = []
    start = np.cumsum([0] + weights[:-1])
    slot = 0
    for w in H:
        b = w[-1]
        size = weights[b]
        localW = table[size]
        if size == flex_weight and slot < len(pairs):
            R, S = alt(A + size, *pairs[slot])
            localW = (R, S)[flip]
            if size == 1:
                localW = puncture(localW, A + 1)
            check(localW, A + size, [[A]] if size else [])
            slot += 1
        block = np.where(
            localW < A, localW + A * w[:K], A * t + int(start[b]) + localW - A
        )
        W.append(block.astype(np.int32))
    assert slot == len(pairs)
    W.append(A * t + fill)
    return np.concatenate(W)


def verify_outer(fill):
    # Each local projection is verified separately. Counting per class maps
    # every mixed pair, and the fill covers every exceptional-exceptional pair.
    A, t = 312, 83
    weights = [20] * 76 + [16, 1, 1] + [0] * 4
    assert len(weights) == t and sum(weights) == 1538
    H = field(t, K + 1)
    for i, j in combinations(range(K + 1), 2):
        assert len(set(zip(H[:, i], H[:, j]))) == t * t
    D = {
        20: ingredient(1, 5),
        16: ingredient(1, 4),
        1: puncture(field(313), 313),
        0: ingredient(1, 0),
    }
    for size, R in D.items():
        check(R, A + size, [list(range(A, A + size))] if size else [])
    check(fill, sum(weights))
    N = A * t + sum(weights)
    assert sum(t * len(D[b]) for b in weights) + len(fill) == N * N
    print(
        f"Even outer order {N}: verified by parts, {N * N} rows counted. No full array allocated."
    )


if __name__ == "__main__":
    parts = local()
    print("Holes: checked orders 28,32,36 with 0,1,2 holes of size four.")
    for s in (0, 1):
        for j in range(6):
            ingredient(s, j)
    print(
        "All twelve weighted ingredients with A=308 or 312 and hole sizes 0 to 20 passed."
    )
    for A, t, weights, table, fill, flex in [
        (
            312,
            5,
            [1, 1, 1, 4, 0],
            {1: puncture(field(313), 313), 4: ingredient(1, 1), 0: ingredient(1, 0)},
            field(7),
            1,
        ),
        (
            307,
            5,
            [1, 1, 1, 0, 0],
            {0: field(307), 1: puncture(ingredient(0, 0), 308)},
            np.array(
                [
                    (x, y, (x + y) % 3, (x + 2 * y) % 3)
                    for x, y in product(range(3), repeat=2)
                ],
                dtype=np.int32,
            ),
            0,
        ),
    ]:
        n = A * t + sum(weights)
        values = []
        for flip in (0, 1):
            W = assemble(A, t, weights, table, fill, flex, flip)
            check(W, n)
            values.append(profile(W, n))
        assert values[0] ^ values[1] == 63
        print(
            f"Full order {n}: {len(W)} words per array. Two sign vectors {values}. All six edge differences checked separately."
        )
        if n == 1538:
            verify_outer(W)
    print("Passed.")

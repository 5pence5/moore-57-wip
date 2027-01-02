"""Exact arithmetic certificate for Section 9 of rank-bounds.tex. Run with python3, assertions enabled."""

from collections import Counter, defaultdict
from fractions import Fraction as F
from functools import cache
from itertools import combinations
from math import comb

V, K, R, SCALE = 3250, 57, 11, 975
PETERSEN = (0, 266266000)
pools = defaultdict(list)


def bits(mask):
    return [i for i in range(mask.bit_length()) if (mask >> i) & 1]


def induced(h, vertices):
    return tuple(sum(((h[i] >> k) & 1) << j for j, k in enumerate(vertices))
                 for i in vertices)


@cache
def labels(h):
    return tuple((x.bit_count(), tuple(sorted(h[j].bit_count() for j in bits(x))))
                 for x in h)


@cache
def match(g, h, count=False):
    """Test isomorphism, or count all isomorphisms when count=True."""
    candidates = [[j for j, y in enumerate(labels(h)) if x == y] for x in labels(g)]
    order = sorted(range(len(g)), key=lambda i: len(candidates[i]))
    image = {}

    def search(t):
        if t == len(order):
            return 1
        i = order[t]
        total = 0
        skip = set()
        for j in candidates[i]:
            if j in skip or j in image.values():
                continue
            if any(((g[i] >> a) ^ (h[j] >> b)) & 1 for a, b in image.items()):
                continue
            # Unassigned twins can be transposed while fixing the partial map.
            twins = {k for k in candidates[i] if k not in image.values() and
                     (h[k] ^ h[j]) in (0, (1 << k) | (1 << j))}
            skip.update(twins)
            image[i] = j
            total += len(twins) * search(t + 1)
            del image[i]
            if not count and total:
                return 1
        return total

    return search(0)


@cache
def representative(h):
    pool = pools[tuple(sorted(labels(h)))]
    for g in pool:
        if match(g, h):
            return g
    pool.append(h)
    return h


@cache
def extensions(g):
    """One pair per legal neighbourhood, keeping repeated isomorphism types."""
    n = len(g)
    out = []
    for mask in range(1 << n):
        if any((g[i] >> j) & 1 or g[i] & g[j] for i, j in combinations(bits(mask), 2)):
            continue
        h = tuple(d | (((mask >> i) & 1) << n) for i, d in enumerate(g)) + (mask,)
        out.append((mask, representative(h)))
    return out


def induced_counts():
    graphs = [representative(())]
    counts = {(): (1, 1)}
    for n in range(1, R + 1):
        graphs = sorted({h for g in graphs for _, h in extensions(g)},
                        key=lambda h: -sum(x.bit_count() for x in h))
        assert len(graphs) == [1, 2, 3, 6, 11, 23, 48, 114, 293, 869, 2963][n - 1]
        total = [0, 0]
        for h in graphs:
            aut = match(h, h, True)
            i = min(range(n), key=lambda j: h[j].bit_count())
            d = h[i].bit_count()
            if d >= 3:
                assert n == 10 and aut == 120 and all(x.bit_count() == 3 for x in h)
                counts[h] = tuple(aut * p for p in PETERSEN)
            else:
                order = [j for j in range(n) if j != i] + [i]
                x = induced(h, order)
                g, u = induced(x, range(n - 1)), x[-1]
                choices = (V, K, 1)[d] - sum(a & u == u for a in g)
                larger = [f for w, f in extensions(g) if w != u and w & u == u]
                counts[h] = tuple(choices * base - sum(counts[f][a] for f in larger)
                                  for a, base in enumerate(counts[representative(g)]))
            assert all(c % aut == 0 for c in counts[h])
            copies = tuple(c // aut for c in counts[h])
            for a in (0, 1):
                total[a] += copies[a]
            yield h, copies
        assert total == [comb(V, n)] * 2
        print(f"order {n}: {len(graphs)} graphs", flush=True)


def traces(h):
    n = len(h)
    matrix = [[456 if i == j else (-64 if h[i] >> j & 1 else 1)
               for j in range(n)] for i in range(n)]
    power = matrix
    tr = [n]
    for j in range(1, R + 1):
        tr.append(sum(power[i][i] for i in range(n)))
        if j < R:
            power = [[sum(x * y for x, y in zip(row, col))
                      for col in matrix] for row in power]  # matrix symmetric
    # Newton identities recover the determinant.
    e = [1]
    for i in range(1, n + 1):
        num = sum((-1)**(j + 1) * tr[j] * e[i - j] for j in range(1, i + 1))
        assert num % i == 0
        e.append(num // i)
    return tr, e[-1]


def moments():
    spanning, deck = {}, {(): Counter()}
    sums = [[0] * (R + 1) for _ in PETERSEN]
    for h, copies in induced_counts():
        n = len(h)
        tr, det = traces(h)
        # Count types of proper nonempty induced subsets via all vertex deletions.
        sub = Counter()
        for i in range(n):
            g = induced(h, [j for j in range(n) if j != i])
            sub.update(deck[representative(g)])
        for u in sub:
            assert sub[u] % (n - len(u)) == 0
            sub[u] //= n - len(u)
            for j, val in enumerate(spanning[u]):
                tr[j] -= sub[u] * val
        sub[h] = 1
        deck[h], spanning[h] = sub, tr
        for a, num in enumerate(copies):
            weight = num * det * SCALE**(R - n)
            for j, val in enumerate(tr):
                sums[a][j] += weight * val
    return [[F(num, SCALE**(R + j)) for j, num in enumerate(row)] for row in sums]


def solve(matrix, rhs):
    rows = [row + [b] for row, b in zip(matrix, rhs)]
    n = len(rows)
    for j in range(n):
        k = next(k for k in range(j, n) if rows[k][j])
        rows[k], rows[j] = rows[j], rows[k]
        rows[j] = [x / rows[j][j] for x in rows[j]]
        for i in range(n):
            if i != j:
                rows[i] = [x - rows[i][j] * y for x, y in zip(rows[i], rows[j])]
    return [row[-1] for row in rows]


def minus_log_lower(x):
    t = (1 - x) / (1 + x)
    return 2 * sum(t**j / j for j in range(1, 701, 2))


def entropy_lower(m, digits):
    x = [F(d, 10000) for d in digits]
    n = len(x)
    matrix = [[u**j for u in x] + [j * u**(j - 1) for u in x] for j in range(2 * n)]
    w = solve(matrix, m[:2 * n])
    assert min(w[:n]) > 0
    log2_upper = sum(F(1, j * 2**j) for j in range(1, 100)) + F(1, 2**99)
    return sum(a * minus_log_lower(u) - b / u
               for a, b, u in zip(w[:n], w[n:], x)) / log2_upper


def verify():
    results = moments()
    assert results[0][:10] == results[1][:10]
    for p, m in zip(PETERSEN, results):
        assert m[:4] == [1520, F(46208, 65), F(96207184, 190125), F(44937274528, 111223125)]
        short = entropy_lower(m, [1440, 8204])
        full = entropy_lower(m, [167, 1452, 3669, 6185, 8399, 9699])
        print(f"Petersen count {p}, floors of bounds times 10^5:", int(short * 10**5),
              int(full * 10**5))
        assert short > F(242375, 100) and full > F(295113, 100)
    for q3, q5 in [(976, 976), (1299, 755), (517, 1289)]:
        assert (13 * 3**(1729 - q3) * 5**(1730 - q5))**100 < 2**295113
    print("Verified.")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Requires assertions")
    verify()

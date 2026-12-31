"""Check equation (1) and test Lemma 3 on the Hoffman–Singleton graph."""

from collections import Counter
from itertools import product

if not __debug__:
    raise SystemExit("Run without -O. The checks use assertions.")


def hoffman_singleton():
    """Five pentagons, five pentagrams, and the edges between them."""
    adjacent = [set() for _ in range(50)]

    def edge(x, y):
        adjacent[x].add(y)
        adjacent[y].add(x)

    for i, x in product(range(5), repeat=2):
        edge(5 * i + x, 5 * i + (x + 1) % 5)
        edge(25 + 5 * i + x, 25 + 5 * i + (x + 2) % 5)
        for j in range(5):
            edge(5 * i + x, 25 + 5 * j + (i * j + x) % 5)
    for x, y in product(range(50), repeat=2):
        common = 7 if x == y else int(y not in adjacent[x])
        assert len(adjacent[x] & adjacent[y]) == common
    return [[7 * (x == y) - (y in adjacent[x]) for y in range(50)] for x in range(50)]


def smith_valuations(matrix):
    """Count powers of 5 by unit pivoting, keeping three digits of precision.

    If there are no unit entries, all remaining entries are multiples of five.
    Divide them all by five and increment the valuation for the remaining block.
    Counts at level three include any zero factors.
    """
    a = [row[:] for row in matrix]
    counts = Counter()
    precision = 125
    level = 0
    while a and precision > 1:
        pivot = next(((i, j) for i, row in enumerate(a) for j, x in enumerate(row) if x % 5), None)
        if pivot is None:
            a = [[x // 5 for x in row] for row in a]
            precision //= 5
            level += 1
            continue
        i, j = pivot
        row = a.pop(i)
        inv = pow(row.pop(j), -1, precision)
        for k, other in enumerate(a):
            multiplier = other.pop(j) * inv
            a[k] = [(x - multiplier * y) % precision for x, y in zip(other, row)]
        counts[level] += 1
    if a:
        counts[3] = len(a)
    return counts


def main():
    laplacian = hoffman_singleton()
    full = smith_valuations(laplacian)
    reduced = smith_valuations([row[1:] for row in laplacian[1:]])
    assert full == reduced + Counter({3: 1})
    # Nonzero Laplacian eigenvalues 5 and 10 give a top power of 25.
    assert reduced == {0: 21, 1: 9, 2: 19} and reduced[2] == full[0] - 2
    print("Hoffman–Singleton: five-rank 21, with 9 factors of order 5 and 19 of order 25.")

    assert 50**1729 * 65**1520 == 3250 * 2**1728 * 5**4975 * 13**1519
    # Check the identities on the entire range where all exponents are nonnegative.
    # This does not assert that any particular rank can be realised.
    for e in range(2, 1522):
        m1, m2, m3 = 1521 - e, 1730 - e, e - 2
        assert e + m1 + m2 + m3 == 3249
        assert m1 + 2 * m2 + 3 * m3 == 4975
    print("Degree 57: Smith factor counts and matrix-tree order agree in equation (1).")


if __name__ == "__main__":
    main()

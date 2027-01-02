"""Check equation (2) and test Theorem 2 on the Hoffman–Singleton graph and the 27 lines."""

from collections import Counter
from itertools import combinations, product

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


def twenty_seven_lines():
    """The lines on a cubic surface, adjacent when they meet: parameters (27, 10, 1, 5)."""
    lines = [("a", i) for i in range(6)] + [("b", i) for i in range(6)]
    lines += [("c", *pair) for pair in combinations(range(6), 2)]

    def meet(x, y):
        x, y = sorted((x, y))
        if x[0] == "c":
            return not set(x[1:]) & set(y[1:])
        if x[0] == y[0]:
            return False
        return x[1] != y[1] if y[0] == "b" else x[1] in y[1:]

    adjacent = [{j for j, y in enumerate(lines) if meet(x, y)} for x in lines]
    for x, y in product(range(27), repeat=2):
        common = 10 if x == y else 1 if y in adjacent[x] else 5
        assert len(adjacent[x] & adjacent[y]) == common
    return [[10 * (x == y) - (y in adjacent[x]) for y in range(27)] for x in range(27)]


def smith_valuations(matrix, p=5, digits=3):
    """Count powers of p by unit pivoting, keeping a few digits of precision.

    If there are no unit entries, all remaining entries are multiples of p.
    Divide them all by p and increment the valuation for the remaining block.
    Counts at the last level include any zero factors.
    """
    a = [row[:] for row in matrix]
    counts = Counter()
    precision = p**digits
    level = 0
    while a and precision > 1:
        pivot = next(((i, j) for i, row in enumerate(a) for j, x in enumerate(row) if x % p), None)
        if pivot is None:
            a = [[x // p for x in row] for row in a]
            precision //= p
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
        counts[digits] = len(a)
    return counts


def main():
    laplacian = hoffman_singleton()
    full = smith_valuations(laplacian)
    reduced = smith_valuations([row[1:] for row in laplacian[1:]])
    assert full == reduced + Counter({3: 1})
    # Nonzero Laplacian eigenvalues 5 and 10 give a top power of 25.
    assert reduced == {0: 21, 1: 9, 2: 19} and reduced[2] == full[0] - 2
    print("Hoffman–Singleton: five-rank 21, with 9 factors of order 5 and 19 of order 25.")

    # Nonzero eigenvalues 15 (6 times) and 9 (20 times), so p = 3, c = 2, f = 6 and g = 20.
    lines = smith_valuations([row[1:] for row in twenty_seven_lines()[1:]], p=3, digits=4)
    assert lines == {0: 7, 2: 20 + 1 - 7, 3: 7 - 2}
    print("27 lines: three-rank 7, with 14 factors of order 9 and 5 of order 27.")

    assert 50**1729 * 65**1520 == 3250 * 2**1728 * 5**4975 * 13**1519
    # Check the identities on the entire range where all exponents are nonnegative.
    # This does not assert that any particular rank can be realised.
    for e in range(2, 1522):
        m1, m2, m3 = 1521 - e, 1730 - e, e - 2
        assert e + m1 + m2 + m3 == 3249
        assert m1 + 2 * m2 + 3 * m3 == 4975
    print("Degree 57: Smith factor counts and matrix-tree order agree in equation (2).")


if __name__ == "__main__":
    main()

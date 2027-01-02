"""Table 1 of paper 29: the parameters (n, k, l, 1) with l >= 2 even and n <= 3,000,000 that pass
the known conditions, and the test that k - l - 1 is not a perfect square.  Under a second."""
from math import isqrt

LIMIT = 3_000_000
TABLE = [
    (400, 21, 2), (23406, 155, 4), (241066, 495, 8), (350456, 595, 6),
    (535800, 737, 10), (567006, 755, 4), (2125740, 1463, 10), (2640610, 1629, 8),
]


def parameter_sets(limit, bagchi=True):
    """Eigenvalues b + l and -(b + 1), so that k - l - 1 = b (b + 1 + l)."""
    found = []
    l = 2
    while 1 + (l + 1 + l + 2) * (1 + l + 2) <= limit:       # the case b = 1
        b = 1
        while True:
            t = b * (b + 1 + l)
            k = l + 1 + t
            n = 1 + k + k * t
            if n > limit:
                break
            whole_lines = k % (l + 1) == 0 and n * (k // (l + 1)) % (l + 2) == 0
            whole_multiplicities = ((n - 1) * (b + 1) - k) % (2 * b + 1 + l) == 0
            if whole_lines and whole_multiplicities and (not bagchi or k >= (l + 1) * (l + 2)):
                found.append((n, k, l))
            b += 1
        l += 2
    return sorted(found)


def is_square(x):
    return isqrt(x) ** 2 == x


def main():
    found = parameter_sets(LIMIT)
    assert found == TABLE, found
    for n, k, l in found:
        assert n % 2 == 0 and not is_square(k - l - 1)
        print(f"({n}, {k}, {l}, 1): k - l - 1 = {k - l - 1}, not a square")
    squares = [p for p in parameter_sets(LIMIT, bagchi=False) if is_square(p[1] - p[2] - 1)]
    assert squares == [(1666, 45, 8)], squares
    print(f"PASS: {len(found)} parameter sets, none with k - l - 1 a square")


if __name__ == "__main__":
    main()

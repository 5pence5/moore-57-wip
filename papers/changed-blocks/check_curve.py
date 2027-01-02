"""The numbers F_M(n, m) of Proposition 1.2, the table for n = 57, and the case of 47 kept branches."""


def smallest(n, m, M=1):
    """F_M(n, m), or None if nothing can change."""
    best = None
    for c in range(2, min(M * m, n - 1) + 1):
        u = -(-(n - 1) // (c - 1))
        if u > m:
            continue
        total = c * u + (n - c) * max(u, -(-c // M))
        value = 1 - (-(total - n) // M)
        best = value if best is None else min(best, value)
    return best


for q in range(3, 15):
    for M in (1, 2, 3, 5):
        n = M * (q * q + q + 1)
        assert smallest(n, q * q, M) == (q + 1) * (q * q + 1)
        assert smallest(n, q, M) is None
for q in range(3, 15):
    assert smallest(q * q, q + 1) == q**3 - q
for n in range(4, 200):
    assert smallest(n, n) == 2 * n - 2
    for m in range(2, 15):
        assert (smallest(n, m) is None) == (n > m * m - m + 1)
table = {7: None, 50: 394, 51: 352, 52: 308, 54: 214, 55: 164, 56: 112, 57: 112}
assert all(smallest(57, m) == value for m, value in table.items())
assert all(smallest(57, m) == 400 for m in range(8, 50))
assert [smallest(47, 10), smallest(48, 9), smallest(49, 8)] == [322, 329, 336]
print("all checks passed")

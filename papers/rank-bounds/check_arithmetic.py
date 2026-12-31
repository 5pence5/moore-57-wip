"""Check the component constants and affine cancellation. Python 3 standard library."""

from fractions import Fraction
from math import ceil

if not __debug__:
    raise SystemExit("Run without -O. The checks use assertions.")

c = {1: Fraction(56)}
for k in range(1, 10):
    c[k + 1] = ((55 - 2 * k) * c[k] + 56) / (2 * (55 - k))
C = {k: ceil(v) for k, v in c.items()}
assert [C[k] for k in range(3, 11)] == [14, 8, 4, 3, 2, 2, 2, 2]
print("Component ceilings", [C[k] for k in range(3, 11)])


def triple_bound(e, b):
    g = [sum(b[: j + 1]) for j in range(13)]
    # Bounds (4) for s=1,2,3 using the computed two-fibre estimate at s=3.
    res = 3 * (2 * (316 + e) + (316 + e - g[2] + 111 - C[5] - 4 * (55 - b[3])))
    for s in range(4, 11):
        res += 2 * (316 + e - g[s - 1] + 111 - C[s - 1] - (55 - b[s]))
        l = 13 - s
        res += g[l + 1] - 55 - l * (55 - b[s])
    res += 3 * (316 + e - g[10] + 111 - C[10] - (55 - b[11]))
    res += 3 * (316 + e - g[11] + 55)
    return res


z = [0, 55, 55] + [0] * 10
v = triple_bound(0, z)
coefs = [triple_bound(0, [x + (i == j) for j, x in enumerate(z)]) - v for i in range(3, 13)]
assert v == 5411 and coefs == [-1] + [0] * 9 and triple_bound(1, z) - v == 29
print("Three times rank is at least 5411 - b_3 + 29(d-428)")
for d in range(424, 429):
    rank_min = ceil(Fraction(v - 55 + 29 * (d - 428), 3))
    rank_max = d * (d - 1) // 2 - 89376 - 218
    print("d", d, "rank lower", rank_min, "rank upper", rank_max)
    assert rank_min > rank_max

"""Checks the numbers in distance-regular.tex with exact arithmetic. Standard library only.

For each family it multiplies out E*E = E from the intersection array, checks that the denominators are
odd and that the entries are the ones printed in the paper. It also recomputes the vertex numbers and
degrees in Table 1 and the parity condition used for {154,150,15,1;1,15,150,154}."""
import pathlib
import re
from fractions import Fraction as F


def tables(b, c):
    """Sizes k_i, and the matrices of A_j acting on functions of the distance."""
    d = len(c)
    b, c = list(b) + [0], [0] + list(c)
    size = [1]
    for i in range(d):
        q, r = divmod(size[i] * b[i], c[i + 1])
        assert r == 0
        size.append(q)
    a = [b[0] - b[i] - c[i] for i in range(d + 1)]
    assert min(a) >= 0
    one = [[F(i == j) for j in range(d + 1)] for i in range(d + 1)]
    adj = [[F(0)] * (d + 1) for _ in one]
    for i in range(d + 1):
        adj[i][i] = F(a[i])
        if i:
            adj[i][i - 1] = F(c[i])
        if i < d:
            adj[i][i + 1] = F(b[i])
    mats = [one, adj]
    for i in range(1, d):
        new = mul(adj, mats[i])
        mats.append([[(new[r][s] - a[i] * mats[i][r][s] - b[i - 1] * mats[i - 1][r][s]) / c[i + 1]
                      for s in range(d + 1)] for r in range(d + 1)])
    return size, mats


def mul(x, y):
    return [[sum(p * q for p, q in zip(row, col)) for col in zip(*y)] for row in x]


def idempotent(b, c, e):
    size, mats = tables(b, c)
    square = [sum(e[j] * sum(m * v for m, v in zip(mats[j][i], e)) for j in range(len(e)))
              for i in range(len(e))]
    assert square == e, (b, c)
    assert all(x.denominator % 2 for x in e), (b, c)
    return size, mats


def hexagon(s, t):
    q, r = s * s + s * t + t * t, s * s * t * t + s * t + 1
    e = [F(q + (-1) ** i * F(s) ** (3 - i) * r) / ((s + 1) * q * r) for i in range(4)]
    size, _ = idempotent([s * (t + 1), s * t, s * t], [1, 1, t + 1], e)
    assert sum(size) == (s + 1) * r and sum(size) % 2 == 0
    assert e[1] == F(-t * (s - 1) * (s * s * t + s + t), q * r) < 0
    assert e[3] == F(-(s - 1) * (t * t - 1), q * r) and (e[3] < 0) == (t > 1)
    return e


def plane(s):
    hexagon(s, 1)
    size, mats = tables([2 * s, s, s], [1, 1, 2])
    n = sum(size)
    assert n == (s + 1) * (s * s + s + 1)
    g = [-2 * s, -s, 1, 2]  # entries of 2J - (A + I)(A + 2I)
    a2 = mul(mats[1], mats[1])
    for i in range(4):
        assert g[i] == 2 - a2[i][0] - 3 * mats[1][i][0] - 2 * (i == 0)
        square = sum(g[j] * sum(m * v for m, v in zip(mats[j][i], g)) for j in range(4))
        assert square.denominator == 1 and square % s == 0


def hexagon_flags(s):
    n = 3 * s * s * (s**4 + s * s + 1)
    top = [3*s**6 - 4*s**5 + 5*s**4 - 4*s**3 + 3*s**2, -s*s*(s - 1)*(2*s*s - s + 2), s*s*(s - 1)**2,
           -s*(s - 1)*(s*s + s + 1), s*(2*s*s - s + 2), (s - 1)**3, -2*(s - 1)**2]
    size, _ = idempotent([2 * s] + [s] * 5, [1] * 5 + [2], [F(x, n) for x in top])
    assert sum(size) % 2 == 0 and top[3] + s * top[5] == -3 * s * s * (s - 1)


def unitary(q):
    n = (q * q - 1) * (q * q - q + 1)
    e = [F(x, n) for x in ((q - 1)**3 * (q + 1), q + 1, q + 1, -q * (q - 2))]
    size, mats = idempotent([q*q - q, q*q - q - 2, q + 1], [1, 1, q*q - 2*q], e)
    assert sum(size) == q * q * (q * q - q + 1)
    assert mats[1][1][1] == 1


def main():
    for s in range(3, 40, 2):
        for t in range(2, 40):
            hexagon(s, t)
        plane(s)
        hexagon_flags(s)
    for q in range(4, 60, 2):
        unitary(q)
    text = pathlib.Path(__file__).with_name("distance-regular.tex").read_text()
    rows = re.findall(r"\\\{([\d,]+); ([\d,]+)\\\}\$\\enspace (\d+)(\*?)", text)
    for b, c, n, _ in rows:
        size, _ = tables([int(x) for x in b.split(",")], [int(x) for x in c.split(",")])
        assert sum(size) == int(n) and int(n) % 2 == 0, (b, c, n)
    assert len(rows) == 34 and sum(r[3] == "*" for r in rows) == 10
    k, b1, b2 = 154, 150, 15
    assert F(k * b1, 4) * (1 + k + F(k * b1, 2 * b2)) % 2 == 1
    print("hexagons, planes, flags of hexagons, unitary arrays, 34 rows of Table 1")
    print("all checks pass")


if __name__ == "__main__":
    main()

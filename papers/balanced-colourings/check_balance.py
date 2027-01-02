"""Recompute the numbers in "Nearly balanced two-colourings of sets that meet in few points".

  python3 check_balance.py             the table for planes, and the numbers for quadrangles and degree 57
  python3 check_balance.py 49 101      only these orders of planes

A bound 2P - k is listed when some weight on a small grid satisfies the condition of the paper, so
the values are upper bounds found in floating point. Needs NumPy and takes a few seconds.
"""
import sys
from fractions import Fraction
from math import comb, e, lgamma, log, pi, sqrt

import numpy as np


def log_comb(n, j):
    return lgamma(n + 1) - lgamma(j + 1) - lgamma(n - j + 1)


def coins(k):
    return np.array([np.exp(log_comb(k, i) - k * log(2)) for i in range(k + 1)])


def majority(q, own):
    """Law of the number of red points on a line l, for a random set of (m-1)/2 red lines.
    own = 1 if l itself is red. Each coefficient is a finite Fourier sum."""
    k, m = q + 1, q * q + q + 1
    r = (m - 1) // 2
    j = np.arange(q + 1)
    w, tot = coins(q), 2 * (j + own)
    red = np.where(tot > k, 1.0, np.where(tot == k, 0.5, 0.0))
    half = min(m // 2, int(9 * m / (pi * sqrt(m - 1))) + 1)
    th = 2 * pi * np.arange(-half, half + 1) / m
    ph = np.exp(1j * np.outer(th, j - q / 2))
    la, lb = np.log(ph @ (w * (1 - red))), np.log(ph @ (w * red))
    sh = np.exp(-1j * th * (r - own - (m - 1) / 2))
    p = np.array([(np.exp(log_comb(k, i) + (k - i) * la + i * lb) * sh).sum().real
                  for i in range(k + 1)])
    return np.maximum(p / p.sum(), 0)


def majority_exact(q, own):
    """The same law from integer arithmetic."""
    k, m = q + 1, q * q + q + 1
    r, bits = (m - 1) // 2, 2 * m + 64
    a = b = 0
    for j in range(q + 1):
        t, c = 2 * (j + own), 2 * comb(q, j)
        x = c if t > k else c // 2 if t == k else 0
        b += x << (bits * j)
        a += (c - x) << (bits * j)
    out = [comb(k, i) * ((a ** (k - i) * b ** i >> (bits * (r - own))) & ((1 << bits) - 1))
           for i in range(k + 1)]
    assert sum(out) == 2 ** k * comb(m - 1, r - own)
    return np.array([float(Fraction(o, sum(out))) for o in out])


def line_law(q, law=majority):
    m = q * q + q + 1
    return (law(q, 1) * ((m - 1) // 2) + law(q, 0) * ((m + 1) // 2)) / m


def union_bound(p, k, m):
    return next(2 * P - k for P in range((k + 1) // 2, k + 1)
                if m * (p[P + 1:].sum() + p[:k - P].sum()) < 1)


def local_lemma(k, others):
    p = coins(k)
    return next(2 * P - k for P in range((k + 1) // 2, k + 1)
                if e * 2 * p[P + 1:].sum() * (others + 1) <= 1)


def least_weight(p, k, m, half=None):
    """Smallest 2P - k allowed by the weight that is exponential up to P and linear after it.
    With half = h, the purely exponential weight and both conditions for equal halves."""
    i = np.arange(k + 1)
    for P in range((k + 1) // 2, k + 1):
        for rho in np.arange(0.02, 4, 0.02):
            if half is None:
                g = np.where(i <= P, (1 + rho) ** np.minimum(i - P, 0.0), 1 + (i - P) * rho)
            else:
                g = (1 + rho) ** (i - float(P))
            phi = m * (p * (g + g[::-1])).sum()
            gain = 0.9999 * (1 - (g[k - P - 1] if P < k else 0))
            if phi < (P + 1) * gain and (half is None or k * phi < (half - k + P + 1) * gain):
                return 2 * P - k


PLANES = {  # order: union bound, local lemma, least weight from coins, from majority
    49: (24, 26, 22, 18), 64: (29, 31, 25, 21), 81: (34, 36, 30, 24), 101: (38, 42, 34, 28),
    128: (45, 47, 37, 31), 256: (69, 73, 57, 45), 1009: (156, 162, 122, 96)}


def plane(q):
    k, m = q + 1, q * q + q + 1
    c = coins(k)
    return (union_bound(c, k, m), local_lemma(k, m - 1), least_weight(c, k, m),
            least_weight(line_law(q), k, m))


def main():
    orders = list(map(int, sys.argv[1:])) or list(PLANES)
    print("order: coins + union bound, coins + local lemma, least weight from coins, from majority")
    for q in orders:
        row = plane(q)
        print(f"{q}: {row}", flush=True)
        assert q not in PLANES or row == PLANES[q]
    if sys.argv[1:]:
        return
    for q in (9, 16, 25):
        gap = abs(line_law(q) - line_law(q, majority_exact)).max()
        print(f"order {q}: the law agrees with integer arithmetic to {gap:.0e}")
        assert gap < 1e-6
    k, m = 26, 651
    print("order 25: coins", union_bound(coins(k), k, m), "majority", union_bound(line_law(25), k, m))
    assert (union_bound(coins(k), k, m), union_bound(line_law(25), k, m)) == (16, 12)
    law = majority(101, 1)
    f = (2 * np.arange(103) - 102) / sqrt(102)
    mean = (law * f).sum()
    print("order 101, red line: shift %.2f, spread %.2f, in units of sqrt(k)"
          % (mean, sqrt((law * (f - mean) ** 2).sum())))
    for s, want in ((49, (26, 28)), (256, (73, 77))):
        k, m = s + 1, (s + 1) * (s * s + 1)
        row = local_lemma(k, s * (s + 1)), least_weight(coins(k), k, m)
        print(f"quadrangle of order ({s},{s}): local lemma {row[0]}, least weight {row[1]}")
        assert row == want
    c = coins(57)
    row = union_bound(c, 57, 3250), least_weight(c, 57, 3250), least_weight(c, 57, 3250, 1625)
    print("degree 57: union bound %d, least weight %d, equal halves %d" % row)
    assert row == (27, 23, 25)
    print("all checks passed")


if __name__ == "__main__":
    main()

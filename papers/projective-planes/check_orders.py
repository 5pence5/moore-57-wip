"""Theorem 1.1 of "Different projective planes differ in many incidences" for orders 16 to 63.

For each possible largest loss r this finds a lower bound for the distance T of a stable labelling.
It takes the inequalities of Lemmas 2.1 to 2.4 and finds the least total they allow, with exact
integers. Needs NumPy. Takes under a minute."""
import sys
import numpy as np


def loss(k, r, s):
    """Lemma 2.3: s lines through a point that loses r lines must lose at least this many points."""
    if s < 2:
        return 0
    best = None
    for c in range(min(s, k - r) + 1):
        pairs = s * (s - 1) - c * (c - 1)
        if pairs == 0:
            return 0
        here = min(
            max(-(-pairs // t), (t - 1) + t * (s - t) - max(0, c - 1))
            for t in range(2, min(s, (2 * k + 1 - r) // 2, r + 1) + 1)
        )
        best = here if best is None else min(best, here)
    return max(best, 0)


def least_distance(n):
    """Pairs (r, bound) for every r that Lemma 2.2 leaves open."""
    k, out = n + 1, []
    near = [0] + [max(f * (k - f), loss(k, f, k)) for f in range(1, k + 1)]
    for r in range(1, k + 1):
        if r * ((k - r) ** 2 - n) >= n * n - n:
            continue
        # the s lines through x that lose least must lose need[s] points between them
        need = [loss(k, r, s) for s in range(k + 1)]
        need[k] = max(need[k], r * (k - r))
        top = max(need)
        best = np.full((k + 1, top + 1), 10**9)
        best[0, 0] = 0
        for f in range(r + 1):  # losses in increasing order
            cost = max(0, near[f] - n)
            to = np.minimum(np.arange(top + 1) + f, top)
            for s in range(k):
                np.minimum.at(best[s + 1], to, best[s] + cost)
                best[s + 1][: need[s + 1]] = 10**9
        out.append((r, int(best[k].min())))
    return out


for order in range(9, 64):
    bounds = least_distance(order)
    worst = min((b for _, b in bounds), default=None)
    done = all(b >= order**2 - order for _, b in bounds)
    print(order, order**2 - order, worst, "proved" if done else "not proved", flush=True)
    if order >= 16 and not done:
        sys.exit("failed")

"""Check the affine-plane obstruction on small models with unsplit point sets.
These instances test the deduction from mergers, not the covering theorem.
"""

from itertools import combinations, product
from math import ceil

if not __debug__:
    raise RuntimeError("Enable Python assertions.")


def line(x, y, g, q):
    return x if g == q else (y - g * x) % q


def audit(q, trim):
    # Remove a line's worth of points in general position: the parabola
    # meets any affine line in at most two points. The full example uses all points.
    P = [(x, y) for x, y in product(range(q), repeat=2) if not trim or y != (x * x) % q]
    dirs = list(range(q + 1))
    pairs = [(g * g % q, (g * g + 1) % q) for g in dirs]
    W = [[line(x, y, g, q) for g in dirs] for x, y in P]
    C = [[(-1 if val in pairs[g] else val) for g, val in enumerate(w)] for w in W]
    n = len(P)
    M = [[{i for i, w in enumerate(W) if w[g] == v} for v in pairs[g]] for g in dirs]
    b = min(len(A) for sides in M for A in sides)
    assert b >= q - 2
    # All-direction exact repair by deleting a minimum union of constituents.
    best = n
    for choices in product((0, 1), repeat=q + 1):
        removed = set().union(*(M[g][c] for g, c in enumerate(choices)))
        if len(removed) >= best:
            continue
        J = set(range(n)) - removed
        for g, h in combinations(dirs, 2):
            assert len({(C[x][g], C[x][h]) for x in J}) == len(J)
        best = len(removed)
    assert best >= ceil((q + 1) * b * b / (2 * q))
    # For every small projection, verify the geometric premise for every
    # cross-constituent pair and the second moment for a sample line choice.
    projections = 0
    for t in range(min(b, 3)):
        for dropped in combinations(dirs, t):
            kept = sorted(set(dirs) - set(dropped))
            r = len(kept)
            for g in kept:
                for x in M[g][0]:
                    ok = [
                        y for y in M[g][1] if sum(C[x][d] == C[y][d] for d in kept) < 2
                    ]
                    assert len(ok) <= t
            # Sum of degrees squared on the whole plane, for one concrete choice.
            counts = [
                sum(line(x, y, g, q) == pairs[g][g % 2] for g in kept)
                for x, y in product(range(q), repeat=2)
            ]
            assert sum(c * c for c in counts) == r * (q + r - 1)
            projections += 1
    print(
        f"q={q}, points={n}, b={b}, lower bound {ceil((q + 1) * b * b / (2 * q))}, exact minimum row deletions {best}, projections {projections}."
    )


if __name__ == "__main__":
    for prime in [5, 7, 11]:
        for trim in (False, True):
            audit(prime, trim)
    print("Passed.")

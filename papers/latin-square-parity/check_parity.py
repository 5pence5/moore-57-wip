#!/usr/bin/env python3
"""Checks for the note on parities of orthogonal arrays. Standard library only, under a minute."""
import itertools, random

class Field:
    """F_p, or F_9 = F_3[i] with i^2 = -1."""
    def __init__(self, q):
        self.q = q
        if q == 9:
            e = [(a, b) for a in range(3) for b in range(3)]
            ix = {x: i for i, x in enumerate(e)}
            self.add = [[ix[(a+c) % 3, (b+d) % 3] for c, d in e] for a, b in e]
            self.mul = [[ix[(a*c-b*d) % 3, (a*d+b*c) % 3] for c, d in e] for a, b in e]
        else:
            self.add = [[(a+b) % q for b in range(q)] for a in range(q)]
            self.mul = [[a*b % q for b in range(q)] for a in range(q)]
        self.neg = [r.index(0) for r in self.add]
        self.squares = {self.mul[a][a] for a in range(1, q)}
    def nonsquare(self, a, b):           # 1 if b - a is a nonsquare
        return int(self.add[b][self.neg[a]] not in self.squares)

def parity(p):
    seen = bytearray(len(p)); s = 0
    for i in range(len(p)):
        n = 0
        while not seen[i]:
            seen[i] = 1; i = p[i]; n += 1
        if n: s ^= (n - 1) & 1
    return s

def linear(F, a):                        # rows of the array with entries x + a_i y
    return [[F.add[x][F.mul[c][y]] for c in a] for x in range(F.q) for y in range(F.q)]

def sigma(A, n):                         # parities read from the array; fails if A is not an OA
    k = len(A[0]); out = []
    for i, j in itertools.combinations(range(k), 2):
        p = [r[i]*n + r[j] for r in A]
        assert sorted(p) == list(range(n*n)), "not an orthogonal array"
        out.append(parity(p))
    return out

def formula(F, a):
    return [F.nonsquare(x, y) for x, y in itertools.combinations(a, 2)]

def bits(v): return sum(b << i for i, b in enumerate(v))

def basis(F, k, base, rng):
    """Injective maps whose difference vectors from `base` form a basis."""
    piv, maps, full = {}, [], k*(k-1)//2
    for _ in range(200000):
        a = rng.sample(range(F.q), k)
        x = bits(formula(F, a)) ^ bits(formula(F, base)); tag = 1 << len(maps)
        while x and x.bit_length() in piv:
            y, t = piv[x.bit_length()]; x ^= y; tag ^= t
        if x:
            piv[x.bit_length()] = (x, tag); maps.append(a)
            if len(maps) == full: return piv, maps
    raise AssertionError("rank below %d" % full)

def main():
    rng = random.Random(1)
    for q in (5, 7, 9, 11, 13):
        F = Field(q)
        for a, b in itertools.permutations(range(q), 2):
            assert sigma(linear(F, [a, b]), q) == [F.nonsquare(a, b)]
        for k in range(2, q-1):
            basis(F, k, list(range(k)), rng)
        print(f"q={q}: sign formula for all {q*(q-1)} ordered pairs; differences span for k=2..{q-2}")
    for q, k, m in ((5, 2, 2), (5, 3, 2), (5, 3, 3), (7, 4, 3), (9, 4, 3), (7, 5, 5), (9, 6, 5)):
        F, M = Field(q), Field(m) if m % 2 else None
        outer = linear(M, list(range(k))) if M and k <= m else \
            [[(x + c*y) % m for c in range(k-1)] + [y] for x in range(m) for y in range(m)]
        assert all(len({(r[i], r[j]) for r in outer}) == m*m for i, j in itertools.combinations(range(k), 2))
        base = list(range(k)); piv, maps = basis(F, k, base, rng); d = k*(k-1)//2
        assert d <= m*m
        def build(choice):
            return [[s*m + t for s, t in zip(r, T)] for T, a in zip(outer, choice) for r in linear(F, a)]
        start = bits(sigma(build([base]*(m*m)), q*m))
        targets = range(2**d) if d <= 6 else [rng.getrandbits(d) for _ in range(20)]
        for target in targets:
            x, tag = target ^ start, 0
            while x:
                y, t = piv[x.bit_length()]; x ^= y; tag ^= t
            choice = [maps[i] if i < d and tag >> i & 1 else base for i in range(m*m)]
            assert bits(sigma(build(choice), q*m)) == target
        print(f"q={q} k={k} m={m}: order {q*m}, {len(targets)} of {2**d} parity vectors requested, all built")
    F = Field(19); seen = {bits(formula(F, a)) for a in itertools.permutations(range(19), 5)}
    assert len({min(v, v ^ 1023) for v in seen}) == 512
    print("q=19: one field gives all 512 parities for k=5")
    print("All checks passed.")

if __name__ == "__main__":
    main()
